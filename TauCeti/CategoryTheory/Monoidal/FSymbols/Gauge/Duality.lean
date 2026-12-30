/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Duality
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Basic
import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.SelfDual
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.Subsingleton
import TauCeti.LinearAlgebra.Matrix.TensorProduct

/-!
# Duality of labels under gauges

Let `P` be F-symbols over a commutative semiring and `a ↦ ā` an involution of the labels that gives
duals (`TauCeti.FSymbols.IsDuality`). It also gives duals for the F-symbols `g • P` of every
normalized gauge `g`. The gauge rescales the basis vectors of `ā ⊗ a → u` and of `a ⊗ ā → u` by
units `x_a` and `y_a = x_ā`, and the zigzag scalar becomes `(x_a / y_a) s_a`. If `ā = a` the two
units agree, and `s_a` is gauge invariant.

## Main definitions

* `TauCeti.FSymbols.IsDuality.gaugeScalar`: the homomorphism `g ↦ x_a` from the group of gauges.

## Main results

* `TauCeti.FSymbols.isDuality_smul_iff`: a normalized gauge does not change which involutions give
  duals.
* `TauCeti.FSymbols.IsDuality.scalar_smul`: the zigzag scalars after a gauge, in terms of entries of
  the gauge.
* `TauCeti.FSymbols.IsDuality.scalar_smul_eq_gaugeScalar`: the same in terms of `gaugeScalar`.
* `TauCeti.FSymbols.IsDuality.scalar_smul_of_bar_eq`: gauge invariance for a label which is its own
  dual.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.2, eq. (186), p. 74, for the scalar `s_a`, and §E.6.1, (239)-(242), pp. 90-91, for
  gauges, both over `ℂ`.
-/

public section

namespace TauCeti.FSymbols

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R] {N : FusionRules ι}
  {P : FSymbols R N} {bar : ι → ι}

/-- If `a ↦ bar a` gives duals for `P`, it gives duals for `g • P`, for every normalized gauge
`g`. -/
theorem IsDuality.smul (h : P.IsDuality bar) (g : N.gaugeGroup R) : (g • P).IsDuality bar where
  involutive := h.involutive
  N_bar_self_unit := h.N_bar_self_unit
  isUnit a i k := by
    have h₁ := h.N_bar_self_unit a
    have h₂ := h.N_self_bar_unit a
    have := Fin.subsingleton_iff_le_one.2 h₁.le
    have := Fin.subsingleton_iff_le_one.2 h₂.le
    -- The entries of the invertible `1 × 1` matrices of the gauge are units.
    have hg := (g.val (bar a) a N.unit).val_mul_inv_apply_of_subsingleton i
    have hg' := (g.val a (bar a) N.unit)⁻¹.val_mul_inv_apply_of_subsingleton k
    rw [FusionRules.gaugeGroup.smul_fSymbols_toPreFSymbols,
      FusionRules.gaugeGroup.smul_F_unit_unit g _ h₁.le h₂.le]
    exact ((IsUnit.of_mul_eq_one _ hg).mul (h.isUnit a i k)).mul (.of_mul_eq_one _ hg')

/-- A normalized gauge does not change which involutions of the labels give duals. -/
@[simp]
theorem isDuality_smul_iff (g : N.gaugeGroup R) : (g • P).IsDuality bar ↔ P.IsDuality bar :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using h.smul g⁻¹, fun h ↦ h.smul g⟩

/-- **The zigzag scalar after a gauge**: a normalized gauge `g` multiplies `s_a` by its scalar on
`bar a ⊗ a → u` and the inverse of its scalar on `a ⊗ bar a → u`. -/
theorem IsDuality.scalar_smul (h : P.IsDuality bar) (g : N.gaugeGroup R) (a : ι)
    (i : Fin (N.N (bar a) a N.unit)) (k : Fin (N.N a (bar a) N.unit)) :
    ((h.smul g).scalar a : R) =
      (g.val (bar a) a N.unit).val i i * h.scalar a * (g.val a (bar a) N.unit).inv k k := by
  rw [← (h.smul g).F_unit_eq_scalar rfl i k, ← h.F_unit_eq_scalar rfl i k,
    FusionRules.gaugeGroup.smul_fSymbols_toPreFSymbols,
    FusionRules.gaugeGroup.smul_F_unit_unit g _ (h.N_bar_self_unit a).le (h.N_self_bar_unit a).le]

namespace IsDuality

variable (h : P.IsDuality bar) (g : N.gaugeGroup R)

/-- The unit `x_a` by which a normalized gauge rescales the basis vector of `ā ⊗ a → u`, as a
homomorphism from the group of gauges. Its value at `ā` is the unit `y_a` for `a ⊗ ā → u`. -/
noncomputable def gaugeScalar (a : ι) : N.gaugeGroup R →* Rˣ where
  -- The gauge on `ā ⊗ a → u` is an invertible `1 × 1` matrix.
  toFun g := Units.map (Matrix.finOneAlgEquiv R R).symm.toMonoidHom
    ((finCongr (h.N_bar_self_unit a)).reindexGL R (g.val (bar a) a N.unit))
  map_one' := by simp only [Subgroup.coe_one, Pi.one_apply, map_one]
  map_mul' g g' := by simp only [Subgroup.coe_mul, Pi.mul_apply, map_mul]

/-- The defining property of `TauCeti.FSymbols.IsDuality.gaugeScalar`. The label `a'` is `bar a`; it
is a variable, so that the lemma also applies to `bar a` and its dual `a`. -/
theorem gauge_val_apply {a a' : ι} (ha : bar a = a') (i j : Fin (N.N a' a N.unit)) :
    (g.val a' a N.unit).val i j = h.gaugeScalar a g := by
  subst ha
  have := Fin.subsingleton_iff_le_one.2 (h.N_bar_self_unit a).le
  rw [Subsingleton.elim i ((finCongr (h.N_bar_self_unit a)).symm 0),
    Subsingleton.elim j ((finCongr (h.N_bar_self_unit a)).symm 0)]
  simp [gaugeScalar]

/-- The entry of the inverse gauge on `ā ⊗ a → u` is the inverse of
`TauCeti.FSymbols.IsDuality.gaugeScalar`. -/
theorem gauge_inv_apply {a a' : ι} (ha : bar a = a') (i j : Fin (N.N a' a N.unit)) :
    (g.val a' a N.unit).inv i j = ↑(h.gaugeScalar a g)⁻¹ := by
  rw [← map_inv, ← h.gauge_val_apply g⁻¹ ha i j, Subgroup.coe_inv, Pi.inv_apply, Pi.inv_apply,
    Pi.inv_apply, Units.inv_eq_val_inv]

/-- A normalized gauge does not rescale the basis vector of `u ⊗ u → u`. -/
@[simp]
theorem gaugeScalar_unit : h.gaugeScalar N.unit = 1 := by
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  rw [← h.gauge_val_apply g h.bar_unit (N.unitLeft N.unit) (N.unitLeft N.unit),
    FusionRules.gaugeGroup.unit_left, Units.val_one, Matrix.one_apply_eq, one_apply,
    Units.val_one]

/-- **The zigzag scalar after a gauge**, in terms of `TauCeti.FSymbols.IsDuality.gaugeScalar`: the
scalar `s_a` is multiplied by `x_a / y_a`. -/
theorem scalar_smul_eq_gaugeScalar (a : ι) :
    (h.smul g).scalar a = h.gaugeScalar a g * h.scalar a * (h.gaugeScalar (bar a) g)⁻¹ :=
  Units.ext <| by
    rw [h.scalar_smul g a ⟨0, h.N_bar_self_unit_pos rfl⟩ ⟨0, h.N_self_bar_unit_pos rfl⟩,
      h.gauge_val_apply g rfl, h.gauge_inv_apply g (h.involutive a), Units.val_mul, Units.val_mul]

end IsDuality

/-- The zigzag scalar of a label which is its own dual is gauge invariant. -/
theorem IsDuality.scalar_smul_of_bar_eq (h : P.IsDuality bar) (g : N.gaugeGroup R) {a : ι}
    (ha : bar a = a) : (h.smul g).scalar a = h.scalar a := by
  rw [h.scalar_smul_eq_gaugeScalar, ha, mul_right_comm, mul_inv_cancel, one_mul]

end TauCeti.FSymbols
