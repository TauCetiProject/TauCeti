/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Duality
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Basic
import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.SelfDual

/-!
# Duality of labels under gauges

Let `P` be F-symbols over a commutative semiring and `a ↦ ā` an involution of the labels that gives
duals (`TauCeti.FSymbols.IsDuality`). It also gives duals for the F-symbols `g • P` of every
normalized gauge `g`. The gauge rescales the basis vectors of `ā ⊗ a → u` and of `a ⊗ ā → u` by
scalars `x_a` and `y_a`, and the zigzag scalar becomes `(x_a / y_a) s_a`. If `ā = a` the two scalars
agree, and `s_a` is gauge invariant.

## Main results

* `TauCeti.FSymbols.isDuality_smul_iff`: a normalized gauge does not change which involutions give
  duals.
* `TauCeti.FSymbols.IsDuality.scalar_smul`: the zigzag scalars after a gauge.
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
    -- A diagonal entry of an invertible `1 × 1` matrix is a unit.
    have hg : (g.val (bar a) a N.unit).val i i * (g.val (bar a) a N.unit).inv i i = 1 := by
      have e := congrFun (congrFun (g.val (bar a) a N.unit).val_inv i) i
      rwa [Matrix.mul_apply, Fintype.sum_subsingleton _ i, Matrix.one_apply_eq] at e
    have hg' : (g.val a (bar a) N.unit).inv k k * (g.val a (bar a) N.unit).val k k = 1 := by
      have e := congrFun (congrFun (g.val a (bar a) N.unit).inv_val k) k
      rwa [Matrix.mul_apply, Fintype.sum_subsingleton _ k, Matrix.one_apply_eq] at e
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

/-- The zigzag scalar of a label which is its own dual is gauge invariant. -/
theorem IsDuality.scalar_smul_of_bar_eq (h : P.IsDuality bar) (g : N.gaugeGroup R) {a : ι}
    (ha : bar a = a) : (h.smul g).scalar a = h.scalar a := by
  let i : Fin (N.N a a N.unit) := ⟨0, h.N_bar_self_unit_pos ha⟩
  have hN : N.N a a N.unit ≤ 1 := by simpa only [ha] using (h.N_bar_self_unit a).le
  refine Units.ext ?_
  rw [← (h.smul g).F_unit_eq_scalar ha i i, ← h.F_unit_eq_scalar ha i i,
    FusionRules.gaugeGroup.smul_fSymbols_toPreFSymbols,
    FusionRules.gaugeGroup.smul_F_unit_unit_self g _ hN]

end TauCeti.FSymbols
