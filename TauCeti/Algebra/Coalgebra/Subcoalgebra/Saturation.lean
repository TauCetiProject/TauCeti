/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Basic
public import TauCeti.Algebra.Module.Projective.Saturation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.Dual.Torsionless
import TauCeti.LinearAlgebra.TensorProduct.Intersection

/-!
# Saturations of subcoalgebras

Let `B` be a coalgebra over a Dedekind domain `R` whose underlying module is flat, and let `D` be a
subcoalgebra of `B`. The saturation of `D`, the set of all `x` with `a • x ∈ D` for some nonzero
`a`, is again a subcoalgebra. If `B` is projective and `D` is finitely generated, both as modules,
then the saturation is finitely generated, and a direct summand of `B` as a module.

The saturation `T` is a subcoalgebra for the following reason. The quotient `B ⧸ T` is torsion-free,
hence flat, so `(B ⧸ T) ⊗ B` and `B ⊗ (B ⧸ T)` are torsion-free. If `a • c ∈ D` with `a ≠ 0`, then
the image of `a • Δ c` in both modules is zero, hence so is the image of `Δ c`. This means that
`Δ c` lies in `T ⊗ T`.

## Main declarations

* `TauCeti.Subcoalgebra.saturation`: the saturation, as a subcoalgebra.
* `TauCeti.Subcoalgebra.saturation_le_saturation_iff`: it is the smallest saturated subcoalgebra
  containing `D`.
* `TauCeti.Subcoalgebra.saturation_toSubmodule_fg`: it is finitely generated if `D` is.
* `TauCeti.Subcoalgebra.exists_leftInverse_subtype_saturation`: it is a retract of `B` if `D` is
  finitely generated.

## References

* J.-P. Serre, *Groupes de Grothendieck des schémas en groupes réductifs déployés*, Publications
  Mathématiques de l'IHÉS 34 (1968), §1, for coalgebras over a principal ideal domain.
-/

public section

open scoped TensorProduct

namespace TauCeti.Subcoalgebra

variable {R B : Type*} [CommRing R] [IsDedekindDomain R] [AddCommGroup B] [Module R B]
  [Coalgebra R B]

section Flat

variable [Module.Flat R B] (D : Subcoalgebra R B)

/-- The saturation of a subcoalgebra `D` of a flat coalgebra over a Dedekind domain: the
subcoalgebra of all `x` with `a • x ∈ D` for some nonzero `a`. -/
def saturation : Subcoalgebra R B :=
  .ofSubmodule (Submodule.saturation (nonZeroDivisors R) D.toSubmodule) fun c hc ↦ by
    obtain ⟨a, ha, hac⟩ := Submodule.mem_saturation_iff.mp hc
    set T := Submodule.saturation (nonZeroDivisors R) D.toSubmodule
    have : Module.IsTorsionFree R (B ⧸ T) :=
      Submodule.isClosed_saturation_nonZeroDivisors_iff.mp
        ((Submodule.saturation _).isClosed_closure _)
    have hD : T.mkQ ∘ₗ D.carrier.subtype = 0 := LinearMap.ext fun x ↦
      (Submodule.Quotient.mk_eq_zero T).mpr (Submodule.mem_saturation_of_mem x.property)
    obtain ⟨t, ht⟩ := D.comul_mem (mem_toSubmodule.mp hac)
    have hmem : Coalgebra.comul (R := R) c ∈
        LinearMap.ker (T.mkQ.rTensor B) ⊓ LinearMap.ker (T.mkQ.lTensor B) := by
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩ <;> refine LinearMap.mem_ker.mpr <|
        smul_right_injective _ (nonZeroDivisors.ne_zero ha) ?_
      · simp only [smul_zero, ← map_smul]
        rw [← ht, LinearMap.rTensor_def, TensorProduct.map_map, hD, TensorProduct.map_zero_left,
          LinearMap.zero_apply]
      · simp only [smul_zero, ← map_smul]
        rw [← ht, LinearMap.lTensor_def, TensorProduct.map_map, hD, TensorProduct.map_zero_right,
          LinearMap.zero_apply]
    have : Module.Flat R (B ⧸ LinearMap.ker T.mkQ) := by
      rw [Submodule.ker_mkQ]
      infer_instance
    rwa [LinearMap.ker_rTensor_inf_ker_lTensor, Submodule.ker_mkQ] at hmem

/-- The underlying submodule of the saturation is the saturation of the underlying submodule. -/
@[simp]
theorem saturation_toSubmodule :
    D.saturation.toSubmodule = Submodule.saturation (nonZeroDivisors R) D.toSubmodule :=
  ofSubmodule_carrier _ _

/-- An element lies in the saturation of `D` if and only if some nonzerodivisor multiplies it into
`D`. -/
@[simp]
theorem mem_saturation_iff {x : B} : x ∈ D.saturation ↔ ∃ a ∈ nonZeroDivisors R, a • x ∈ D := by
  rw [← mem_toSubmodule, saturation_toSubmodule, Submodule.mem_saturation_iff]
  simp only [mem_toSubmodule]

/-- A subcoalgebra lies in its saturation. -/
theorem le_saturation : D ≤ D.saturation := by
  rw [← toSubmodule_le_toSubmodule, saturation_toSubmodule]
  exact (Submodule.saturation _).le_closure _

/-- The saturation is monotone in the subcoalgebra. -/
theorem saturation_mono {D E : Subcoalgebra R B} (h : D ≤ E) : D.saturation ≤ E.saturation := by
  rw [← toSubmodule_le_toSubmodule, saturation_toSubmodule, saturation_toSubmodule]
  exact (Submodule.saturation _).monotone (toSubmodule_le_toSubmodule.mpr h)

/-- Saturation is idempotent. -/
@[simp]
theorem saturation_saturation : D.saturation.saturation = D.saturation :=
  SetLike.ext fun x ↦ by
    rw [← mem_toSubmodule, ← mem_toSubmodule, saturation_toSubmodule, saturation_toSubmodule,
      ClosureOperator.idempotent]

variable {D} in
/-- The saturation of `D` is the smallest saturated subcoalgebra containing `D`. -/
theorem saturation_le_saturation_iff {E : Subcoalgebra R B} :
    D.saturation ≤ E.saturation ↔ D ≤ E.saturation := by
  rw [← toSubmodule_le_toSubmodule, ← toSubmodule_le_toSubmodule, saturation_toSubmodule,
    saturation_toSubmodule, ← ClosureOperator.le_closure_iff]

end Flat

variable [Module.Projective R B] {D : Subcoalgebra R B} (hD : D.toSubmodule.FG)

include hD

/-- The saturation of a finitely generated subcoalgebra of a projective coalgebra is finitely
generated. -/
theorem saturation_toSubmodule_fg : D.saturation.toSubmodule.FG := by
  rw [saturation_toSubmodule]
  exact hD.saturation_nonZeroDivisors (Module.eval_apply_injective R)

/-- The saturation of a finitely generated subcoalgebra of a projective coalgebra is a retract of
the coalgebra, as a module. -/
theorem exists_leftInverse_subtype_saturation :
    ∃ r : B →ₗ[R] D.saturation.toSubmodule, r ∘ₗ D.saturation.toSubmodule.subtype = .id := by
  rw [saturation_toSubmodule]
  exact hD.exists_leftInverse_subtype_saturation

end TauCeti.Subcoalgebra
