/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.LinearAlgebra.End.FamilyInvariant
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Diagonal scalar endomorphisms of an internal direct sum

Given an internal direct sum `hV : DirectSum.IsInternal V` of submodules `V : ι → Submodule R M`
over a commutative semiring `R`, every `t : ι → R` defines an endomorphism acting as `t i • ·` on
`V i`, assembling into `DirectSum.IsInternal.diagonalAlgHom hV : (ι → R) →ₐ[R] Module.End R M`
whose commutant is `Submodule.familyInvariant V`.

## Main definitions and results

* `DirectSum.IsInternal.diagonalAlgHom`, `DirectSum.IsInternal.diagonalAlgHom_apply_of_mem`,
  `DirectSum.IsInternal.diagonalAlgHom_single_one_mem`,
  `DirectSum.IsInternal.diagonalAlgHom_injective`: the diagonal algebra homomorphism, its action
  on summands, coordinate projections, and injectivity.
* `DirectSum.IsInternal.forall_commute_diagonalAlgHom_iff`: commutant is `familyInvariant V`.

## Provenance

Adapted from `New.Patching.BaseLevel.diagOp`, `formEnd_ext`, `systemAction`,
and `localOperators.commute_heckeAction` in
`src/Lib/GaloisRep/TaylorWiles.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Submodule

namespace DirectSum.IsInternal

section Algebra
variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  {V : ι → Submodule R M}

private noncomputable def diagonalEnd (hV : DirectSum.IsInternal V) (t : ι → R) :
    Module.End R M :=
  DirectSum.toModule R ι M (fun i ↦ t i • (V i).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hV).symm.toLinearMap

private theorem diagonalEnd_apply_of_mem (hV : DirectSum.IsInternal V) (t : ι → R) {i : ι} {v : M}
    (hv : v ∈ V i) : hV.diagonalEnd t v = t i • v := by
  simp [diagonalEnd, hV.ofBijective_coeLinearMap_symm_eq_lof hv]

/-- The `R`-algebra homomorphism `(ι → R) →ₐ[R] Module.End R M` acting as `t i • ·` on `V i`. -/
noncomputable def diagonalAlgHom (hV : DirectSum.IsInternal V) : (ι → R) →ₐ[R] Module.End R M where
  toFun := hV.diagonalEnd
  map_one' := Submodule.hom_ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [hV.diagonalEnd_apply_of_mem _ hv]
  map_mul' s t := Submodule.hom_ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp only [mul_apply_eq_comp, Pi.mul_apply, hV.diagonalEnd_apply_of_mem _ hv,
      map_smul, mul_smul]
    exact smul_comm (s i) (t i) v
  map_zero' := Submodule.hom_ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [hV.diagonalEnd_apply_of_mem _ hv]
  map_add' s t := Submodule.hom_ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [hV.diagonalEnd_apply_of_mem _ hv, add_smul]
  commutes' r := Submodule.hom_ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [hV.diagonalEnd_apply_of_mem _ hv, Module.algebraMap_end_apply]

/-- On the summand `V i`, `hV.diagonalAlgHom t` acts as scalar multiplication by `t i`. -/
theorem diagonalAlgHom_apply_of_mem (hV : DirectSum.IsInternal V) (t : ι → R) {i : ι} {v : M}
    (hv : v ∈ V i) : hV.diagonalAlgHom t v = t i • v :=
  hV.diagonalEnd_apply_of_mem t hv

/-- The diagonal projection `hV.diagonalAlgHom (Pi.single i 1)` maps `M` into `V i`. -/
theorem diagonalAlgHom_single_one_mem (hV : DirectSum.IsInternal V) (i : ι) (x : M) :
    hV.diagonalAlgHom (Pi.single i 1) x ∈ V i := by
  induction x using hV.induction with
  | mem j y hy =>
    rw [hV.diagonalAlgHom_apply_of_mem _ hy]
    by_cases hji : j = i
    · subst hji; simpa using hy
    · simp [Pi.single_eq_of_ne hji]
  | zero => simp
  | add _ _ hy hz => simp [add_mem hy hz]

/-- If no two distinct scalars agree on any summand `V i`, then `hV.diagonalAlgHom` is injective. -/
theorem diagonalAlgHom_injective (hV : DirectSum.IsInternal V)
    (h_faith : ∀ i, ∀ r s : R, (∀ v ∈ V i, r • v = s • v) → r = s) :
    Function.Injective hV.diagonalAlgHom := fun s t hst ↦
  funext fun i ↦ h_faith i (s i) (t i) fun v hv ↦ by
    simpa [hV.diagonalAlgHom_apply_of_mem _ hv] using LinearMap.congr_fun hst v

/-- An endomorphism commutes with every diagonal operator iff it lies in
`Submodule.familyInvariant V`. -/
theorem forall_commute_diagonalAlgHom_iff (hV : DirectSum.IsInternal V) (f : Module.End R M) :
    (∀ t : ι → R, Commute (hV.diagonalAlgHom t) f) ↔ f ∈ Submodule.familyInvariant V := by
  rw [Submodule.mem_familyInvariant]
  refine ⟨fun h i v hv ↦ ?_, fun h t ↦
    Submodule.hom_ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ ?_⟩
  · have hproj : hV.diagonalAlgHom (Pi.single i 1) (f v) = f v := by
      simpa [mul_apply_eq_comp, hV.diagonalAlgHom_apply_of_mem _ hv] using
        LinearMap.congr_fun (h (Pi.single i 1)).eq v
    exact hproj ▸ hV.diagonalAlgHom_single_one_mem i (f v)
  · simp [mul_apply_eq_comp, hV.diagonalAlgHom_apply_of_mem _ hv,
      hV.diagonalAlgHom_apply_of_mem _ (h i v hv), map_smul]
end Algebra

end DirectSum.IsInternal
