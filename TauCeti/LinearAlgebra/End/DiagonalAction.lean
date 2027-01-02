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
# Block-diagonal and diagonal endomorphisms of an internal direct sum

Given an internal direct sum `hV : DirectSum.IsInternal V` of submodules `V : ι → Submodule R M`
over a commutative semiring `R`, a family of endomorphisms `t i` of the summands `V i` defines an
endomorphism of `M` acting as `t i` on `V i`. These assemble into the algebra homomorphism
`DirectSum.IsInternal.blockDiagonalAlgHom hV : (∀ i, Module.End R (V i)) →ₐ[R] Module.End R M`.
For scalars `t : ι → R` it gives the endomorphisms acting as `t i • ·` on `V i`, the algebra
homomorphism `DirectSum.IsInternal.diagonalAlgHom hV : (ι → R) →ₐ[R] Module.End R M` whose
commutant is `Submodule.familyInvariant V`.

## Main definitions and results

* `DirectSum.IsInternal.blockDiagonalAlgHom`,
  `DirectSum.IsInternal.blockDiagonalAlgHom_apply_of_mem`,
  `DirectSum.IsInternal.blockDiagonalAlgHom_injective`,
  `DirectSum.IsInternal.toSubmodule_range_blockDiagonalAlgHom`: the block-diagonal algebra
  homomorphism, its action on summands, injectivity, and its image `Submodule.familyInvariant V`.
* `DirectSum.IsInternal.diagonalAlgHom`, `DirectSum.IsInternal.diagonalAlgHom_apply_of_mem`,
  `DirectSum.IsInternal.blockDiagonalAlgHom_algebraMap`,
  `DirectSum.IsInternal.diagonalAlgHom_single_one_mem`,
  `DirectSum.IsInternal.diagonalAlgHom_injective`: the diagonal algebra homomorphism, its action
  on summands, its description as the block-diagonal one at scalars, coordinate projections, and
  injectivity.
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

private noncomputable def blockDiagonalEnd (hV : DirectSum.IsInternal V)
    (t : ∀ i, Module.End R (V i)) : Module.End R M :=
  DirectSum.toModule R ι M (fun i ↦ (V i).subtype ∘ₗ t i) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hV).symm.toLinearMap

private theorem blockDiagonalEnd_apply_of_mem (hV : DirectSum.IsInternal V)
    (t : ∀ i, Module.End R (V i)) {i : ι} {v : M} (hv : v ∈ V i) :
    hV.blockDiagonalEnd t v = t i ⟨v, hv⟩ := by
  simp [blockDiagonalEnd, hV.ofBijective_coeLinearMap_symm_eq_lof hv]

/-- The `R`-algebra homomorphism `(∀ i, Module.End R (V i)) →ₐ[R] Module.End R M` which assembles
endomorphisms `t i` of the summands `V i` into the endomorphism of `M` acting as `t i` on `V i`. -/
noncomputable def blockDiagonalAlgHom (hV : DirectSum.IsInternal V) :
    (∀ i, Module.End R (V i)) →ₐ[R] Module.End R M where
  toFun := hV.blockDiagonalEnd
  map_one' := Submodule.hom_ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [hV.blockDiagonalEnd_apply_of_mem _ hv]
  map_mul' s t := Submodule.hom_ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [mul_apply_eq_comp, hV.blockDiagonalEnd_apply_of_mem _ hv,
      hV.blockDiagonalEnd_apply_of_mem s (t i ⟨v, hv⟩).property]
  map_zero' := Submodule.hom_ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [hV.blockDiagonalEnd_apply_of_mem _ hv]
  map_add' s t := Submodule.hom_ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [hV.blockDiagonalEnd_apply_of_mem _ hv]
  commutes' r := Submodule.hom_ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [hV.blockDiagonalEnd_apply_of_mem _ hv, Module.algebraMap_end_apply]

/-- On the summand `V i`, `hV.blockDiagonalAlgHom t` acts as `t i`. -/
theorem blockDiagonalAlgHom_apply_of_mem (hV : DirectSum.IsInternal V)
    (t : ∀ i, Module.End R (V i)) {i : ι} {v : M} (hv : v ∈ V i) :
    hV.blockDiagonalAlgHom t v = t i ⟨v, hv⟩ :=
  hV.blockDiagonalEnd_apply_of_mem t hv

/-- Endomorphisms of the summands are determined by the endomorphism of `M` they assemble to. -/
theorem blockDiagonalAlgHom_injective (hV : DirectSum.IsInternal V) :
    Function.Injective hV.blockDiagonalAlgHom := fun s t hst ↦
  funext fun i ↦ LinearMap.ext fun v ↦ Subtype.ext <| by
    simpa [hV.blockDiagonalAlgHom_apply_of_mem _ v.property] using LinearMap.congr_fun hst v

/-- The endomorphism `hV.blockDiagonalAlgHom t` preserves every summand. -/
theorem blockDiagonalAlgHom_mem_familyInvariant (hV : DirectSum.IsInternal V)
    (t : ∀ i, Module.End R (V i)) : hV.blockDiagonalAlgHom t ∈ Submodule.familyInvariant V :=
  Submodule.mem_familyInvariant.mpr fun _ _ hv ↦
    hV.blockDiagonalAlgHom_apply_of_mem t hv ▸ Subtype.property _

/-- The image of `hV.blockDiagonalAlgHom` consists of the endomorphisms of `M` which preserve every
summand. -/
theorem toSubmodule_range_blockDiagonalAlgHom (hV : DirectSum.IsInternal V) :
    Subalgebra.toSubmodule hV.blockDiagonalAlgHom.range = Submodule.familyInvariant V := by
  refine le_antisymm ?_ fun f hf ↦ ?_
  · rintro _ ⟨t, rfl⟩
    exact hV.blockDiagonalAlgHom_mem_familyInvariant t
  · refine ⟨fun i ↦ f.restrict (Submodule.mem_familyInvariant.mp hf i),
      Submodule.hom_ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ ?_⟩
    exact (hV.blockDiagonalAlgHom_apply_of_mem _ hv).trans (LinearMap.coe_restrict_apply _ _)

/-- The `R`-algebra homomorphism `(ι → R) →ₐ[R] Module.End R M` acting as `t i • ·` on `V i`. -/
noncomputable def diagonalAlgHom (hV : DirectSum.IsInternal V) : (ι → R) →ₐ[R] Module.End R M :=
  hV.blockDiagonalAlgHom.comp <| AlgHom.pi fun i ↦
    (Algebra.ofId R (Module.End R (V i))).comp (Pi.evalAlgHom R (fun _ ↦ R) i)

/-- On the summand `V i`, `hV.diagonalAlgHom t` acts as scalar multiplication by `t i`. -/
theorem diagonalAlgHom_apply_of_mem (hV : DirectSum.IsInternal V) (t : ι → R) {i : ι} {v : M}
    (hv : v ∈ V i) : hV.diagonalAlgHom t v = t i • v := by
  simp [diagonalAlgHom, hV.blockDiagonalAlgHom_apply_of_mem _ hv, Algebra.ofId_apply,
    Module.algebraMap_end_apply]

/-- The block-diagonal endomorphism assembled from the scalars `t i` is `hV.diagonalAlgHom t`. -/
@[simp]
theorem blockDiagonalAlgHom_algebraMap (hV : DirectSum.IsInternal V) (t : ι → R) :
    hV.blockDiagonalAlgHom (fun i ↦ algebraMap R (Module.End R (V i)) (t i)) =
      hV.diagonalAlgHom t :=
  Submodule.hom_ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [hV.blockDiagonalAlgHom_apply_of_mem _ hv, hV.diagonalAlgHom_apply_of_mem _ hv,
      Module.algebraMap_end_apply]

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
