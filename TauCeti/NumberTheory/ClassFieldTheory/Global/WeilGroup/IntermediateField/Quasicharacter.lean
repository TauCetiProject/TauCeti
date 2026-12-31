/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IntermediateField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Quasicharacter

/-!
# Quasicharacters of the Weil group of an intermediate field

Let `K ⊆ E ⊆ L` be number fields with `L/K` Galois. The continuous homomorphisms from the image of
`W_{L/E}` in `W_{L/K}` to a commutative topological monoid are those of the idele class group `C_E`.
Restricting such a homomorphism from `W_{L/K}` to `W_{L/E}` is composing the homomorphism on `C_K`
with the norm `N_{E/K}`.

## Main definitions

* `TauCeti.ClassFieldTheory.relativeGlobalWeilSubgroupHomEquiv`: the characters of the image of
  `W_{L/E}` in `W_{L/K}` are the characters of `C_E`.

## Main results

* `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv_comp_subgroupSubtype`: restriction of
  characters from `W_{L/K}` to `W_{L/E}` is composition with the norm.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations, and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable (K : Type) {E : Type} (L : Type) [Field K] [Field E] [Field L] [NumberField K]
  [NumberField E] [NumberField L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
  [IsGalois K L] [IsGalois E L]
variable (A : Type*) [CommMonoid A] [TopologicalSpace A] [ContinuousMul A]

/-- **Characters of the image of `W_{L/E}` in `W_{L/K}`** are the characters of the idele class
group of `E`: a character `θ` of `C_E` corresponds to its composite with `W_{L/E} → C_E`. -/
def relativeGlobalWeilSubgroupHomEquiv :
    (IdeleClassGroup (𝓞 E) E →ₜ* A) ≃* (relativeGlobalWeilSubgroup K E L →ₜ* A) :=
  (relativeGlobalWeilHomEquiv E L A).trans
    { toFun ψ := ψ.comp (relativeGlobalWeilSubgroupEquiv K L).symm.toContinuousMonoidHom
      invFun ψ := ψ.comp (relativeGlobalWeilSubgroupEquiv K L).toContinuousMonoidHom
      left_inv ψ := ContinuousMonoidHom.ext fun w ↦
        congrArg ψ ((relativeGlobalWeilSubgroupEquiv K L).symm_apply_apply w)
      right_inv ψ := ContinuousMonoidHom.ext fun x ↦
        congrArg ψ ((relativeGlobalWeilSubgroupEquiv K L).apply_symm_apply x)
      map_mul' _ _ := rfl }

variable {K L A}

/-- The character of the image of `W_{L/E}` attached to `θ` takes the value `θ` of the idele class
of `w` at the image of `w`. -/
@[simp]
theorem relativeGlobalWeilSubgroupHomEquiv_apply (θ : IdeleClassGroup (𝓞 E) E →ₜ* A)
    (w : RelativeGlobalWeilGroup E L) :
    relativeGlobalWeilSubgroupHomEquiv K L A θ (relativeGlobalWeilSubgroupEquiv K L w) =
      θ (relativeGlobalWeilToIdeleClass E L w) :=
  -- By definition the left side is the character of `W_{L/E}` attached to `θ`, at the preimage of
  -- the image of `w`.
  (congrArg (relativeGlobalWeilHomEquiv E L A θ)
    ((relativeGlobalWeilSubgroupEquiv K L).symm_apply_apply w)).trans
      (relativeGlobalWeilHomEquiv_apply θ w)

/-- The character of `C_E` attached to a character `ψ` of the image of `W_{L/E}` takes the value of
`ψ` at the image of `w` at the idele class of `w`. -/
@[simp]
theorem relativeGlobalWeilSubgroupHomEquiv_symm_apply (ψ : relativeGlobalWeilSubgroup K E L →ₜ* A)
    (w : RelativeGlobalWeilGroup E L) :
    (relativeGlobalWeilSubgroupHomEquiv K L A).symm ψ (relativeGlobalWeilToIdeleClass E L w) =
      ψ (relativeGlobalWeilSubgroupEquiv K L w) := by
  rw [← relativeGlobalWeilSubgroupHomEquiv_apply (K := K), MulEquiv.apply_symm_apply]

/-- **Restriction from `W_{L/K}` to `W_{L/E}` is composition with the norm**: the character of
`W_{L/K}` attached to a character `χ` of `C_K` restricts on the image of `W_{L/E}` to the one
attached to `χ ∘ N_{E/K}`. -/
@[simp]
theorem relativeGlobalWeilHomEquiv_comp_subgroupSubtype (χ : IdeleClassGroup (𝓞 K) K →ₜ* A) :
    (relativeGlobalWeilHomEquiv K L A χ).comp
        (ContinuousMonoidHom.subgroupSubtype (relativeGlobalWeilSubgroup K E L)) =
      relativeGlobalWeilSubgroupHomEquiv K L A (χ.comp (ideleClassNormMap K E)) := by
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  obtain ⟨w, rfl⟩ := (relativeGlobalWeilSubgroupEquiv K L).surjective x
  -- The inclusion of `W_{L/E}` in `W_{L/K}` is the norm on idele classes: compare in `C_L`, where
  -- the class of an element is its transfer.
  have h : relativeGlobalWeilToIdeleClass K L (relativeGlobalWeilInclusion K E L w) =
      ideleClassNormMap K E (relativeGlobalWeilToIdeleClass E L w) := by
    refine ideleClassExtension_injective K L ?_
    rw [ideleClassExtension_relativeGlobalWeilToIdeleClass]
    exact transfer_relativeGlobalWeilInclusion w
      (ideleClassExtension_relativeGlobalWeilToIdeleClass w).symm
  simp [h]

end TauCeti.ClassFieldTheory
