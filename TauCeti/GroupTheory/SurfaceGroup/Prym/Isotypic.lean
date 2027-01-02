/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.GroupTheory.SurfaceGroup.Prym.Basic
public import TauCeti.GroupTheory.SurfaceGroup.Prym.Deck
public import TauCeti.RepresentationTheory.Isotypic
public import TauCeti.RepresentationTheory.Maschke

/-!
# Isotypic subspaces of Prym cohomology

This file defines the `σ`-isotypic subspace `prymIsotypic φ σ` of the conjugation action of
`S⁺(g, n)` on `Hom(ker φ, ℂ)` and proves its basic properties from
`MappingClassGroupsAndCanonicalRepresentations` §6.1.

For a homomorphism `φ : S⁺(g, n) →* H` and a representation `σ` of `H` on a complex vector space
`W`, the conjugation action of the surface group on `φ.kerCharacters ℂ` is
`φ.ker.characterConjugationRepresentation ℂ ℂ`. The subspace `prymIsotypic φ σ` is the sum of the
images of all equivariant linear maps `W → φ.kerCharacters ℂ` from `σ ∘ φ` to this conjugation
action, i.e. `Representation.isotypicComponent` for the pulled-back representation.

Main results:

* `prymIsotypic_def`: the sum-of-images description.
* `prymIsotypic_congr`: invariance under isomorphism of `σ`.
* `prymIsotypic_stable_conj`: stability under the conjugation action of the surface group.
* `prymIsotypic_stable_prymStabilizer`: stability under the Prym stabilizer. A stabilizer
  element `γ` with `φ ∘ γ = c_h ∘ φ` transports intertwiners from `σ` to intertwiners from
  `σ ∘ c_{h⁻¹}`, which is isomorphic to `σ` through `σ(h⁻¹)`.
* `prymIsotypic_eq_isotypicComponent`: for surjective `φ`, the subspace agrees with the
  `σ`-isotypic component of the descended deck representation of `H`.
* `iSup_prymIsotypic_eq_top`, `iSupIndep_prymIsotypic`: the Maschke decomposition for finite
  `H` and surjective `φ` into the isotypic subspaces of representatives of the irreducible
  representations of `H`.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Notation 7.1.1 and §7.2.
-/

public section

noncomputable section

open Representation
open scoped MonoidAlgebra

namespace TauCeti.SurfaceGroup.Orientable

variable {g n : ℕ} {H : Type*} [Group H] (φ : Orientable g n →* H)

section Definition

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The `σ`-isotypic subspace of `Hom(ker φ, ℂ)` for the conjugation action of the surface
group. It is the sum of the images of all linear maps from `σ ∘ φ` to the conjugation
representation that intertwine the actions. -/
noncomputable def prymIsotypic (σ : Representation ℂ H W) : Submodule ℂ (φ.kerCharacters ℂ) :=
  (φ.ker.characterConjugationRepresentation ℂ ℂ).isotypicComponent (σ.comp φ)

/-- `prymIsotypic` is the supremum of the ranges of all intertwiners from `σ ∘ φ` to the
conjugation action. -/
theorem prymIsotypic_def (σ : Representation ℂ H W) :
    prymIsotypic φ σ =
      ⨆ T : IntertwiningMap (σ.comp φ) (φ.ker.characterConjugationRepresentation ℂ ℂ),
        LinearMap.range T.toLinearMap :=
  by
    simp only [prymIsotypic]
    exact Representation.isotypicComponent_def _ _

/-- Every intertwiner from `σ ∘ φ` to the conjugation action has image in `prymIsotypic φ σ`. -/
theorem apply_mem_prymIsotypic {σ : Representation ℂ H W}
    (T : IntertwiningMap (σ.comp φ) (φ.ker.characterConjugationRepresentation ℂ ℂ)) (w : W) :
    T w ∈ prymIsotypic φ σ :=
  Representation.apply_mem_isotypicComponent T w

/-- The least-submodule characterization of `prymIsotypic φ σ`. -/
theorem prymIsotypic_le_iff {σ : Representation ℂ H W} {P : Submodule ℂ (φ.kerCharacters ℂ)} :
    prymIsotypic φ σ ≤ P ↔
      ∀ T : IntertwiningMap (σ.comp φ) (φ.ker.characterConjugationRepresentation ℂ ℂ),
        LinearMap.range T.toLinearMap ≤ P :=
  Representation.isotypicComponent_le_iff _ _

/-- Equivalent representations of `H` define the same isotypic subspace. -/
theorem prymIsotypic_congr {σ : Representation ℂ H W} {W' : Type*} [AddCommGroup W']
    [Module ℂ W'] {τ : Representation ℂ H W'} (e : σ.Equiv τ) :
    prymIsotypic φ σ = prymIsotypic φ τ := by
  simpa only [prymIsotypic] using
    Representation.isotypicComponent_congr (ρ := φ.ker.characterConjugationRepresentation ℂ ℂ)
      (e.res φ)

/-- Twisting a representation by the inner automorphism `c_{h⁻¹}` gives an equivalent
representation, through `σ(h⁻¹)`. -/
noncomputable def equivConj (σ : Representation ℂ H W) (h : H) :
    σ.Equiv (σ.comp (MulAut.conj h⁻¹).toMonoidHom) := by
  let eLin : W ≃ₗ[ℂ] W :=
    { toFun := σ (h⁻¹)
      invFun := σ h
      map_add' := (σ (h⁻¹)).map_add
      map_smul' := (σ (h⁻¹)).map_smul
      left_inv := fun v => by
        change (σ h * σ (h⁻¹)) v = v
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      right_inv := fun v => by
        change (σ (h⁻¹) * σ h) v = v
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl }
  refine Representation.Equiv.mk eLin (fun x => LinearMap.ext fun v => ?_)
  change (σ (h⁻¹) * σ x) v = (σ ((MulAut.conj h⁻¹) x) * σ (h⁻¹)) v
  rw [← map_mul, ← map_mul]
  congr 1
  simp only [MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]

/-- `prymIsotypic φ σ` is stable under the conjugation action of the surface group. -/
theorem prymIsotypic_stable_conj {σ : Representation ℂ H W} (x : Orientable g n)
    {f : φ.kerCharacters ℂ} (hf : f ∈ prymIsotypic φ σ) :
    φ.ker.characterConjugationRepresentation ℂ ℂ x f ∈ prymIsotypic φ σ :=
  Representation.apply_mem_isotypicComponent_of_mem
    (ρ := φ.ker.characterConjugationRepresentation ℂ ℂ) (σ := σ.comp φ) x hf

/-- Inverting the symmetry of a Prym stabilizer element: `φ ∘ γ = c_h ∘ φ` implies
`φ ∘ γ⁻¹ = c_{h⁻¹} ∘ φ`. -/
private lemma prymStabilizer_comp_symm_eq_conj (h : H) (γ : prymStabilizer φ)
    (hh : φ.comp γ.val.toMonoidHom = (MulAut.conj h).toMonoidHom.comp φ) :
    φ.comp γ.val.symm.toMonoidHom = (MulAut.conj h⁻¹).toMonoidHom.comp φ := by
  apply MonoidHom.ext
  intro x
  have h1 : φ x = h * φ ((γ.val).symm x) * h⁻¹ := by
    have := DFunLike.congr_fun hh ((γ.val).symm x)
    simpa [MulEquiv.apply_symm_apply, MulAut.conj_apply] using this
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [h1]
  group

/-- The transport step: an intertwiner `T` from `σ ∘ φ` to the conjugation representation,
followed by the conjugation action of a Prym stabilizer element, lands in `prymIsotypic φ σ`. -/
private lemma prymCohomologyRepresentation_mem_prymIsotypic_of_intertwiner
    {σ : Representation ℂ H W} (γ : prymStabilizer φ)
    (T : IntertwiningMap (σ.comp φ) (φ.ker.characterConjugationRepresentation ℂ ℂ)) (v : W) :
    prymCohomologyRepresentation φ ℂ γ (T v) ∈ prymIsotypic φ σ := by
  obtain ⟨h, hh⟩ := ((mem_prymStabilizer_iff (φ := φ)).1 γ.property).2
  let c : H →* H := (MulAut.conj h⁻¹).toMonoidHom
  have hh_inv : φ.comp γ.val.symm.toMonoidHom = c.comp φ :=
    prymStabilizer_comp_symm_eq_conj (φ := φ) h γ hh
  let eRes : Representation.Equiv (σ.comp φ) ((σ.comp c).comp φ) := (equivConj σ h).res φ
  let γc : φ.conjClassStabilizer :=
    Subgroup.inclusion (prymStabilizer_le_conjClassStabilizer φ) γ
  let U : IntertwiningMap ((σ.comp c).comp φ)
      (φ.ker.characterConjugationRepresentation ℂ ℂ) :=
    { toLinearMap := (prymCohomologyRepresentation φ ℂ γ).comp T.toLinearMap
      isIntertwining' := by
        intro x
        apply LinearMap.ext
        intro w
        change (prymCohomologyRepresentation φ ℂ γ) (T (σ (c (φ x)) w)) =
          (φ.ker.characterConjugationRepresentation ℂ ℂ x)
            ((prymCohomologyRepresentation φ ℂ γ) (T w))
        have hcx : c (φ x) = φ (γ.val.symm x) := by
          have := DFunLike.congr_fun hh_inv x
          simpa [c] using this.symm
        rw [hcx]
        change (prymCohomologyRepresentation φ ℂ γ)
          (T (((σ.comp φ) (γ.val.symm x)) w)) =
          (φ.ker.characterConjugationRepresentation ℂ ℂ x)
            ((prymCohomologyRepresentation φ ℂ γ) (T w))
        rw [IntertwiningMap.isIntertwining _ _ T (γ.val.symm x) w]
        have hrel := φ.conjClassStabilizerRepresentation_mul_characterConjugationRepresentation
          ℂ ℂ γc (γ.val.symm x)
        have hrel' := LinearMap.congr_fun hrel (T w)
        simpa [γc, prymCohomologyRepresentation_apply,
          MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using hrel'
    }
  have hUw : U v ∈ (φ.ker.characterConjugationRepresentation ℂ ℂ).isotypicComponent
      ((σ.comp c).comp φ) :=
    Representation.apply_mem_isotypicComponent U v
  change (prymCohomologyRepresentation φ ℂ γ) (T v) ∈
    (φ.ker.characterConjugationRepresentation ℂ ℂ).isotypicComponent (σ.comp φ)
  rw [Representation.isotypicComponent_congr
    (ρ := φ.ker.characterConjugationRepresentation ℂ ℂ) eRes]
  have hUv : U v = (prymCohomologyRepresentation φ ℂ γ) (T v) := rfl
  rw [← hUv]
  exact hUw


/-- **Stability under the Prym stabilizer.** If `γ ∈ prymStabilizer φ` and
`φ ∘ γ = c_h ∘ φ`, then transport by `γ` sends `prymIsotypic φ σ` into itself: it carries
intertwiners from `σ` to intertwiners from `σ ∘ c_{h⁻¹}`, which is isomorphic to `σ` through
`σ(h⁻¹)`. -/
theorem prymIsotypic_stable_prymStabilizer {σ : Representation ℂ H W}
    (γ : prymStabilizer φ) {f : φ.kerCharacters ℂ} (hf : f ∈ prymIsotypic φ σ) :
    prymCohomologyRepresentation φ ℂ γ f ∈ prymIsotypic φ σ := by
  rw [prymIsotypic_def] at hf
  refine Submodule.iSup_induction _ (motive := fun f =>
    prymCohomologyRepresentation φ ℂ γ f ∈ prymIsotypic φ σ) hf ?_ ?_ ?_
  · rintro T _ ⟨v, rfl⟩
    exact prymCohomologyRepresentation_mem_prymIsotypic_of_intertwiner (φ := φ) γ T v
  · simp
  · intro a b ha hb
    simpa only [map_add] using add_mem ha hb

/-- The general pullback statement: along a surjection `φ`, the isotypic component of the
pulled-back representation is the isotypic component of the original one. -/
theorem isotypicComponent_comp_of_surjective {G' H' : Type*} [Group G'] [Group H']
    {V W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W'] [Module ℂ W']
    {ψ : G' →* H'} (hψ : Function.Surjective ψ)
    (ρ : Representation ℂ H' V) (σ : Representation ℂ H' W') :
    Representation.isotypicComponent (ρ.comp ψ) (σ.comp ψ) =
      Representation.isotypicComponent ρ σ := by
  apply le_antisymm
  · refine (Representation.isotypicComponent_le_iff (ρ := ρ.comp ψ) (σ := σ.comp ψ)).2 ?_
    intro T
    let T' : IntertwiningMap σ ρ :=
      { toLinearMap := T.toLinearMap
        isIntertwining' := by
          intro x
          apply LinearMap.ext
          intro v
          obtain ⟨y, rfl⟩ := hψ x
          exact IntertwiningMap.isIntertwining _ _ T y v }
    exact Representation.range_le_isotypicComponent T'
  · refine (Representation.isotypicComponent_le_iff (ρ := ρ) (σ := σ)).2 ?_
    intro T
    let Tψ : IntertwiningMap (σ.comp ψ) (ρ.comp ψ) :=
      { toLinearMap := T.toLinearMap
        isIntertwining' := by
          intro x
          exact T.isIntertwining' (ψ x) }
    exact Representation.range_le_isotypicComponent Tψ

/-- For surjective `φ`, `prymIsotypic φ σ` is the `σ`-isotypic component of the descended deck
representation of `H`. -/
theorem prymIsotypic_eq_isotypicComponent (hφ : Function.Surjective φ)
    (σ : Representation ℂ H W) :
    prymIsotypic φ σ =
      (φ.kerCharacterConjugationRepresentation ℂ ℂ hφ).isotypicComponent σ := by
  have h := isotypicComponent_comp_of_surjective (ψ := φ) hφ
    (φ.kerCharacterConjugationRepresentation ℂ ℂ hφ) σ
  rw [MonoidHom.kerCharacterConjugationRepresentation_comp φ ℂ ℂ hφ] at h
  simpa only [prymIsotypic] using h

end Definition

section Maschke

variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

/-- **The isotypic components of pairwise inequivalent irreducible representations of `H` are
independent** in `Hom(ker φ, ℂ)`. -/
theorem iSupIndep_prymIsotypic (hφ : Function.Surjective φ)
    (σ : ∀ i, Representation ℂ H (W i)) [∀ i, (σ i).IsIrreducible]
    (hσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j) :
    iSupIndep fun i => prymIsotypic φ (σ i) := by
  have h := Representation.iSupIndep_isotypicComponent
    (ρ := φ.kerCharacterConjugationRepresentation ℂ ℂ hφ) (σ := σ) hσ
  simpa only [prymIsotypic_eq_isotypicComponent φ hφ] using h

/-- **Maschke decomposition for Prym cohomology.** For finite `H` and surjective `φ`, if the
family `σ` contains a representative of every irreducible representation of `H`, then
`Hom(ker φ, ℂ)` is the sum of the `prymIsotypic φ (σ i)`. -/
theorem iSup_prymIsotypic_eq_top [Finite H] [NeZero (Nat.card H : ℂ)]
    (hφ : Function.Surjective φ) (σ : ∀ i, Representation ℂ H (W i))
    (hσ : ∀ U : Subrepresentation (φ.kerCharacterConjugationRepresentation ℂ ℂ hφ),
      U.toRepresentation.IsIrreducible → ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    ⨆ i, prymIsotypic φ (σ i) = ⊤ := by
  have h := Representation.iSup_isotypicComponent_eq_top
    (ρ := φ.kerCharacterConjugationRepresentation ℂ ℂ hφ) (σ := σ) hσ
  simpa only [prymIsotypic_eq_isotypicComponent φ hφ] using h

end Maschke

end TauCeti.SurfaceGroup.Orientable
