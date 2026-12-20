/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.Topology.Homotopy.StarConvexComplement
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.Topology.Homeomorph.Prod
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# Thickening the zero section of a product bundle

Let `B` be a topological space, `F` a real normed space, and `K ⊆ F` a bounded set containing a
point `y` and star-convex about `y`, such as a closed ball about `y`. Removing `B × K` from `B × F`
instead of the section `B × {y}` does not change relative singular cohomology: the inclusion of
pairs `(B × F, B × (F ∖ K)) ⟶ (B × F, B × (F ∖ {y}))` induces isomorphisms in every degree
(`TauCeti.isIso_singularCohomologyMap_preimage_snd_compl_of_starConvex`). For `y = 0` the target is
the Thom pair of the product bundle `B × F → B` (`TauCeti.prodThomPair`).

Both `F ∖ K` and `F ∖ {y}` deformation retract onto a large sphere about `y`
(`StarConvex.complSphereHomotopyEquiv`), and these deformations are carried along the factor `B`.
For `B` a point this is `TauCeti.isIso_singularCohomologyMap_compl_of_starConvex`.

This is the fibrewise form of the statement that a class with support on the zero section is the
same as a class with support on a closed tube about it. Through excision along a framed tube it
gives the same comparison for the core of the tube in an ambient space
(`TauCeti.IsFramedTube.isIso_singularCohomologyComplRestrict`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0 (the deformation retraction of `ℝⁿ ∖ {0}` onto a sphere) and Section 3.3 (local
  cohomology and cohomology with supports).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)
  (B : Type w) [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set F} {y : F}

/-- **Removing a bounded star-convex set fibrewise does not change cohomology.** If `K` contains
`y`, is star-convex about `y` and is bounded, then the inclusion of pairs
`(B × F, B × (F ∖ K)) ⟶ (B × F, B × (F ∖ {y}))` induces isomorphisms on relative singular
cohomology. -/
theorem isIso_singularCohomologyMap_preimage_snd_compl_of_starConvex (hK : StarConvex ℝ y K)
    (hy : y ∈ K) (hKb : Bornology.IsBounded K) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (B × F))) (B := Prod.snd ⁻¹' Kᶜ)
        (B' := Prod.snd ⁻¹' {y}ᶜ)
        (preimage_mono (compl_subset_compl.2 (singleton_subset_iff.2 hy)))) n) := by
  -- Both `B × (F ∖ K)` and `B × (F ∖ {y})` deformation retract onto `B × S`, for a sphere `S`
  -- about `y` containing `K` in its interior, so the inclusion is an isomorphism on the cohomology
  -- of the subspaces, and the five lemma concludes.
  obtain ⟨r, hKr⟩ := (isBounded_iff_subset_ball y).1 hKb
  let e₁ : ContinuousMap.HomotopyEquiv (B × sphere y r) ↥(Prod.snd ⁻¹' Kᶜ : Set (B × F)) :=
    ((ContinuousMap.HomotopyEquiv.refl B).prodCongr (hK.complSphereHomotopyEquiv hy hKr)).trans
      (Homeomorph.Set.preimageSnd Kᶜ).symm.toHomotopyEquiv
  let e₂ : ContinuousMap.HomotopyEquiv (B × sphere y r)
      ↥(Prod.snd ⁻¹' {y}ᶜ : Set (B × F)) :=
    ((ContinuousMap.HomotopyEquiv.refl B).prodCongr
        ((starConvex_singleton y).complSphereHomotopyEquiv rfl
          (singleton_subset_iff.2 (hKr hy)))).trans
      (Homeomorph.Set.preimageSnd {y}ᶜ).symm.toHomotopyEquiv
  set f := TopPair.ofSubsetMap (𝟙 (TopCat.of (B × F))) (B := Prod.snd ⁻¹' Kᶜ)
    (B' := Prod.snd ⁻¹' {y}ᶜ) (preimage_mono (compl_subset_compl.2 (singleton_subset_iff.2 hy)))
  refine TopPair.isIso_singularCohomologyMap_of_forall_isIso f (fun m ↦ ?_) (fun m ↦ ?_) n
  · -- The ambient map is the identity of `B × F`, an isomorphism.
    have : IsIso (TopPair.Hom.fst f) := by
      rw [show TopPair.Hom.fst f = 𝟙 (TopCat.of (B × F)) from TopPair.ofSubsetMap_fst _ _]
      exact IsIso.id (TopCat.of (B × F))
    exact (singularCohomologyFunctor R k M m).map_isIso (TopPair.Hom.fst f).op
  · -- The inclusion of `B × S` into `B × (F ∖ K)`, followed by the inclusion into
    -- `B × (F ∖ {y})`, is the inclusion of `B × S` into `B × (F ∖ {y})`.
    let g₁ : TopCat.of (B × sphere y r) ⟶
        (TopPair.ofSubset (Prod.snd ⁻¹' Kᶜ : Set (TopCat.of (B × F)))).snd :=
      TopCat.ofHom e₁.toFun
    let g₂ : TopCat.of (B × sphere y r) ⟶
        (TopPair.ofSubset (Prod.snd ⁻¹' {y}ᶜ : Set (TopCat.of (B × F)))).snd :=
      TopCat.ofHom e₂.toFun
    -- Each of `e₁` and `e₂` is the inclusion `(b, z) ↦ (b, z)` of `B × S`.
    have he₁ (x : B × sphere y r) : (e₁ x : B × F) = (x.1, (x.2 : F)) :=
      Prod.ext rfl (hK.coe_complSphereHomotopyEquiv_apply hy hKr x.2)
    have he₂ (x : B × sphere y r) : (e₂ x : B × F) = (x.1, (x.2 : F)) :=
      Prod.ext rfl ((starConvex_singleton y).coe_complSphereHomotopyEquiv_apply rfl
        (singleton_subset_iff.2 (hKr hy)) x.2)
    have hfac : g₁ ≫ TopPair.Hom.snd f = g₂ := by
      ext x
      exact Subtype.ext <| (TopPair.ofSubsetMap_snd_apply _ _ _).trans <| (he₁ x).trans (he₂ x).symm
    have h₁ : IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) g₁ m) :=
      e₁.isIso_singularCohomologyMap R k M m
    have h₂ : IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopPair.Hom.snd f) m ≫ TopCat.singularCohomologyMap g₁ m) := by
      rw [← TopCat.singularCohomologyMap_comp, hfac]
      exact e₂.isIso_singularCohomologyMap R k M m
    exact IsIso.of_isIso_comp_right _ (TopCat.singularCohomologyMap g₁ m)

end TauCeti
