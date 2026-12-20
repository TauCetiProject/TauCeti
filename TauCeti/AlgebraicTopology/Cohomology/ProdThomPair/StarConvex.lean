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
  -- about `y` containing `K` in its interior; both homotopy equivalences are the inclusion of
  -- `B × S`.
  obtain ⟨r, hKr⟩ := (isBounded_iff_subset_ball y).1 hKb
  have hyr := singleton_subset_iff.2 (hKr hy)
  let e₁ : ContinuousMap.HomotopyEquiv (B × sphere y r) ↥(Prod.snd ⁻¹' Kᶜ : Set (B × F)) :=
    ((ContinuousMap.HomotopyEquiv.refl B).prodCongr (hK.complSphereHomotopyEquiv hy hKr)).trans
      (Homeomorph.Set.preimageSnd Kᶜ).symm.toHomotopyEquiv
  let e₂ : ContinuousMap.HomotopyEquiv (B × sphere y r)
      ↥(Prod.snd ⁻¹' {y}ᶜ : Set (B × F)) :=
    ((ContinuousMap.HomotopyEquiv.refl B).prodCongr
        ((starConvex_singleton y).complSphereHomotopyEquiv rfl hyr)).trans
      (Homeomorph.Set.preimageSnd {y}ᶜ).symm.toHomotopyEquiv
  have he₁ (x : B × sphere y r) : (e₁ x : B × F) = (x.1, (x.2 : F)) := by
    simp only [e₁, ContinuousMap.HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv,
      ContinuousMap.HomotopyEquiv.prodCongr_apply, ContinuousMap.HomotopyEquiv.refl_apply]
    rw [← Function.comp_apply (f := Subtype.val), Homeomorph.Set.subtypeVal_comp_preimageSnd_symm]
    exact congrArg (Prod.mk x.1) (hK.coe_complSphereHomotopyEquiv_apply hy hKr x.2)
  have he₂ (x : B × sphere y r) : (e₂ x : B × F) = (x.1, (x.2 : F)) := by
    simp only [e₂, ContinuousMap.HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv,
      ContinuousMap.HomotopyEquiv.prodCongr_apply, ContinuousMap.HomotopyEquiv.refl_apply]
    rw [← Function.comp_apply (f := Subtype.val), Homeomorph.Set.subtypeVal_comp_preimageSnd_symm]
    exact congrArg (Prod.mk x.1)
      ((starConvex_singleton y).coe_complSphereHomotopyEquiv_apply (mem_singleton y) hyr x.2)
  exact TopPair.isIso_singularCohomologyMap_ofSubsetMap_id_of_homotopyEquiv _ e₁ e₂
    (fun x ↦ (he₁ x).trans (he₂ x).symm) R k M n

end TauCeti
