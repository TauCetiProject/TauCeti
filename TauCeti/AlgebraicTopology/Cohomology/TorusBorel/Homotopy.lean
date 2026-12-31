/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.Topology.FiberBundle.Associated.TrivialAction
public import TauCeti.Topology.FiberBundle.Associated.Homotopy

/-!
# Finite Borel constructions of an equivariant deformation retract

Let `T = (S¹)^ι` be the torus of a finite type `ι`, and let `ETₙ ×_T M → (CPⁿ)^ι` be the `n`-th
finite Borel construction of a space `M` with a continuous action of `T`
(`TauCeti.ComplexProjectiveSpace.TorusBorel`). Equivariant homotopy equivalences and equivariant
deformation retractions of `M` induce homotopy equivalences of the finite Borel constructions
(`TauCeti.AssociatedBundle.totalSpaceHomotopyEquiv`,
`TauCeti.AssociatedBundle.totalSpaceHomotopyEquivOfDeformationRetraction`), so the cohomology of
each finite Borel construction `ETₙ ×_T M`, in every degree, only depends on the equivariant
homotopy type of `M` (`ContinuousMap.HomotopyEquiv.isIso_singularCohomologyMap`).

This file records the case of a retraction onto a subspace with trivial action, for the bundle
`P ×_G M` associated with any principal `G`-bundle `P → B`. Let `i : A → M` be the inclusion of an
invariant subspace on which `G` acts trivially, as on the fixed locus `M^G`, and let `r : M → A` be
a retraction of `i` with `i ∘ r` joined to the identity by equivariant maps. The associated bundle
of `A` is `B × A`, and the map `B × A → P ×_G M` sending `(b, v)` to `[p, i v]`, for a frame `p`
over `b`, induces isomorphisms on cohomology in every degree
(`isIso_singularCohomologyMap_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm`, in the namespace
`TauCeti.AssociatedBundle`). It lies over `B`
(`TauCeti.AssociatedBundle.proj_prodHomeomorphOfTrivial_symm`). For the torus
model, an invariant neighbourhood `V` of the fixed locus which retracts onto it through equivariant
maps has `H(ETₙ ×_T V) ≅ H((CPⁿ)^ι × M^T)` in every degree, with `T` acting trivially on `M^T`.
This is the comparison between a neighbourhood of the fixed locus and the fixed locus itself in the
localization theorem of Atiyah–Bott and Quillen.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, §III.1.
-/

public section

noncomputable section

open Bundle CategoryTheory ContinuousMap Metric TauCeti.AssociatedBundle

universe u

namespace TauCeti.AssociatedBundle

variable {G B : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace B]
  {P : B → Type u} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {M : Type u} [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]
  {R : Type u} [Ring R] {k : Type*} [Ring k] [Linear k (ModuleCat.{u} R)] {A : ModuleCat.{u} R}

variable (P R k A) in
/-- **A deformation retraction onto a trivial subspace computes the cohomology of associated
bundles.** Let `P → B` be a principal `G`-bundle, let `G` act trivially on `A'`, and let
`i : A' → M` and `r : M → A'` be continuous equivariant maps with `r ∘ i = id` and `i ∘ r` joined to
the identity of `M` by a homotopy through equivariant maps, as for an invariant neighbourhood `M` of
the fixed locus `A'` which retracts onto it equivariantly. Then pullback along the Borel map
`B × A' → P ×_G M`, sending `(b, v)` to `[p, i v]` for a frame `p` over `b`, is an isomorphism
`Hᵐ(P ×_G M; A) ≅ Hᵐ(B × A'; A)` in every degree `m`. -/
theorem isIso_singularCohomologyMap_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm
    {A' : Type u} [TopologicalSpace A'] [MulAction G A'] [ContinuousSMul G A']
    (hA' : ∀ (t : G) (v : A'), t • v = v) (i : A' →[G] M) (r : M →[G] A') (hi : Continuous i)
    (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id M))
    (hH : ∀ (s : unitInterval) (t : G) (v : M), H (s, t • v) = t • H (s, v)) (m : ℕ) :
    IsIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
      (_root_.TopCat.ofHom (⟨totalSpaceMap i ∘ (prodHomeomorphOfTrivial P hA').symm,
          (continuous_totalSpaceMap i hi).comp (Homeomorph.continuous _)⟩ :
        C(B × A', TotalSpace M (AssociatedBundle G P M)))) m) := by
  -- The Borel map is the composite of a homeomorphism and a homotopy equivalence.
  let e := ((prodHomeomorphOfTrivial P hA').symm.toHomotopyEquiv).trans
    (totalSpaceHomotopyEquivOfDeformationRetraction P i r hi hr hri H hH)
  have he : e.toFun = ⟨totalSpaceMap i ∘ (prodHomeomorphOfTrivial P hA').symm,
      (continuous_totalSpaceMap i hi).comp (Homeomorph.continuous _)⟩ :=
    ContinuousMap.ext fun x ↦ by
      rw [HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv,
        totalSpaceHomotopyEquivOfDeformationRetraction_apply, ContinuousMap.coe_mk,
        Function.comp_apply]
  rw [← he]
  exact e.isIso_singularCohomologyMap (ModuleCat.of R R) k A m

end TauCeti.AssociatedBundle
