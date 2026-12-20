/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Borel
public import TauCeti.Topology.FiberBundle.Associated.Homotopy

/-!
# Equivariant cohomology is an invariant of equivariant homotopy type

Let `T = (S¹)^ι` be the torus of a finite type `ι`, and let `ETₙ ×_T M → (CPⁿ)^ι` be the `n`-th
finite Borel construction of a space `M` with a continuous action of `T`
(`TauCeti.ComplexProjectiveSpace.TorusBorel`), whose cohomology in degrees `m ≤ 2n` is the
equivariant cohomology `H_Tᵐ(M)`. This file shows that the finite Borel constructions, and hence
equivariant cohomology, only depend on the equivariant homotopy type of `M`.

* **Equivariant homotopy equivalences.** If continuous equivariant maps `f : M → N` and
  `g : N → M` have composites joined to the identities by homotopies through equivariant maps, then
  the induced map `ETₙ ×_T M → ETₙ ×_T N`, `[x, v] ↦ [x, f v]`, is a homotopy equivalence, so it
  induces isomorphisms on singular cohomology with all coefficients, at every stage `n` and in every
  degree (`TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_totalSpaceMap`).
* **Equivariant deformation retractions.** In particular, if an invariant subspace `A` of `M` is
  an equivariant deformation retract, through a retraction `r` of the inclusion `i : A → M` with
  `i ∘ r` joined to the identity by equivariant maps, then `ETₙ ×_T A → ETₙ ×_T M` induces
  isomorphisms on cohomology
  (`TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_totalSpaceMap_of_retraction`).
* **Retractions onto trivial subspaces.** If moreover `T` acts trivially on `A`, as on the fixed
  locus `M^T`, the Borel construction of `A` is `(CPⁿ)^ι × A`, and the map
  `(CPⁿ)^ι × A → ETₙ ×_T M` sending the image of `x` and `v` to `[x, i v]` induces isomorphisms on
  cohomology
  (`isIso_singularCohomologyMap_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm`, in the namespace
  `TauCeti.ComplexProjectiveSpace`). So an invariant neighbourhood `V` of the fixed locus which
  retracts onto it through equivariant maps has the equivariant cohomology
  `H_T(V) ≅ H((CPⁿ)^ι × M^T)` of the fixed locus, with `T` acting trivially. This is the comparison
  between a neighbourhood of the fixed locus and the fixed locus itself in the localization theorem
  of Atiyah–Bott and Quillen.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, §III.1.
-/

public section

noncomputable section

open Bundle CategoryTheory ContinuousMap Metric TauCeti.AssociatedBundle

universe u

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type u} [Finite ι] {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  [MulAction (ι → sphere (0 : ℂ) 1) N] [ContinuousSMul (ι → sphere (0 : ℂ) 1) N]
  {R : Type u} [Ring R] {k : Type*} [Ring k] [Linear k (ModuleCat.{u} R)] {A : ModuleCat.{u} R}

variable (R k A) in
/-- **Equivariant homotopy equivalences induce isomorphisms on equivariant cohomology.** Let
`f : M → N` and `g : N → M` be continuous equivariant maps of torus spaces whose composites are
joined to the identities by homotopies through equivariant maps. Then pullback along the induced
map `ETₙ ×_T M → ETₙ ×_T N`, `[x, v] ↦ [x, f v]`, of finite Borel constructions is an isomorphism
`Hᵐ(ETₙ ×_T N; A) ≅ Hᵐ(ETₙ ×_T M; A)` in every degree `m`, for every coefficient ring `R` and every
`R`-module `A`. -/
theorem isIso_singularCohomologyMap_totalSpaceMap (f : M →[ι → sphere (0 : ℂ) 1] N)
    (g : N →[ι → sphere (0 : ℂ) 1] M) (hf : Continuous f) (hg : Continuous g)
    (H : Homotopy ⟨g ∘ f, hg.comp hf⟩ (ContinuousMap.id M))
    (hH : ∀ (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : M), H (s, t • v) = t • H (s, v))
    (K : Homotopy ⟨f ∘ g, hf.comp hg⟩ (ContinuousMap.id N))
    (hK : ∀ (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : N), K (s, t • v) = t • K (s, v))
    (m : ℕ) :
    IsIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
      (_root_.TopCat.ofHom (⟨totalSpaceMap f, continuous_totalSpaceMap f hf⟩ :
        C(TotalSpace M (TorusBorel ι n M), TotalSpace N (TorusBorel ι n N)))) m) := by
  have h := (totalSpaceHomotopyEquiv (MapFiber (torusModelProj ι n)) f g hf hg H hH K
    hK).isIso_singularCohomologyMap (ModuleCat.of R R) k A m
  rwa [totalSpaceHomotopyEquiv_toFun] at h

variable (R k A) in
/-- **Equivariant deformation retracts have the same equivariant cohomology.** Let `i : A' → M`
and `r : M → A'` be continuous equivariant maps of torus spaces with `r ∘ i = id`, such as the
inclusion of an invariant subspace and a retraction onto it, and let `i ∘ r` be joined to the
identity of `M` by a homotopy through equivariant maps. Then pullback along the induced map
`ETₙ ×_T A' → ETₙ ×_T M` of finite Borel constructions is an isomorphism on cohomology in every
degree, for every coefficient ring `R` and every `R`-module `A`. -/
theorem isIso_singularCohomologyMap_totalSpaceMap_of_retraction {A' : Type u}
    [TopologicalSpace A'] [MulAction (ι → sphere (0 : ℂ) 1) A']
    [ContinuousSMul (ι → sphere (0 : ℂ) 1) A'] (i : A' →[ι → sphere (0 : ℂ) 1] M)
    (r : M →[ι → sphere (0 : ℂ) 1] A') (hi : Continuous i) (hr : Continuous r)
    (hri : ∀ v, r (i v) = v) (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id M))
    (hH : ∀ (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : M), H (s, t • v) = t • H (s, v))
    (m : ℕ) :
    IsIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
      (_root_.TopCat.ofHom (⟨totalSpaceMap i, continuous_totalSpaceMap i hi⟩ :
        C(TotalSpace A' (TorusBorel ι n A'), TotalSpace M (TorusBorel ι n M)))) m) := by
  have h := (totalSpaceHomotopyEquivOfRetraction (MapFiber (torusModelProj ι n)) i r hi hr hri H
    hH).isIso_singularCohomologyMap (ModuleCat.of R R) k A m
  rwa [totalSpaceHomotopyEquivOfRetraction_toFun] at h

variable (R k A) in
/-- **A deformation retraction onto a trivial subspace computes equivariant cohomology.** Let the
torus act trivially on `A'`, and let `i : A' → M` and `r : M → A'` be continuous equivariant maps
with `r ∘ i = id` and `i ∘ r` joined to the identity of `M` by a homotopy through equivariant maps,
as for an invariant neighbourhood `M` of the fixed locus `A'` which retracts onto it equivariantly.
Then pullback along the Borel map `(CPⁿ)^ι × A' → ETₙ ×_T M`, sending the image of `x` and `v` to
`[x, i v]`, is an isomorphism `Hᵐ(ETₙ ×_T M; A) ≅ Hᵐ((CPⁿ)^ι × A'; A)` in every degree `m`. -/
theorem isIso_singularCohomologyMap_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm
    {A' : Type u} [TopologicalSpace A'] [MulAction (ι → sphere (0 : ℂ) 1) A']
    [ContinuousSMul (ι → sphere (0 : ℂ) 1) A']
    (hA' : ∀ (t : ι → sphere (0 : ℂ) 1) (v : A'), t • v = v) (i : A' →[ι → sphere (0 : ℂ) 1] M)
    (r : M →[ι → sphere (0 : ℂ) 1] A') (hi : Continuous i) (hr : Continuous r)
    (hri : ∀ v, r (i v) = v) (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id M))
    (hH : ∀ (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : M), H (s, t • v) = t • H (s, v))
    (m : ℕ) :
    IsIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
      (_root_.TopCat.ofHom (⟨totalSpaceMap i ∘
          (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hA').symm,
          (continuous_totalSpaceMap i hi).comp (Homeomorph.continuous _)⟩ :
        C((ι → ComplexProjectiveSpace n) × A', TotalSpace M (TorusBorel ι n M)))) m) := by
  -- The Borel map is the composite of a homeomorphism and a homotopy equivalence.
  have h := ContinuousMap.HomotopyEquiv.isIso_singularCohomologyMap
    (((prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hA').symm.toHomotopyEquiv).trans
      (totalSpaceHomotopyEquivOfRetraction (MapFiber (torusModelProj ι n)) i r hi hr hri H hH))
    (ModuleCat.of R R) k A m
  convert h using 3
  refine ContinuousMap.ext fun x ↦ ?_
  exact (totalSpaceHomotopyEquivOfRetraction_apply i r hi hr hri H hH _).symm

end TauCeti.ComplexProjectiveSpace
