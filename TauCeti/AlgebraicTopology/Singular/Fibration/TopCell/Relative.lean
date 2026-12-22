/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.TopCell
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LivesOver.Relative

/-!
# The skeletal quotient over a single top cell, for a base with boundary

Let `p : E ⟶ B` be a Serre fibration and `C ⊆ B` a CW complex relative to a base `D`, with skeleta
`Xⁿ = skeletonLT C (n + 1)`, whose `n`-skeleton is all of `B` and which has a single `n`-cell `j`,
with centre `b = χⱼ(0)` and fibre `F = p⁻¹(b)`. This is the CW model of a compact `n`-manifold with
boundary `D` and one top cell. For a subset `U` of the base whose complement lies in the
`(n - 1)`-skeleton, such as the interior `U = B ∖ D`, a class `α ∈ Hₖ(E, E ∖ p⁻¹(U))` lives over
the fundamental class at `b` relative to `U` (`TauCeti.LivesOverFundamentalClassRel`), that is, its
restriction to `Hₖ(E, E ∖ F)` is nonzero, exactly when its image in `Hₖ(E, p⁻¹(Xⁿ⁻¹))` is nonzero
(`TauCeti.TopCat.livesOverFundamentalClassRel_iff_singularHomologyMap_ne_zero`).

Indeed the restriction factors through `Hₖ(E, p⁻¹(Xⁿ⁻¹))`, and the pair `(E ∖ F, p⁻¹(Xⁿ⁻¹))` is
acyclic (`TauCeti.TopCat.isZero_singularHomology_complFiber_preimageSkeletonLT`), so
`Hₖ(E, p⁻¹(Xⁿ⁻¹)) ⟶ Hₖ(E, E ∖ F)` is an isomorphism
(`TauCeti.TopCat.isIso_singularHomologyMap_preimageToComplFiber`). This is the nonvanishing
criterion of Lemma 2.9 of Barraud–Damian–Humilière–Oancea for a base with boundary, of which
`TauCeti.TopCat.livesOverFundamentalClass_iff_singularHomologyπ_ne_zero` is the closed case.

## Main results

* `TauCeti.TopCat.livesOverFundamentalClassRel_iff_singularHomologyMap_ne_zero`: over an
  `n`-dimensional relative CW complex with a single `n`-cell, a class of `Hₖ(E, E ∖ p⁻¹(U))` lives
  over the fundamental class at the centre of the top cell exactly when its image in
  `Hₖ(E, p⁻¹(Xⁿ⁻¹))` is nonzero.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Definition 2.3, Example 2.4 and
  Lemma 2.9.
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {C D : Set B} [RelCWComplex C D] [T2Space B]
  {n : ℕ} [Subsingleton (cell C n)] {j : cell C n} (hp : serreFibrations p)
  (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) {R : Type*} [Ring R]
  (M : ModuleCat.{u} R) {U : Set B} (hU : Uᶜ ⊆ (skeletonLT C n : Set B))

include hp hB

/-- **Living over the fundamental class of a base with boundary, through the skeletal quotient**:
the nonvanishing criterion corresponding to Lemma 2.9 of Barraud–Damian–Humilière–Oancea, for a
base with boundary. Let `p : E ⟶ B` be a Serre fibration and `C ⊆ B` a relative CW complex whose
`n`-skeleton is all of `B` and which has a single `n`-cell `j`, with centre `b = χⱼ(0)`. Let `U` be
a subset of `B` containing `b` whose complement lies in the `(n - 1)`-skeleton `Xⁿ⁻¹`, such as the
complement of the base of `C`. A class `α ∈ Hₖ(E, E ∖ p⁻¹(U); M)` lives over the fundamental class
at `b` relative to `U` exactly when its image in `Hₖ(E, p⁻¹(Xⁿ⁻¹); M)` is nonzero. -/
theorem livesOverFundamentalClassRel_iff_singularHomologyMap_ne_zero (hb : map n j 0 ∈ U) {k : ℕ}
    (α : (localHomology M (p ⁻¹' U) k : ModuleCat.{u} R)) :
    LivesOverFundamentalClassRel M p hb α ↔
      ((TopPair.ofSubset (X := _root_.TopCat.of E) (p ⁻¹' U)ᶜ).singularHomologyMap
          (TopPair.ofSubsetMap (Y := _root_.TopCat.of E) (B' := p ⁻¹' (skeletonLT C n : Set B))
            (𝟙 _) fun _ hx ↦ hU hx) M k).hom α ≠ 0 := by
  have := isIso_singularHomologyMap_preimageToComplFiber (map_zero_notMem_skeletonLT j) M
    (isZero_singularHomology_complFiber_preimageSkeletonLT hp M hB) k
  -- The restriction to the fibre factors through the quotient by the part over `Xⁿ⁻¹`.
  have hfac : localHomologyRestriction M (preimage_mono (f := p) (singleton_subset_iff.2 hb)) k =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (X := _root_.TopCat.of E)
        (Y := _root_.TopCat.of E) (B := (p ⁻¹' U)ᶜ) (B' := p ⁻¹' (skeletonLT C n : Set B)) (𝟙 _)
        fun _ hx ↦ hU hx) M k ≫
        TopPair.singularHomologyMap (preimageToComplFiber p (map_zero_notMem_skeletonLT j)) M
          k := by
    rw [localHomologyRestriction_def, ← TopPair.singularHomologyMap_comp]
    exact congrArg (TopPair.singularHomologyMap · M k)
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _)).symm
  rw [livesOverFundamentalClassRel_iff, hfac, ModuleCat.comp_apply, not_iff_not]
  exact ((ModuleCat.mono_iff_injective _).1 inferInstance).eq_iff' (map_zero _)

end TopCat

end TauCeti
