/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Relative
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Support
public import TauCeti.AlgebraicTopology.Singular.Fibration.TopCell.Relative

/-!
# Classes living over the fundamental class of a base with boundary, on Brown's twisted complex

Let `C ⊆ B` be a CW complex relative to a base `D` whose `n`-skeleton is all of `B` and which has a
single `n`-cell `j`, as for a compact connected `n`-manifold with boundary `D` and a suitable CW
structure relative to it, and let `p : E → B` be a map with Moore-path replacement `E' → B` and
fibre `F'_b` over the base point. Let `M` be a Brown model at `b` on base generators `P` together
with the cells of `C`, built relative to `D` as in Brown's theorem relative to the base
(`TauCeti.BrownModel.exists_coefficientDifferential_sub_mem_and_fibrationComparison_add_sub_mem`).
Its fibration comparison

`Ψ : C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m → C_*(E')`

induces a quasi-isomorphism from the twisted complex modulo the base generators to the chains of
`E'` modulo those over `D`, so a relative cycle `u` of the twisted complex modulo the base
generators gives a class of `Hₖ(E', E'|_D)`. This file identifies, on such a cycle, the classes
living over the fundamental class of the base relative to its interior `B ∖ D`
(`TauCeti.LivesOverFundamentalClassRel`, the restriction to the local homology along the fibre over
the centre of `j`): the class of `Ψ u` lives over the fundamental class exactly when the component
of `u` at `j` is not a boundary of `C_*(F'_b)`
(`TauCeti.BrownModel.livesOverFundamentalClassRel_endpoint_iff_notMem_range`). For a Hurewicz
fibration `p` the inclusion `E → E'` is a fibre homotopy equivalence over `B`, which preserves and
reflects living over the fundamental class, so the same criterion holds for the classes of
`Hₖ(E, E|_D)` (`TauCeti.BrownModel.livesOverFundamentalClassRel_iff_notMem_range`). This is the
chain characterization of Barraud, Damian, Humilière and Oancea (Proposition 2.5) for a base with
boundary and the DG local system of chains on the fibre (their Example 2.4), over an arbitrary
commutative ring; `TauCeti.BrownModel.livesOverFundamentalClass_iff_notMem_range` is the closed
case.

The proof joins three statements. On the chain level, `Ψ u` is homologous to a chain over the
preimage of the `(n - 1)`-skeleton exactly when the component of `u` at `j` is a boundary
(`TauCeti.BrownModel.forall_inr_mem_range_iff_exists_sub_fibrationComparison_mem`). Read in
singular homology, this is the vanishing of the class of `Ψ u` relative to that preimage
(`TopPair.singularHomologyMap_ofSubsetMap_singularCubicalHomologyIso_inv_eq_zero_iff`). Finally,
for a Serre fibration over such a complex, a class of `Hₖ(E', E'|_D)` lives over the fundamental
class at the centre of `j` exactly when it does not vanish relative to the preimage of the
`(n - 1)`-skeleton (`TauCeti.TopCat.livesOverFundamentalClassRel_iff_singularHomologyMap_ne_zero`).

## Main results

* `TauCeti.BrownModel.livesOverFundamentalClassRel_endpoint_iff_notMem_range`,
  `TauCeti.BrownModel.livesOverFundamentalClassRel_iff_notMem_range`: the criterion for a Brown
  model built relative to the base, for the classes of `(E', E'|_D)` and of `(E, E|_D)`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Definition 2.3, Example 2.4,
  Proposition 2.5 and Lemma 2.9.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex Finsupp

namespace TauCeti

open MooreReplacement

namespace BrownModel

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B}
  {C D : Set B} [RelCWComplex C D] {H : Type*} {R : Type} [CommRing R] {P : Type*}
  {ind : P ⊕ (Σ n, cell C n) → ℤ}
  (M : BrownModel B b H R (P ⊕ Σ n, cell C n) ind)
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) {p : C(E, B)}

include τ in
/-- **The chain characterization of classes living over the fundamental class of a base with
boundary, on the Moore-path replacement** (Barraud–Damian–Humilière–Oancea, Proposition 2.5, for
the chains on the fibre and a base with boundary). Let `C ⊆ B` be a CW complex relative to a base
`D` whose `n`-skeleton is all of `B`, with a single `n`-cell `j`, and `p : E → B` a map. Let `M` be
a Brown model at `b` on base generators together with the cells of `C`, built relative to `D` as
in Brown's theorem relative to the base. Let `u` be a relative cycle of the twisted complex of `M`
modulo the base generators, with coefficients in the chains on the fibre `F'_b`, whose image under
the fibration comparison agrees modulo the chains over `D` with a cubical `k`-chain `c` of the
Moore-path replacement `E'`, representing the class `μ` of `Hₖ(E', E'|_D)`. Then the singular class
of `μ` lives over the fundamental class at the centre of `j` relative to `B ∖ D`, for the end point
map `E' → B`, exactly when the component of `u` at `j` is not a boundary of the chains on `F'_b`. -/
theorem livesOverFundamentalClassRel_endpoint_iff_notMem_range
    (hbase : ∀ i y, M.cocycle.m (.inl i) (.inr y) = 0)
    (hbaseD : ∀ i, M.comparison (.inl i) ∈ pathFromChainSkeleton b C H R (-1))
    (hcell : ∀ x, M.comparison (.inr x) - cellPathChain H R τ x.1 x.2 ∈
      pathFromChainSkeleton b C H R ((x.1 : ℤ) - 1))
    (hrow : ∀ x y, .inr y ∈ (M.cocycle.m (.inr x)).support → y.1 < x.1) {n : ℕ}
    (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) [Subsingleton (cell C n)]
    (j : cell C n)
    {u : (P ⊕ Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u ∈
        supported (cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) R (range Sum.inl))
    {k : ℕ} {c : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).X k}
    {μ : ((TopPair.ofSubset (X := TopCat.of (MooreReplacement p))
      (endpoint p ⁻¹' Dᶜ)ᶜ).cubicalChainComplex R).homology k}
    (hc : (TopPair.ofSubset (X := TopCat.of (MooreReplacement p))
      (endpoint p ⁻¹' Dᶜ)ᶜ).IsCubicalRepresentative R c μ)
    (hz : M.fibrationComparison p u - cubicalChainModuleLof (MooreReplacement p) H R k
        (normalizedCubicalChainComplexXEquiv _ k c) ∈
      cubicalChainModuleSupportedIn H R (endpoint p ⁻¹' D)) :
    LivesOverFundamentalClassRel (ModuleCat.of R R) (endpoint p)
        ((disjointBase n j).notMem_of_mem_left (map_zero_mem_openCell n j))
        ((TopPair.singularCubicalHomologyIso R _ k).inv.hom μ) ↔
      u (.inr ⟨n, j⟩) ∉
        LinearMap.range (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) := by
  have hn (x : Σ k, cell C k) : x.1 ≤ n :=
    le_of_subset_skeletonLT (hB ▸ subset_univ _) x.2
  -- The complement of the interior `B ∖ D` is the base, which lies in the `(n - 1)`-skeleton.
  have hD : (Dᶜ)ᶜ ⊆ (skeletonLT C n : Set B) := fun x hx ↦ skeletonLT_mono
    (show (0 : ℕ∞) ≤ n from bot_le) (by rwa [skeletonLT_zero_eq_base, ← compl_compl D])
  refine (TopCat.livesOverFundamentalClassRel_iff_singularHomologyMap_ne_zero
    (p := TopCat.ofHom (endpoint p)) (j := j)
    (IsHurewiczFibration.mem_serreFibrations (isHurewiczFibration_endpoint.{0} p)) hB _ hD _
    _).trans (not_congr ?_)
  refine (TopPair.singularHomologyMap_ofSubsetMap_singularCubicalHomologyIso_inv_eq_zero_iff _
    hc).trans ?_
  -- The chains over `D` are chains over the `(n - 1)`-skeleton.
  have hzn : M.fibrationComparison p u - cubicalChainModuleLof (MooreReplacement p) H R k
      (normalizedCubicalChainComplexXEquiv _ k c) ∈
        cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1)) := by
    refine cubicalChainModuleSupportedIn_mono ?_ hz
    rw [preimageSkeleton_natCast_sub_one]
    exact preimage_mono fun x hx ↦ hD (by rwa [compl_compl])
  rw [← exists_cubicalChainModuleLof_sub_differential_mem_cubicalChainModuleSupportedIn_iff
      (H := H), ← preimageSkeleton_natCast_sub_one]
  refine Iff.trans ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩⟩
    ((M.forall_inr_mem_range_iff_exists_sub_fibrationComparison_mem τ p hbase hbaseD hcell hrow hn
      (by rw [hB]; exact subset_univ _) hu).symm.trans
      ⟨fun h ↦ h j, fun h j' ↦ Subsingleton.elim j j' ▸ h⟩)
  · simpa using add_mem hw hzn
  · simpa using sub_mem hw hzn

include τ in
/-- **The chain characterization of classes living over the fundamental class of a base with
boundary** (Barraud–Damian–Humilière–Oancea, Proposition 2.5, for the chains on the fibre and a base
with boundary). Let `p : E → B` be a Hurewicz fibration and `C ⊆ B` a CW complex relative to a base
`D` whose `n`-skeleton is all of `B`, with a single `n`-cell `j`. Let `M` be a Brown model at `b`
on base generators together with the cells of `C`, built relative to `D` as in Brown's theorem
relative to the base. Let `u` be a relative cycle of the twisted complex of `M` modulo the base
generators, with coefficients in the chains on the fibre `F'_b` of the Moore-path replacement `E'`,
whose image under the fibration comparison agrees modulo the chains over `D` with a cubical
`k`-chain `c` of `E'`, representing the class `μ` of `Hₖ(E', E'|_D)`. A class
`α ∈ Hₖ(E, E|_D)` whose image under the inclusion `E → E'` is the singular class of `μ` lives over
the fundamental class at the centre of `j`, relative to `B ∖ D`, exactly when the component of `u`
at `j` is not a boundary of the chains on `F'_b`, that is, when its class in the homology of the
fibre is nonzero. -/
theorem livesOverFundamentalClassRel_iff_notMem_range (hp : IsHurewiczFibration.{0} p)
    (hbase : ∀ i y, M.cocycle.m (.inl i) (.inr y) = 0)
    (hbaseD : ∀ i, M.comparison (.inl i) ∈ pathFromChainSkeleton b C H R (-1))
    (hcell : ∀ x, M.comparison (.inr x) - cellPathChain H R τ x.1 x.2 ∈
      pathFromChainSkeleton b C H R ((x.1 : ℤ) - 1))
    (hrow : ∀ x y, .inr y ∈ (M.cocycle.m (.inr x)).support → y.1 < x.1) {n : ℕ}
    (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) [Subsingleton (cell C n)]
    (j : cell C n)
    {u : (P ⊕ Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u ∈
        supported (cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) R (range Sum.inl))
    {k : ℕ} {c : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).X k}
    {μ : ((TopPair.ofSubset (X := TopCat.of (MooreReplacement p))
      (endpoint p ⁻¹' Dᶜ)ᶜ).cubicalChainComplex R).homology k}
    (hc : (TopPair.ofSubset (X := TopCat.of (MooreReplacement p))
      (endpoint p ⁻¹' Dᶜ)ᶜ).IsCubicalRepresentative R c μ)
    (hz : M.fibrationComparison p u - cubicalChainModuleLof (MooreReplacement p) H R k
        (normalizedCubicalChainComplexXEquiv _ k c) ∈
      cubicalChainModuleSupportedIn H R (endpoint p ⁻¹' D))
    {α : (localHomology (ModuleCat.of R R) (p ⁻¹' Dᶜ) k : ModuleCat R)}
    (hα : localHomologyMap (ModuleCat.of R R) (incl p)
        (by rw [← preimage_comp, ← ContinuousMap.coe_comp, endpoint_comp_incl]) k α =
      (TopPair.singularCubicalHomologyIso R _ k).inv.hom μ) :
    LivesOverFundamentalClassRel (ModuleCat.of R R) p
        ((disjointBase n j).notMem_of_mem_left (map_zero_mem_openCell n j)) α ↔
      u (.inr ⟨n, j⟩) ∉
        LinearMap.range (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) := by
  refine (FiberHomotopyEquiv.livesOverFundamentalClassRel_localHomologyMap_iff (ModuleCat.of R R)
    (fiberHomotopyEquiv hp)).symm.trans ?_
  -- The fibre homotopy equivalence `E → E'` is the inclusion.
  simp only [fiberHomotopyEquiv_toFun]
  rw [hα]
  exact M.livesOverFundamentalClassRel_endpoint_iff_notMem_range τ hbase hbaseD hcell hrow hB j hu
    hc hz

end BrownModel

end TauCeti
