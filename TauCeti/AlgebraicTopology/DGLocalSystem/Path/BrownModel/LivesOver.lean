/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.TopCell
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Fibration.TopCell
public import TauCeti.AlgebraicTopology.Singular.Homotopy.FiberHomotopyEquiv

/-!
# Classes living over the fundamental class, read on Brown's twisted complex

Let `C ⊆ B` be a CW complex whose `n`-skeleton is all of `B` and which has a single `n`-cell `j`,
as for a closed connected `n`-manifold with a suitable CW structure, and let `p : E → B` be a map
with Moore-path replacement `E' → B` and fibre `F'_b` over the base point. Brown's model `M` of the
chains on the Moore paths from `b` (`TauCeti.brownModel`) gives the fibration comparison

`Ψ : C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m → C_*(E')`,

a quasi-isomorphism from the twisted complex with coefficients in the chains on the fibre to the
cubical chains of `E'`. This file identifies, on a cycle `u` of the twisted complex, the classes of
the total space living over the fundamental class of the base
(`TauCeti.LivesOverFundamentalClass`, localization at the fibre over the centre of the top cell):
the class of `Ψ u` lives over the fundamental class exactly when the component of `u` at the top
cell is not a boundary of `C_*(F'_b)`
(`TauCeti.livesOverFundamentalClass_endpoint_iff_notMem_range_of_brownModel`). For a Hurewicz
fibration `p` the inclusion `E → E'` is a fibre homotopy equivalence over `B`, which preserves and
reflects living over the fundamental class, so the same criterion holds for the classes of `E`
itself (`TauCeti.livesOverFundamentalClass_iff_notMem_range_of_brownModel`). This is the chain
characterization of Barraud, Damian, Humilière and Oancea (Proposition 2.5) for the DG local system
of chains on the fibre (their Example 2.4), over an arbitrary commutative ring.

The proof joins three statements. Brown's theorem in the form
`TauCeti.mem_range_iff_exists_sub_brownModel_fibrationComparison_mem` says that `Ψ u` is
homologous to a chain over the preimage of the `(n - 1)`-skeleton exactly when the component of `u`
at `j` is a boundary. The comparison of cubical and singular relative homology
(`TopPair.singularHomologyπ_singularCubicalHomologyIso_inv_eq_zero_iff`) reads this as the
vanishing of the singular class of `Ψ u` relative to that preimage. Finally, for a Serre fibration
over such a complex, a class lives over the fundamental class at the centre of `j` exactly when it
does not vanish relative to the preimage of the `(n - 1)`-skeleton
(`TauCeti.TopCat.livesOverFundamentalClass_iff_singularHomologyπ_ne_zero`); the end point map of
the Moore-path replacement is a Hurewicz fibration, hence a Serre fibration.

## Main results

* `TauCeti.livesOverFundamentalClass_endpoint_iff_notMem_range_of_brownModel`: the criterion for
  the classes of the Moore-path replacement `E'`, for any map `p`.
* `TauCeti.livesOverFundamentalClass_iff_notMem_range_of_brownModel`: the criterion for the classes
  of `E`, for a Hurewicz fibration `p`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Definition 2.3, Proposition 2.5 and
  Lemma 2.9.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti

section TopCell

open MooreReplacement

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] {H : Type*} {R : Type} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
  {p : C(E, B)}

/-- **The chain characterization of classes living over the fundamental class, on the Moore-path
replacement** (Barraud–Damian–Humilière–Oancea, Proposition 2.5, for the chains on the fibre). Let
`C ⊆ B` be a CW complex whose `n`-skeleton is all of `B`, with a single `n`-cell `j`, containing the
path component of `b`, and `p : E → B` a map. Let `u` be a cycle of the twisted complex of Brown's
model with coefficients in the chains on the fibre `F'_b`, whose image under the fibration
comparison `Ψ` is a cubical `k`-cycle `z` of the Moore-path replacement `E'`. Then the singular
class of `z` lives over the fundamental class at the centre of `j`, for the end point map
`E' → B`, exactly when the component of `u` at `j` is not a boundary of the chains on `F'_b`. -/
theorem livesOverFundamentalClass_endpoint_iff_notMem_range_of_brownModel {n : ℕ}
    (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) [Subsingleton (cell C n)]
    (j : cell C n)
    {u : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : (brownModel H R τ hC).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0) {k : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).cycles k)
    (hz : (brownModel H R τ hC).fibrationComparison p u =
      cubicalChainModuleLof (MooreReplacement p) H R k
        (normalizedCubicalChainComplexXEquiv _ k
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).iCycles k).hom
            z))) :
    LivesOverFundamentalClass (ModuleCat.of R R) (endpoint p) (map n j 0)
        ((singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv.hom
          ((((normalizedCubicalChainComplex R).obj
            (TopCat.of (MooreReplacement p))).homologyπ k).hom z)) ↔
      u ⟨n, j⟩ ∉
        LinearMap.range (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) := by
  have hBC : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) ⊆ C :=
    (skeletonLT_mono le_top).trans skeletonLT_top.subset
  have hn (x : Σ k, cell C k) : x.1 ≤ n := by
    by_contra! h
    exact map_zero_notMem_skeletonLT x.2 (skeletonLT_mono (by exact_mod_cast h)
      (hB.symm ▸ mem_univ (map x.1 x.2 0)))
  have hpC : range (endpoint p) ⊆ C := (hB ▸ subset_univ _).trans hBC
  refine (TopCat.livesOverFundamentalClass_iff_singularHomologyπ_ne_zero
    (p := TopCat.ofHom (endpoint p)) (j := j)
    (IsHurewiczFibration.mem_serreFibrations (isHurewiczFibration_endpoint.{0} p)) _ hB _).trans
    (not_congr ?_)
  refine (TopPair.singularHomologyπ_singularCubicalHomologyIso_inv_eq_zero_iff
    (X := MooreReplacement p) _ z).trans ?_
  rw [mem_range_iff_exists_sub_brownModel_fibrationComparison_mem τ hC hpC hn j hu, hz,
    preimageSkeleton_eq_preimage_skeletonLT _ n _ rfl,
    exists_cubicalChainModuleLof_sub_differential_mem_cubicalChainModuleSupportedIn_iff]
  simp only [TopCat.hom_ofHom]

/-- **The chain characterization of classes living over the fundamental class**
(Barraud–Damian–Humilière–Oancea, Proposition 2.5, for the chains on the fibre). Let `p : E → B`
be a Hurewicz
fibration and `C ⊆ B` a CW complex whose `n`-skeleton is all of `B`, with a single `n`-cell `j`,
containing the path component of `b`. Let `u` be a cycle of the twisted complex of Brown's model
with coefficients in the chains on the fibre `F'_b` of the Moore-path replacement `E'`, whose image
under the fibration comparison is a cubical `k`-cycle `z` of `E'`. A class `α ∈ Hₖ(E)` whose image
under the inclusion `E → E'` is the singular class of `z` lives over the fundamental class at the
centre of `j` exactly when the component of `u` at `j` is not a boundary of the chains on `F'_b`,
that is, when its class in the homology of the fibre is nonzero. -/
theorem livesOverFundamentalClass_iff_notMem_range_of_brownModel (hp : IsHurewiczFibration.{0} p)
    {n : ℕ} (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) [Subsingleton (cell C n)]
    (j : cell C n)
    {u : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : (brownModel H R τ hC).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0) {k : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).cycles k)
    (hz : (brownModel H R τ hC).fibrationComparison p u =
      cubicalChainModuleLof (MooreReplacement p) H R k
        (normalizedCubicalChainComplexXEquiv _ k
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).iCycles k).hom
            z)))
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology (ModuleCat.of R R) k : ModuleCat R)}
    (hα : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (incl p))) (ModuleCat.of R R) k).hom
        α =
      (singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv.hom
        ((((normalizedCubicalChainComplex R).obj
          (TopCat.of (MooreReplacement p))).homologyπ k).hom z)) :
    LivesOverFundamentalClass (ModuleCat.of R R) p (map n j 0) α ↔
      u ⟨n, j⟩ ∉
        LinearMap.range (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) := by
  refine ((fiberHomotopyEquiv hp).livesOverFundamentalClass_homologyMap_iff _).symm.trans ?_
  rw [fiberHomotopyEquiv_toFun, hα]
  exact livesOverFundamentalClass_endpoint_iff_notMem_range_of_brownModel τ hC hB j hu z hz

end TopCell

end TauCeti
