/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.LivesOver
public import TauCeti.Geometry.Manifold.Morse.DG.Sphere.Fibration

/-!
# Classes living over the fundamental class of the sphere, read at the north pole

Let `X` be a pseudo-gradient adapted to the height function `sphereHeight v` on the unit sphere
`S^{m+2}`, with its maximum at the north pole `p = v` and its minimum at the south pole `q = -v`,
and `θ : S^{m+2} → S^{m+2}` a map homotopic to the identity sending both critical points to the pole
`b` of the two-cell decomposition. Under the hypotheses of the fibration theorem for the sphere
(`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeight`), the
Barraud–Cornea cocycle with the evaluated Latour cells is a Brown model at `b`, the north pole is
the only critical point of index `m + 2`, and every critical point has index at most `m + 2`.

So for a Hurewicz fibration `p' : Z → S^{m+2}` and a CW structure on `S^{m+2}` with a single
`(m + 2)`-cell `j`, a class of `Z` represented through the Morse fibration comparison by a cycle `u`
of the DG Morse complex with coefficients in the chains on the fibre lives over the fundamental
class of the sphere exactly when the coefficient of `u` at the north pole is not a boundary of the
chains on the fibre
(`livesOverFundamentalClass_iff_notMem_range_of_morseFibrationComparison_sphereHeight`). This is
Proposition 2.5 of Barraud, Damian, Humilière and Oancea on the sphere, with every hypothesis on the
Morse model discharged: the fundamental class of the trajectory space `L(p, q) ≅ S^{m+1}` and the
unit augmentation of the Latour cell of the south pole are the only inputs.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `livesOverFundamentalClass_iff_notMem_range_of_morseFibrationComparison_sphereHeight`: a class
  of the total space of a Hurewicz fibration over the sphere lives over the fundamental class
  exactly when its coefficient at the north pole is not a boundary.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Proposition 2.5.
-/

public section

open Metric Module Set Topology Topology.RelCWComplex
open scoped Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {ι : Type} [Fintype ι] {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ ι) = m + 2 + 1)]
  {v : sphere (0 : EuclideanSpace ℝ ι) 1}
  {p q : criticalPoints (𝓡 (m + 2)) (sphereHeight v)} (hp : (p : sphere _ 1) = v)
  (hq : (q : sphere _ 1) = -v)
  (h : Fintype.card ι = m + 3)
  {X : (x : sphere (0 : EuclideanSpace ℝ ι) 1) → TangentSpace (𝓡 (m + 2)) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {κ : Type} [Countable κ] {c : κ → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] {k : Type} [CommRing k]
  {θ : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1)}
  (hθ : ∀ x : criticalPoints (𝓡 (m + 2)) (sphereHeight v), θ x = spherePolePoint h)
  (S : TwistingChainSystem
    (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k)
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

open MooreReplacement in
include hp hq in
/-- **Classes living over the fundamental class of the sphere are read at the north pole**
(Barraud–Damian–Humilière–Oancea, Proposition 2.5, for `B = S^{m+2}`). Let `p` and `q` be the north
and south poles, as critical points, and `θ` a map homotopic to the identity and sending them to the
pole `b = spherePolePoint h` of the two-cell decomposition. Suppose that the chain of `S` on the
trajectory space `L(p, q) ≅ S^{m+1}` represents a class `μ` generating the local homology of
`L(p, q)` at some trajectory, as a fundamental class does, and that the chain of the Latour cell of
the south pole has unit augmentation. Let `W` be a CW structure on the sphere with a single
`(m + 2)`-cell `j`, and `p' : Z → S^{m+2}` a Hurewicz fibration. Let `u` be a cycle of the DG Morse
complex with coefficients in the chains on the fibre `F'_b` of the Moore-path replacement `Z'`,
whose image under the Morse fibration comparison is a cubical `n`-cycle `z` of `Z'` with
coefficients in `k`. A class `α ∈ H_n(Z)` whose image under the inclusion `Z → Z'` is the singular
class of `z` lives over the fundamental class at the centre of `j` exactly when the coefficient of
`u` at the north pole is not a boundary of the chains on `F'_b`. -/
theorem livesOverFundamentalClass_iff_notMem_range_of_morseFibrationComparison_sphereHeight
    (hθh : θ.Homotopic (ContinuousMap.id _))
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c p q))
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ →
        hX.morseBrokenTrajectorySpace c p q))ᶜ).cubicalChainComplex k).homology (m + 1)}
    (hμS : IsRepresentingChain (S.chain p q) μ)
    (t : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ)
    (hμ : (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self t)) (m + 1)
        ((TopPair.singularCubicalHomologyIso k _ (m + 1)).inv.hom μ)) = ⊤)
    (hΓ : IsUnit (NormalizedCubicalChain.augment _ k (Γ.chain q 0)))
    {W : Set (sphere (0 : EuclideanSpace ℝ ι) 1)} [CWComplex W]
    (hτ : ∀ (n : ℕ) (j : cell W n),
      Nonempty (MoorePathBetween (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)
        (map n j 0)))
    (hB : (skeletonLT W ((m + 2 + 1 : ℕ) : ℕ∞) : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) = univ)
    [Subsingleton (cell W (m + 2))] (j : cell W (m + 2))
    {Z : Type} [TopologicalSpace Z] {p' : C(Z, sphere (0 : EuclideanSpace ℝ ι) 1)}
    (hp' : IsHurewiczFibration.{0} p')
    {u : criticalPoints (𝓡 (m + 2)) (sphereHeight v) →₀
      cubicalChainModule (Fiber p' (spherePolePoint h))
        (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k}
    (hu : RowFiniteTwistingCocycle.coefficientDifferential
      (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).toRowFinite
      (cubicalChainModule_isDGRightModule (Fiber p' (spherePolePoint h))
        (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k) u = 0)
    {n : ℕ} (z : ((normalizedCubicalChainComplex k).obj (TopCat.of (MooreReplacement p'))).cycles n)
    (hz : hX.morseFibrationComparison hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc
        hdense hθ K Γ p' u =
      cubicalChainModuleLof (MooreReplacement p') K k n
        (normalizedCubicalChainComplexXEquiv _ n
          ((((normalizedCubicalChainComplex k).obj (TopCat.of (MooreReplacement p'))).iCycles
            n).hom z)))
    {α : ((TopCat.toSSet.obj (TopCat.of Z)).homology (ModuleCat.of k k) n : ModuleCat k)}
    (hα : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (incl p'))) (ModuleCat.of k k)
        n).hom α =
      (singularCubicalHomologyIso k (TopCat.of (MooreReplacement p')) n).inv.hom
        ((((normalizedCubicalChainComplex k).obj
          (TopCat.of (MooreReplacement p'))).homologyπ n).hom z)) :
    LivesOverFundamentalClass (ModuleCat.of k k) p' (map (m + 2) j 0) α ↔
      u p ∉ LinearMap.range (cubicalChainModuleDifferential (Fiber p' (spherePolePoint h))
        (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k) := by
  obtain ⟨a, y, hy⟩ :=
    exists_smul_sphereAttachingChain_add_eq_barraudCorneaCocycle_m hp hq h hX hc hdense hθ S
  -- The north pole is the only critical point of index `m + 2`, and the south pole has index `0`.
  have hind (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)) :
      (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ) ≤ (m + 2 : ℕ) := by
    rcases eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq x with rfl | rfl
    · rw [manifoldMorseIndex_sphereHeight_of_coe_eq_self hp]
    · rw [manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq]
      omega
  have hxu (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v))
      (hx : (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ) = (m + 2 : ℕ)) : x = p := by
    refine (eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq x).resolve_right ?_
    rintro rfl
    rw [manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq] at hx
    omega
  exact hX.livesOverFundamentalClass_iff_notMem_range_of_morseFibrationComparison
    hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc hdense hθ K Γ
    (exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight hp hq h hX hc
      hdense hθ S K Γ
      (isUnit_of_barraudCorneaCocycle_m_eq_smul_add hp hq h hX hc hdense hθ S hθh hμS t hμ
        hy.symm)
      hy.symm hΓ)
    hτ hp' hB j hind
    (by rw [manifoldMorseIndex_sphereHeight_of_coe_eq_self hp]) hxu hu z hz hα

end IsAdaptedPseudoGradient

end TauCeti
