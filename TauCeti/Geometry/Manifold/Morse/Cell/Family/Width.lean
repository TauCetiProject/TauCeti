/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.CharacteristicHomotopy
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band

/-!
# Uniform widths for families of Morse cells

A comparison of two families of characteristic maps needs a single width for the
critical band and a common domain for the chart transitions. The neighbourhoods on
which the charts and their derivatives are controlled can initially depend on both
the parameter and the cell.

* `TauCeti.IsMorse.eventually_admissible_width` fits the coordinate balls inside
  prescribed neighbourhoods of the zero section while isolating the critical value.
* `TauCeti.IsMorse.eventually_exists_homotopy_morseFamilyCharacteristicMap_polarFactor`
  gives the homotopies of pairs for every sufficiently small positive width. The
  orthogonal changes of coordinates are prescribed by the transition derivatives
  at zero, independently of the width.

The comparison uses Milnor, *Morse Theory* (1963), §3, Remark 3.3 and Lemma 3.6,
via `TauCeti.exists_homotopy_morseFamilyCharacteristicMap_polarFactor`.
For the uniform width statement see also sqrt-of-2,
Tau Ceti #42977 (statement reference), commit
https://github.com/TauCetiProject/TauCeti/commit/39bd6433136d5b0f9abdd15b1f8af90a91a81781.
-/

public section

universe u

open Filter Set Metric Topology
open LinearIsometry (piLpExtendByZero)
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {c δ : ℝ} {ι P : Type*} [Finite ι] [TopologicalSpace P] [CompactSpace P]

/-- For a Morse function with a compact band about `c`, every sufficiently small positive
width gives a compact band with no other critical value. Simultaneously, the closed balls
of radius `√ε` fit in all the prescribed coordinate neighbourhoods, uniformly over the
compact parameter space and the finite set of labels. -/
theorem IsMorse.eventually_admissible_width [IsManifold Iₘ 1 M] (hf : IsMorse Iₘ f)
    (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ)))
    {F : Type*} [PseudoMetricSpace F] [Zero F] {U : ι → Set (P × F)}
    (hU : ∀ i p, U i ∈ 𝓝 (p, 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ δ ∧ IsCompact (f ⁻¹' Icc (c - ε) (c + ε)) ∧
      criticalPoints Iₘ f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ f ⁻¹' {c} ∧
      ∀ i, univ ×ˢ closedBall 0 √ε ⊆ U i := by
  obtain ⟨a, ha, haδ, hcrit⟩ := hf.exists_criticalPoints_inter_preimage_Icc_subset hδ hcompact
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hfit : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, univ ×ˢ closedBall 0 √ε ⊆ U i := by
    refine eventually_all.2 fun i ↦ ?_
    have ht : {y : F | ∀ p ∈ (univ : Set P), (p, y) ∈ U i} ∈ 𝓝 0 :=
      isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun y p ↦ (p, y) ∈ U i) fun p _ ↦
          (continuous_swap.tendsto (0, p)) (hU i p)
    filter_upwards [hs.eventually (eventually_closedBall_subset ht)] with ε hε q hq
    exact hε hq.2 q.1 hq.1
  filter_upwards [Ioc_mem_nhdsGT ha, hfit] with ε hε hballs
  have hεδ := hε.2.trans haδ
  exact ⟨hε.1, hεδ, hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.contMDiff.continuous)
    (preimage_mono (Icc_subset_Icc (sub_le_sub_left hεδ c) (add_le_add_right hεδ c))),
    fun x hx ↦ hcrit ⟨hx.1, Icc_subset_Icc (sub_le_sub_left hε.2 c)
      (add_le_add_right hε.2 c) hx.2⟩, hballs⟩

variable [FiniteDimensional ℝ E] [Iₘ.Boundaryless] [IsManifold Iₘ ∞ M] [T2Space M] {n : ℕ}

/-- Two compact families of normal-form charts with common centres give homotopic
characteristic maps of pairs after the polar change of negative coordinates, for all
sufficiently small positive widths. The joint neighbourhoods `U i` need only contain
the zero section locally. Neither a uniform transition radius nor isolation of the
critical value in the original compact band is required. -/
theorem IsMorse.eventually_exists_homotopy_morseFamilyCharacteristicMap_polarFactor
    (hf : IsMorse Iₘ f) (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ)))
    (ψ₀ ψ₁ : P → ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
    (hf₀ : ∀ p i, ∀ y ∈ (ψ₀ p i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₀ p i y j ^ 2)
    (hf₁ : ∀ p i, ∀ y ∈ (ψ₁ p i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₁ p i y j ^ 2)
    (hp : ∀ p i, (ψ₀ p i).symm 0 = (ψ₁ p i).symm 0)
    {U : ι → Set (P × EuclideanSpace ℝ (Fin n))} (hU : ∀ i p, U i ∈ 𝓝 (p, 0))
    (ht : ∀ i, ∀ q ∈ U i, q.2 ∈ (ψ₀ q.1 i).target ∧ q.2 ∈ (ψ₁ q.1 i).target ∧
      (ψ₁ q.1 i).symm q.2 ∈ (ψ₀ q.1 i).source)
    (hinv₀ : ∀ i, ContinuousOn (fun q ↦ (ψ₀ q.1 i).symm q.2) (U i))
    (hinv₁ : ∀ i, ContinuousOn (fun q ↦ (ψ₁ q.1 i).symm q.2) (U i))
    {D : ι → P → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT : ∀ i, ∀ q ∈ U i, HasFDerivAt (fun z ↦ ψ₀ q.1 i ((ψ₁ q.1 i).symm z)) (D i q.1 q.2) q.2)
    (hD : ∀ i, ContinuousOn (Function.uncurry (D i)) (U i)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (hε : 0 < ε)
    (hdisc₀ : ∀ p i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ₀ p i).target)
    (hdisc₁ : ∀ p i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ₁ p i).target)
    (hs₀ : ∀ i, ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin n) ↦ (ψ₀ q.1 i).symm q.2)
      (univ ×ˢ (closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0})))
    (hs₁ : ∀ i, ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin n) ↦ (ψ₁ q.1 i).symm q.2)
      (univ ×ˢ (closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0}))),
    ε ≤ δ ∧ IsCompact (f ⁻¹' Icc (c - ε) (c + ε)) ∧
    criticalPoints Iₘ f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ f ⁻¹' {c} ∧
    ∃ g : ∀ i, P → EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i)),
      (∀ i p, ⇑(g i p) = (ContinuousLinearMap.adjoint
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap ∘L D i p 0 ∘L
            (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap).polarFactor) ∧
      ∃ (hgc : ∀ i, Continuous fun p ↦ (g i p :
          EuclideanSpace ℝ (Fin (k i)) →L[ℝ] EuclideanSpace ℝ (Fin (k i))))
        (K : ∀ i, (morseFamilyCharacteristicMap ψ₁ k hk hε.le hdisc₁ hf₁ hs₁ i).Homotopy
          ((morseFamilyCharacteristicMap ψ₀ k hk hε.le hdisc₀ hf₀ hs₀ i).comp
            (ContinuousMap.fst.prodMk (diskMapFamily.{u} (g i) (hgc i))))),
        ∀ i t p (s : TopCat.diskBoundary.{u} (k i)),
          K i (t, (p, TopCat.diskBoundaryInclusion (k i) s)) ∈
            {y : {x | f x ≤ c + ε} | f y ≤ c - ε} := by
  filter_upwards [hf.eventually_admissible_width hδ hcompact hU] with ε h
  obtain ⟨hε, hεδ, hband, hcrit, hfit⟩ := h
  -- The closed coordinate ball controls both the disc and the open transition ball.
  have hd (i : ι) : univ ×ˢ (closedBall 0 √ε ∩
      {y | ∀ j : Fin n, k i ≤ j.val → y j = 0}) ⊆ U i :=
    (prod_mono_right inter_subset_left).trans (hfit i)
  have hb (i : ι) : univ ×ˢ ball 0 √ε ⊆ U i :=
    (prod_mono_right ball_subset_closedBall).trans (hfit i)
  refine ⟨hε, fun p i y hy ↦ (ht i (p, y) (hd i ⟨mem_univ p, hy⟩)).1,
    fun p i y hy ↦ (ht i (p, y) (hd i ⟨mem_univ p, hy⟩)).2.1,
    fun i ↦ (hinv₀ i).mono (hd i), fun i ↦ (hinv₁ i).mono (hd i), hεδ, hband, hcrit, ?_⟩
  have htarget (p : P) (i : ι) (y) (hy : y ∈ ball 0 √ε) :=
    ht i (p, y) (hb i ⟨mem_univ p, hy⟩)
  refine exists_homotopy_morseFamilyCharacteristicMap_polarFactor hf.contMDiff ψ₀ ψ₁ k hk hε
    _ _ hf₀ hf₁ _ _ hp (r := fun _ ↦ √ε) (fun _ ↦ Real.sqrt_pos.2 hε)
    (fun p i y hy ↦ (htarget p i y hy).1) (fun p i y hy ↦ (htarget p i y hy).2.1)
    (fun i ↦ (hinv₀ i).mono (hb i)) (fun p i y hy ↦ (htarget p i y hy).2.2)
    (D := D) (fun p i y hy ↦ hT i (p, y) (hb i ⟨mem_univ p, hy⟩))
    (fun i ↦ (hD i).mono (hb i)) (hband.of_isClosed_subset
      (isClosed_Icc.preimage hf.contMDiff.continuous)
      (preimage_mono (Icc_subset_Icc_right (le_add_of_nonneg_right hε.le)))) ?_
  intro x hx hxc hzero
  exact hxc.ne (hcrit ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 hzero,
    hx, hxc.le.trans (le_add_of_nonneg_right hε.le)⟩)

end TauCeti
