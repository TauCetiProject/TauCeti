/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.CharacteristicHomotopy
import TauCeti.Topology.Compactness.Compact

/-!
# Uniform widths for families of Morse cells

A comparison of two families of characteristic maps needs a single width for the
critical band and a common domain for the chart transitions. The neighbourhoods on
which the charts and their derivatives are controlled can initially depend on both
the parameter and the cell.

`TauCeti.eventually_criticalPoints_inter_preimage_Icc_subset_and_closedBall_subset`
fits the balls uniformly and excludes critical values different from `c` in the smaller band.

* `TauCeti.eventually_exists_homotopy_morseFamilyCharacteristicMap_polarFactor`
  gives the homotopies of pairs for every sufficiently small positive width. The
  orthogonal changes of coordinates are prescribed by the transition derivatives
  at zero, independently of the width.

The comparison uses Milnor, *Morse Theory* (1963), §3, Remark 3.3 and Lemma 3.6,
via `TauCeti.exists_homotopy_morseFamilyCharacteristicMap_polarFactor`.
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

variable [FiniteDimensional ℝ E] [Iₘ.Boundaryless] [IsManifold Iₘ ∞ M] [T2Space M] {n : ℕ}

/-- Two compact families of normal-form charts with common centres give homotopic
characteristic maps of pairs after the polar change of negative coordinates, for all
sufficiently small positive widths. The joint neighbourhoods `U i` need only contain
the zero section locally. On these sets both charts must admit the coordinates, the transitions
must be defined and differentiable with jointly continuous derivatives, and the first inverse
chart must be jointly continuous. Joint continuity of the second inverse chart is needed
only
on the negative-coordinate subspace. The original compact band may contain
any finite set of critical values. -/
theorem eventually_exists_homotopy_morseFamilyCharacteristicMap_polarFactor
    (hf : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ)))
    (hfin : (f '' (criticalPoints Iₘ f ∩ f ⁻¹' Icc (c - δ) (c + δ))).Finite)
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
    (hinv₁ : ∀ i, ContinuousOn (fun q ↦ (ψ₁ q.1 i).symm q.2)
      (U i ∩ {q | ∀ j : Fin n, k i ≤ j.val → q.2 j = 0}))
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
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [eventually_criticalPoints_inter_preimage_Icc_subset_and_closedBall_subset
    hf.continuous hδ hcompact hfin hs hU] with ε h
  obtain ⟨hε, hεδ, hband, hcrit, hfit⟩ := h
  -- The closed coordinate ball controls both the disc and the open transition ball.
  have hd (i : ι) : univ ×ˢ (closedBall 0 √ε ∩
      {y | ∀ j : Fin n, k i ≤ j.val → y j = 0}) ⊆ U i :=
    (prod_mono_right inter_subset_left).trans (hfit i)
  have hb (i : ι) : univ ×ˢ ball 0 √ε ⊆ U i :=
    (prod_mono_right ball_subset_closedBall).trans (hfit i)
  refine ⟨hε, fun p i y hy ↦ (ht i (p, y) (hd i ⟨mem_univ p, hy⟩)).1,
    fun p i y hy ↦ (ht i (p, y) (hd i ⟨mem_univ p, hy⟩)).2.1,
    fun i ↦ (hinv₀ i).mono (hd i),
    fun i ↦ (hinv₁ i).mono (fun _ hq ↦ ⟨hd i hq, hq.2.2⟩), hεδ, hband, hcrit, ?_⟩
  have htarget (p : P) (i : ι) (y) (hy : y ∈ ball 0 √ε) :=
    ht i (p, y) (hb i ⟨mem_univ p, hy⟩)
  refine exists_homotopy_morseFamilyCharacteristicMap_polarFactor hf ψ₀ ψ₁ k hk hε
    _ _ hf₀ hf₁ _ _ hp (r := fun _ ↦ √ε) (fun _ ↦ Real.sqrt_pos.2 hε)
    (fun p i y hy ↦ (htarget p i y hy).1) (fun p i y hy ↦ (htarget p i y hy).2.1)
    (fun i ↦ (hinv₀ i).mono (hb i)) (fun p i y hy ↦ (htarget p i y hy).2.2)
    (D := D) (fun p i y hy ↦ hT i (p, y) (hb i ⟨mem_univ p, hy⟩))
    (fun i ↦ (hD i).mono (hb i))
    (hband.preimage_of_isClosed_subset hf.continuous isClosed_Icc
      (Icc_subset_Icc le_rfl (le_add_of_nonneg_right hε.le))) ?_
  intro x hx hxc hzero
  exact hxc.ne (hcrit ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 hzero,
    hx, hxc.le.trans (le_add_of_nonneg_right hε.le)⟩)

end TauCeti
