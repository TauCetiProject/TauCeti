/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
public import TauCeti.Geometry.Manifold.Morse.Cell.Map
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.Morse.Cell.NegativeDisc
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.MetricSpace.Pseudo.Prod

/-!
# Uniform widths for families of Morse cells

For finitely many cells parametrized by a compact space, a single width works
for every chart transition, even when the neighbourhoods depend on the cell and
the parameter. `IsCompact.eventually_prod_closedBall_subset` fits the balls uniformly.

* `TauCeti.eventually_exists_homotopy_morseFamilyCharacteristicMap_polarFactor`
  gives homotopies of pairs for every sufficiently small positive width. The
  orthogonal changes of coordinates are prescribed by the transition derivatives
  at zero, independently of the width.
* `ContinuousOn.eventually_exists_homotopy_morseFamilyCharacteristicMap_polarFactor`
  also isolates the critical value in a compact band using
  `ContinuousOn.eventually_criticalPoints_inter_preimage_Icc_subset`.

The comparison uses Milnor, *Morse Theory* (1963), §3, Remark 3.3 and Lemma 3.6,
via `TauCeti.exists_negativeDisc_homotopy_family_of_charts_euclidean`.
-/

public section

universe u

open Filter Set Metric Topology unitInterval
open LinearIsometry (piLpExtendByZero)
open OpenPartialHomeomorph (morseCellMap_def)
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {c δ : ℝ} {ι P : Type*} [Finite ι] [TopologicalSpace P]

variable {n : ℕ}

variable [CompactSpace P]

/-- For finitely many cells parametrized by a compact space, two families of
normal-form charts with common centres give homotopic
characteristic maps of pairs after the polar change of negative coordinates, for all
sufficiently small positive widths. The joint neighbourhoods `U i` need only contain
the zero section locally. On these sets both charts must admit the coordinates, the transitions
must be defined and differentiable with jointly continuous derivatives, and the first inverse
chart must be jointly continuous. The small-disc homotopy supplies joint continuity
of the second inverse on the negative discs. -/
theorem eventually_exists_homotopy_morseFamilyCharacteristicMap_polarFactor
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
  -- Choose a common chart radius using compactness of P and finiteness of the cells.
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Real.tendsto_sqrt_nhdsGT_zero.mono_right nhdsWithin_le_nhds
  have hw := (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    (eventually_all.2 fun i ↦ hs.eventually
      (isCompact_univ.eventually_prod_closedBall_subset fun p _ ↦ hU i p))
  obtain ⟨a, ha, hfit⟩ := hw.exists
  have hb (i : ι) : univ ×ˢ ball 0 √a ⊆ U i :=
    (prod_mono_right ball_subset_closedBall).trans (hfit i)
  have ht' (i : ι) (p : P) (y) (hy : y ∈ ball 0 √a) := ht i (p, y) (hb i ⟨mem_univ p, hy⟩)
  -- Construct the homotopies cell by cell, then shrink the width to meet every radius bound.
  have key (i : ι) := exists_negativeDisc_homotopy_family_of_charts_euclidean
    (fun p ↦ ψ₀ p i) (fun p ↦ ψ₁ p i) (hk i) (fun p ↦ hf₀ p i) (fun p ↦ hf₁ p i)
    (fun p ↦ hp p i) (Real.sqrt_pos.2 ha) (fun p y hy ↦ (ht' i p y hy).1)
    (fun p y hy ↦ (ht' i p y hy).2) ((hinv₀ i).mono (hb i)) (D := D i)
    (fun p y hy ↦ hT i (p, y) (hb i ⟨mem_univ p, hy⟩)) ((hD i).mono (hb i))
  choose g heq hgc r hr hG using key
  filter_upwards [hw, eventually_all.2 fun i ↦ hs.eventually (ge_mem_nhds (hr i))]
    with ε ⟨hε, hfit'⟩ hsmall
  choose G hG₀ hG₁ hGf using fun i ↦ hG i √ε ⟨Real.sqrt_pos.2 hε, hsmall i⟩
  -- Restrict both charts to the negative discs at this width.
  let S i := closedBall 0 √ε ∩ {y : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, k i ≤ j.val → y j = 0}
  have hd (i : ι) : univ ×ˢ S i ⊆ U i := (prod_mono_right inter_subset_left).trans (hfit' i)
  have hd₀ (p : P) (i : ι) : S i ⊆ (ψ₀ p i).target :=
    fun y hy ↦ (ht i (p, y) (hd i ⟨mem_univ p, hy⟩)).1
  have hd₁ (p : P) (i : ι) : S i ⊆ (ψ₁ p i).target :=
    fun y hy ↦ (ht i (p, y) (hd i ⟨mem_univ p, hy⟩)).2.1
  have hs₀ := fun i ↦ (hinv₀ i).mono (hd i)
  -- Each disc is the image of a closed ball under zero extension. On that ball the second
  -- inverse chart is the time-zero map of G, so its joint continuity descends to the disc.
  have hs₁ (i : ι) : ContinuousOn (fun q ↦ (ψ₁ q.1 i).symm q.2) (univ ×ˢ S i) := by
    unfold S
    rw [← LinearIsometry.range_piLpExtendByZero_castLEEmb (𝕜 := ℝ) (hk i)]
    have he := (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).isometry
    have hpre := he.preimage_closedBall 0 √ε
    rw [map_zero] at hpre
    rw [← image_preimage_eq_inter_range, hpre]
    exact (he.isUniformInducing.isInducing.continuousOn_uncurry_prod_image_iff _
      (φ := fun p ↦ (ψ₁ p i).symm)).mpr (((G i).continuous.comp
        (f := fun q : P × closedBall (0 : EuclideanSpace ℝ (Fin (k i))) √ε ↦
          (q.1, 0, q.2)) (by fun_prop)).congr fun q ↦ hG₀ i q.1 q.2)
  -- Rescale to the unit disk, using the norm estimate on its boundary.
  choose K hK using fun i ↦ ((G i).exists_homotopy_disk_of_closedBall
    (B := {x | f x ≤ c - ε}) (Real.sqrt_nonneg ε)
    (fun p t v ↦ (hGf i p t v).trans
      ((sub_le_self _ (sq_nonneg _)).trans (le_add_of_nonneg_right hε.le)))
    (fun p t v hv ↦ (hGf i p t v).trans_eq (by rw [hv, Real.sq_sqrt hε.le]))
    (morseFamilyCharacteristicMap ψ₁ k hk hε.le hd₁ hf₁ hs₁ i)
    ((morseFamilyCharacteristicMap ψ₀ k hk hε.le hd₀ hf₀ hs₀ i).comp
      (ContinuousMap.fst.prodMk (diskMapFamily.{u} (g i) (hgc i))))
    (fun p w v hv ↦ by
      rw [coe_morseFamilyCharacteristicMap_apply, hG₀, hv, map_smul, morseCellMap_def])
    (fun p w v hv ↦ by
      rw [coe_morseFamilyCharacteristicMap_comp_diskMapFamily_apply, hG₁, hv, map_smul,
        map_smul, morseCellMap_def])).imp fun _ h ↦ h.2
  exact ⟨hε, hd₀, hd₁, hs₀, hs₁, g, heq, hgc, K, hK⟩

/-- For finitely many cells parametrized by a compact space, choose the common width
for the homotopies of pairs so that the smaller band is compact and contains no critical
values other than `c`. Continuity and finiteness of the critical values are needed only
on the original compact band. -/
theorem _root_.ContinuousOn.eventually_exists_homotopy_morseFamilyCharacteristicMap_polarFactor
    (hf : ContinuousOn f (f ⁻¹' Icc (c - δ) (c + δ)))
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
  filter_upwards [hf.eventually_criticalPoints_inter_preimage_Icc_subset hδ hcompact hfin,
    TauCeti.eventually_exists_homotopy_morseFamilyCharacteristicMap_polarFactor
      ψ₀ ψ₁ k hk hf₀ hf₁ hp hU ht hinv₀ hT hD]
    with ε ⟨_, hεδ, hband, hcrit⟩ ⟨hε, hd₀, hd₁, hs₀, hs₁, h⟩
  exact ⟨hε, hd₀, hd₁, hs₀, hs₁, hεδ, hband, hcrit, h⟩

end TauCeti
