/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.Map
public import TauCeti.Geometry.Manifold.Morse.Cell.NegativeDisc
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band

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
via `TauCeti.exists_negativeDisc_homotopy_family_of_charts_euclidean`.
-/

public section

universe u

open Filter Set Metric Topology unitInterval
open LinearIsometry (piLpExtendByZero)
open OpenPartialHomeomorph (coe_morseCharacteristicMap_apply morseCellMap_def)
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {c δ : ℝ} {ι P : Type*} [Finite ι] [TopologicalSpace P]

variable {n : ℕ}

-- Recover continuity on the entire negative disc from the time-zero endpoint.
private theorem continuousOn_negativeDisc_of_endpoint {k : ℕ} (hk : k ≤ n) {r : ℝ}
    (φ : P → EuclideanSpace ℝ (Fin n) → M)
    (G : C(P × I × closedBall (0 : EuclideanSpace ℝ (Fin k)) r, M))
    (hG : ∀ p w, G (p, 0, w) = φ p (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w)) :
    ContinuousOn (Function.uncurry φ)
      (univ ×ˢ (closedBall 0 r ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0})) := by
  let e := piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)
  let A := ContinuousLinearMap.adjoint e.toContinuousLinearMap
  have hinv (x : EuclideanSpace ℝ (Fin k)) : A (e x) = x :=
    DFunLike.congr_fun e.adjoint_comp_self x
  have hproj (y : EuclideanSpace ℝ (Fin n)) (hy : ∀ j : Fin n, k ≤ j.val → y j = 0) :
      e (A y) = y := by
    obtain ⟨x, rfl⟩ : y ∈ range e := by
      unfold e
      rw [LinearIsometry.range_piLpExtendByZero_castLEEmb]
      exact hy
    rw [hinv]
  rw [continuousOn_iff_continuous_domRestrict]
  have hmem (q : ↥(univ ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {y | ∀ j : Fin n, k ≤ j.val → y j = 0}) : Set (P × _))) :
      A q.val.2 ∈ closedBall 0 r := by
    rw [mem_closedBall_zero_iff, ← e.norm_map, hproj _ q.property.2.2]
    exact mem_closedBall_zero_iff.mp q.property.2.1
  refine (G.continuous.comp (f := fun q ↦ (q.val.1, 0, ⟨_, hmem q⟩)) (by fun_prop)).congr ?_
  intro q
  exact (hG _ _).trans (congrArg (φ q.val.1) (hproj _ q.property.2.2))

-- Rescale the small-disc homotopy to the unit disc, keeping its boundary estimate.
private theorem exists_homotopy_of_negativeDisc {k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (G : C(P × I × closedBall (0 : EuclideanSpace ℝ (Fin k)) √ε, M))
    (hG : ∀ p t w, f (G (p, t, w)) ≤ c - ‖(w : EuclideanSpace ℝ (Fin k))‖ ^ 2)
    (a b : C(P × TopCat.disk.{u} k, {x | f x ≤ c + ε}))
    (ha : ∀ p w (v : closedBall (0 : EuclideanSpace ℝ (Fin k)) √ε),
      (v : EuclideanSpace ℝ (Fin k)) = √ε • (w : TopCat.disk.{u} k).down.val →
      G (p, 0, v) = (a (p, w) : M))
    (hb : ∀ p w (v : closedBall (0 : EuclideanSpace ℝ (Fin k)) √ε),
      (v : EuclideanSpace ℝ (Fin k)) = √ε • (w : TopCat.disk.{u} k).down.val →
      G (p, 1, v) = (b (p, w) : M)) :
    ∃ K : a.Homotopy b, ∀ t p (s : TopCat.diskBoundary.{u} k),
      K (t, (p, TopCat.diskBoundaryInclusion k s)) ∈
        {y : {x | f x ≤ c + ε} | f y ≤ c - ε} := by
  let scale (w : TopCat.disk.{u} k) : closedBall (0 : EuclideanSpace ℝ (Fin k)) √ε :=
    ⟨√ε • w.down.val, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (mem_closedBall_zero_iff.mp w.down.prop)⟩
  have hc : Continuous scale := by unfold scale; fun_prop
  have hle (p : P) (t : I) (w : TopCat.disk.{u} k) : f (G (p, t, scale w)) ≤ c + ε :=
    (hG p t _).trans ((sub_le_self _ (sq_nonneg _)).trans (le_add_of_nonneg_right hε))
  refine ⟨{ toFun := fun q ↦ ⟨G (q.2.1, q.1, scale q.2.2), hle _ _ _⟩
            continuous_toFun := by fun_prop
            map_zero_left := fun q ↦ Subtype.ext (ha _ _ _ rfl)
            map_one_left := fun q ↦ Subtype.ext (hb _ _ _ rfl) }, ?_⟩
  intro t p s
  apply (hG p t (scale (TopCat.diskBoundaryInclusion k s))).trans
  simp only [scale, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    TopCat.norm_diskBoundaryInclusion, mul_one, Real.sq_sqrt hε, le_refl]

variable [CompactSpace P]

/-- Two compact families of normal-form charts with common centres give homotopic
characteristic maps of pairs after the polar change of negative coordinates, for all
sufficiently small positive widths. The joint neighbourhoods `U i` need only contain
the zero section locally. On these sets both charts must admit the coordinates, the transitions
must be defined and differentiable with jointly continuous derivatives, and the first inverse
chart must be jointly continuous. The small-disc homotopy supplies joint continuity
of the second inverse on the negative discs. The function need only be continuous
on the compact band, which may contain any finite set of critical values. -/
theorem eventually_exists_homotopy_morseFamilyCharacteristicMap_polarFactor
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
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hw := eventually_criticalPoints_inter_preimage_Icc_subset_and_closedBall_subset
    hf hδ hcompact hfin hs hU
  obtain ⟨a, ha, -, -, -, hfit⟩ := hw.exists
  have hb (i : ι) : univ ×ˢ ball 0 √a ⊆ U i :=
    (prod_mono_right ball_subset_closedBall).trans (hfit i)
  have ht' (i : ι) (p : P) (y) (hy : y ∈ ball 0 √a) := ht i (p, y) (hb i ⟨mem_univ p, hy⟩)
  have key (i : ι) := exists_negativeDisc_homotopy_family_of_charts_euclidean
    (fun p ↦ ψ₀ p i) (fun p ↦ ψ₁ p i) (hk i) (fun p ↦ hf₀ p i) (fun p ↦ hf₁ p i)
    (fun p ↦ hp p i) (Real.sqrt_pos.2 ha) (fun p y hy ↦ (ht' i p y hy).1)
    (fun p y hy ↦ (ht' i p y hy).2) ((hinv₀ i).mono (hb i)) (D := D i)
    (fun p y hy ↦ hT i (p, y) (hb i ⟨mem_univ p, hy⟩)) ((hD i).mono (hb i))
  choose r hr hG using fun i ↦ (key i).2
  have hiso (i : ι) (p : P) := OpenPartialHomeomorph.exists_negativeDisc_homotopy_euclidean
    (ψ₀ p i) (ψ₁ p i) (hk i) (hf₀ p i) (hf₁ p i)
    (ht i (p, 0) (mem_of_mem_nhds (hU i p))).1 (ht i (p, 0) (mem_of_mem_nhds (hU i p))).2.1
    (hp p i) (hT i (p, 0) (mem_of_mem_nhds (hU i p))).differentiableAt
  choose g heq _ using hiso
  simp_rw [(hT _ (_, 0) (mem_of_mem_nhds (hU _ _))).fderiv] at heq
  have hgc (i : ι) : Continuous fun p ↦ (g i p :
      EuclideanSpace ℝ (Fin (k i)) →L[ℝ] EuclideanSpace ℝ (Fin (k i))) :=
    (key i).1.congr fun p ↦ DFunLike.coe_injective (heq i p).symm
  filter_upwards [hw, eventually_all.2 fun i ↦ hs.eventually (ge_mem_nhds (hr i))]
    with ε ⟨hε, hεδ, hband, hcrit, hfit'⟩ hsmall
  choose G hG₀ hG₁ hGf using fun i ↦ hG i √ε ⟨Real.sqrt_pos.2 hε, hsmall i⟩
  have hd (i : ι) : univ ×ˢ (closedBall 0 √ε ∩
      {y | ∀ j : Fin n, k i ≤ j.val → y j = 0}) ⊆ U i :=
    (prod_mono_right inter_subset_left).trans (hfit' i)
  refine ⟨hε, fun p i y hy ↦ (ht i (p, y) (hd i ⟨mem_univ p, hy⟩)).1,
    fun p i y hy ↦ (ht i (p, y) (hd i ⟨mem_univ p, hy⟩)).2.1,
    fun i ↦ (hinv₀ i).mono (hd i),
    fun i ↦ continuousOn_negativeDisc_of_endpoint (hk i) (fun p ↦ (ψ₁ p i).symm) (G i) (hG₀ i),
    hεδ, hband, hcrit, g, heq, hgc, ?_⟩
  refine (Classical.skolem (p := fun i K ↦ ∀ t p (s : TopCat.diskBoundary.{u} (k i)),
    (K : ContinuousMap.Homotopy _ _) (t, (p, TopCat.diskBoundaryInclusion (k i) s)) ∈
      {y : {x | f x ≤ c + ε} | f y ≤ c - ε})).mp ?_
  intro i
  -- Both endpoint rewrites unfold TopCat.disk to match the lifted closed ball in w.down.
  refine exists_homotopy_of_negativeDisc hε.le (G i) (hGf i) _ _ ?_ ?_
  · intro p w v hv
    erw [hG₀, hv, map_smul, morseFamilyCharacteristicMap_apply,
      coe_morseCharacteristicMap_apply, morseCellMap_def]
  · intro p w v hv
    erw [hG₁, ← heq, hv, map_smul, map_smul, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
      ContinuousMap.fst_apply, diskMapFamily_apply, morseFamilyCharacteristicMap_apply,
      coe_morseCharacteristicMap_apply, morseCellMap_def,
      LinearIsometryEquiv.coe_diskMap_apply_down]

end TauCeti
