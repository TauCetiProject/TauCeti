/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Topology
public import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Bounded sets of compactly supported sections lie in a single support stage

Let `V` be a smooth vector bundle over a Hausdorff, σ-compact, locally compact manifold `M`. Its
compactly supported `C^n` sections carry the test topology
`ContMDiffSection.compactlySupportedTopology`, the final locally convex topology of the
fixed-support stages `supportedIn I F n V K`, `K` compact. This file proves that a bounded set of
compactly supported sections lies in one stage.

* **Bounded sets** (`ContMDiffSection.exists_compacts_forall_tsupport_subset_of_isVonNBounded`).
  For a von Neumann bounded set `B` of compactly supported sections there is a compact set
  `K ⊆ M` containing the support of every element of `B`.
* **Compact sets**
  (`ContMDiffSection.exists_compacts_subset_range_ofSupportedIn_and_isCompact_preimage`). A compact
  set of compactly supported sections lies in a single stage and is compact there, for the compact
  derivative topology of that stage.
* **Compact families**
  (`ContMDiffSection.exists_compacts_continuous_ofSupportedIn_comp_eq_of_continuous`). A continuous
  family of compactly supported sections parametrized by a compact space, for instance a path or a
  homotopy, factors continuously through a single stage. So questions about such families reduce
  to the fixed-support stages, where the topology is the compact derivative one.

The argument is the classical one for test functions. If `B` is not supported in any single
compact set, choose `sₖ ∈ B` and points `xₖ` leaving every compact set with `sₖ(xₖ) ≠ 0`, and
continuous linear functionals `ℓₖ` on the fibres with `ℓₖ(sₖ(xₖ)) = 1`. The linear map
`s ↦ (k ℓₖ(s(xₖ)))ₖ` into `ℓ^∞` is continuous: on each stage only finitely many of the points
`xₖ` lie in the support, so it is a finite combination of point evaluations there. Its image of the
bounded set `B` is then bounded, although the `k`-th coordinate of the image of `sₖ` is `k`.

The hypotheses on `M` are those of a compact exhaustion (Mathlib's `CompactExhaustion`), which
supplies points leaving every compact set; the frame domains must cover `M`, so that point
evaluations are continuous.

## References

* W. Rudin, *Functional Analysis*, second edition, McGraw-Hill, 1991, Theorem 6.5 (bounded subsets
  of the test functions `𝒟(Ω)` lie in some `𝒟_K`).
* J. Dieudonné and L. Schwartz, *La dualité dans les espaces (F) et (LF)*, Annales de l'Institut
  Fourier 1 (1949), 61–101 (bounded sets of strict inductive limits).
-/

public section

open Bundle Set TopologicalSpace Topology Filter
open scoped ContDiff Manifold ENNReal

namespace ContMDiffSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞ω}
  [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  {ι : Type*} (e : ι → Trivialization F (π F V))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- Weighted evaluation along a sequence of points leaving every compact set is a continuous
linear map into `ℓ^∞`: for points `x k` with `Tendsto x atTop (cocompact M)`, weights `a k` and
continuous linear functionals `ℓ k` on the fibres, `t ↦ (a k * ℓ k (t (x k)))ₖ` is continuous for
the test topology. Each fixed-compact stage sees only finitely many of the points `x k`. -/
private theorem exists_continuousLinearMap_lp_apply (hcover : ∀ x, ∃ i, x ∈ U i) {x : ℕ → M}
    (hx : Tendsto x atTop (cocompact M)) (a : ℕ → ℝ) (ℓ : ∀ k, V (x k) →L[ℝ] ℝ) :
    letI := compactlySupportedTopology (I := I) (n := n) e U hU
    ∃ L : compactlySupported I F n V →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞,
      ∀ t k, L t k = a k * ℓ k ((t : Cₛ^n⟮I; F, V⟯) (x k)) := by
  let := frameTopology (I := I) (n := n) e U hU
  let := compactlySupportedTopology (I := I) (n := n) e U hU
  let c : compactlySupported I F n V → ℕ → ℝ := fun t k ↦ a k * ℓ k ((t : Cₛ^n⟮I; F, V⟯) (x k))
  -- The coordinates of `t` at the points `x k` outside a set containing its support vanish, and
  -- the points `x k` lie outside a given compact set from some index on.
  have hzero : ∀ (t : compactlySupported I F n V) (C : Set M) k,
      (t : Cₛ^n⟮I; F, V⟯).tsupport ⊆ C → x k ∉ C → c t k = 0 := fun t C k htC hk ↦ by
    simp [c, (t : Cₛ^n⟮I; F, V⟯).eq_zero_of_notMem_tsupport fun h ↦ hk (htC h)]
  have hN : ∀ C : Set M, IsCompact C → ∃ N, ∀ k, N ≤ k → x k ∉ C := fun C hC ↦
    eventually_atTop.1 (hasBasis_cocompact.tendsto_right_iff.1 hx C hC)
  have hmem : ∀ t, Memℓp (c t) ∞ := fun t ↦ by
    obtain ⟨N, hN⟩ := hN _ (mem_compactlySupported.1 t.property)
    refine (memℓp_zero_iff.2 ((finite_lt_nat N).subset fun k hk ↦ ?_)).of_exponent_ge le_top
    by_contra hkN
    exact hk (hzero t _ k subset_rfl (hN k (not_lt.1 hkN)))
  let L : compactlySupported I F n V →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
    { toFun t := ⟨c t, hmem t⟩
      map_add' t t' := lp.ext <| funext fun k ↦ by simp [c, mul_add]
      map_smul' b t := lp.ext <| funext fun k ↦ by simp [c, mul_left_comm] }
  have hL : ∀ t k, L t k = c t k := fun _ _ ↦ rfl
  refine ⟨⟨L, (continuous_compactlySupportedTopology_iff e U hU L).2 fun C ↦ ?_⟩, hL⟩
  -- On the stage of `C`, the norm of `L` is bounded by a finite sum of point evaluations.
  obtain ⟨N, hN⟩ := hN C C.isCompact
  let q : supportedIn I F n V C → ℝ := fun σ ↦ ∑ k ∈ Finset.range N, |c (ofSupportedIn C σ) k|
  have hq : Continuous q := by
    simp only [q, c, ofSupportedIn_apply]
    exact continuous_finsetSum _ fun k _ ↦ (continuous_const.mul ((ℓ k).continuous.comp
      ((continuous_eval_const e U hU hcover (x k)).comp continuous_subtypeVal))).abs
  have hbound : ∀ σ, ‖L (ofSupportedIn C σ)‖ ≤ q σ := fun σ ↦ by
    refine lp.norm_le_of_forall_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun k ↦ ?_
    rw [hL, Real.norm_eq_abs]
    rcases lt_or_ge k N with hk | hk
    · exact Finset.single_le_sum (f := fun k ↦ |c (ofSupportedIn C σ) k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 hk)
    · rw [hzero _ C k (by simpa using mem_supportedIn.1 σ.property) (hN k hk), abs_zero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hq0 : q 0 = 0 := by simp [q, c]
  have := isTopologicalAddGroup_frameTopology (I := I) (n := n) e U hU
  have hcomp : ⇑(L ∘ₗ ofSupportedIn C) = L ∘ ofSupportedIn C := LinearMap.coe_comp _ _
  rw [← hcomp]
  refine continuous_of_continuousAt_zero (L ∘ₗ ofSupportedIn C) ?_
  rw [ContinuousAt, map_zero]
  exact squeeze_zero_norm hbound (hq0 ▸ hq.tendsto 0)

variable [T2Space M] [SigmaCompactSpace M] [WeaklyLocallyCompactSpace M]

/-- **Bounded sets of compactly supported sections have a common compact support.** For a
covering frame system over a Hausdorff σ-compact locally compact manifold, every von Neumann
bounded set of compactly supported sections, for the test topology, is supported in a single
compact set. -/
theorem exists_compacts_forall_tsupport_subset_of_isVonNBounded (hcover : ∀ x, ∃ i, x ∈ U i)
    {B : Set (compactlySupported I F n V)}
    (hB : letI := compactlySupportedTopology (I := I) (n := n) e U hU
      Bornology.IsVonNBounded ℝ B) :
    ∃ K : Compacts M, ∀ s ∈ B, (s : Cₛ^n⟮I; F, V⟯).tsupport ⊆ K := by
  let := compactlySupportedTopology (I := I) (n := n) e U hU
  let K := CompactExhaustion.choice M
  -- It suffices that the values of all elements of `B` vanish off one set of the exhaustion.
  suffices h : ∃ N, ∀ s ∈ B, ∀ x, (s : Cₛ^n⟮I; F, V⟯) x ≠ 0 → x ∈ K N by
    obtain ⟨N, hN⟩ := h
    exact ⟨⟨K N, K.isCompact N⟩, fun s hs ↦ (tsupport_def _).trans_subset <|
      closure_minimal (fun x hx ↦ hN s hs x hx) (K.isCompact N).isClosed⟩
  -- Otherwise choose `s k ∈ B` with a nonzero value at a point `x k` outside `K k`.
  by_contra! h
  choose s hsB x hsx hxK using h
  have hx : Tendsto x atTop (cocompact M) := hasBasis_cocompact.tendsto_right_iff.2 fun C hC ↦ by
    obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact hC
    exact eventually_atTop.2 ⟨N, fun k hk hxC ↦ hxK k (K.subset hk (hN hxC))⟩
  -- Continuous linear functionals on the fibres normalizing the values `s k (x k)`.
  have hℓ : ∀ k, ∃ ℓ : V (x k) →L[ℝ] ℝ, ℓ ((s k : Cₛ^n⟮I; F, V⟯) (x k)) = 1 := fun k ↦ by
    let ψ := (trivializationAt F V (x k)).continuousLinearEquivAt ℝ (x k)
      (mem_baseSet_trivializationAt F V (x k))
    obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := ℝ) (ψ.map_ne_zero_iff.2 (hsx k))
    exact ⟨g ∘L (ψ : V (x k) →L[ℝ] F), hg⟩
  choose ℓ hℓ using hℓ
  -- The image of `B` under `t ↦ (k ℓₖ(t(xₖ)))ₖ` is bounded in `ℓ^∞`, but the `k`-th coordinate of
  -- the image of `s k` is `k`.
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_lp_apply (I := I) (n := n) e U hU hcover hx
    (fun k ↦ k) ℓ
  obtain ⟨r, hr⟩ := (NormedSpace.image_isVonNBounded_iff ℝ).1 (hB.image L)
  obtain ⟨k, hk⟩ := exists_nat_gt r
  have hle := (lp.norm_apply_le_norm ENNReal.top_ne_zero (L (s k)) k).trans (hr (s k) (hsB k))
  rw [hL, hℓ, mul_one, Real.norm_natCast] at hle
  exact absurd hle (not_le.2 hk)

/-- **Compact sets of compactly supported sections lie in a single support stage.** For a
covering frame system over a Hausdorff σ-compact locally compact manifold, a compact set of
compactly supported sections, for the test topology, is contained in the image of one
fixed-compact stage, and it is compact for the compact derivative topology of that stage. -/
theorem exists_compacts_subset_range_ofSupportedIn_and_isCompact_preimage
    (hcover : ∀ x, ∃ i, x ∈ U i) {B : Set (compactlySupported I F n V)}
    (hB : letI := compactlySupportedTopology (I := I) (n := n) e U hU
      IsCompact B) :
    letI := frameTopology (I := I) (n := n) e U hU
    ∃ K : Compacts M, B ⊆ range (ofSupportedIn (I := I) (F := F) (V := V) (n := n) K) ∧
      IsCompact (ofSupportedIn (I := I) (F := F) (V := V) (n := n) K ⁻¹' B) := by
  let := frameTopology (I := I) (n := n) e U hU
  let := compactlySupportedTopology (I := I) (n := n) e U hU
  have := isTopologicalAddGroup_compactlySupportedTopology (I := I) (n := n) e U hU
  have := continuousSMul_compactlySupportedTopology (I := I) (n := n) e U hU
  obtain ⟨K, hK⟩ :=
    exists_compacts_forall_tsupport_subset_of_isVonNBounded e U hU hcover (hB.isVonNBounded ℝ)
  have hrange : B ⊆ range (ofSupportedIn (I := I) (F := F) (V := V) (n := n) K) :=
    fun s hs ↦ ⟨⟨s, mem_supportedIn.2 (hK s hs)⟩, Subtype.ext (ofSupportedIn_apply K _)⟩
  refine ⟨K, hrange, ?_⟩
  rw [(isEmbedding_ofSupportedIn e U hU K).isCompact_preimage_iff hrange]
  exact hB

/-- **Compact families of compactly supported sections factor through a single support stage.**
For a covering frame system over a Hausdorff σ-compact locally compact manifold, a continuous
family `f : P → compactlySupported I F n V` of compactly supported sections parametrized by a
compact space, for the test topology, is the composite of a continuous family in one
fixed-compact stage, with its compact derivative topology, and the inclusion of that stage. -/
theorem exists_compacts_continuous_ofSupportedIn_comp_eq_of_continuous
    (hcover : ∀ x, ∃ i, x ∈ U i) {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {f : P → compactlySupported I F n V}
    (hf : letI := compactlySupportedTopology (I := I) (n := n) e U hU
      Continuous f) :
    letI := frameTopology (I := I) (n := n) e U hU
    ∃ (K : Compacts M) (g : P → supportedIn I F n V K),
      Continuous g ∧ ofSupportedIn (I := I) (F := F) (V := V) (n := n) K ∘ g = f := by
  let := frameTopology (I := I) (n := n) e U hU
  let := compactlySupportedTopology (I := I) (n := n) e U hU
  obtain ⟨K, hK, -⟩ := exists_compacts_subset_range_ofSupportedIn_and_isCompact_preimage e U hU
    hcover (isCompact_range hf)
  choose g hg using fun p ↦ hK (mem_range_self (f := f) p)
  have hfg : ofSupportedIn (I := I) (F := F) (V := V) (n := n) K ∘ g = f := funext hg
  refine ⟨K, g, ?_, hfg⟩
  rw [(isEmbedding_ofSupportedIn e U hU K).continuous_iff, hfg]
  exact hf

end ContMDiffSection
