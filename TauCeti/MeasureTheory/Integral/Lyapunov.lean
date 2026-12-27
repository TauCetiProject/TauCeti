/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.Convex.Zonotope.Fractional
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms
import TauCeti.Topology.Algebra.Affine.Span

/-!
# Lyapunov's convexity theorem

Let `P` be a finite measure without atoms (`MeasureTheory.NoAtoms`) and `f` an integrable function
with values in a finite-dimensional real normed space `E`. Lyapunov's convexity theorem says that
the range `{∫ ω in s, f ω ∂P | s measurable}` of the vector measure `s ↦ ∫ ω in s, f ω ∂P` is
convex and compact. Without the atomless hypothesis it fails: for the Dirac measure at `ω₀` the
range is `{0, f ω₀}`.

This is what makes selection expectations of random sets convex for atomless probability spaces:
for two integrable selections `ξ₁, ξ₂` and `t ∈ [0, 1]`, splitting off the fraction `t` of the
vector measure of `(ξ₁, ξ₂)` gives an event `A` with `∫ ω in A, ξᵢ ω ∂P = t • ∫ ω, ξᵢ ω ∂P`, and
gluing `ξ₁` on `A` to `ξ₂` off `A` produces a selection with mean `t • E ξ₁ + (1 - t) • E ξ₂`.

## Main results

* `MeasureTheory.Integrable.exists_measurableSet_subset_setIntegral_eq_sum`: every weighted sum
  `∑ i, v i • ∫ ω in C i, f ω ∂P` over disjoint measurable sets `C i`, with weights in `[0, 1]`, is
  the integral of `f` over a measurable subset of `⋃ i, C i`.
* `MeasureTheory.Integrable.exists_measurableSet_subset_setIntegral_eq_smul`: every measurable `A`
  has, for each `t ∈ [0, 1]`, a measurable subset `B` with
  `∫ ω in B, f ω ∂P = t • ∫ ω in A, f ω ∂P`.
* `MeasureTheory.Integrable.convex_and_isCompact_setIntegral_range`: **Lyapunov's convexity
  theorem**, the range of `s ↦ ∫ ω in s, f ω ∂P` is convex and compact.

## Implementation notes

The proof works in finite dimension throughout, without the duality of `L¹` and `L^∞`.

*Convexity.* Cut the sets `C i` into pieces of measure at most `η` (Sierpiński's theorem,
`MeasureTheory.NoAtoms.exists_partition_measure_eq_div`). By
`TauCeti.exists_sum_smul_eq_card_fractional_le` the weights on the pieces can be replaced by
weights in `[0, 1]` with the same weighted sum of integrals, at most `finrank ℝ E` of which are
fractional. The pieces of weight `1` are kept, and the fractional pieces are rounded again with
`η` halved. The kept pieces are disjoint, the fractional ones shrink to a null set, so the
remainders tend to `0` and the union of the kept pieces is the required set.

*Closedness*, by induction on the dimension. A point `x` of the closure of the (convex) range
either lies in its interior, hence in the range, or maximizes a nonzero functional `u` on it. In
the second case let `s n` be measurable sets whose integrals tend to `x`. Their parts where
`u ∘ f ≠ 0` converge to `{0 < u ∘ f}` in the sense that the integrals of `|u ∘ f|` over the
symmetric differences tend to `0`, so the integrals over `s n ∩ {u ∘ f = 0}` tend to
`x - ∫ ω in {0 < u ∘ f}, f ω ∂P`. There `f` takes values in `ker u`, of smaller dimension, whose
range is closed by induction.

## References

* A. Liapounoff, *Sur les fonctions-vecteurs complètement additives*, Bull. Acad. Sci. URSS Sér.
  Math. 4 (1940), 465–478.
* P. R. Halmos, *The range of a vector measure*, Bull. Amer. Math. Soc. 54 (1948), 416–421.
* I. Molchanov, *Theory of Random Sets*, 2nd ed., Springer, 2017, Theorem 2.1.26 and its proof,
  pp. 239–240.
-/

public section

open Set Finset Module Filter Topology Function
open scoped ENNReal

namespace MeasureTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : Ω → E}

/-- If the sets `B n` lie where a real integrable function `h` does not vanish and the integrals of
`|h|` over them tend to `0`, then so do the integrals over them of every integrable `f`. -/
private theorem tendsto_setIntegral_of_tendsto_setIntegral_abs {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [IsFiniteMeasure P] {g : Ω → F} {h : Ω → ℝ}
    (hg : Integrable g P) (hh : Integrable h P) (hhm : Measurable h) {B : ℕ → Set Ω}
    (hBh : ∀ n, B n ⊆ {ω | h ω ≠ 0})
    (hlim : Tendsto (fun n ↦ ∫ ω in B n, |h ω| ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω in B n, g ω ∂P) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Where `0 < |h| < δ` for small `δ`, the integral of `‖g‖` is small.
  let G : ℕ → Set Ω := fun k ↦ {ω | h ω ≠ 0} ∩ {ω | |h ω| < 1 / (k + 1)}
  have hGm (k) : MeasurableSet (G k) :=
    (hhm (measurableSet_singleton 0).compl).inter
      (measurableSet_lt (continuous_abs.measurable.comp hhm) measurable_const)
  have hGanti : Antitone G := by
    intro k l hkl ω ⟨hω₁, hω₂⟩
    have hkl' : (1 : ℝ) / (l + 1) ≤ 1 / (k + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_le (α := ℝ)).2 hkl])
    exact ⟨hω₁, hω₂.trans_le hkl'⟩
  have hGempty : ⋂ k, G k = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 (mem_iInter.1 hω 0).1)
    exact (mem_iInter.1 hω k).2.not_gt hk
  have hGlim := tendsto_setIntegral_of_antitone hGm hGanti ⟨0, hg.norm.integrableOn⟩
  rw [hGempty, Measure.restrict_empty, integral_zero_measure] at hGlim
  obtain ⟨k, hk⟩ := (hGlim.eventually (gt_mem_nhds (half_pos hε))).exists
  set δ : ℝ := 1 / (k + 1)
  have hδ : 0 < δ := by positivity
  -- Where `δ ≤ |h|`, the sets `B n` have measure tending to `0`, by Markov's inequality.
  let S : Set Ω := {ω | δ ≤ |h ω|}
  have hSm : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hhm)
  have hμ : Tendsto (P ∘ fun n ↦ B n ∩ S) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n ↦ ENNReal.ofReal (δ⁻¹ * ∫ ω in B n, |h ω| ∂P)) atTop
        (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hlim.const_mul δ⁻¹)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ zero_le) fun n ↦ ?_
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all (P.restrict (B n))
      fun ω ↦ abs_nonneg (h ω)) hh.abs.integrableOn δ
    rw [measureReal_restrict_apply hSm, inter_comm] at hmarkov
    rw [Function.comp_apply, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hδ).2 hmarkov)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hg.tendsto_setIntegral_nhds_zero hμ) (ε / 2)
    (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub : B n \ S ⊆ G k := fun ω hω ↦
    ⟨hBh n hω.1, show |h ω| < δ from not_le.1 hω.2⟩
  have hsmall : ‖∫ ω in B n \ S, g ω ∂P‖ ≤ ∫ ω in G k, ‖g ω‖ ∂P :=
    (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hg.norm.integrableOn
      (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub))
  have hbig : ‖∫ ω in B n ∩ S, g ω ∂P‖ < ε / 2 := by simpa using hN n hn
  rw [dist_zero_right, ← integral_inter_add_sdiff hSm hg.integrableOn]
  calc ‖∫ ω in B n ∩ S, g ω ∂P + ∫ ω in B n \ S, g ω ∂P‖
      ≤ ‖∫ ω in B n ∩ S, g ω ∂P‖ + ‖∫ ω in B n \ S, g ω ∂P‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hbig (hsmall.trans hk.le)
    _ = ε := add_halves ε

namespace Integrable

/-- Each of finitely many disjoint measurable sets `C i` is the union of `N` disjoint measurable
pieces of measure at most `η`, for some `N`. -/
private theorem exists_pieces [IsFiniteMeasure P] [NoAtoms P] {ι : Type*} {C : ι → Set Ω}
    (hC : ∀ i, MeasurableSet (C i)) (hCd : Pairwise (Disjoint on C)) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ (N : ℕ) (A : ι × Fin N → Set Ω), (∀ p, MeasurableSet (A p)) ∧
      Pairwise (Disjoint on A) ∧ (∀ i, ⋃ j, A (i, j) = C i) ∧ ∀ p, P (A p) ≤ η := by
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hη (measure_ne_top P univ)
  have : NeZero N := ⟨by rintro rfl; simp at hN⟩
  choose A hAm hAd hAU hAμ using fun i ↦
    NoAtoms.exists_partition_measure_eq_div (hC i) (measure_ne_top P (C i)) N
  have hsub (p : ι × Fin N) : A p.1 p.2 ⊆ C p.1 := hAU p.1 ▸ subset_iUnion (A p.1) p.2
  refine ⟨N, fun p ↦ A p.1 p.2, fun p ↦ hAm p.1 p.2, ?_, hAU, fun p ↦ ?_⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    by_cases hi : i = i'
    · subst hi
      exact hAd i fun hj ↦ hne (by simp_all)
    · exact (hCd hi).mono (hsub _) (hsub _)
  · rw [hAμ p.1 p.2]
    exact (ENNReal.div_le_div_right (measure_mono (Set.subset_univ _)) _).trans
      (ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hN.le))

omit [FiniteDimensional ℝ E] in
/-- A family of disjoint sets `A p` with weights `w p`, for `p` in a finset `F` with at most `d`
elements, listed along `Fin d` and padded with empty sets of weight `0`. -/
private theorem exists_fin_reindex {κ : Type*} {d : ℕ} {A : κ → Set Ω}
    (hAd : Pairwise (Disjoint on A)) (w : κ → ℝ) {F : Finset κ} (hF : #F ≤ d) :
    ∃ (D : Fin d → Set Ω) (w' : Fin d → ℝ),
      (∀ k, (∃ p ∈ F, D k = A p ∧ w' k = w p) ∨ (D k = ∅ ∧ w' k = 0)) ∧
      Pairwise (Disjoint on D) ∧
      ∑ k, w' k • ∫ ω in D k, f ω ∂P = ∑ p ∈ F, w p • ∫ ω in A p, f ω ∂P := by
  classical
  let e : Fin #F ≃ F := F.equivFin.symm
  have hι : Injective (Fin.castLE hF) := Fin.castLE_injective hF
  refine ⟨Function.extend (Fin.castLE hF) (fun j ↦ A (e j)) fun _ ↦ ∅,
    Function.extend (Fin.castLE hF) (fun j ↦ w (e j)) 0, fun k ↦ ?_, ?_, ?_⟩
  · by_cases hk : ∃ j, Fin.castLE hF j = k
    · obtain ⟨j, rfl⟩ := hk
      exact Or.inl ⟨e j, (e j).property, hι.extend_apply _ _ _, hι.extend_apply _ _ _⟩
    · exact Or.inr ⟨Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk⟩
  · intro k k' hkk'
    by_cases hk : ∃ j, Fin.castLE hF j = k
    · by_cases hk' : ∃ j, Fin.castLE hF j = k'
      · obtain ⟨j, rfl⟩ := hk
        obtain ⟨j', rfl⟩ := hk'
        simp only [onFun, hι.extend_apply]
        refine hAd fun h ↦ hkk' ?_
        rw [Subtype.val_injective.eq_iff, e.injective.eq_iff] at h
        rw [h]
      · simp [onFun, Function.extend_apply' _ _ _ hk']
    · simp [onFun, Function.extend_apply' _ _ _ hk]
  · have hext : (fun k ↦ Function.extend (Fin.castLE hF) (fun j ↦ w (e j)) 0 k •
        ∫ ω in Function.extend (Fin.castLE hF) (fun j ↦ A (e j)) (fun _ ↦ ∅) k, f ω ∂P) =
        Function.extend (Fin.castLE hF) (fun j ↦ w (e j) • ∫ ω in A (e j), f ω ∂P) 0 := by
      ext k
      by_cases hk : ∃ j, Fin.castLE hF j = k
      · obtain ⟨j, rfl⟩ := hk
        simp only [hι.extend_apply]
      · simp [Function.extend_apply' _ _ _ hk]
    rw [hext, Finset.sum_extend_zero_of_injective _ hι fun _ ↦ Finset.mem_univ _,
      ← Finset.sum_coe_sort F]
    exact e.sum_comp fun q : F ↦ w q • ∫ ω in A q, f ω ∂P

/-- One rounding step: a weighted sum of set integrals over disjoint sets is the integral over a
subset of their union plus a weighted sum over at most `finrank ℝ E` further disjoint subsets of
measure at most `η`. -/
private theorem exists_round [IsFiniteMeasure P] [NoAtoms P] (hf : Integrable f P)
    {ι : Type*} [Fintype ι] {C : ι → Set Ω} (hC : ∀ i, MeasurableSet (C i))
    (hCd : Pairwise (Disjoint on C)) {v : ι → ℝ} (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1)
    {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ (B : Set Ω) (D : Fin (finrank ℝ E) → Set Ω) (w : Fin (finrank ℝ E) → ℝ),
      MeasurableSet B ∧ B ⊆ ⋃ i, C i ∧ (∀ k, MeasurableSet (D k)) ∧
      Pairwise (Disjoint on D) ∧ (∀ k, Disjoint B (D k)) ∧ (∀ k, D k ⊆ ⋃ i, C i) ∧
      (∀ k, P (D k) ≤ η) ∧ (∀ k, w k ∈ Icc (0 : ℝ) 1) ∧
      ∑ i, v i • ∫ ω in C i, f ω ∂P = ∫ ω in B, f ω ∂P + ∑ k, w k • ∫ ω in D k, f ω ∂P := by
  classical
  -- Cut the sets into small pieces and round the weights on the pieces.
  obtain ⟨N, A, hAm, hAd, hAU, hAμ⟩ := exists_pieces (P := P) hC hCd hη
  have hAC (p : ι × Fin N) : A p ⊆ ⋃ i, C i :=
    (hAU p.1 ▸ subset_iUnion (fun j ↦ A (p.1, j)) p.2).trans (subset_iUnion C p.1)
  let m : ι × Fin N → E := fun p ↦ ∫ ω in A p, f ω ∂P
  obtain ⟨w, hw01, hwsum, hwcard⟩ :=
    TauCeti.exists_sum_smul_eq_card_fractional_le m (fun p ↦ v p.1) (fun p ↦ hv p.1)
  have hlhs : ∑ i, v i • ∫ ω in C i, f ω ∂P = ∑ p, v p.1 • m p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hAU i, integral_iUnion_fintype (s := fun j ↦ A (i, j)) (fun j ↦ hAm _)
      (fun j j' h ↦ hAd (by simpa using h)) (fun j ↦ hf.integrableOn), Finset.smul_sum]
  -- The pieces of weight `1` make up `B`; the at most `finrank ℝ E` pieces of fractional
  -- weight are listed as `D`.
  set T : Finset (ι × Fin N) := {p | w p = 1}
  set F : Finset (ι × Fin N) := {p | w p ∈ Ioo (0 : ℝ) 1}
  have hsplit : ∑ p, w p • m p = ∑ p ∈ T, m p + ∑ p ∈ F, w p • m p := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases (hw01 p).1.eq_or_lt with h0 | h0
    · simp [← h0]
    rcases (hw01 p).2.eq_or_lt with h1 | h1
    · simp [h1]
    · simp [h0, h1, h1.ne]
  let B := ⋃ p ∈ T, A p
  have hB : ∫ ω in B, f ω ∂P = ∑ p ∈ T, m p :=
    integral_biUnion_finset T (fun p _ ↦ hAm p) (fun p _ q _ hpq ↦ hAd hpq)
      (fun p _ ↦ hf.integrableOn)
  obtain ⟨D, w', hDk, hDd, hDsum⟩ := exists_fin_reindex (f := f) (P := P) hAd w hwcard
  have hBF (p) (hp : p ∈ F) : Disjoint B (A p) := by
    refine Set.disjoint_iUnion₂_left.2 fun q hq ↦ hAd fun hqp ↦ ?_
    have h₁ : w q = 1 := (Finset.mem_filter.1 hq).2
    exact (Finset.mem_filter.1 hp).2.2.ne (hqp ▸ h₁)
  refine ⟨B, D, w', Finset.measurableSet_biUnion _ fun p _ ↦ hAm p,
    iUnion₂_subset fun p _ ↦ hAC p, fun k ↦ ?_, hDd, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_, by rw [hlhs, ← hwsum, hsplit, hB, hDsum]⟩ <;>
  rcases hDk k with ⟨p, hp, hD, hw⟩ | ⟨hD, hw⟩ <;> simp only [hD, hw]
  exacts [hAm p, .empty, hBF p hp, disjoint_empty _, hAC p, empty_subset _, hAμ p,
    by simp, Ioo_subset_Icc_self (Finset.mem_filter.1 hp).2, ⟨le_rfl, zero_le_one⟩]

/-- Iterated rounding: a weighted sum of set integrals over disjoint sets is, for every `n`, the
sum of the integrals over `n + 1` disjoint sets `Bs m` plus a weighted sum over at most
`finrank ℝ E` disjoint sets of measure at most `2⁻¹ ^ n`, whose unions decrease with `n`. -/
private theorem exists_round_seq [IsFiniteMeasure P] [NoAtoms P] (hf : Integrable f P)
    {ι : Type*} [Fintype ι] {C : ι → Set Ω} (hC : ∀ i, MeasurableSet (C i))
    (hCd : Pairwise (Disjoint on C)) {v : ι → ℝ} (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) :
    ∃ (Bs : ℕ → Set Ω) (D : ℕ → Fin (finrank ℝ E) → Set Ω) (w : ℕ → Fin (finrank ℝ E) → ℝ),
      (∀ n, MeasurableSet (Bs n)) ∧ (∀ n k, MeasurableSet (D n k)) ∧
      (∀ n k, w n k ∈ Icc (0 : ℝ) 1) ∧ (∀ n k, P (D n k) ≤ 2⁻¹ ^ n) ∧
      Antitone (fun n ↦ ⋃ k, D n k) ∧ (∀ n, Disjoint (Bs n) (⋃ k, D n k)) ∧
      (∀ n, Bs (n + 1) ⊆ ⋃ k, D n k) ∧ Bs 0 ⊆ ⋃ i, C i ∧ (⋃ k, D 0 k) ⊆ ⋃ i, C i ∧
      ∀ n, ∑ i, v i • ∫ ω in C i, f ω ∂P =
        ∑ m ∈ Finset.range (n + 1), ∫ ω in Bs m, f ω ∂P + ∑ k, w n k • ∫ ω in D n k, f ω ∂P := by
  set d := finrank ℝ E
  -- Step `n + 1` rounds the fractional pieces left by step `n`, into pieces of measure at most
  -- `2⁻¹ ^ (n + 1)`.
  have H (n : ℕ) (D : Fin d → Set Ω) (w : Fin d → ℝ) :
      ∃ (B : Set Ω) (D' : Fin d → Set Ω) (w' : Fin d → ℝ),
      (∀ k, MeasurableSet (D k)) → Pairwise (Disjoint on D) → (∀ k, w k ∈ Icc (0 : ℝ) 1) →
      MeasurableSet B ∧ B ⊆ ⋃ k, D k ∧ (∀ k, MeasurableSet (D' k)) ∧
      Pairwise (Disjoint on D') ∧ (∀ k, Disjoint B (D' k)) ∧ (∀ k, D' k ⊆ ⋃ k, D k) ∧
      (∀ k, P (D' k) ≤ 2⁻¹ ^ (n + 1)) ∧ (∀ k, w' k ∈ Icc (0 : ℝ) 1) ∧
      ∑ k, w k • ∫ ω in D k, f ω ∂P = ∫ ω in B, f ω ∂P + ∑ k, w' k • ∫ ω in D' k, f ω ∂P := by
    by_cases h : (∀ k, MeasurableSet (D k)) ∧ Pairwise (Disjoint on D) ∧
        ∀ k, w k ∈ Icc (0 : ℝ) 1
    · obtain ⟨B, D', w', hB⟩ := exists_round hf h.1 h.2.1 h.2.2 (η := 2⁻¹ ^ (n + 1)) (by simp)
      exact ⟨B, D', w', fun _ _ _ ↦ hB⟩
    · exact ⟨∅, D, w, fun h₁ h₂ h₃ ↦ (h ⟨h₁, h₂, h₃⟩).elim⟩
  choose B' D' w' hstep using H
  obtain ⟨B₀, D₀, w₀, hB₀, hB₀C, hD₀, hD₀d, hB₀D₀, hD₀C, hD₀μ, hw₀, hsum₀⟩ :=
    exists_round hf hC hCd hv (η := 1) one_ne_zero
  -- `s n` lists the fractional pieces and their weights after step `n`.
  let s : ℕ → (Fin d → Set Ω) × (Fin d → ℝ) := fun n ↦
    Nat.rec (D₀, w₀) (fun n p ↦ (D' n p.1 p.2, w' n p.1 p.2)) n
  have hsucc (n) : s (n + 1) = (D' n (s n).1 (s n).2, w' n (s n).1 (s n).2) := rfl
  have hvalid (n) : (∀ k, MeasurableSet ((s n).1 k)) ∧ Pairwise (Disjoint on (s n).1) ∧
      ∀ k, (s n).2 k ∈ Icc (0 : ℝ) 1 := by
    induction n with
    | zero => exact ⟨hD₀, hD₀d, hw₀⟩
    | succ n ih =>
      obtain ⟨-, -, h1, h2, -, -, -, h3, -⟩ := hstep n _ _ ih.1 ih.2.1 ih.2.2
      rw [hsucc]
      exact ⟨h1, h2, h3⟩
  have hst (n) := hstep n _ _ (hvalid n).1 (hvalid n).2.1 (hvalid n).2.2
  -- `Bs n` is the set of full weight produced by step `n`.
  let Bs : ℕ → Set Ω := fun n ↦ Nat.casesOn n B₀ fun n ↦ B' n (s n).1 (s n).2
  refine ⟨Bs, fun n ↦ (s n).1, fun n ↦ (s n).2, fun n ↦ ?_, fun n ↦ (hvalid n).1,
    fun n ↦ (hvalid n).2.2, fun n k ↦ ?_, antitone_nat_of_succ_le fun n ↦ ?_, fun n ↦ ?_,
    fun n ↦ (hst n).2.1, hB₀C, iUnion_subset hD₀C, fun n ↦ ?_⟩
  · cases n
    exacts [hB₀, (hst _).1]
  · cases n with
    | zero => exact pow_zero (2⁻¹ : ℝ≥0∞) ▸ hD₀μ k
    | succ n => exact (hst n).2.2.2.2.2.2.1 k
  · exact iUnion_subset (hst n).2.2.2.2.2.1
  · cases n with
    | zero => exact disjoint_iUnion_right.2 hB₀D₀
    | succ n => exact disjoint_iUnion_right.2 (hst n).2.2.2.2.1
  · induction n with
    | zero => simpa [Bs, s] using hsum₀
    | succ n ih =>
      rw [ih, Finset.sum_range_succ _ (n + 1), add_assoc]
      exact congrArg _ (hst n).2.2.2.2.2.2.2.2

omit [FiniteDimensional ℝ E] in
/-- The remainders of the iterated rounding tend to `0`: the fractional pieces have weights in
`[0, 1]` and lie in decreasing sets of measure at most `d * 2⁻¹ ^ n`. -/
private theorem tendsto_sum_smul_setIntegral (hf : Integrable f P) {d : ℕ}
    {D : ℕ → Fin d → Set Ω} (hDm : ∀ n k, MeasurableSet (D n k)) {w : ℕ → Fin d → ℝ}
    (hw : ∀ n k, w n k ∈ Icc (0 : ℝ) 1) (hDμ : ∀ n k, P (D n k) ≤ 2⁻¹ ^ n)
    (hanti : Antitone fun n ↦ ⋃ k, D n k) :
    Tendsto (fun n ↦ ∑ k, w n k • ∫ ω in D n k, f ω ∂P) atTop (𝓝 0) := by
  set U : ℕ → Set Ω := fun n ↦ ⋃ k, D n k
  have hnull : P (⋂ n, U n) = 0 := by
    have hlim : Tendsto (fun n : ℕ ↦ (d : ℝ≥0∞) * 2⁻¹ ^ n) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
        (Or.inr (ENNReal.natCast_ne_top d))
    refine le_antisymm (ge_of_tendsto' hlim fun n ↦ (measure_mono (iInter_subset U n)).trans ?_)
      zero_le
    calc P (U n) ≤ ∑ k, P (D n k) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _k : Fin d, (2⁻¹ : ℝ≥0∞) ^ n := Finset.sum_le_sum fun k _ ↦ hDμ n k
      _ = d * 2⁻¹ ^ n := by simp
  have hint : Tendsto (fun n ↦ ∫ ω in U n, ‖f ω‖ ∂P) atTop (𝓝 0) := by
    have := tendsto_setIntegral_of_antitone (fun n ↦ .iUnion (hDm n)) hanti
      ⟨0, hf.norm.integrableOn⟩
    rwa [Measure.restrict_eq_zero.2 hnull, integral_zero_measure] at this
  refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hint.const_mul (d : ℝ))
  calc ‖∑ k, w n k • ∫ ω in D n k, f ω ∂P‖ ≤ ∑ k, ‖w n k • ∫ ω in D n k, f ω ∂P‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin d, ∫ ω in U n, ‖f ω‖ ∂P := Finset.sum_le_sum fun k _ ↦ ?_
    _ = d * ∫ ω in U n, ‖f ω‖ ∂P := by simp
  rw [norm_smul, ← one_mul (∫ ω in U n, ‖f ω‖ ∂P)]
  have hw1 : ‖w n k‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hw n k).1], (hw n k).2⟩
  gcongr
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hf.norm.integrableOn
    (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall (subset_iUnion (D n) k)))

/-- **Purification of simple densities.** For a finite measure without atoms and an integrable
function `f` with values in a finite-dimensional real normed space, every weighted sum
`∑ i, v i • ∫ ω in C i, f ω ∂P` over pairwise disjoint measurable sets `C i`, with weights
`v i ∈ [0, 1]`, is the integral of `f` over a measurable subset of `⋃ i, C i`. -/
theorem exists_measurableSet_subset_setIntegral_eq_sum [IsFiniteMeasure P] [NoAtoms P]
    (hf : Integrable f P) {ι : Type*} [Fintype ι] {C : ι → Set Ω}
    (hC : ∀ i, MeasurableSet (C i)) (hCd : Pairwise (Disjoint on C)) {v : ι → ℝ}
    (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) :
    ∃ B ⊆ ⋃ i, C i, MeasurableSet B ∧ ∫ ω in B, f ω ∂P = ∑ i, v i • ∫ ω in C i, f ω ∂P := by
  obtain ⟨Bs, D, w, hBsm, hDm, hw, hDμ, hanti, hBsD, hBsD', hBs0, hD0, hsum⟩ :=
    exists_round_seq hf hC hCd hv
  -- The sets `Bs n` are disjoint and lie in `⋃ i, C i`; their union is the required set.
  have hBsd : Pairwise (Disjoint on Bs) := by
    have key (m n : ℕ) (h : m < n) : Disjoint (Bs m) (Bs n) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact (hBsD m).mono_right ((hBsD' _).trans (hanti (by omega)))
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    exacts [key m n h, (key n m h).symm]
  have hBsC (n) : Bs n ⊆ ⋃ i, C i := by
    cases n with
    | zero => exact hBs0
    | succ n => exact (hBsD' n).trans ((hanti (Nat.zero_le n)).trans hD0)
  refine ⟨⋃ n, Bs n, iUnion_subset hBsC, .iUnion hBsm, ?_⟩
  have h₁ := (hasSum_integral_iUnion hBsm hBsd hf.integrableOn).tendsto_sum_nat
  have h₂ : Tendsto (fun n ↦ ∑ m ∈ Finset.range (n + 1), ∫ ω in Bs m, f ω ∂P) atTop
      (𝓝 (∑ i, v i • ∫ ω in C i, f ω ∂P)) := by
    have := (tendsto_const_nhds (x := ∑ i, v i • ∫ ω in C i, f ω ∂P)).sub
      (tendsto_sum_smul_setIntegral hf hDm hw hDμ hanti)
    rw [sub_zero] at this
    exact this.congr fun n ↦ by rw [hsum n, add_sub_cancel_right]
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 h₁) h₂

/-- **Splitting off a fraction.** For a finite measure without atoms and an integrable `f` with
values in a finite-dimensional real normed space, every measurable set `A` has, for each
`t ∈ [0, 1]`, a measurable subset `B` with `∫ ω in B, f ω ∂P = t • ∫ ω in A, f ω ∂P`. -/
theorem exists_measurableSet_subset_setIntegral_eq_smul [IsFiniteMeasure P] [NoAtoms P]
    (hf : Integrable f P) {A : Set Ω} (hA : MeasurableSet A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ B ⊆ A, MeasurableSet B ∧ ∫ ω in B, f ω ∂P = t • ∫ ω in A, f ω ∂P := by
  simpa [iUnion_const] using hf.exists_measurableSet_subset_setIntegral_eq_sum (ι := Unit)
    (C := fun _ ↦ A) (fun _ ↦ hA) (fun i j h ↦ (h (Subsingleton.elim i j)).elim)
    (v := fun _ ↦ t) fun _ ↦ ht

/-- The range of the vector measure `s ↦ ∫ ω in s, f ω ∂P` is convex. -/
private theorem convex_setIntegral_range [IsFiniteMeasure P] [NoAtoms P] (hf : Integrable f P) :
    Convex ℝ ((fun s ↦ ∫ ω in s, f ω ∂P) '' {s | MeasurableSet s}) := by
  rintro _ ⟨A₁, hA₁ : MeasurableSet A₁, rfl⟩ _ ⟨A₂, hA₂ : MeasurableSet A₂, rfl⟩ a b ha hb hab
  have hm : ∀ i, MeasurableSet (![A₁ ∩ A₂, A₁ \ A₂, A₂ \ A₁] i) := by
    intro i
    fin_cases i
    exacts [hA₁.inter hA₂, hA₁.diff hA₂, hA₂.diff hA₁]
  have hd : Pairwise (Disjoint on ![A₁ ∩ A₂, A₁ \ A₂, A₂ \ A₁]) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [onFun, Set.disjoint_left] at hij ⊢ <;>
      first | exact absurd rfl hij | (intro x; simp; tauto)
  obtain ⟨B, -, hB, hBeq⟩ := hf.exists_measurableSet_subset_setIntegral_eq_sum hm hd
    (v := ![1, a, b]) fun i ↦ by fin_cases i <;> simp [ha, hb] <;> linarith
  refine ⟨B, hB, ?_⟩
  have h₁ := integral_inter_add_sdiff hA₂ (hf.integrableOn (s := A₁))
  have h₂ := integral_inter_add_sdiff hA₁ (hf.integrableOn (s := A₂))
  rw [inter_comm] at h₂
  dsimp only
  rw [hBeq, Fin.sum_univ_three, ← h₁, ← h₂]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_smul, smul_add]
  linear_combination (norm := module) -hab • ∫ ω in A₁ ∩ A₂, f ω ∂P

omit [FiniteDimensional ℝ E] in
/-- Let `x` maximize a functional `u` on the range of `s ↦ ∫ ω in s, g ω ∂P`, and let the integrals
over `s n` tend to `x`. Then the integrals over the parts of `s n` where `u ∘ g` vanishes tend to
`x` minus the integral over the set where `u ∘ g` is positive. -/
private theorem tendsto_setIntegral_inter_setOf_eq_zero [IsFiniteMeasure P] [CompleteSpace E]
    {g : Ω → E} (hg : Integrable g P) (hgm : StronglyMeasurable g) (u : StrongDual ℝ E) {x : E}
    (hux : ∀ s, MeasurableSet s → u (∫ ω in s, g ω ∂P) ≤ u x) {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet (s n)) (hsx : Tendsto (fun n ↦ ∫ ω in s n, g ω ∂P) atTop (𝓝 x)) :
    Tendsto (fun n ↦ ∫ ω in s n ∩ {ω | u (g ω) = 0}, g ω ∂P) atTop
      (𝓝 (x - ∫ ω in {ω | 0 < u (g ω)}, g ω ∂P)) := by
  set h : Ω → ℝ := fun ω ↦ u (g ω)
  have hhm : Measurable h := (u.continuous.comp_stronglyMeasurable hgm).measurable
  have hu (s : Set Ω) : u (∫ ω in s, g ω ∂P) = ∫ ω in s, h ω ∂P :=
    (u.integral_comp_comm hg.integrableOn).symm
  set Pos : Set Ω := {ω | 0 < h ω}
  set Z : Set Ω := {ω | h ω = 0}
  set Neg : Set Ω := {ω | h ω < 0}
  obtain ⟨hPos, hZ, hNeg⟩ : MeasurableSet Pos ∧ MeasurableSet Z ∧ MeasurableSet Neg :=
    ⟨measurableSet_lt measurable_const hhm, measurableSet_eq_fun hhm measurable_const,
      measurableSet_lt hhm measurable_const⟩
  -- Replacing `s n` by `Pos ∪ (s n ∩ Z)` changes the integral by the integrals over
  -- `Pos \ s n` and `s n ∩ Neg`, where `|h|` integrates to at most `u x - u (∫ ω in s n, g ω ∂P)`.
  have hdiff (n) : ∫ ω in Pos ∪ (s n ∩ Z), g ω ∂P - ∫ ω in s n, g ω ∂P =
      ∫ ω in Pos \ s n, g ω ∂P - ∫ ω in s n ∩ Neg, g ω ∂P := by
    have hs' : MeasurableSet (Pos ∪ (s n ∩ Z)) := hPos.union ((hs n).inter hZ)
    rw [← integral_indicator hs', ← integral_indicator (hs n), ← integral_indicator
      (hPos.diff (hs n)), ← integral_indicator ((hs n).inter hNeg), ← integral_sub
      (hg.indicator hs') (hg.indicator (hs n)), ← integral_sub (hg.indicator (hPos.diff (hs n)))
      (hg.indicator ((hs n).inter hNeg))]
    congr 1 with ω
    rcases lt_trichotomy (h ω) 0 with hω | hω | hω
    · have h₁ : ¬ 0 < h ω := not_lt.2 hω.le
      by_cases hωs : ω ∈ s n <;> simp [Pos, Z, Neg, hω, h₁, hω.ne, hωs]
    · by_cases hωs : ω ∈ s n <;> simp [Pos, Z, Neg, hω, hωs]
    · have h₁ : ¬ h ω < 0 := not_lt.2 hω.le
      by_cases hωs : ω ∈ s n <;> simp [Pos, Z, Neg, hω, h₁, hω.ne', hωs]
  have hle (n) : ∫ ω in Pos \ s n, |h ω| ∂P + ∫ ω in s n ∩ Neg, |h ω| ∂P ≤
      u x - u (∫ ω in s n, g ω ∂P) := by
    have heq : ∫ ω in Pos \ s n, |h ω| ∂P + ∫ ω in s n ∩ Neg, |h ω| ∂P =
        u (∫ ω in Pos ∪ (s n ∩ Z), g ω ∂P) - u (∫ ω in s n, g ω ∂P) := by
      rw [← map_sub, hdiff, map_sub, hu, hu, sub_eq_add_neg, ← integral_neg]
      congr 1
      · exact setIntegral_congr_fun (hPos.diff (hs n)) fun ω hω ↦ abs_of_pos hω.1
      · exact setIntegral_congr_fun ((hs n).inter hNeg) fun ω hω ↦ abs_of_neg hω.2
    linarith [hux _ (hPos.union ((hs n).inter hZ))]
  have hlimu : Tendsto (fun n ↦ u x - u (∫ ω in s n, g ω ∂P)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := u x)).sub ((u.continuous.tendsto x).comp hsx)
  have hnn₁ (n) : 0 ≤ ∫ ω in Pos \ s n, |h ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  have hnn₂ (n) : 0 ≤ ∫ ω in s n ∩ Neg, |h ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  have h₁ := tendsto_setIntegral_of_tendsto_setIntegral_abs hg (u.integrable_comp hg) hhm
    (B := fun n ↦ Pos \ s n) (fun n ω (hω : ω ∈ Pos \ s n) ↦ (show 0 < h ω from hω.1).ne')
    (squeeze_zero hnn₁ (fun n ↦ by linarith [hle n, hnn₂ n]) hlimu)
  have h₂ := tendsto_setIntegral_of_tendsto_setIntegral_abs hg (u.integrable_comp hg) hhm
    (B := fun n ↦ s n ∩ Neg) (fun n ω (hω : ω ∈ s n ∩ Neg) ↦ (show h ω < 0 from hω.2).ne)
    (squeeze_zero hnn₂ (fun n ↦ by linarith [hle n, hnn₁ n]) hlimu)
  refine (by simpa using (hsx.add (h₁.sub h₂)).sub (tendsto_const_nhds (x := ∫ ω in Pos, g ω ∂P)) :
    Tendsto _ atTop _).congr fun n ↦ ?_
  rw [← hdiff n, setIntegral_union (Set.disjoint_left.2 fun ω (hω₁ : 0 < h ω)
    (hω₂ : ω ∈ s n ∩ Z) ↦ hω₁.ne' hω₂.2) ((hs n).inter hZ) hg.integrableOn hg.integrableOn]
  abel

omit [FiniteDimensional ℝ E] in
/-- If the ranges of the vector measures with densities in `ker u` are closed, then every limit of
integrals of `g` over the parts of sets where `u ∘ g` vanishes is such an integral. -/
private theorem exists_setIntegral_inter_setOf_eq_zero_eq [CompleteSpace E] {g : Ω → E}
    (hg : Integrable g P) (hgm : StronglyMeasurable g) (u : StrongDual ℝ E)
    (hW : ∀ G : Ω → LinearMap.ker (u : E →ₗ[ℝ] ℝ), Integrable G P →
      IsClosed ((fun s ↦ ∫ ω in s, G ω ∂P) '' {s | MeasurableSet s}))
    {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet (s n)) {y : E}
    (hy : Tendsto (fun n ↦ ∫ ω in s n ∩ {ω | u (g ω) = 0}, g ω ∂P) atTop (𝓝 y)) :
    ∃ t, MeasurableSet t ∧ ∫ ω in t ∩ {ω | u (g ω) = 0}, g ω ∂P = y := by
  set W : Submodule ℝ E := LinearMap.ker (u : E →ₗ[ℝ] ℝ)
  set Z : Set Ω := {ω | u (g ω) = 0}
  have hWc : IsClosed (W : Set E) := u.isClosed_ker
  have := hWc.completeSpace_coe
  have hZ : MeasurableSet Z :=
    measurableSet_eq_fun (u.continuous.comp_stronglyMeasurable hgm).measurable measurable_const
  -- On `Z`, the function `g` takes values in `W`.
  have hmemW (ω : Ω) : Z.indicator g ω ∈ W := by
    by_cases hω : ω ∈ Z
    · rw [Set.indicator_of_mem hω]
      exact LinearMap.mem_ker.2 hω
    · simp [hω]
  let gW : Ω → W := fun ω ↦ ⟨Z.indicator g ω, hmemW ω⟩
  have hgW : Integrable gW P :=
    ⟨Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1
      (hg.indicator hZ).aestronglyMeasurable,
      (hg.indicator hZ).hasFiniteIntegral.mono (ae_of_all _ fun ω ↦ le_of_eq rfl)⟩
  have hgWint (t : Set Ω) : ((∫ ω in t, gW ω ∂P : W) : E) = ∫ ω in t ∩ Z, g ω ∂P := by
    rw [← W.subtypeL_apply, ← W.subtypeL.integral_comp_comm hgW.integrableOn,
      ← setIntegral_indicator hZ]
    rfl
  have hyW : y ∈ W := hWc.mem_of_tendsto hy
    (Eventually.of_forall fun n ↦ hgWint (s n) ▸ (∫ ω in s n, gW ω ∂P).property)
  obtain ⟨t, ht, hteq⟩ := (hW gW hgW).mem_of_tendsto
    (tendsto_subtype_rng.2 (hy.congr fun n ↦ (hgWint (s n)).symm) :
      Tendsto (fun n ↦ ∫ ω in s n, gW ω ∂P) atTop (𝓝 (⟨y, hyW⟩ : W)))
    (Eventually.of_forall fun n ↦ ⟨s n, hs n, rfl⟩)
  exact ⟨t, ht, (hgWint t).symm.trans (congrArg Subtype.val hteq)⟩

/-- The range of the vector measure `s ↦ ∫ ω in s, f ω ∂P` is closed, by induction on the
dimension: a point of the closure off the interior lies on a supporting hyperplane `u = c`, and
the problem reduces to the part of `f` on `{u ∘ f = 0}`, with values in `ker u`. -/
private theorem isClosed_setIntegral_range [IsFiniteMeasure P] [NoAtoms P] (hf : Integrable f P) :
    IsClosed ((fun s ↦ ∫ ω in s, f ω ∂P) '' {s | MeasurableSet s}) := by
  induction hn : finrank ℝ E using Nat.strong_induction_on generalizing E with
  | _ n ih =>
  have := FiniteDimensional.completeSpace ℝ E
  -- Replace `f` by a strongly measurable representative.
  obtain ⟨g, hgm, hfg⟩ := hf.1
  have hfg' : (fun s ↦ ∫ ω in s, f ω ∂P) = fun s ↦ ∫ ω in s, g ω ∂P :=
    funext fun s ↦ integral_congr_ae (ae_restrict_of_ae hfg)
  replace hf : Integrable g P := hf.congr hfg
  rw [hfg']
  set S := (fun s ↦ ∫ ω in s, g ω ∂P) '' {s | MeasurableSet s}
  have hconv : Convex ℝ S := convex_setIntegral_range hf
  refine closure_subset_iff_isClosed.1 fun x hx ↦ ?_
  by_cases hint : x ∈ interior (closure S)
  · -- An interior point of the closure is an interior point of the convex set `S`.
    have hne : (interior S).Nonempty := by
      rw [hconv.interior_nonempty_iff_affineSpan_eq_top, ← TauCeti.affineSpan_closure]
      exact hconv.closure.interior_nonempty_iff_affineSpan_eq_top.1 ⟨x, hint⟩
    rw [hconv.interior_closure_eq_interior_of_nonempty_interior hne] at hint
    exact interior_subset hint
  -- Otherwise `x` maximizes a nonzero functional `u` on `S`; pass to its kernel, of smaller
  -- dimension, and apply the induction hypothesis there.
  obtain ⟨u, hu0, hux⟩ := hconv.closure.exists_strongDual_ne_zero_forall_le_of_notMem_interior
    ⟨x, hx⟩ hint
  obtain ⟨y, hyS, hyx⟩ := mem_closure_iff_seq_limit.1 hx
  choose s hs hsy using hyS
  have hWlt : finrank ℝ (LinearMap.ker (u : E →ₗ[ℝ] ℝ)) < n := hn ▸ Submodule.finrank_lt
    fun htop ↦ hu0 <| ContinuousLinearMap.ext fun y ↦ by
      simpa using (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (u : E →ₗ[ℝ] ℝ))
  obtain ⟨t, ht, hteq⟩ := exists_setIntegral_inter_setOf_eq_zero_eq hf hgm u
    (fun G hG ↦ ih _ hWlt hG rfl) hs
    (tendsto_setIntegral_inter_setOf_eq_zero hf hgm u
      (fun s hs ↦ hux _ (subset_closure ⟨s, hs, rfl⟩)) hs (by simpa [hsy] using hyx))
  have hhm : Measurable fun ω ↦ u (g ω) := (u.continuous.comp_stronglyMeasurable hgm).measurable
  have hZ : MeasurableSet (t ∩ {ω | u (g ω) = 0}) :=
    ht.inter (measurableSet_eq_fun hhm measurable_const)
  refine ⟨{ω | 0 < u (g ω)} ∪ (t ∩ {ω | u (g ω) = 0}),
    (measurableSet_lt measurable_const hhm).union hZ, ?_⟩
  simp only
  rw [setIntegral_union (Set.disjoint_left.2 fun ω (hω₁ : 0 < u (g ω))
    (hω₂ : ω ∈ t ∩ {ω | u (g ω) = 0}) ↦ hω₁.ne' hω₂.2) hZ hf.integrableOn hf.integrableOn,
    hteq, add_sub_cancel]

/-- **Lyapunov's convexity theorem.** For a finite measure `P` without atoms and an integrable
function `f` with values in a finite-dimensional real normed space, the range
`{∫ ω in s, f ω ∂P | s measurable}` of the vector measure `s ↦ ∫ ω in s, f ω ∂P` is convex and
compact. -/
theorem convex_and_isCompact_setIntegral_range [IsFiniteMeasure P] [NoAtoms P]
    (hf : Integrable f P) :
    Convex ℝ ((fun s ↦ ∫ ω in s, f ω ∂P) '' {s | MeasurableSet s}) ∧
      IsCompact ((fun s ↦ ∫ ω in s, f ω ∂P) '' {s | MeasurableSet s}) := by
  refine ⟨convex_setIntegral_range hf, Metric.isCompact_of_isClosed_isBounded
    (isClosed_setIntegral_range hf) ((Metric.isBounded_closedBall (x := 0)
      (r := ∫ ω, ‖f ω‖ ∂P)).subset ?_)⟩
  rintro _ ⟨s, -, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hf.norm (ae_of_all _ fun _ ↦ norm_nonneg _))

end Integrable

end MeasureTheory
