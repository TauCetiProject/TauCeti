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
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Convex.Zonotope.Fractional
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.MeasureTheory.Integral.Bochner.RelativelyCompact
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms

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
`MeasureTheory.NoAtoms.exists_partition_measure_le`). By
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

namespace Integrable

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

omit [FiniteDimensional ℝ E] in
/-- A sum with weights in `[0, 1]` is the sum of the terms of weight `1` plus the weighted sum of
the terms of fractional weight. -/
private theorem sum_smul_eq_sum_add_sum_fractional {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : ∀ p, w p ∈ Icc (0 : ℝ) 1) (m : κ → E) :
    ∑ p, w p • m p = ∑ p with w p = 1, m p + ∑ p with w p ∈ Ioo (0 : ℝ) 1, w p • m p := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases (hw p).1.eq_or_lt with h0 | h0
  · simp [← h0]
  rcases (hw p).2.eq_or_lt with h1 | h1
  · simp [h1]
  · simp [h0, h1, h1.ne]

/-- Finitely many disjoint measurable sets with weights in `[0, 1]`: the state that the rounding
steps below pass on. -/
private structure WeightedPieces (Ω κ : Type*) [MeasurableSpace Ω] where
  /-- The sets. -/
  sets : κ → Set Ω
  /-- The weights. -/
  weight : κ → ℝ
  measurableSet_sets : ∀ k, MeasurableSet (sets k)
  pairwise_disjoint_sets : Pairwise (Disjoint on sets)
  weight_mem_Icc : ∀ k, weight k ∈ Icc (0 : ℝ) 1

/-- The result of rounding the weighted pieces `C`: a set `B` of full weight and pieces `D` of
measure at most `η`, disjoint from `B`, with the same weighted sum of integrals of `f`. -/
private structure IsRounding (P : Measure Ω) (f : Ω → E) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : WeightedPieces Ω ι) (η : ℝ≥0∞) (B : Set Ω) (D : WeightedPieces Ω κ) : Prop where
  measurableSet : MeasurableSet B
  subset_iUnion : B ⊆ ⋃ i, C.sets i
  sets_subset_iUnion : ∀ k, D.sets k ⊆ ⋃ i, C.sets i
  disjoint_sets : ∀ k, Disjoint B (D.sets k)
  measure_sets_le : ∀ k, P (D.sets k) ≤ η
  sum_eq : ∑ i, C.weight i • ∫ ω in C.sets i, f ω ∂P =
    ∫ ω in B, f ω ∂P + ∑ k, D.weight k • ∫ ω in D.sets k, f ω ∂P

/-- One rounding step: weighted pieces can be rounded to a subset of their union and at most
`finrank ℝ E` further weighted pieces of measure at most `η`. -/
private theorem exists_isRounding [IsFiniteMeasure P] [NoAtoms P] (hf : Integrable f P)
    {ι : Type*} [Fintype ι] (C : WeightedPieces Ω ι) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ (B : Set Ω) (D : WeightedPieces Ω (Fin (finrank ℝ E))), IsRounding P f C η B D := by
  classical
  -- Cut the sets into small pieces and round the weights on the pieces.
  obtain ⟨N, A, hAm, hAd, hAU, hAμ⟩ :=
    NoAtoms.exists_partition_measure_le C.measurableSet_sets C.pairwise_disjoint_sets
      (measure_ne_top P _) hη
  have hAC (p : ι × Fin N) : A p ⊆ ⋃ i, C.sets i :=
    (hAU p.1 ▸ subset_iUnion (fun j ↦ A (p.1, j)) p.2).trans (subset_iUnion C.sets p.1)
  let m : ι × Fin N → E := fun p ↦ ∫ ω in A p, f ω ∂P
  obtain ⟨w, hw01, hwsum, hwcard⟩ :=
    TauCeti.exists_sum_smul_eq_card_fractional_le m (fun p ↦ C.weight p.1)
      fun p ↦ C.weight_mem_Icc p.1
  have hlhs : ∑ i, C.weight i • ∫ ω in C.sets i, f ω ∂P = ∑ p, C.weight p.1 • m p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hAU i, integral_iUnion_fintype (s := fun j ↦ A (i, j)) (fun j ↦ hAm _)
      (fun j j' h ↦ hAd (by simpa using h)) (fun j ↦ hf.integrableOn), Finset.smul_sum]
  -- The pieces of weight `1` make up `B`; the at most `finrank ℝ E` pieces of fractional
  -- weight are listed as `D`.
  set T : Finset (ι × Fin N) := {p | w p = 1}
  set F : Finset (ι × Fin N) := {p | w p ∈ Ioo (0 : ℝ) 1}
  have hsplit : ∑ p, w p • m p = ∑ p ∈ T, m p + ∑ p ∈ F, w p • m p :=
    sum_smul_eq_sum_add_sum_fractional hw01 m
  let B := ⋃ p ∈ T, A p
  have hB : ∫ ω in B, f ω ∂P = ∑ p ∈ T, m p :=
    integral_biUnion_finset T (fun p _ ↦ hAm p) (fun p _ q _ hpq ↦ hAd hpq)
      (fun p _ ↦ hf.integrableOn)
  obtain ⟨D, w', hDk, hDd, hDsum⟩ := exists_fin_reindex (f := f) (P := P) hAd w hwcard
  have hBF (p) (hp : p ∈ F) : Disjoint B (A p) := by
    refine Set.disjoint_iUnion₂_left.2 fun q hq ↦ hAd fun hqp ↦ ?_
    have h₁ : w q = 1 := (Finset.mem_filter.1 hq).2
    exact (Finset.mem_filter.1 hp).2.2.ne (hqp ▸ h₁)
  -- A property of the pieces in `F` and of the empty set with weight `0` holds for all of `D`.
  have hDF {Q : Set Ω → ℝ → Prop} (hQ : ∀ p ∈ F, Q (A p) (w p)) (hQ₀ : Q ∅ 0) (k) :
      Q (D k) (w' k) := by
    rcases hDk k with ⟨p, hp, hD, hw⟩ | ⟨hD, hw⟩
    · exact hD ▸ hw ▸ hQ p hp
    · exact hD ▸ hw ▸ hQ₀
  exact ⟨B,
    { sets := D
      weight := w'
      measurableSet_sets := hDF (Q := fun s _ ↦ MeasurableSet s) (fun p _ ↦ hAm p) .empty
      pairwise_disjoint_sets := hDd
      weight_mem_Icc := hDF (Q := fun _ r ↦ r ∈ Icc (0 : ℝ) 1) (fun p _ ↦ hw01 p) (by simp) },
    { measurableSet := Finset.measurableSet_biUnion _ fun p _ ↦ hAm p
      subset_iUnion := iUnion₂_subset fun p _ ↦ hAC p
      sets_subset_iUnion := hDF (Q := fun s _ ↦ s ⊆ _) (fun p _ ↦ hAC p) (empty_subset _)
      disjoint_sets := hDF (Q := fun s _ ↦ Disjoint B s) hBF (disjoint_empty _)
      measure_sets_le := hDF (Q := fun s _ ↦ P s ≤ η) (fun p _ ↦ hAμ p) (by simp)
      sum_eq := by rw [hlhs, ← hwsum, hsplit, hB, hDsum] }⟩

/-- Iterated rounding: round the weighted pieces `C`, then at step `n + 1` round the pieces `D n`
left by step `n` into pieces of measure at most `2⁻¹ ^ (n + 1)`. -/
private theorem exists_isRounding_seq [IsFiniteMeasure P] [NoAtoms P] (hf : Integrable f P)
    {ι : Type*} [Fintype ι] (C : WeightedPieces Ω ι) :
    ∃ (Bs : ℕ → Set Ω) (D : ℕ → WeightedPieces Ω (Fin (finrank ℝ E))),
      IsRounding P f C 1 (Bs 0) (D 0) ∧
      ∀ n, IsRounding P f (D n) (2⁻¹ ^ (n + 1)) (Bs (n + 1)) (D (n + 1)) := by
  obtain ⟨B₀, D₀, h₀⟩ := exists_isRounding hf C one_ne_zero
  choose B' D' hstep using fun (n : ℕ) (D : WeightedPieces Ω (Fin (finrank ℝ E))) ↦
    exists_isRounding hf D (η := 2⁻¹ ^ (n + 1)) (by simp)
  let D (n : ℕ) : WeightedPieces Ω (Fin (finrank ℝ E)) := Nat.rec D₀ D' n
  exact ⟨fun n ↦ Nat.casesOn n B₀ fun n ↦ B' n (D n), D, h₀, fun n ↦ hstep n (D n)⟩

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
  obtain ⟨Bs, D, h₀, hstep⟩ := exists_isRounding_seq hf ⟨C, v, hC, hCd, hv⟩
  have hBsm (n) : MeasurableSet (Bs n) := by
    cases n with
    | zero => exact h₀.measurableSet
    | succ n => exact (hstep n).measurableSet
  have hBsD (n) : Disjoint (Bs n) (⋃ k, (D n).sets k) := by
    cases n with
    | zero => exact disjoint_iUnion_right.2 h₀.disjoint_sets
    | succ n => exact disjoint_iUnion_right.2 (hstep n).disjoint_sets
  have hDμ (n k) : P ((D n).sets k) ≤ 2⁻¹ ^ n := by
    cases n with
    | zero => simpa using h₀.measure_sets_le k
    | succ n => exact (hstep n).measure_sets_le k
  have hanti : Antitone fun n ↦ ⋃ k, (D n).sets k :=
    antitone_nat_of_succ_le fun n ↦ iUnion_subset (hstep n).sets_subset_iUnion
  have hsum (n) : ∑ i, v i • ∫ ω in C i, f ω ∂P = ∑ m ∈ Finset.range (n + 1),
      ∫ ω in Bs m, f ω ∂P + ∑ k, (D n).weight k • ∫ ω in (D n).sets k, f ω ∂P := by
    induction n with
    | zero => simpa using h₀.sum_eq
    | succ n ih => rw [ih, (hstep n).sum_eq, Finset.sum_range_succ _ (n + 1), add_assoc]
  -- The sets `Bs n` are disjoint and lie in `⋃ i, C i`; their union is the required set.
  have hBsd : Pairwise (Disjoint on Bs) := by
    have key (m n : ℕ) (h : m < n) : Disjoint (Bs m) (Bs n) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact (hBsD m).mono_right ((hstep _).subset_iUnion.trans (hanti (by omega)))
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    exacts [key m n h, (key n m h).symm]
  have hBsC (n) : Bs n ⊆ ⋃ i, C i := by
    cases n with
    | zero => exact h₀.subset_iUnion
    | succ n => exact (hstep n).subset_iUnion.trans ((hanti (Nat.zero_le n)).trans
        (iUnion_subset h₀.sets_subset_iUnion))
  refine ⟨⋃ n, Bs n, iUnion_subset hBsC, .iUnion hBsm, ?_⟩
  have h₁ := (hasSum_integral_iUnion hBsm hBsd hf.integrableOn).tendsto_sum_nat
  have h₂ : Tendsto (fun n ↦ ∑ m ∈ Finset.range (n + 1), ∫ ω in Bs m, f ω ∂P) atTop
      (𝓝 (∑ i, v i • ∫ ω in C i, f ω ∂P)) := by
    have := (tendsto_const_nhds (x := ∑ i, v i • ∫ ω in C i, f ω ∂P)).sub
      (tendsto_sum_smul_setIntegral hf (fun n ↦ (D n).measurableSet_sets)
        (fun n ↦ (D n).weight_mem_Icc) hDμ hanti)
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
private theorem tendsto_setIntegral_inter_setOf_eq_zero [CompleteSpace E]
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
  have h₁ := hg.tendsto_setIntegral_of_tendsto_setIntegral_abs (u.integrable_comp hg)
    (B := fun n ↦ Pos \ s n) (fun n ω (hω : ω ∈ Pos \ s n) ↦ (show 0 < h ω from hω.1).ne')
    (squeeze_zero hnn₁ (fun n ↦ by linarith [hle n, hnn₂ n]) hlimu)
  have h₂ := hg.tendsto_setIntegral_of_tendsto_setIntegral_abs (u.integrable_comp hg)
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
      (hg.indicator hZ).hasFiniteIntegral.mono (ae_of_all _ fun ω ↦ (Submodule.norm_coe (gW ω)).ge)⟩
  have hgWint (t : Set Ω) : ((∫ ω in t, gW ω ∂P : W) : E) = ∫ ω in t ∩ Z, g ω ∂P := by
    rw [← W.subtypeL_apply, ← W.subtypeL.integral_comp_comm hgW.integrableOn,
      ← setIntegral_indicator hZ]
    simp only [Submodule.subtypeL_apply, gW]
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
    exact interior_subset (hconv.interior_closure ▸ hint)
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
  exact ⟨convex_setIntegral_range hf, hf.isCompact_closure_range_setIntegral.of_isClosed_subset
    (isClosed_setIntegral_range hf) ((image_subset_range _ _).trans subset_closure)⟩

end Integrable

end MeasureTheory
