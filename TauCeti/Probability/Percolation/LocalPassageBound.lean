/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Percolation.FirstPassage
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Independence.Growth
import TauCeti.Probability.ProductMeasure
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# First-passage percolation: local bound on passage times

For i.i.d. nonnegative edge weights on the lattice `ι → ℤ` (for finite `ι`, such as `ℤ^d` when
`ι = Fin d`) with law `ν` having an exponential moment `∫ t, exp (s * t) ∂ν < ∞` for some `s > 0`,
we prove a local upper bound on passage times between nearby sites at large distance from the
origin: for every constant `C > log (∫ t, exp (s * t) ∂ν) / s`, almost surely, for every `ε > 0`
there exists `R` such that `T(x, y) ≤ C * ε * ‖x‖₁` for all `x, y` with `‖x‖₁ ≥ R` and
`‖y - x‖₁ ≤ ε * ‖x‖₁`.

The proof avoids regularised passage times and instead applies Chernoff's bound along a single
coordinate-monotone lattice path from `x` to `y`, whose `‖y - x‖₁` edges are pairwise distinct.
Splitting the resulting exponential decay evenly between `‖x‖₁` and `‖y - x‖₁` makes the tail
probabilities summable over all near pairs `(x, y)` via
`ENNReal.tsum_prod_inv_pow_natAbs_lt_top`, and the first Borel-Cantelli lemma
(`MeasureTheory.ae_finite_setOfPred_mem`) gives the local bound.

## Main results

* `TauCeti.FirstPassage.exists_finset_edges_passageTime_le`: between any two sites `x, y` on a
  finite-dimensional lattice, there is a finite set of `‖y - x‖₁` distinct edges whose total weight
  upper-bounds `T(x, y)` for every edge-weight configuration.
* `TauCeti.FirstPassage.measureReal_passageTime_ge_le`: Chernoff upper tail bound on `T(x, y)`
  under i.i.d. edge weights with a finite exponential moment.
* `TauCeti.FirstPassage.ae_exists_passageTime_le_of_near`: for any `ε : ℝ` and any
  `C > log (∫ t, exp (s * t) ∂ν) / s`, almost surely `T(x, y) ≤ C * ε * ‖x‖₁` for all large `x`
  and nearby `y`.
* `TauCeti.FirstPassage.ae_forall_exists_passageTime_le_of_near`: the simultaneous version where
  the full-measure event does not depend on `ε : ℝ`.
* `TauCeti.FirstPassage.exists_passageTime_le_of_near`: existence of a constant `C` giving the
  local passage-time bound under an exponential moment.

## References

* R. Cerf and M. Théret, *Weak shape theorem in first passage percolation with infinite passage
  times*, Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 52 (2016),
  Lemma 1, p. 16 (arXiv:1404.4539v2).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace TauCeti.FirstPassage

/-! ### Monotone lattice paths with distinct edges -/

section MonotonePath

variable {ι : Type*}

/-- Straight-line lattice path moving by `k` along coordinate `i`. -/
private def axisPath (i : ι) (k : ℤ) : List (ι × Bool) :=
  List.replicate k.natAbs (i, decide (0 ≤ k))

/-- Coordinate-monotone path traversing each axis in `l` in order according to `v`. -/
private def coordPath (l : List ι) (v : ι → ℤ) : List (ι × Bool) :=
  l.flatMap fun i ↦ axisPath i (v i)

private theorem length_coordPath (l : List ι) (v : ι → ℤ) :
    (coordPath l v).length = (l.map fun i ↦ (v i).natAbs).sum := by
  simp [coordPath, axisPath, List.length_flatMap]

variable [DecidableEq ι]

/-- The list of lattice edges traversed by a path `p` starting at `x`. -/
private def pathEdges : (ι → ℤ) → List (ι × Bool) → List (ι × (ι → ℤ))
  | _, [] => []
  | x, (i, b) :: p => (i, if b then x else x - Pi.single i 1) ::
      pathEdges (x + stepVec i b) p

private theorem pathEdges_append (x : ι → ℤ) (p q : List (ι × Bool)) :
    pathEdges x (p ++ q) = pathEdges x p ++ pathEdges (pathEnd x p) q := by
  induction p generalizing x with
  | nil => simp [pathEdges]
  | cons s p ih =>
    obtain ⟨i, b⟩ := s
    simp [pathEdges, ih]

private theorem length_pathEdges (x : ι → ℤ) (p : List (ι × Bool)) :
    (pathEdges x p).length = p.length := by
  induction p generalizing x with
  | nil => simp [pathEdges]
  | cons s p ih =>
    obtain ⟨i, b⟩ := s
    simp [pathEdges, ih]

private theorem pathWeight_eq_sum_pathEdges (τ : ι × (ι → ℤ) → ℝ≥0) (x : ι → ℤ)
    (p : List (ι × Bool)) :
    pathWeight τ x p = ((pathEdges x p).map τ).sum := by
  induction p generalizing x with
  | nil => simp [pathEdges]
  | cons s p ih =>
    obtain ⟨i, b⟩ := s
    simp [pathEdges, ih]

private theorem pathEnd_axisPath (x : ι → ℤ) (i : ι) (k : ℤ) :
    pathEnd x (axisPath i k) = x + Pi.single i k := by
  unfold axisPath
  by_cases hk : 0 ≤ k
  · simp only [hk, decide_true, pathEnd_def, List.map_replicate, stepVec_true, List.sum_replicate]
    rw [← Pi.single_smul, nsmul_eq_mul, mul_one, Int.natAbs_of_nonneg hk]
  · simp only [hk, decide_false, pathEnd_def, List.map_replicate, stepVec_false, List.sum_replicate]
    rw [← Pi.single_neg, ← Pi.single_smul, nsmul_eq_mul, mul_neg_one]
    have hneg : -(k.natAbs : ℤ) = k := by omega
    rw [hneg]

private theorem mem_pathEdges_replicate (x : ι → ℤ) (i : ι) (b : Bool) (m : ℕ)
    {e : ι × (ι → ℤ)} (he : e ∈ pathEdges x (List.replicate m (i, b))) :
    e.fst = i ∧ if b then x i ≤ e.snd i ∧ e.snd i < x i + m
      else x i - m ≤ e.snd i ∧ e.snd i < x i := by
  induction m generalizing x with
  | zero => simp [pathEdges] at he
  | succ m ih =>
    rw [List.replicate_succ, pathEdges, List.mem_cons] at he
    rcases he with rfl | he
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Pi.single_eq_same, true_and]
        omega
      · simp only [↓reduceIte, true_and]
        omega
    · obtain ⟨hfst, hbd⟩ := ih (x + stepVec i b) he
      refine ⟨hfst, ?_⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, stepVec_false, Pi.add_apply, Pi.neg_apply,
          Pi.single_eq_same] at hbd ⊢
        omega
      · simp only [↓reduceIte, stepVec_true, Pi.add_apply, Pi.single_eq_same] at hbd ⊢
        omega

private theorem nodup_pathEdges_replicate (x : ι → ℤ) (i : ι) (b : Bool) (m : ℕ) :
    (pathEdges x (List.replicate m (i, b))).Nodup := by
  induction m generalizing x with
  | zero => simp [pathEdges]
  | succ m ih =>
    rw [List.replicate_succ, pathEdges, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih _⟩
    have hbd := (mem_pathEdges_replicate _ i b m hmem).right
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, stepVec_false, Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply, Pi.single_eq_same] at hbd
      omega
    · simp only [↓reduceIte, stepVec_true, Pi.add_apply, Pi.single_eq_same] at hbd
      omega

private theorem mem_pathEdges_axisPath (x : ι → ℤ) (i : ι) (k : ℤ)
    {e : ι × (ι → ℤ)} (he : e ∈ pathEdges x (axisPath i k)) :
    e.fst = i ∧ if 0 ≤ k then x i ≤ e.snd i ∧ e.snd i < x i + k
      else x i + k ≤ e.snd i ∧ e.snd i < x i := by
  obtain ⟨hfst, hbd⟩ := mem_pathEdges_replicate x i (decide (0 ≤ k)) k.natAbs he
  refine ⟨hfst, ?_⟩
  by_cases hk : 0 ≤ k
  · simp only [hk, decide_true, ↓reduceIte] at hbd ⊢
    omega
  · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte] at hbd ⊢
    omega

private theorem pathEnd_coordPath (x : ι → ℤ) (l : List ι) (v : ι → ℤ) :
    pathEnd x (coordPath l v) = x + (l.map fun i ↦ Pi.single i (v i)).sum := by
  induction l generalizing x with
  | nil => simp [coordPath]
  | cons i t ih =>
    rw [coordPath, List.flatMap_cons, pathEnd_append, pathEnd_axisPath, List.map_cons,
      List.sum_cons]
    exact (ih _).trans (add_assoc _ _ _)

private theorem mem_pathEdges_coordPath (x : ι → ℤ) (l : List ι) (v : ι → ℤ)
    {e : ι × (ι → ℤ)} (he : e ∈ pathEdges x (coordPath l v)) :
    if 0 ≤ v e.fst then x e.fst ≤ e.snd e.fst else e.snd e.fst < x e.fst := by
  induction l generalizing x with
  | nil => simp [coordPath, pathEdges] at he
  | cons j t ih =>
    rw [coordPath, List.flatMap_cons, pathEdges_append, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨rfl, hbd⟩ := mem_pathEdges_axisPath x j (v j) he
      split_ifs at hbd ⊢ <;> omega
    · have hbd := ih (pathEnd x (axisPath j (v j))) he
      rw [pathEnd_axisPath, Pi.add_apply] at hbd
      by_cases hij : e.fst = j
      · subst hij
        rw [Pi.single_eq_same] at hbd
        split_ifs at hbd ⊢ <;> omega
      · rw [Pi.single_eq_of_ne hij, add_zero] at hbd
        exact hbd

private theorem nodup_pathEdges_coordPath (x : ι → ℤ) (l : List ι) (v : ι → ℤ) :
    (pathEdges x (coordPath l v)).Nodup := by
  induction l generalizing x with
  | nil => simp [coordPath, pathEdges]
  | cons i t ih =>
    rw [coordPath, List.flatMap_cons, pathEdges_append, List.nodup_append]
    refine ⟨nodup_pathEdges_replicate x i _ _, ih _, fun e he₁ e' he₂ hEq ↦ ?_⟩
    subst hEq
    obtain ⟨hfst, h₁⟩ := mem_pathEdges_axisPath x i (v i) he₁
    have h₂ := mem_pathEdges_coordPath (pathEnd x (axisPath i (v i))) t v he₂
    rw [hfst, pathEnd_axisPath, Pi.add_apply, Pi.single_eq_same] at h₂
    split_ifs at h₁ h₂ <;> omega

/-- Between any two sites `x` and `y` on a finite-dimensional lattice, there is a finite set of
`∑ i, (y i - x i).natAbs` distinct edges whose sum of weights upper-bounds `passageTime τ x y` for
every weight configuration `τ`. -/
theorem exists_finset_edges_passageTime_le [Fintype ι] (x y : ι → ℤ) :
    ∃ E : Finset (ι × (ι → ℤ)),
      E.card = ∑ i, (y i - x i).natAbs ∧
      ∀ τ : ι × (ι → ℤ) → ℝ≥0, passageTime τ x y ≤ ∑ e ∈ E, τ e := by
  let l : List ι := Finset.univ.toList
  have hl : l.Nodup := Finset.nodup_toList Finset.univ
  have hl_fin : l.toFinset = Finset.univ := Finset.toList_toFinset Finset.univ
  let p : List (ι × Bool) := coordPath l (y - x)
  have hnodup : (pathEdges x p).Nodup := nodup_pathEdges_coordPath x l (y - x)
  have hend : pathEnd x p = y := by
    rw [pathEnd_coordPath, ← List.sum_toFinset _ hl, hl_fin]
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨(pathEdges x p).toFinset, ?_, fun τ ↦ ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup, length_pathEdges, length_coordPath,
      ← List.sum_toFinset _ hl, hl_fin]
    rfl
  · refine (passageTime_le_pathWeight hend).trans_eq ?_
    rw [pathWeight_eq_sum_pathEdges, List.sum_toFinset _ hnodup]

end MonotonePath

/-! ### Chernoff upper tail bound on passage times -/

section Chernoff

private theorem measureReal_finsetSum_ge_le {κ : Type*} (ν : Measure ℝ≥0)
    {s : ℝ} (hs : 0 ≤ s) (hint : Integrable (fun t : ℝ≥0 ↦ Real.exp (s * t)) ν)
    (E : Finset κ) (a : ℝ) :
    (Measure.infinitePi fun _ : κ ↦ ν).real {τ | a ≤ ∑ e ∈ E, (τ e : ℝ)} ≤
      Real.exp (-s * a) * (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) ^ E.card := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · rcases isEmpty_or_nonempty κ with hκ | hκ
    · rw [Finset.eq_empty_of_isEmpty E]
      have : ∀ _ : κ, IsProbabilityMeasure ν := hκ.elim
      simpa only [Finset.sum_empty, Finset.card_empty, pow_zero, mul_one, Pi.zero_apply,
        mgf_zero_fun, probReal_univ] using measure_ge_le_exp_mul_mgf
        (μ := Measure.infinitePi fun _ : κ ↦ ν) (X := 0) a hs (by simp)
    · rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure fun h ↦
        hν (h (Classical.arbitrary κ))]
      simp only [Measure.real_def, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero]
      exact mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) _)
  set P := Measure.infinitePi fun _ : κ ↦ ν
  let X : κ → (κ → ℝ≥0) → ℝ := fun e τ ↦ (τ e : ℝ)
  have hmeas : ∀ e, Measurable (X e) := fun e ↦
    measurable_coe_nnreal_real.comp (measurable_pi_apply e)
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (t : ℝ≥0) ↦ (t : ℝ)) fun _ ↦ measurable_coe_nnreal_real
  have hmp : ∀ e, MeasurePreserving (fun τ : κ → ℝ≥0 ↦ τ e) P ν :=
    fun e ↦ measurePreserving_eval_infinitePi (fun _ ↦ ν) e
  have hint_e : ∀ e ∈ E, Integrable (fun τ ↦ Real.exp (s * X e τ)) P :=
    fun e _ ↦ (hmp e).integrable_comp_of_integrable hint
  have hmgf_e : ∀ e, mgf (X e) P s = ∫ t : ℝ≥0, Real.exp (s * t) ∂ν := fun e ↦ by
    unfold mgf
    have hmap : P.map (fun τ ↦ τ e) = ν := (hmp e).map_eq
    rw [← hmap, integral_map (measurable_pi_apply e).aemeasurable
      (hmap.symm ▸ hint.aestronglyMeasurable)]
  have hmgf_sum : mgf (∑ e ∈ E, X e) P s = (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) ^ E.card := by
    rw [hindep.mgf_sum hmeas E]
    simp [hmgf_e]
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ e ∈ E, X e) (t := s) a hs
    (hindep.integrable_exp_mul_sum hmeas hint_e)
  simpa only [Finset.sum_apply, hmgf_sum] using hchernoff

private theorem sum_abs_coe_eq_natAbs {ι : Type*} [Fintype ι] (x : ι → ℤ) :
    ∑ i : ι, |(x i : ℝ)| = ((∑ i : ι, (x i).natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem sum_abs_sub_coe_eq_natAbs {ι : Type*} [Fintype ι] (x y : ι → ℤ) :
    ∑ i : ι, |(y i : ℝ) - x i| = ((∑ i : ι, (y i - x i).natAbs : ℕ) : ℝ) := by
  simpa only [Pi.sub_apply, Int.cast_sub] using sum_abs_coe_eq_natAbs (y - x)

private theorem one_le_integral_exp_mul (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) (hint : Integrable (fun t : ℝ≥0 ↦ Real.exp (s * t)) ν) :
    1 ≤ ∫ t : ℝ≥0, Real.exp (s * t) ∂ν := by
  have h1 : ∫ _ : ℝ≥0, (1 : ℝ) ∂ν = 1 := by simp
  rw [← h1]
  exact integral_mono (integrable_const 1) hint fun t ↦
    Real.one_le_exp (mul_nonneg hs t.coe_nonneg)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Chernoff upper tail bound for passage times.** Under i.i.d. edge weights of law `ν` with a
finite exponential moment at `s ≥ 0`, the probability that `passageTime τ x y ≥ a` is at most
`exp (-s * a) * (∫ t, exp (s * t) ∂ν) ^ ‖y - x‖₁`. -/
theorem measureReal_passageTime_ge_le (ν : Measure ℝ≥0) {s : ℝ} (hs : 0 ≤ s)
    (hint : Integrable (fun t : ℝ≥0 ↦ Real.exp (s * t)) ν) (x y : ι → ℤ) (a : ℝ) :
    (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν).real {τ | a ≤ (passageTime τ x y : ℝ)} ≤
      Real.exp (-s * a) * (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) ^ (∑ i, (y i - x i).natAbs) := by
  obtain ⟨E, hcard, hle⟩ := exists_finset_edges_passageTime_le x y
  have hsub : {τ : ι × (ι → ℤ) → ℝ≥0 | a ≤ (passageTime τ x y : ℝ)} ⊆
      {τ | a ≤ ∑ e ∈ E, (τ e : ℝ)} := fun τ hτ ↦
    (show a ≤ (passageTime τ x y : ℝ) from hτ).trans
      (by rw [← NNReal.coe_sum]; exact_mod_cast hle τ)
  calc (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν).real {τ | a ≤ (passageTime τ x y : ℝ)}
      ≤ (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν).real {τ | a ≤ ∑ e ∈ E, (τ e : ℝ)} :=
        measureReal_mono hsub
    _ ≤ Real.exp (-s * a) * (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) ^ E.card :=
        measureReal_finsetSum_ge_le ν hs hint E a
    _ = Real.exp (-s * a) * (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) ^ (∑ i, (y i - x i).natAbs) := by
        rw [hcard]

private theorem measure_passageTime_ge_le_exp (ν : Measure ℝ≥0)
    {s C ε : ℝ} (hs : 0 ≤ s) (hint : Integrable (fun t : ℝ≥0 ↦ Real.exp (s * t)) ν)
    {x y : ι → ℤ} (hxy : ∑ i, |(y i : ℝ) - x i| ≤ ε * ∑ i, |(x i : ℝ)|) :
    (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
        {τ | C * ε * ∑ i, |(x i : ℝ)| ≤ (passageTime τ x y : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-((s * C - Real.log (∫ t : ℝ≥0, Real.exp (s * t) ∂ν)) * ε) *
        (∑ i, (x i).natAbs : ℕ))) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · rcases isEmpty_or_nonempty ι with hι | hι
    · have : ∀ _ : ι × (ι → ℤ), IsProbabilityMeasure ν := fun e ↦ hι.elim e.fst
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, mul_zero,
        Real.exp_zero, ENNReal.ofReal_one] using prob_le_one
    · rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure fun h ↦
        hν (h (Classical.arbitrary ι, 0))]
      simp
  set M := ∫ t : ℝ≥0, Real.exp (s * t) ∂ν
  have hM1 : 1 ≤ M := one_le_integral_exp_mul ν hs hint
  have hpow : M ^ (∑ i, (y i - x i).natAbs) =
      Real.exp (((∑ i, (y i - x i).natAbs : ℕ) : ℝ) * Real.log M) := by
    rw [Real.exp_natCast_mul, Real.exp_log (zero_lt_one.trans_le hM1)]
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_passageTime_ge_le ν hs hint x y _).trans ?_)
  change Real.exp (-s * (C * ε * ∑ i, |(x i : ℝ)|)) * M ^ (∑ i, (y i - x i).natAbs) ≤ _
  rw [hpow, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [sum_abs_coe_eq_natAbs x] at hxy ⊢
  rw [sum_abs_sub_coe_eq_natAbs x y] at hxy
  have hmul := mul_le_mul_of_nonneg_right hxy (Real.log_nonneg hM1)
  linarith

end Chernoff

/-! ### Summability over near pairs -/

section Summability

private theorem ofReal_exp_neg_mul_sum_natAbs {ι : Type*} [Fintype ι] (α : ℝ) (x : ι → ℤ) :
    ENNReal.ofReal (Real.exp (-α * ((∑ i, (x i).natAbs : ℕ) : ℝ))) =
      ∏ i, (ENNReal.ofReal (Real.exp α))⁻¹ ^ (x i).natAbs := by
  have hprod : Real.exp (-α * ((∑ i, (x i).natAbs : ℕ) : ℝ)) =
      ∏ i, (Real.exp α)⁻¹ ^ (x i).natAbs := by
    rw [Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Real.exp_natCast_mul, Real.exp_neg]
  rw [hprod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (Real.exp_pos α)]

private theorem tsum_measure_near_ne_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure ℝ≥0) {s C ε : ℝ} (hs : 0 < s)
    (hint : Integrable (fun t : ℝ≥0 ↦ Real.exp (s * t)) ν)
    (hC : Real.log (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) / s < C) (hε : 0 < ε) :
    let β := {p : (ι → ℤ) × (ι → ℤ) // ∑ i, |(p.snd i : ℝ) - p.fst i| ≤ ε * ∑ i, |(p.fst i : ℝ)|}
    ∑' p : β, (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
        {τ | C * ε * ∑ i, |(p.val.fst i : ℝ)| ≤ (passageTime τ p.val.fst p.val.snd : ℝ)} ≠ ∞ := by
  intro β
  set δ := s * C - Real.log (∫ t : ℝ≥0, Real.exp (s * t) ∂ν)
  have hδ : 0 < δ := sub_pos.mpr ((div_lt_iff₀ hs).mp hC |>.trans_eq (mul_comm C s))
  set q₁ := ENNReal.ofReal (Real.exp (δ * ε / 2))
  set q₂ := ENNReal.ofReal (Real.exp (δ / 2))
  have hq₁ : 1 < q₁ := ENNReal.one_lt_ofReal.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hq₂ : 1 < q₂ := ENNReal.one_lt_ofReal.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  let f : β → (ι → ℤ) × (ι → ℤ) := fun p ↦ (p.val.fst, p.val.snd - p.val.fst)
  have hf : Function.Injective f := fun p₁ p₂ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Subtype.ext (Prod.ext h1 (by rw [← sub_add_cancel p₁.val.snd p₁.val.fst, h2, h1,
      sub_add_cancel]))
  have hterm (p : β) : (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
      {τ | C * ε * ∑ i, |(p.val.fst i : ℝ)| ≤ (passageTime τ p.val.fst p.val.snd : ℝ)} ≤
      (∏ i, q₁⁻¹ ^ ((f p).fst i).natAbs) * (∏ i, q₂⁻¹ ^ ((f p).snd i).natAbs) := by
    refine (measure_passageTime_ge_le_exp ν hs.le hint p.property (C := C)).trans ?_
    rw [← ofReal_exp_neg_mul_sum_natAbs, ← ofReal_exp_neg_mul_sum_natAbs,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hxy := p.property
    rw [sum_abs_sub_coe_eq_natAbs, sum_abs_coe_eq_natAbs] at hxy
    have hsub : ∑ i, ((p.val.snd - p.val.fst) i).natAbs = ∑ i, (p.val.snd i - p.val.fst i).natAbs :=
      rfl
    rw [hsub]
    nlinarith
  refine ne_of_lt ((tsum_le_tsum hterm).trans_lt ?_)
  refine (tsum_comp_le_tsum_of_injective hf
    (fun r : (ι → ℤ) × (ι → ℤ) ↦ (∏ i, q₁⁻¹ ^ (r.fst i).natAbs) *
      (∏ i, q₂⁻¹ ^ (r.snd i).natAbs))).trans_lt ?_
  rw [tsum_prod']
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top (ENNReal.tsum_prod_inv_pow_natAbs_lt_top hq₁)
    (ENNReal.tsum_prod_inv_pow_natAbs_lt_top hq₂)

end Summability

/-! ### Local passage-time bounds -/

section LocalBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exists_passageTime_le_of_near_of_nonpos (τ : ι × (ι → ℤ) → ℝ≥0) (C : ℝ)
    {ε : ℝ} (hε : ε ≤ 0) :
    ∃ R : ℝ, ∀ x y : ι → ℤ, R ≤ ∑ i, |(x i : ℝ)| →
      ∑ i, |(y i : ℝ) - x i| ≤ ε * ∑ i, |(x i : ℝ)| →
        (passageTime τ x y : ℝ) ≤ C * ε * ∑ i, |(x i : ℝ)| := by
  refine ⟨1, fun x y hx hxy ↦ ?_⟩
  rcases eq_or_lt_of_le hε with rfl | hε_neg
  · have hsum0 : ∑ i : ι, |(y i : ℝ) - x i| = 0 :=
      le_antisymm (by simpa using hxy) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at hsum0
    have heq : x = y := funext fun i ↦ by
      have hi : (y i : ℝ) - x i = 0 := abs_eq_zero.mp (hsum0 i (Finset.mem_univ i))
      exact_mod_cast (sub_eq_zero.mp hi).symm
    rw [heq, passageTime_self]
    simp
  · have hnonneg : 0 ≤ ∑ i : ι, |(y i : ℝ) - x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith

/-- **Local bound on passage times for fixed `ε`.** For i.i.d. edge weights of law `ν` with a
finite exponential moment at `s > 0`, and any `C > log (∫ t, exp (s * t) ∂ν) / s` and `ε : ℝ`,
almost surely there is `R` such that `T(x, y) ≤ C * ε * ‖x‖₁` for all `x, y` with `‖x‖₁ ≥ R` and
`‖y - x‖₁ ≤ ε * ‖x‖₁`. -/
theorem ae_exists_passageTime_le_of_near (ν : Measure ℝ≥0) {s C : ℝ} (hs : 0 < s)
    (hint : Integrable (fun t : ℝ≥0 ↦ Real.exp (s * t)) ν)
    (hC : Real.log (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) / s < C) (ε : ℝ) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν),
      ∃ R : ℝ, ∀ x y : ι → ℤ, R ≤ ∑ i, |(x i : ℝ)| →
        ∑ i, |(y i : ℝ) - x i| ≤ ε * ∑ i, |(x i : ℝ)| →
          (passageTime τ x y : ℝ) ≤ C * ε * ∑ i, |(x i : ℝ)| := by
  rcases le_or_gt ε 0 with hε | hε
  · exact .of_forall fun τ ↦ exists_passageTime_le_of_near_of_nonpos τ C hε
  let β := {p : (ι → ℤ) × (ι → ℤ) // ∑ i, |(p.snd i : ℝ) - p.fst i| ≤ ε * ∑ i, |(p.fst i : ℝ)|}
  let A : β → Set (ι × (ι → ℤ) → ℝ≥0) := fun p ↦
    {τ | C * ε * ∑ i, |(p.val.fst i : ℝ)| ≤ (passageTime τ p.val.fst p.val.snd : ℝ)}
  filter_upwards [ae_finite_setOfPred_mem (s := A) (tsum_measure_near_ne_top ν hs hint hC hε)]
    with τ hfin
  refine ⟨((hfin.toFinset.sup fun p ↦ ∑ i, (p.val.fst i).natAbs : ℕ) : ℝ) + 1,
    fun x y hx hxy ↦ ?_⟩
  let p : β := ⟨(x, y), hxy⟩
  have hnotmem : p ∉ hfin.toFinset := fun hmem ↦ by
    have hle : ∑ i, (x i).natAbs ≤ hfin.toFinset.sup fun q ↦ ∑ i, (q.val.fst i).natAbs :=
      Finset.le_sup (f := fun q : β ↦ ∑ i, (q.val.fst i).natAbs) hmem
    rw [sum_abs_coe_eq_natAbs] at hx
    have hle' : ((∑ i, (x i).natAbs : ℕ) : ℝ) ≤
        ((hfin.toFinset.sup fun q ↦ ∑ i, (q.val.fst i).natAbs : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  have hnotA : τ ∉ A p := by simpa [Set.Finite.mem_toFinset] using hnotmem
  exact le_of_not_ge (show ¬ (C * ε * ∑ i, |(x i : ℝ)| ≤ (passageTime τ x y : ℝ)) from hnotA)

/-- **Simultaneous local bound on passage times.** Under a finite exponential moment at `s > 0`,
for any `C > log (∫ t, exp (s * t) ∂ν) / s`, there is a single full-measure event on which, for
every `ε : ℝ`, there exists `R` such that `T(x, y) ≤ C * ε * ‖x‖₁` whenever `‖x‖₁ ≥ R` and
`‖y - x‖₁ ≤ ε * ‖x‖₁`. -/
theorem ae_forall_exists_passageTime_le_of_near (ν : Measure ℝ≥0) {s C : ℝ} (hs : 0 < s)
    (hint : Integrable (fun t : ℝ≥0 ↦ Real.exp (s * t)) ν)
    (hC : Real.log (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) / s < C) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν),
      ∀ ε : ℝ, ∃ R : ℝ, ∀ x y : ι → ℤ, R ≤ ∑ i, |(x i : ℝ)| →
        ∑ i, |(y i : ℝ) - x i| ≤ ε * ∑ i, |(x i : ℝ)| →
          (passageTime τ x y : ℝ) ≤ C * ε * ∑ i, |(x i : ℝ)| := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · rcases isEmpty_or_nonempty ι with hι | hι
    · exact .of_forall fun _ _ ↦ ⟨0, fun x y _ _ ↦ by
        rw [Subsingleton.elim x y, passageTime_self]; simp⟩
    · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
        (μ := fun _ : ι × (ι → ℤ) ↦ ν) fun h ↦ hν (h (Classical.arbitrary ι, 0))]
  set M := ∫ t : ℝ≥0, Real.exp (s * t) ∂ν
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (one_le_integral_exp_mul ν hs.le hint)
  let C' : ℝ := (Real.log M / s + C) / 2
  have hC'_lt : Real.log M / s < C' := by dsimp only [C']; linarith
  have hC'_pos : 0 < C' := lt_of_le_of_lt (div_nonneg hlogM hs.le) hC'_lt
  let r : ℝ := C / C'
  have hr_gt : 1 < r := (one_lt_div hC'_pos).mpr (by dsimp only [C']; linarith)
  have hae : ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν), ∀ m : ℤ,
      ∃ R : ℝ, ∀ x y : ι → ℤ, R ≤ ∑ i, |(x i : ℝ)| →
        ∑ i, |(y i : ℝ) - x i| ≤ r ^ m * ∑ i, |(x i : ℝ)| →
          (passageTime τ x y : ℝ) ≤ C' * r ^ m * ∑ i, |(x i : ℝ)| :=
    ae_all_iff.mpr fun m ↦ ae_exists_passageTime_le_of_near ν hs hint hC'_lt (r ^ m)
  filter_upwards [hae] with τ hτ ε
  rcases le_or_gt ε 0 with hε | hε
  · exact exists_passageTime_le_of_near_of_nonpos τ C hε
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ioc_zpow hε hr_gt
  obtain ⟨R, hR⟩ := hτ (n + 1)
  refine ⟨R, fun x y hx hxy ↦ ?_⟩
  have hsum_nonneg : 0 ≤ ∑ i : ι, |(x i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hr_le : r ^ (n + 1) ≤ r * ε := by
    rw [zpow_add_one₀ (zero_lt_one.trans hr_gt).ne', mul_comm]
    exact mul_le_mul_of_nonneg_left hn.le (zero_lt_one.trans hr_gt).le
  have hCr : C' * (r * ε) = C * ε := by
    dsimp only [r]
    rw [← mul_assoc, mul_div_cancel₀ _ hC'_pos.ne']
  calc (passageTime τ x y : ℝ)
      ≤ C' * r ^ (n + 1) * ∑ i, |(x i : ℝ)| :=
        hR x y hx (hxy.trans (mul_le_mul_of_nonneg_right hn' hsum_nonneg))
    _ ≤ C' * (r * ε) * ∑ i, |(x i : ℝ)| := by gcongr
    _ = C * ε * ∑ i, |(x i : ℝ)| := by rw [hCr]

/-- **Local bound on passage times.** Under an exponential moment there is a constant `C` such
that, for every `ε > 0`, almost surely `T(x, y) ≤ C * ε * ‖x‖₁` for all lattice points `x, y` with
`‖y - x‖₁ ≤ ε * ‖x‖₁` and `‖x‖₁` large. -/
theorem exists_passageTime_le_of_near (ν : Measure ℝ≥0)
    (hexp : ∃ s : ℝ, 0 < s ∧ Integrable (fun t : ℝ≥0 ↦ Real.exp (s * t)) ν) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν),
      ∃ R : ℝ, ∀ x y : ι → ℤ, R ≤ ∑ i, |(x i : ℝ)| →
        ∑ i, |(y i : ℝ) - x i| ≤ ε * ∑ i, |(x i : ℝ)| →
          (passageTime τ x y : ℝ) ≤ C * ε * ∑ i, |(x i : ℝ)| := by
  obtain ⟨s, hs, hint⟩ := hexp
  refine ⟨(1 + Real.log (∫ t : ℝ≥0, Real.exp (s * t) ∂ν)) / s, fun ε _ ↦ ?_⟩
  have hC : Real.log (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) / s <
      (1 + Real.log (∫ t : ℝ≥0, Real.exp (s * t) ∂ν)) / s := by
    rw [add_div]
    linarith [div_pos one_pos hs]
  exact ae_exists_passageTime_le_of_near ν hs hint hC ε

end LocalBound

/-! ### Sharpness examples -/

section Sharpness

/-- On `ℤ`, every path crossing from `≤ m` to `> m` uses the edge `(0, fun _ ↦ m)`. -/
private theorem weight_le_pathWeight_fin1 (τ : Fin 1 × (Fin 1 → ℤ) → ℝ≥0) (m : ℤ)
    (x : Fin 1 → ℤ) (p : List (Fin 1 × Bool)) (hx : x 0 ≤ m) (hy : m < pathEnd x p 0) :
    τ (0, fun _ ↦ m) ≤ pathWeight τ x p := by
  induction p generalizing x with
  | nil => simp at hy; omega
  | cons s p ih =>
    obtain ⟨i, b⟩ := s
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [pathWeight_cons]
    cases b
    · have hx' : (x + stepVec (0 : Fin 1) false) 0 ≤ m := by
        simp only [stepVec_false, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same]
        omega
      exact (ih _ hx' (by simpa [pathEnd_cons] using hy)).trans le_add_self
    · by_cases hxm : x 0 = m
      · have hxeq : x = fun _ ↦ m := funext fun j ↦ by rw [Subsingleton.elim j 0, hxm]
        simp [hxeq]
      · have hx' : (x + stepVec (0 : Fin 1) true) 0 ≤ m := by
          simp only [stepVec_true, Pi.add_apply, Pi.single_eq_same]
          omega
        exact (ih _ hx' (by simpa [pathEnd_cons] using hy)).trans le_add_self

private theorem weight_le_passageTime_fin1 (τ : Fin 1 × (Fin 1 → ℤ) → ℝ≥0) (m : ℤ) :
    τ (0, fun _ ↦ m) ≤ passageTime τ (fun _ ↦ m) (fun _ ↦ m + 1) :=
  le_passageTime τ (exists_pathEnd_eq _ _) fun p hp ↦
    weight_le_pathWeight_fin1 τ m _ p le_rfl (by rw [hp]; simp)

/-- Sharpness of `hC` and `hs` in `ae_forall_exists_passageTime_le_of_near`: for `ν = dirac 1`
on `ℤ`, `log (∫ t, exp (1 * t) ∂ν) / 1 = 1`, and the conclusion fails for `C = 1 / 2` (which also
shows `0 < s` cannot be dropped, since at `s = 0` we have `log 1 / 0 = 0 < 1 / 2`). -/
example :
    ¬ ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ Measure.dirac (1 : ℝ≥0)),
        ∃ R : ℝ, ∀ x y : Fin 1 → ℤ, R ≤ ∑ i, |(x i : ℝ)| →
          ∑ i, |(y i : ℝ) - x i| ≤ 1 * ∑ i, |(x i : ℝ)| →
            (passageTime τ x y : ℝ) ≤ (1 / 2 : ℝ) * 1 * ∑ i, |(x i : ℝ)| := by
  intro h
  rw [Measure.infinitePi_dirac, ae_dirac_eq, eventually_pure] at h
  obtain ⟨R, hR⟩ := h
  let n : ℕ := max 1 ⌈R⌉₊
  have hn1 : 1 ≤ n := le_max_left 1 _
  have hRn : R ≤ (n : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast le_max_right 1 ⌈R⌉₊)
  let x : Fin 1 → ℤ := fun _ ↦ (n : ℤ)
  let y : Fin 1 → ℤ := fun _ ↦ (2 * n : ℤ)
  have hx : ∑ i : Fin 1, |(x i : ℝ)| = (n : ℝ) := by simp [x]
  have hxy : ∑ i : Fin 1, |(y i : ℝ) - x i| = (n : ℝ) := by
    simp only [Fin.sum_univ_one, y, x, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    rw [show (2 : ℝ) * n - n = n by ring, abs_of_nonneg (Nat.cast_nonneg n)]
  have hbound := hR x y (by rw [hx]; exact hRn) (by rw [hx, hxy, one_mul])
  have hpt : passageTime (fun _ : Fin 1 × (Fin 1 → ℤ) ↦ (1 : ℝ≥0)) x y = n := by
    have htr := passageTime_translate (fun _ : Fin 1 × (Fin 1 → ℤ) ↦ (1 : ℝ≥0)) x 0
      (n • Pi.single 0 1)
    have htr_const : translateWeights x (fun _ : Fin 1 × (Fin 1 → ℤ) ↦ (1 : ℝ≥0)) = fun _ ↦ 1 := by
      funext e; simp
    have hadd : n • Pi.single (0 : Fin 1) (1 : ℤ) + x = y := by
      funext i; rw [Subsingleton.elim i 0]; simp [x, y, two_mul]
    rw [htr_const, zero_add, hadd, passageTime_const_zero_nsmul_single, mul_one] at htr
    exact htr.symm
  rw [hpt, NNReal.coe_natCast, hx] at hbound
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  linarith

/-- Heavy-tailed probability law on `ℝ≥0` putting mass `2^{-(k+1)}` at `2^k`. -/
private def heavyLaw : Measure ℝ≥0 :=
  Measure.sum fun k : ℕ ↦ ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ • Measure.dirac ((2 ^ k : ℕ) : ℝ≥0)

private instance : IsProbabilityMeasure heavyLaw := by
  refine ⟨?_⟩
  rw [heavyLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  simp_rw [ENNReal.inv_pow, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem lintegral_heavyLaw_eq_top : ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂heavyLaw = ∞ := by
  rw [heavyLaw, lintegral_sum_measure]
  have hterm (k : ℕ) :
      ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂(((2 : ℝ≥0∞) ^ (k + 1))⁻¹ • Measure.dirac ((2 ^ k : ℕ) : ℝ≥0)) =
        (2 : ℝ≥0∞)⁻¹ := by
    rw [lintegral_smul_measure, lintegral_dirac' _ measurable_coe_nnreal_ennreal,
      ENNReal.coe_natCast, smul_eq_mul, pow_succ',
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc, Nat.cast_pow,
      Nat.cast_ofNat, ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)),
      mul_one]
  simp_rw [hterm]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)

/-- Sharpness of `hexp` in `exists_passageTime_le_of_near`: for `heavyLaw` on `ℤ`, which is a
probability measure without an exponential moment (indeed with infinite mean), no constant `C`
satisfies the local passage-time bound at `ε = 1`. -/
example :
    ¬ ∃ C : ℝ, ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ heavyLaw),
        ∃ R : ℝ, ∀ x y : Fin 1 → ℤ, R ≤ ∑ i, |(x i : ℝ)| →
          ∑ i, |(y i : ℝ) - x i| ≤ 1 * ∑ i, |(x i : ℝ)| →
            (passageTime τ x y : ℝ) ≤ C * 1 * ∑ i, |(x i : ℝ)| := by
  rintro ⟨C, hC⟩
  set P := Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ heavyLaw
  let e : ℕ → Fin 1 × (Fin 1 → ℤ) := fun n ↦ (0, fun _ ↦ (n : ℤ))
  have he : Function.Injective e := fun n₁ n₂ h ↦ by
    have h0 := congrFun (congrArg Prod.snd h) 0
    dsimp only [e] at h0
    omega
  let X : ℕ → (Fin 1 × (Fin 1 → ℤ) → ℝ≥0) → ℝ := fun n τ ↦ (τ (e n) : ℝ)
  have hmeas (n : ℕ) : Measurable (X n) :=
    measurable_coe_nnreal_real.comp (measurable_pi_apply (e n))
  have hind : iIndepFun X P :=
    (iIndepFun_infinitePi (X := fun _ (t : ℝ≥0) ↦ (t : ℝ)) fun _ ↦
      measurable_coe_nnreal_real).precomp he
  have hmap (n : ℕ) : P.map (X n) = heavyLaw.map NNReal.toReal := by
    rw [show X n = NNReal.toReal ∘ fun τ ↦ τ (e n) from rfl,
      ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply (e n)),
      (measurePreserving_eval_infinitePi (fun _ ↦ heavyLaw) (e n)).map_eq]
  have hid (n : ℕ) : IdentDistrib (X n) (X 0) P P :=
    ⟨(hmeas n).aemeasurable, (hmeas 0).aemeasurable, (hmap n).trans (hmap 0).symm⟩
  have htop : ∫⁻ τ, ENNReal.ofReal (X 0 τ) ∂P = ∞ := by
    simpa only [X, ENNReal.ofReal_coe_nnreal, lintegral_heavyLaw_eq_top] using
      (measurePreserving_eval_infinitePi (fun _ ↦ heavyLaw) (e 0)).lintegral_comp
        measurable_coe_nnreal_ennreal
  obtain ⟨τ, ⟨R, hR⟩, hτ⟩ :=
    (hC.and (hind.ae_frequently_lt_div_of_lintegral_ofReal_eq_top hid htop)).exists
  obtain ⟨n, hnC, hnR⟩ := ((hτ C).and_eventually (eventually_ge_atTop (max 1 ⌈R⌉₊))).exists
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hnR
  have hRle : R ≤ (n : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast (le_max_right 1 _).trans hnR)
  let x : Fin 1 → ℤ := fun _ ↦ (n : ℤ)
  let y : Fin 1 → ℤ := fun _ ↦ ((n : ℤ) + 1)
  have hx : ∑ i : Fin 1, |(x i : ℝ)| = (n : ℝ) := by simp [x]
  have hxy : ∑ i : Fin 1, |(y i : ℝ) - x i| = 1 := by simp [x, y]
  have hbound := hR x y (by rw [hx]; exact hRle) (by rw [hx, hxy, one_mul]; exact_mod_cast hn1)
  have hpt : (τ (0, x) : ℝ) ≤ (passageTime τ x y : ℝ) := by
    exact_mod_cast weight_le_passageTime_fin1 τ (n : ℤ)
  rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega))] at hnC
  rw [hx] at hbound
  linarith

end Sharpness

end TauCeti.FirstPassage
