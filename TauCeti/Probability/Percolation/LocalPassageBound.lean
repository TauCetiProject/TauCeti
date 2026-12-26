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
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# First-passage percolation: local bound on passage times

For i.i.d. nonnegative edge weights on the lattice `ι → ℤ` (for finite `ι`, such as `ℤ^d` when
`ι = Fin d`) with law `ν` having an exponential moment `∫ t, exp (s * t) ∂ν < ∞` for some `s > 0`,
we prove a local upper bound on passage times between nearby sites at large distance from the
origin: for every constant `C > log (∫ t, exp (s * t) ∂ν) / s`, almost surely, for every `ε > 0`
there exists `R` such that `T(x, y) ≤ C * ε * ‖x‖₁` for all `x, y` with `‖x‖₁ ≥ R` and
`‖y - x‖₁ ≤ ε * ‖x‖₁`.

The proof avoids regularised passage times and instead applies Chernoff's bound along a single
coordinate-monotone lattice path from `x` to `y`, whose `‖y - x‖₁` edges are pairwise distinct, and
then sums the resulting exponential tail bounds over all pairs `(x, y)` via the first
Borel-Cantelli lemma for countable families.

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
  induction l with
  | nil => simp [coordPath]
  | cons i t _ => simp [coordPath, axisPath]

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

private theorem mem_pathEdges_replicate_true (x : ι → ℤ) (i : ι) (m : ℕ)
    {e : ι × (ι → ℤ)} (he : e ∈ pathEdges x (List.replicate m (i, true))) :
    e.fst = i ∧ x i ≤ e.snd i := by
  induction m generalizing x with
  | zero => simp [pathEdges] at he
  | succ m ih =>
    rw [List.replicate_succ, pathEdges, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨rfl, le_rfl⟩
    · obtain ⟨hfst, hle⟩ := ih (x + stepVec i true) he
      refine ⟨hfst, ?_⟩
      simp only [stepVec_true, Pi.add_apply, Pi.single_eq_same] at hle
      omega

private theorem nodup_pathEdges_replicate_true (x : ι → ℤ) (i : ι) (m : ℕ) :
    (pathEdges x (List.replicate m (i, true))).Nodup := by
  induction m generalizing x with
  | zero => simp [pathEdges]
  | succ m ih =>
    rw [List.replicate_succ, pathEdges, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih _⟩
    have hle := (mem_pathEdges_replicate_true _ i m hmem).right
    simp only [↓reduceIte, stepVec_true, Pi.add_apply, Pi.single_eq_same] at hle
    omega

private theorem mem_pathEdges_replicate_false (x : ι → ℤ) (i : ι) (m : ℕ)
    {e : ι × (ι → ℤ)} (he : e ∈ pathEdges x (List.replicate m (i, false))) :
    e.fst = i ∧ e.snd i < x i := by
  induction m generalizing x with
  | zero => simp [pathEdges] at he
  | succ m ih =>
    rw [List.replicate_succ, pathEdges, List.mem_cons] at he
    rcases he with rfl | he
    · refine ⟨rfl, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Pi.single_eq_same]
      omega
    · obtain ⟨hfst, hlt⟩ := ih (x + stepVec i false) he
      refine ⟨hfst, ?_⟩
      simp only [stepVec_false, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same] at hlt
      omega

private theorem nodup_pathEdges_replicate_false (x : ι → ℤ) (i : ι) (m : ℕ) :
    (pathEdges x (List.replicate m (i, false))).Nodup := by
  induction m generalizing x with
  | zero => simp [pathEdges]
  | succ m ih =>
    rw [List.replicate_succ, pathEdges, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih _⟩
    have hlt := (mem_pathEdges_replicate_false _ i m hmem).right
    simp only [Bool.false_eq_true, ↓reduceIte, stepVec_false, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.single_eq_same] at hlt
    omega

private theorem fst_eq_of_mem_pathEdges_axisPath (x : ι → ℤ) (i : ι) (k : ℤ)
    {e : ι × (ι → ℤ)} (he : e ∈ pathEdges x (axisPath i k)) : e.fst = i := by
  unfold axisPath at he
  by_cases hk : 0 ≤ k
  · simp only [hk, decide_true] at he
    exact (mem_pathEdges_replicate_true x i k.natAbs he).left
  · simp only [hk, decide_false] at he
    exact (mem_pathEdges_replicate_false x i k.natAbs he).left

private theorem nodup_pathEdges_axisPath (x : ι → ℤ) (i : ι) (k : ℤ) :
    (pathEdges x (axisPath i k)).Nodup := by
  unfold axisPath
  by_cases hk : 0 ≤ k
  · simp only [hk, decide_true]
    exact nodup_pathEdges_replicate_true x i k.natAbs
  · simp only [hk, decide_false]
    exact nodup_pathEdges_replicate_false x i k.natAbs

private theorem pathEnd_coordPath (x : ι → ℤ) (l : List ι) (v : ι → ℤ) :
    pathEnd x (coordPath l v) = x + (l.map fun i ↦ Pi.single i (v i)).sum := by
  induction l generalizing x with
  | nil => simp [coordPath]
  | cons i t ih =>
    rw [coordPath, List.flatMap_cons, pathEnd_append, pathEnd_axisPath, List.map_cons,
      List.sum_cons]
    exact (ih _).trans (add_assoc _ _ _)

private theorem fst_mem_of_mem_pathEdges_coordPath (x : ι → ℤ) (l : List ι) (v : ι → ℤ)
    {e : ι × (ι → ℤ)} (he : e ∈ pathEdges x (coordPath l v)) : e.fst ∈ l := by
  induction l generalizing x with
  | nil => simp [coordPath, pathEdges] at he
  | cons i t ih =>
    rw [coordPath, List.flatMap_cons, pathEdges_append, List.mem_append] at he
    rcases he with he | he
    · rw [fst_eq_of_mem_pathEdges_axisPath x i (v i) he]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem i (ih _ he)

private theorem nodup_pathEdges_coordPath (x : ι → ℤ) {l : List ι} (hl : l.Nodup) (v : ι → ℤ) :
    (pathEdges x (coordPath l v)).Nodup := by
  induction l generalizing x with
  | nil => simp [coordPath, pathEdges]
  | cons i t ih =>
    rw [List.nodup_cons] at hl
    rw [coordPath, List.flatMap_cons, pathEdges_append, List.nodup_append]
    refine ⟨nodup_pathEdges_axisPath x i (v i), ih _ hl.right, fun e he₁ e' he₂ hEq ↦ ?_⟩
    subst hEq
    have h₁ := fst_eq_of_mem_pathEdges_axisPath x i (v i) he₁
    have h₂ := fst_mem_of_mem_pathEdges_coordPath _ t v he₂
    rw [h₁] at h₂
    exact hl.left h₂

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
  have hnodup : (pathEdges x p).Nodup := nodup_pathEdges_coordPath x hl (y - x)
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

private theorem measureReal_finsetSum_ge_le {ι : Type*} (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) (hint : Integrable (fun t : ℝ≥0 ↦ Real.exp (s * t)) ν)
    (E : Finset (ι × (ι → ℤ))) (a : ℝ) :
    (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν).real {τ | a ≤ ∑ e ∈ E, (τ e : ℝ)} ≤
      Real.exp (-s * a) * (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) ^ E.card := by
  set P := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν
  let X : (ι × (ι → ℤ)) → (ι × (ι → ℤ) → ℝ≥0) → ℝ := fun e τ ↦ (τ e : ℝ)
  have hmeas : ∀ e, Measurable (X e) := fun e ↦
    measurable_coe_nnreal_real.comp (measurable_pi_apply e)
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (t : ℝ≥0) ↦ (t : ℝ)) fun _ ↦ measurable_coe_nnreal_real
  have hmp : ∀ e, MeasurePreserving (fun τ : ι × (ι → ℤ) → ℝ≥0 ↦ τ e) P ν :=
    fun e ↦ measurePreserving_eval_infinitePi (fun _ ↦ ν) e
  have hint_e : ∀ e ∈ E, Integrable (fun τ ↦ Real.exp (s * X e τ)) P :=
    fun e _ ↦ (hmp e).integrable_comp_of_integrable hint
  have hint_sum : Integrable (fun τ ↦ Real.exp (s * (∑ e ∈ E, X e) τ)) P :=
    hindep.integrable_exp_mul_sum hmeas hint_e
  have hmgf_e : ∀ e, mgf (X e) P s = ∫ t : ℝ≥0, Real.exp (s * t) ∂ν := fun e ↦ by
    unfold mgf
    have hmap : P.map (fun τ ↦ τ e) = ν := (hmp e).map_eq
    have hae : AEStronglyMeasurable (fun t : ℝ≥0 ↦ Real.exp (s * t)) (P.map fun τ ↦ τ e) :=
      hmap.symm ▸ hint.aestronglyMeasurable
    rw [← hmap, integral_map (measurable_pi_apply e).aemeasurable hae]
  have hmgf_sum : mgf (∑ e ∈ E, X e) P s = (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) ^ E.card := by
    rw [hindep.mgf_sum hmeas E]
    simp [hmgf_e]
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ e ∈ E, X e) (t := s) a hs hint_sum
  simpa only [Finset.sum_apply, hmgf_sum] using hchernoff

private theorem infinitePi_eq_zero_of_not_isProbabilityMeasure {ι : Type*} [Nonempty ι]
    {ν : Measure ℝ≥0} (hν : ¬ IsProbabilityMeasure ν) :
    (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) = 0 := by
  rw [Measure.infinitePi, dite_eq_right]
  intro hall
  exact hν (hall (Classical.arbitrary ι, 0))

private theorem sum_abs_coe_eq_natAbs {ι : Type*} [Fintype ι] (x : ι → ℤ) :
    ∑ i : ι, |(x i : ℝ)| = ((∑ i : ι, (x i).natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem sum_abs_sub_coe_eq_natAbs {ι : Type*} [Fintype ι] (x y : ι → ℤ) :
    ∑ i : ι, |(y i : ℝ) - x i| = ((∑ i : ι, (y i - x i).natAbs : ℕ) : ℝ) := by
  have h : ∀ i : ι, |(y i : ℝ) - x i| = |((y - x) i : ℝ)| := fun i ↦ by
    simp [Pi.sub_apply]
  simp_rw [h]
  exact sum_abs_coe_eq_natAbs (y - x)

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
  by_cases hν : IsProbabilityMeasure ν
  · obtain ⟨E, hcard, hle⟩ := exists_finset_edges_passageTime_le x y
    have hsub : {τ : ι × (ι → ℤ) → ℝ≥0 | a ≤ (passageTime τ x y : ℝ)} ⊆
        {τ | a ≤ ∑ e ∈ E, (τ e : ℝ)} := fun τ hτ ↦ by
      have hτ' : a ≤ (passageTime τ x y : ℝ) := hτ
      exact hτ'.trans (by rw [← NNReal.coe_sum]; exact_mod_cast hle τ)
    calc (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν).real {τ | a ≤ (passageTime τ x y : ℝ)}
        ≤ (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν).real {τ | a ≤ ∑ e ∈ E, (τ e : ℝ)} :=
          measureReal_mono hsub
      _ ≤ Real.exp (-s * a) * (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) ^ E.card :=
          measureReal_finsetSum_ge_le ν hs hint E a
      _ = Real.exp (-s * a) * (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) ^ (∑ i, (y i - x i).natAbs) := by
          rw [hcard]
  · rcases isEmpty_or_nonempty ι with hι | hι
    · have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp only [passageTime_self, NNReal.coe_zero, sub_self, Int.natAbs_zero,
        Finset.sum_const_zero, pow_zero, mul_one]
      by_cases ha : a ≤ 0
      · have : ∀ _ : ι × (ι → ℤ), IsProbabilityMeasure ν := fun e ↦ hι.elim e.fst
        have hle1 : (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν).real {_τ | a ≤ (0 : ℝ)} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real_def])
        exact hle1.trans (Real.one_le_exp (by nlinarith))
      · have hemp : {_τ : ι × (ι → ℤ) → ℝ≥0 | a ≤ (0 : ℝ)} = ∅ := by ext; simp [ha]
        rw [hemp, measureReal_empty]
        exact (Real.exp_pos _).le
    · rw [infinitePi_eq_zero_of_not_isProbabilityMeasure hν]
      simp only [Measure.real_def, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero]
      exact mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (integral_nonneg fun t ↦ (Real.exp_pos _).le) _)

private theorem measure_passageTime_ge_le_exp (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {s C ε : ℝ} (hs : 0 < s) (hint : Integrable (fun t : ℝ≥0 ↦ Real.exp (s * t)) ν)
    {x y : ι → ℤ} (hxy : ∑ i, |(y i : ℝ) - x i| ≤ ε * ∑ i, |(x i : ℝ)|) :
    (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
        {τ | C * ε * ∑ i, |(x i : ℝ)| ≤ (passageTime τ x y : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-((s * C - Real.log (∫ t : ℝ≥0, Real.exp (s * t) ∂ν)) * ε) *
        (∑ i, (x i).natAbs : ℕ))) := by
  set M := ∫ t : ℝ≥0, Real.exp (s * t) ∂ν
  have hM1 : 1 ≤ M := one_le_integral_exp_mul ν hs.le hint
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hpow : M ^ (∑ i, (y i - x i).natAbs) =
      Real.exp (((∑ i, (y i - x i).natAbs : ℕ) : ℝ) * Real.log M) := by
    rw [Real.exp_natCast_mul, Real.exp_log hMpos]
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (measureReal_passageTime_ge_le ν hs.le hint x y _).trans ?_
  change Real.exp (-s * (C * ε * ∑ i, |(x i : ℝ)|)) * M ^ (∑ i, (y i - x i).natAbs) ≤ _
  rw [hpow, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [sum_abs_coe_eq_natAbs x] at hxy ⊢
  rw [sum_abs_sub_coe_eq_natAbs x y] at hxy
  have hmul : ((∑ i, (y i - x i).natAbs : ℕ) : ℝ) * Real.log M ≤
      (ε * ((∑ i, (x i).natAbs : ℕ) : ℝ)) * Real.log M :=
    mul_le_mul_of_nonneg_right hxy hlogM
  linarith

end Chernoff

/-! ### Lattice point counting and summability -/

section LatticeCounting

private theorem poly_bound_mul_pow (d : ℕ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ((2 * n + 1 : ℕ) : ℝ) ^ d * ((2 * ⌊ε * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ d ≤
      (3 * (2 * ε + 1)) ^ d * ((n + 1 : ℕ) : ℝ) ^ (2 * d) := by
  have hfloor : (⌊ε * (n : ℝ)⌋₊ : ℝ) ≤ ε * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hε.le (Nat.cast_nonneg n))
  have h1 : ((2 * n + 1 : ℕ) : ℝ) ≤ 3 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : ((2 * ⌊ε * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (2 * ε + 1) * ((n + 1 : ℕ) : ℝ) := by
    have hεn : 0 ≤ 2 * ε := by linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    linarith [mul_nonneg hεn hn]
  have h3 : (0 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ ((2 * ⌊ε * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ (3 * ((n + 1 : ℕ) : ℝ)) ^ d := pow_nonneg (by positivity) d
  have hle : ((2 * n + 1 : ℕ) : ℝ) ^ d * ((2 * ⌊ε * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ d ≤
      (3 * ((n + 1 : ℕ) : ℝ)) ^ d * ((2 * ε + 1) * ((n + 1 : ℕ) : ℝ)) ^ d :=
    mul_le_mul (pow_le_pow_left₀ h3 h1 d) (pow_le_pow_left₀ h4 h2 d) (pow_nonneg h4 d) h5
  refine hle.trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, pow_mul, sq, mul_pow]
  ac_rfl

private theorem summable_poly_mul_geom (d : ℕ) {ε r : ℝ} (hε : 0 < ε) (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ) ^ d *
      ((2 * ⌊ε * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ d * r ^ n := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have hbase : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (2 * d) * r ^ (n + 1) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (2 * d) * r ^ n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one (2 * d) hnorm)
  have hdom : Summable fun n : ℕ ↦
      ((3 * (2 * ε + 1)) ^ d * r⁻¹) * (((n + 1 : ℕ) : ℝ) ^ (2 * d) * r ^ (n + 1)) :=
    hbase.mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (mul_nonneg
    (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hr0.le _))
    (fun n ↦ ?_) hdom
  have hrpow : r ^ n = r⁻¹ * r ^ (n + 1) := by
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
  rw [hrpow]
  have hmul := mul_le_mul_of_nonneg_right (poly_bound_mul_pow d hε n)
    (mul_nonneg (inv_nonneg.mpr hr0.le) (pow_nonneg hr0.le (n + 1)))
  refine hmul.trans_eq ?_
  rw [mul_assoc, mul_left_comm (((n + 1 : ℕ) : ℝ) ^ (2 * d)), ← mul_assoc]

private theorem summable_poly_mul_exp (d : ℕ) {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    Summable fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ) ^ d *
      ((2 * ⌊ε * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ d * Real.exp (-α * (n : ℝ)) := by
  refine (summable_poly_mul_geom d hε (Real.exp_pos (-α))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))).congr fun n ↦ ?_
  rw [← Real.exp_natCast_mul, mul_comm (n : ℝ) (-α)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `ℓ^∞` box `[-r, r]^ι` in `ι → ℤ`. -/
private def latticeBox (r : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(r : ℤ)) (r : ℤ)

private theorem card_latticeBox (r : ℕ) :
    (latticeBox (ι := ι) r).card = (2 * r + 1) ^ Fintype.card ι := by
  simp only [latticeBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
  congr 1
  omega

private theorem mem_latticeBox_of_sum_natAbs_le {x : ι → ℤ} {r : ℕ}
    (hx : ∑ i, (x i).natAbs ≤ r) : x ∈ latticeBox r := by
  rw [latticeBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hi : (x i).natAbs ≤ r :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hx
  omega

/-- Finite cover of pairs `(x, y)` with `‖x‖₁ ≤ n` and `‖y - x‖₁ ≤ r`. -/
private def nearBox (n r : ℕ) : Finset ((ι → ℤ) × (ι → ℤ)) :=
  (latticeBox n ×ˢ latticeBox r).image fun q ↦ (q.fst, q.fst + q.snd)

private theorem card_nearBox_le (n r : ℕ) :
    (nearBox (ι := ι) n r).card ≤ (2 * n + 1) ^ Fintype.card ι * (2 * r + 1) ^ Fintype.card ι := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, card_latticeBox, card_latticeBox]

private theorem mem_nearBox {x y : ι → ℤ} {n r : ℕ}
    (hx : ∑ i, (x i).natAbs ≤ n) (hxy : ∑ i, (y i - x i).natAbs ≤ r) :
    (x, y) ∈ nearBox n r := by
  rw [nearBox, Finset.mem_image]
  refine ⟨(x, y - x), Finset.mem_product.mpr ⟨mem_latticeBox_of_sum_natAbs_le hx,
    mem_latticeBox_of_sum_natAbs_le hxy⟩, ?_⟩
  ext i <;> simp

private theorem tsum_fiber_near_le (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {s C ε : ℝ} (hs : 0 < s) (hint : Integrable (fun t : ℝ≥0 ↦ Real.exp (s * t)) ν)
    (n : ℕ) :
    let β := {p : (ι → ℤ) × (ι → ℤ) // ∑ i, |(p.snd i : ℝ) - p.fst i| ≤ ε * ∑ i, |(p.fst i : ℝ)|}
    let g : β → ℕ := fun p ↦ ∑ i, (p.val.fst i).natAbs
    ∑' b : g ⁻¹' {n}, (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
        {τ | C * ε * ∑ i, |(b.val.val.fst i : ℝ)| ≤
          (passageTime τ b.val.val.fst b.val.val.snd : ℝ)} ≤
      ENNReal.ofReal (((2 * n + 1 : ℕ) : ℝ) ^ Fintype.card ι *
        ((2 * ⌊ε * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ Fintype.card ι *
        Real.exp (-((s * C - Real.log (∫ t : ℝ≥0, Real.exp (s * t) ∂ν)) * ε) * (n : ℝ))) := by
  intro β g
  set c := Real.exp (-((s * C - Real.log (∫ t : ℝ≥0, Real.exp (s * t) ∂ν)) * ε) * (n : ℝ))
  let φ : g ⁻¹' {n} → nearBox (ι := ι) n ⌊ε * (n : ℝ)⌋₊ := fun b ↦
    ⟨b.val.val, by
      have hn : ∑ i, (b.val.val.fst i).natAbs = n := b.property
      have hxy : ∑ i, (b.val.val.snd i - b.val.val.fst i).natAbs ≤ ⌊ε * (n : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        have hp := b.val.property
        rw [sum_abs_sub_coe_eq_natAbs, sum_abs_coe_eq_natAbs, hn] at hp
        exact hp
      exact mem_nearBox hn.le hxy⟩
  have hφ : Function.Injective φ := fun b₁ b₂ h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : nearBox (ι := ι) n ⌊ε * (n : ℝ)⌋₊ → _) h))
  let _ : Fintype (g ⁻¹' {n}) := Fintype.ofInjective φ hφ
  have hcard : Fintype.card (g ⁻¹' {n}) ≤
      (2 * n + 1) ^ Fintype.card ι * (2 * ⌊ε * (n : ℝ)⌋₊ + 1) ^ Fintype.card ι :=
    (Fintype.card_le_of_injective φ hφ).trans (by
      simpa only [Fintype.card_coe] using card_nearBox_le (ι := ι) n ⌊ε * (n : ℝ)⌋₊)
  calc ∑' b : g ⁻¹' {n}, (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
          {τ | C * ε * ∑ i, |(b.val.val.fst i : ℝ)| ≤
            (passageTime τ b.val.val.fst b.val.val.snd : ℝ)}
      ≤ ∑' _ : g ⁻¹' {n}, ENNReal.ofReal c := by
        refine tsum_le_tsum fun b ↦ ?_
        have hn : ∑ i, (b.val.val.fst i).natAbs = n := b.property
        simpa only [hn] using measure_passageTime_ge_le_exp ν hs hint b.val.property (C := C)
    _ = (Fintype.card (g ⁻¹' {n}) : ℝ≥0∞) * ENNReal.ofReal c := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (((2 * n + 1 : ℕ) : ℝ) ^ Fintype.card ι *
          ((2 * ⌊ε * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ Fintype.card ι * c) := by
        rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
        gcongr
        exact_mod_cast hcard

private theorem tsum_measure_near_ne_top (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {s C ε : ℝ} (hs : 0 < s) (hint : Integrable (fun t : ℝ≥0 ↦ Real.exp (s * t)) ν)
    (hC : Real.log (∫ t : ℝ≥0, Real.exp (s * t) ∂ν) / s < C) (hε : 0 < ε) :
    let β := {p : (ι → ℤ) × (ι → ℤ) // ∑ i, |(p.snd i : ℝ) - p.fst i| ≤ ε * ∑ i, |(p.fst i : ℝ)|}
    ∑' p : β, (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
        {τ | C * ε * ∑ i, |(p.val.fst i : ℝ)| ≤ (passageTime τ p.val.fst p.val.snd : ℝ)} ≠ ∞ := by
  intro β
  set δ := s * C - Real.log (∫ t : ℝ≥0, Real.exp (s * t) ∂ν)
  have hδ : 0 < δ := sub_pos.mpr ((div_lt_iff₀ hs).mp hC |>.trans_eq (mul_comm C s))
  let g : β → ℕ := fun p ↦ ∑ i, (p.val.fst i).natAbs
  rw [← tsum_fiberwise _ g]
  refine ne_of_lt ((tsum_le_tsum fun n ↦ tsum_fiber_near_le ν hs hint n).trans_lt ?_)
  have hsum := summable_poly_mul_exp (Fintype.card ι) hε (mul_pos hδ hε)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum]
  exact ENNReal.ofReal_lt_top

end LatticeCounting

/-! ### Local passage-time bounds -/

section LocalBound

private theorem exists_zpow_between {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) :
    ∃ m : ℤ, ε ≤ r ^ m ∧ r ^ m ≤ r * ε := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hlogr : 0 < Real.log r := Real.log_pos hr
  let m : ℤ := ⌈Real.log ε / Real.log r⌉
  have hrpow : r ^ m = Real.exp ((m : ℝ) * Real.log r) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hr_pos, mul_comm]
  refine ⟨m, ?_, ?_⟩
  · have hle : Real.log ε ≤ (m : ℝ) * Real.log r := (div_le_iff₀ hlogr).mp (Int.le_ceil _)
    calc ε = Real.exp (Real.log ε) := (Real.exp_log hε).symm
      _ ≤ Real.exp ((m : ℝ) * Real.log r) := Real.exp_le_exp.mpr hle
      _ = r ^ m := hrpow.symm
  · have hlt : (m : ℝ) < Real.log ε / Real.log r + 1 := Int.ceil_lt_add_one _
    have hmul : (m : ℝ) * Real.log r < Real.log (r * ε) := by
      rw [Real.log_mul hr_pos.ne' hε.ne']
      have h := (mul_lt_mul_iff_left₀ hlogr).mpr hlt
      rw [add_mul, div_mul_cancel₀ _ hlogr.ne', one_mul, add_comm] at h
      exact h
    calc r ^ m = Real.exp ((m : ℝ) * Real.log r) := hrpow
      _ ≤ Real.exp (Real.log (r * ε)) := (Real.exp_lt_exp.mpr hmul).le
      _ = r * ε := Real.exp_log (mul_pos hr_pos hε)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exists_passageTime_le_of_near_of_nonpos (τ : ι × (ι → ℤ) → ℝ≥0) (C : ℝ)
    {ε : ℝ} (hε : ε ≤ 0) :
    ∃ R : ℝ, ∀ x y : ι → ℤ, R ≤ ∑ i, |(x i : ℝ)| →
      ∑ i, |(y i : ℝ) - x i| ≤ ε * ∑ i, |(x i : ℝ)| →
        (passageTime τ x y : ℝ) ≤ C * ε * ∑ i, |(x i : ℝ)| := by
  refine ⟨1, fun x y hx hxy ↦ ?_⟩
  rcases eq_or_lt_of_le hε with rfl | hε_neg
  · have h0 : ∀ i : ι, |(y i : ℝ) - x i| = 0 := fun i ↦
      le_antisymm ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
        (by simpa using hxy)) (abs_nonneg _)
    have heq : x = y := funext fun i ↦ by
      have hi : (y i : ℝ) - x i = 0 := abs_eq_zero.mp (h0 i)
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
  by_cases hν : IsProbabilityMeasure ν
  swap
  · rcases isEmpty_or_nonempty ι with hι | hι
    · exact .of_forall fun _ ↦ ⟨0, fun x y _ _ ↦ by
        rw [Subsingleton.elim x y, passageTime_self]
        simp⟩
    · simp [infinitePi_eq_zero_of_not_isProbabilityMeasure hν]
  let β := {p : (ι → ℤ) × (ι → ℤ) // ∑ i, |(p.snd i : ℝ) - p.fst i| ≤ ε * ∑ i, |(p.fst i : ℝ)|}
  let A : β → Set (ι × (ι → ℤ) → ℝ≥0) := fun p ↦
    {τ | C * ε * ∑ i, |(p.val.fst i : ℝ)| ≤ (passageTime τ p.val.fst p.val.snd : ℝ)}
  have hbc : (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) (limsup A cofinite) = 0 :=
    measure_limsup_cofinite_eq_zero (tsum_measure_near_ne_top ν hs hint hC hε)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbc] with τ hτ
  obtain ⟨S, hSfin, hS⟩ : ∃ S : Set β, Sᶜ.Finite ∧ ∀ p ∈ S, τ ∉ A p := by
    simpa [limsup_eq_iInf_iSup, mem_cofinite] using hτ
  have hfin : {p : β | τ ∈ A p}.Finite := hSfin.subset fun p hp hmem ↦ hS p hmem hp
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
    · simp [infinitePi_eq_zero_of_not_isProbabilityMeasure hν]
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
  obtain ⟨m, hε_le, hr_le⟩ := exists_zpow_between hr_gt hε
  obtain ⟨R, hR⟩ := hτ m
  refine ⟨R, fun x y hx hxy ↦ ?_⟩
  have hsum_nonneg : 0 ≤ ∑ i : ι, |(x i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hxy' : ∑ i, |(y i : ℝ) - x i| ≤ r ^ m * ∑ i, |(x i : ℝ)| :=
    hxy.trans (mul_le_mul_of_nonneg_right hε_le hsum_nonneg)
  refine (hR x y hx hxy').trans ?_
  have hCr : C' * (r * ε) = C * ε := by
    dsimp only [r]
    rw [← mul_assoc, mul_div_cancel₀ _ hC'_pos.ne']
  calc C' * r ^ m * ∑ i, |(x i : ℝ)|
      ≤ C' * (r * ε) * ∑ i, |(x i : ℝ)| := by gcongr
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
  filter_upwards [ae_forall_exists_passageTime_le_of_near ν hs hint hC] with τ hτ
  exact hτ ε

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
  rw [Measure.infinitePi_dirac (fun _ ↦ (1 : ℝ≥0))] at h
  have hae_eq : ∀ᵐ τ ∂(Measure.dirac fun _ : Fin 1 × (Fin 1 → ℤ) ↦ (1 : ℝ≥0)),
      τ = fun _ ↦ 1 :=
    (ae_all_iff.mpr fun e ↦
      (ae_dirac_iff ((measurable_pi_apply e) (measurableSet_singleton 1))).mpr rfl).mono
      fun _ hτ ↦ funext hτ
  obtain ⟨_, ⟨R, hR⟩, rfl⟩ := (h.and hae_eq).exists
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
  have hterm : ∀ k : ℕ, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
    rw [pow_succ', ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ENNReal.inv_pow]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [← ENNReal.add_halves 1]
    simp
  rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private theorem heavyLaw_tail_ge (M n : ℕ) (hM : 0 < M) (hn : 0 < n) :
    ((4 * M * n : ℕ) : ℝ≥0∞)⁻¹ ≤ heavyLaw {t : ℝ≥0 | ((M * n : ℕ) : ℝ) < (t : ℝ)} := by
  let k : ℕ := Nat.log 2 (M * n) + 1
  have hlt : M * n < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) (M * n)
  have hle : 2 ^ (Nat.log 2 (M * n)) ≤ M * n := Nat.pow_log_le_self 2 (Nat.mul_pos hM hn).ne'
  have hmeas : MeasurableSet {t : ℝ≥0 | ((M * n : ℕ) : ℝ) < (t : ℝ)} :=
    measurableSet_lt measurable_const measurable_coe_nnreal_real
  rw [heavyLaw, Measure.sum_apply _ hmeas]
  refine le_trans ?_ (le_tsum (f := fun j ↦ (((2 : ℝ≥0∞) ^ (j + 1))⁻¹ •
    Measure.dirac ((2 ^ j : ℕ) : ℝ≥0)) {t : ℝ≥0 | ((M * n : ℕ) : ℝ) < (t : ℝ)}) k)
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas, Set.indicator_apply,
    Set.mem_ofPred_eq, NNReal.coe_natCast, Nat.cast_lt.mpr hlt, ↓reduceIte, Pi.one_apply, mul_one]
  refine ENNReal.inv_le_inv.mpr ?_
  have hpow : 2 ^ (k + 1) ≤ 4 * M * n := by
    calc 2 ^ (k + 1) = 4 * 2 ^ Nat.log 2 (M * n) := by dsimp only [k]; rw [pow_add]; ring
      _ ≤ 4 * (M * n) := Nat.mul_le_mul_left 4 hle
      _ = 4 * M * n := by ring
  exact_mod_cast hpow

private theorem tsum_natCast_inv_eq_top : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = ∞ := by
  by_contra hne
  have hreal : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ :=
    (ENNReal.summable_toReal hne).congr fun n ↦ by rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hreal)

private theorem ae_limsup_heavyLaw_edges (M : ℕ) (hM : 0 < M) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ heavyLaw),
      ∀ N : ℕ, ∃ n ≥ N, ((M * (n + 1) : ℕ) : ℝ) < (τ (0, fun _ ↦ ((n + 1 : ℕ) : ℤ)) : ℝ) := by
  set P := Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ heavyLaw
  let e : ℕ → Fin 1 × (Fin 1 → ℤ) := fun n ↦ (0, fun _ ↦ ((n + 1 : ℕ) : ℤ))
  have he : Function.Injective e := fun n₁ n₂ h ↦ by
    have h0 := congrFun (congrArg Prod.snd h) 0
    dsimp only [e] at h0
    omega
  let s : ℕ → Set (Fin 1 × (Fin 1 → ℤ) → ℝ≥0) := fun n ↦
    (fun τ ↦ τ (e n)) ⁻¹' {t : ℝ≥0 | ((M * (n + 1) : ℕ) : ℝ) < (t : ℝ)}
  have hmeas_t (n : ℕ) : MeasurableSet {t : ℝ≥0 | ((M * (n + 1) : ℕ) : ℝ) < (t : ℝ)} :=
    measurableSet_lt measurable_const measurable_coe_nnreal_real
  have hmeas : ∀ n, MeasurableSet (s n) := fun n ↦ (measurable_pi_apply (e n)) (hmeas_t n)
  have hind' : iIndepFun (fun n (τ : Fin 1 × (Fin 1 → ℤ) → ℝ≥0) ↦ τ (e n)) P :=
    (iIndepFun_infinitePi (X := fun _ (t : ℝ≥0) ↦ t) fun _ ↦ measurable_id).precomp he
  have hind : iIndepSet s P := (iIndepSet_iff_meas_biInter hmeas).mpr fun S ↦
    hind'.measure_inter_preimage_eq_mul S fun i _ ↦ hmeas_t i
  have hsum : ∑' n : ℕ, P (s n) = ∞ := by
    have hterm (n : ℕ) : ((4 * M : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ P (s n) := by
      have hmp := measurePreserving_eval_infinitePi (fun _ : Fin 1 × (Fin 1 → ℤ) ↦ heavyLaw) (e n)
      rw [show P (s n) = heavyLaw {t : ℝ≥0 | ((M * (n + 1) : ℕ) : ℝ) < (t : ℝ)} from
        hmp.measure_preimage (hmeas_t n).nullMeasurableSet]
      refine (le_of_eq ?_).trans (heavyLaw_tail_ge M (n + 1) hM (Nat.succ_pos n))
      rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
        ← Nat.cast_mul]
    have hge := tsum_le_tsum hterm
    rw [ENNReal.tsum_mul_left, tsum_natCast_inv_eq_top,
      ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (4 * M)))] at hge
    exact top_unique hge
  have hlim : P (limsup s atTop) = 1 := measure_limsup_eq_one hmeas hind hsum
  have hlim_meas : MeasurableSet (limsup s atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      hmeas _
  have hae : ∀ᵐ τ ∂P, τ ∈ limsup s atTop :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hlim_meas).mpr hlim)
  filter_upwards [hae] with τ hτ N
  rw [limsup_eq_iInf_iSup_of_nat] at hτ
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    exists_prop] at hτ
  simpa only [s, e, Set.mem_preimage, Set.mem_ofPred_eq] using hτ N

/-- Sharpness of `hexp` in `exists_passageTime_le_of_near`: for `heavyLaw` on `ℤ`, which is a
probability measure without an exponential moment (indeed with infinite mean), no constant `C`
satisfies the local passage-time bound at `ε = 1`. -/
example :
    ¬ ∃ C : ℝ, ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ heavyLaw),
        ∃ R : ℝ, ∀ x y : Fin 1 → ℤ, R ≤ ∑ i, |(x i : ℝ)| →
          ∑ i, |(y i : ℝ) - x i| ≤ 1 * ∑ i, |(x i : ℝ)| →
            (passageTime τ x y : ℝ) ≤ C * 1 * ∑ i, |(x i : ℝ)| := by
  rintro ⟨C, hC⟩
  let M : ℕ := max 1 ⌈C⌉₊
  have hM : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hCM : C ≤ (M : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_max_right 1 ⌈C⌉₊)
  obtain ⟨τ, ⟨R, hR⟩, hτ⟩ := (hC.and (ae_limsup_heavyLaw_edges M hM)).exists
  obtain ⟨n, hnR, hτn⟩ := hτ ⌈max R 0⌉₊
  have hRle : R ≤ ((n + 1 : ℕ) : ℝ) := by
    have h1 : R ≤ (⌈max R 0⌉₊ : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
    have h2 : (⌈max R 0⌉₊ : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hnR.trans (Nat.le_succ n)
    exact h1.trans h2
  let x : Fin 1 → ℤ := fun _ ↦ ((n + 1 : ℕ) : ℤ)
  let y : Fin 1 → ℤ := fun _ ↦ (((n + 1 : ℕ) : ℤ) + 1)
  have hx : ∑ i : Fin 1, |(x i : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
    simp only [Fin.sum_univ_one, x, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
  have hxy : ∑ i : Fin 1, |(y i : ℝ) - x i| = 1 := by simp [x, y]
  have hbound := hR x y (by rw [hx]; exact hRle) (by
    rw [hx, hxy, one_mul]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hpt : (τ (0, x) : ℝ) ≤ (passageTime τ x y : ℝ) := by
    exact_mod_cast weight_le_passageTime_fin1 τ ((n + 1 : ℕ) : ℤ)
  rw [hx] at hbound
  rw [Nat.cast_mul] at hτn
  nlinarith [Nat.cast_nonneg (α := ℝ) (n + 1)]

end Sharpness

end TauCeti.FirstPassage
