/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BranchingRandomWalk.BranchingProperty
public import TauCeti.Probability.BranchingRandomWalk.Intensity
import TauCeti.Topology.Algebra.InfiniteSum.List

/-!
# Harmonic path weights of a branching random walk and the conditional sum rule

A *path weight* assigns to each finite path of positions `x = (x₀, …, xₙ)` a weight
`H n x ∈ [0, ∞]`. It is *harmonic* for the offspring intensity `λ` of a family law `L` when, for
every path `x` from zero, appending one more displacement `d` and integrating against `λ` gives
back the weight of `x`:

`∫ H (n + 1) (x₀, …, xₙ, xₙ + d) λ(dd) = H n x`.

Weighting each particle `u` of a branching random walk by `H(u) = H |u| (path of u)`, harmonicity
is the statement that, on average, the children of a particle carry the weight of their parent.
Weights may vanish, and histories of weight zero are allowed: no division by the weight occurs.
The exponential weights `wₙ(x) = e^{-tx} / m(t)ⁿ` at an admissible parameter are harmonic
(`TauCeti.BranchingRandomWalk.isHarmonicWeight_weight`).

The main result is the *conditional sum rule*
(`TauCeti.BranchingRandomWalk.IsHarmonicWeight.setLIntegral_tsum_generation_append`): for an
address `u` and a depth `m ≥ |u|`, on every event `A` of the families strictly below depth `|u|`,
the expected total weight of the descendants of `u` at depth `m` is the expected weight of `u`,

`∫_A ∑_{|uv| = m, uv present} H(uv) dP = ∫_{A ∩ {u present}} H(u) dP`.

It follows from one step
(`TauCeti.BranchingRandomWalk.IsHarmonicWeight.setLIntegral_tsum_generation_append_singleton`),
which combines the branching property at a generation with Campbell's formula for the family at
`u`, by induction on the depth. Summing over `u` shows that the total weights
`Mₙ = ∫ H n dπₙ` of the generations, where `πₙ` is the path measure, have the same integral on
every event of the families below depth `n` at every later depth
(`TauCeti.BranchingRandomWalk.IsHarmonicWeight.setLIntegral_lintegral_pathMeasure`); in
particular `E[Mₙ] = H 0 0` for every `n`. These identities are what make the weighted generation
sums a martingale and what give the measure change along a distinguished ray (the spine) unit mass
and consistency.

## Main definitions

* `TauCeti.BranchingRandomWalk.IsHarmonicWeight L H`: the path weight `H` is harmonic for the
  offspring intensity of `L`.

## Main statements

* `TauCeti.BranchingRandomWalk.isHarmonicWeight_weight`: the exponential weights are harmonic at
  an admissible parameter.
* `TauCeti.BranchingRandomWalk.IsHarmonicWeight.setLIntegral_tsum_generation_append_singleton`:
  the children of a particle carry, on average, its weight.
* `TauCeti.BranchingRandomWalk.IsHarmonicWeight.setLIntegral_tsum_generation_append`: the
  conditional sum rule for the descendants of a particle at any later depth, and
  `TauCeti.BranchingRandomWalk.IsHarmonicWeight.tsum_indicator_setLIntegral_generation`: the same
  rule with the descendants described by their prefix.
* `TauCeti.BranchingRandomWalk.IsHarmonicWeight.setLIntegral_lintegral_pathMeasure`,
  `TauCeti.BranchingRandomWalk.IsHarmonicWeight.lintegral_lintegral_pathMeasure`: the total
  weights of the generations have the same integrals on the events of the past, and mean `H 0 0`.

## References

* J. D. Biggins and A. E. Kyprianou, *Measure change in multitype branching*, Adv. in Appl.
  Probab. 36 (2004), §§12 and 14 (mean-harmonic functions of the ancestral path and the
  associated measure change).
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti.BranchingRandomWalk

variable {L : Measure Family} {H : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ≥0∞}

/-! ### Harmonic path weights -/

/-- A path weight `H`, giving each path of `n + 1` positions a weight `H n x ∈ [0, ∞]`, is
*harmonic* for the offspring intensity of `L` when, for every path `x` from zero, the weight of
`x` extended by one more displacement, integrated against the offspring intensity, is the weight
of `x`. -/
def IsHarmonicWeight (L : Measure Family) (H : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → ℝ), x 0 = 0 →
    ∫⁻ d, H (n + 1) (Fin.snoc x (x (Fin.last n) + d)) ∂intensity L = H n x

theorem isHarmonicWeight_iff :
    IsHarmonicWeight L H ↔ ∀ (n : ℕ) (x : Fin (n + 1) → ℝ), x 0 = 0 →
      ∫⁻ d, H (n + 1) (Fin.snoc x (x (Fin.last n) + d)) ∂intensity L = H n x :=
  Iff.rfl

/-- The harmonicity identity at a path from zero. -/
theorem IsHarmonicWeight.lintegral_snoc (hH : IsHarmonicWeight L H) {n : ℕ}
    {x : Fin (n + 1) → ℝ} (hx : x 0 = 0) :
    ∫⁻ d, H (n + 1) (Fin.snoc x (x (Fin.last n) + d)) ∂intensity L = H n x :=
  hH n x hx

/-- At an admissible parameter `t`, the exponential weight `wₙ(xₙ) = e^{-t xₙ} / m(t)ⁿ` of the
endpoint of a path is a harmonic path weight. -/
theorem isHarmonicWeight_weight {t : ℝ} (ht : Admissible L t) :
    IsHarmonicWeight L fun n x ↦ weight L t n (x (Fin.last n)) := by
  intro n x _
  simp only [Fin.snoc_last]
  have hw (d : ℝ) : weight L t (n + 1) (x (Fin.last n) + d) =
      weight L t n (x (Fin.last n)) * weight L t 1 d := weight_add t n 1 _ d
  have hw1 : ∫⁻ d, weight L t 1 d ∂intensity L = 1 := by
    simp only [weight_def, pow_one, div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 ht.laplace_ne_zero), ← laplace_def,
      ENNReal.mul_inv_cancel ht.laplace_ne_zero ht.laplace_ne_top]
  simp_rw [hw]
  rw [lintegral_const_mul _ (measurable_weight t 1), hw1, mul_one]

/-! ### The conditional sum rule -/

/-- The sum over the children of `w` of their weights, as a sum over the slots of the family at
`w`, when `w` is present at depth `n`. -/
private theorem tsum_indicator_generation_append_singleton {n : ℕ} (ω : Environment)
    {w : Address} (hw : w.length = n) :
    ∑' i, (generation (n + 1) ω).indicator (fun v ↦ H (n + 1) (path (n + 1) ω v)) (w ++ [i]) =
      {ω | Present ω w}.indicator (fun ω ↦ ∑' i, (ω w i).elim 0
        fun d ↦ H (n + 1) (Fin.snoc (path n ω w) (path n ω w (Fin.last n) + d))) ω := by
  -- Child `0` is never present, and child `i + 1` is present exactly when slot `i` is occupied.
  rw [tsum_eq_zero_add' CompleteLattice.summable, indicator_of_notMem (by simp), zero_add]
  by_cases hp : Present ω w
  · rw [indicator_of_mem (show ω ∈ {ω | Present ω w} from hp)]
    refine tsum_congr fun i ↦ ?_
    cases h : ω w i <;>
      simp [hw, hp, h, path_succ_append_singleton ω hw, path_apply_last ω hw]
  · rw [indicator_of_notMem (show ω ∉ {ω | Present ω w} from hp)]
    refine tsum_eq_zero_iff.2 fun i ↦ ?_
    simp [hp]

/-- **One step of the conditional sum rule.** For a particle `w` of depth `n` and an event `A` of
the families strictly below depth `n`, the expected total weight on `A` of the children of `w` is
the expected weight of `w` on `A`. -/
theorem IsHarmonicWeight.setLIntegral_tsum_generation_append_singleton
    (hH : IsHarmonicWeight L H) {n : ℕ} (hHm : Measurable (H (n + 1))) {w : Address}
    (hw : w.length = n) {A : Set Environment} (hA : MeasurableSet[familyFiltration n] A) :
    ∫⁻ ω in A, ∑' i, (generation (n + 1) ω).indicator
        (fun v ↦ H (n + 1) (path (n + 1) ω v)) (w ++ [i]) ∂fieldLaw L =
      ∫⁻ ω in A ∩ {ω | Present ω w}, H n (path n ω w) ∂fieldLaw L := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  let G : (Fin (n + 1) → ℝ) → ℝ → ℝ≥0∞ := fun x d ↦ H (n + 1) (Fin.snoc x (x (Fin.last n) + d))
  have hG : Measurable (uncurry G) := by fun_prop
  have hp : MeasurableSet[familyFiltration n] {ω | Present ω w} :=
    measurableSet_present_familyFiltration hw.le
  have hAp : MeasurableSet (A ∩ {ω | Present ω w}) := familyFiltration.le n _ (hA.inter hp)
  -- Integrating the family at `w` first, Campbell's formula gives the weight of `w`.
  have hinner (x : Fin (n + 1) → ℝ) (hx : x 0 = 0) :
      ∫⁻ ω', ∑' i, (ω' [] i).elim 0 (G x) ∂fieldLaw L = H n x := by
    have hm : Measurable fun f : Family ↦ ∑' i, (f i).elim 0 (G x) :=
      (measurable_tsum_elim hG).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_map (f := fun f : Family ↦ ∑' i, (f i).elim 0 (G x)) hm
      (measurable_pi_apply []), fieldLaw_map_eval]
    rw [← hH.lintegral_snoc hx, lintegral_intensity (by fun_prop)]
  have hcomp := setLIntegral_comp_subtree L (hA.inter hp)
    (measurable_path_familyFiltration hw.le n) hw
    (F := fun x ω' ↦ ∑' i, (ω' [] i).elim 0 (G x))
    ((measurable_tsum_elim hG).comp (measurable_fst.prodMk
      ((measurable_pi_apply []).comp measurable_snd)))
  simp only [subtree_apply, List.append_nil] at hcomp
  simp_rw [tsum_indicator_generation_append_singleton _ hw]
  rw [setLIntegral_indicator (measurableSet_present w), inter_comm]
  exact hcomp.trans (setLIntegral_congr_fun hAp fun ω _ ↦ hinner _ (path_apply_zero n ω w))

/-- **The conditional sum rule.** For an address `u`, a depth `m ≥ |u|` and an event `A` of the
families strictly below depth `|u|`, the expected total weight on `A` of the descendants `uv` of
`u` in generation `m` is the expected weight of `u` on `A`. -/
theorem IsHarmonicWeight.setLIntegral_tsum_generation_append (hH : IsHarmonicWeight L H)
    (hHm : ∀ n, Measurable (H n))
    {u : Address} {m : ℕ} (hm : u.length ≤ m) {A : Set Environment}
    (hA : MeasurableSet[familyFiltration u.length] A) :
    ∫⁻ ω in A, ∑' v, (generation m ω).indicator (fun v ↦ H m (path m ω v)) (u ++ v) ∂fieldLaw L =
      ∫⁻ ω in A ∩ {ω | Present ω u}, H u.length (path u.length ω u) ∂fieldLaw L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero =>
    -- Only `v = []` has the right length.
    have h (ω : Environment) :
        ∑' v, (generation u.length ω).indicator (fun v ↦ H u.length (path u.length ω v)) (u ++ v)
          = {ω | Present ω u}.indicator (fun ω ↦ H u.length (path u.length ω u)) ω := by
      rw [tsum_eq_single [] fun v hv ↦ indicator_of_notMem
          (fun h ↦ hv (by simpa using (mem_generation.1 h).1)) _,
        List.append_nil, indicator_generation_eq_indicator_present _ ω rfl]
    simp_rw [Nat.add_zero, h]
    rw [setLIntegral_indicator (measurableSet_present u), inter_comm]
  | succ k ih =>
    rw [← Nat.add_assoc]
    -- Split each descendant at depth `|u| + k + 1` into its parent `u ++ v` and its last letter,
    -- apply the one-step rule at each parent of depth `|u| + k`, then the induction hypothesis.
    have hsplit (ω : Environment) := tsum_append_eq_tsum_tsum_append_singleton u
      (f := (generation (u.length + k + 1) ω).indicator
        fun v ↦ H _ (path (u.length + k + 1) ω v))
      (indicator_of_notMem (by simp only [mem_generation, not_and]; omega) _)
    have hle : familyFiltration u.length ≤ familyFiltration (u.length + k) :=
      familyFiltration.mono (Nat.le_add_right _ k)
    simp_rw [hsplit]
    rw [lintegral_tsum fun v ↦ (Measurable.tsum fun i ↦
      measurable_indicator_generation (hHm _) _).aemeasurable, ← ih (by omega),
      lintegral_tsum fun v ↦ (measurable_indicator_generation (hHm _) _).aemeasurable]
    refine tsum_congr fun v ↦ ?_
    by_cases hv : (u ++ v).length = u.length + k
    · rw [hH.setLIntegral_tsum_generation_append_singleton (hHm _) hv (hle _ hA)]
      simp_rw [indicator_generation_eq_indicator_present _ _ hv]
      rw [setLIntegral_indicator (measurableSet_present _), inter_comm]
    · have h₁ (ω : Environment) (i : ℕ) : (generation (u.length + k + 1) ω).indicator
          (fun v ↦ H _ (path (u.length + k + 1) ω v)) ((u ++ v) ++ [i]) = 0 :=
        indicator_of_notMem (by
          simp only [mem_generation, List.length_append, List.length_singleton, not_and] at hv ⊢
          omega) _
      have h₂ (ω : Environment) : (generation (u.length + k) ω).indicator
          (fun v ↦ H _ (path (u.length + k) ω v)) (u ++ v) = 0 :=
        indicator_of_notMem (by simp only [mem_generation, not_and]; exact fun h ↦ absurd h hv) _
      simp only [h₁, h₂, tsum_zero, lintegral_zero]

/-- **The conditional sum rule, summed over prefixes.** The form of
`TauCeti.BranchingRandomWalk.IsHarmonicWeight.setLIntegral_tsum_generation_append` in which the
sum runs over the addresses `v` whose prefix of length `m` is `u`, outside the integral. -/
theorem IsHarmonicWeight.tsum_indicator_setLIntegral_generation
    (hH : IsHarmonicWeight L H) (hHm : ∀ n, Measurable (H n)) {m N : ℕ} (hm : m ≤ N)
    {A : Set Environment} (hA : MeasurableSet[familyFiltration m] A) {u : Address}
    (hu : u.length = m) :
    ∑' v : Address, {v : Address | v.take m = u}.indicator (fun v ↦
        ∫⁻ ω in A, (generation N ω).indicator (fun v ↦ H N (path N ω v)) v ∂fieldLaw L) v =
      ∫⁻ ω in A, (generation m ω).indicator (fun v ↦ H m (path m ω v)) u ∂fieldLaw L := by
  subst hu
  have hsum := hH.setLIntegral_tsum_generation_append hHm hm hA
  rw [lintegral_tsum fun v ↦ (measurable_indicator_generation (hHm N) (u ++ v)).aemeasurable]
    at hsum
  simp_rw [indicator_generation_eq_indicator_present _ _ rfl]
  rw [setLIntegral_indicator (measurableSet_present u), inter_comm, ← hsum]
  refine ((List.append_right_injective u).tsum_eq
    (f := {v : Address | v.take u.length = u}.indicator fun v ↦
      ∫⁻ ω in A, (generation N ω).indicator (fun v ↦ H N (path N ω v)) v ∂fieldLaw L)
    fun v hv ↦ ?_).symm.trans (tsum_congr fun v ↦ by simp)
  have hvu : v.take u.length = u := mem_of_indicator_ne_zero hv
  exact ⟨v.drop u.length, (List.prefix_append_drop (List.prefix_iff_eq_take.2 hvu.symm)).symm⟩

/-- **Total weights of the generations.** For depths `n ≤ m` and an event `A` of the families
strictly below depth `n`, the total weight `∫ H m dπₘ` of generation `m` has the same integral on
`A` as the total weight of generation `n`. -/
theorem IsHarmonicWeight.setLIntegral_lintegral_pathMeasure (hH : IsHarmonicWeight L H)
    (hHm : ∀ n, Measurable (H n)) {n m : ℕ} (hnm : n ≤ m) {A : Set Environment}
    (hA : MeasurableSet[familyFiltration n] A) :
    ∫⁻ ω in A, ∫⁻ x, H m x ∂pathMeasure m ω ∂fieldLaw L =
      ∫⁻ ω in A, ∫⁻ x, H n x ∂pathMeasure n ω ∂fieldLaw L := by
  -- Group the members of generation `m` according to their ancestor in generation `n`.
  have hinj : Injective fun p : {u : Address // u.length = n} × Address ↦ p.1.val ++ p.2 :=
    fun p q h ↦ by
      obtain ⟨h₁, h₂⟩ := List.append_inj h (p.1.property.trans q.1.property.symm)
      exact Prod.ext (Subtype.ext h₁) h₂
  have hsplit (ω : Environment) :
      ∫⁻ x, H m x ∂pathMeasure m ω = ∑' u : {u : Address // u.length = n}, ∑' v,
        (generation m ω).indicator (fun v ↦ H m (path m ω v)) (u.val ++ v) := by
    rw [lintegral_pathMeasure, ← tsum_prod (f := fun (u : {u : Address // u.length = n}) v
      ↦ (generation m ω).indicator (fun v ↦ H m (path m ω v)) (u.val ++ v))]
    refine (hinj.tsum_eq (f := fun v ↦ (generation m ω).indicator
      (fun v ↦ H m (path m ω v)) v) fun v hv ↦ ?_).symm
    have hl := (mem_generation.1 (mem_of_indicator_ne_zero hv)).1
    exact ⟨(⟨v.take n, by simp [hl, hnm]⟩, v.drop n), List.take_append_drop n v⟩
  have hgen (ω : Environment) :
      ∫⁻ x, H n x ∂pathMeasure n ω = ∑' u : {u : Address // u.length = n},
        {ω | Present ω u.val}.indicator (fun ω ↦ H n (path n ω u.val)) ω := by
    rw [lintegral_pathMeasure, ← tsum_subtype_eq_of_support_subset (s := {u | u.length = n})
      fun v hv ↦ (mem_generation.1 (mem_of_indicator_ne_zero hv)).1]
    exact tsum_congr fun u ↦ indicator_generation_eq_indicator_present _ ω u.property
  simp_rw [hsplit, hgen]
  rw [lintegral_tsum fun u ↦ (Measurable.tsum fun v ↦
      measurable_indicator_generation (hHm m) _).aemeasurable,
    lintegral_tsum (f := fun (u : {u : Address // u.length = n}) ω ↦
      {ω | Present ω u.val}.indicator (fun ω ↦ H n (path n ω u.val)) ω) fun u ↦
      (((hHm n).comp (measurable_path n _)).indicator (measurableSet_present _)).aemeasurable]
  refine tsum_congr fun u ↦ ?_
  obtain ⟨u, rfl⟩ := u
  rw [hH.setLIntegral_tsum_generation_append hHm hnm hA, setLIntegral_indicator
    (measurableSet_present u), inter_comm]

/-- **Mean total weight.** The expected total weight `∫ H n dπₙ` of every generation is the weight
`H 0 0` of the root. -/
theorem IsHarmonicWeight.lintegral_lintegral_pathMeasure [IsProbabilityMeasure L]
    (hH : IsHarmonicWeight L H) (hHm : ∀ n, Measurable (H n)) (n : ℕ) :
    ∫⁻ ω, ∫⁻ x, H n x ∂pathMeasure n ω ∂fieldLaw L = H 0 0 := by
  have h := hH.setLIntegral_lintegral_pathMeasure hHm (Nat.zero_le n)
    (A := univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  rw [h]
  simp

end TauCeti.BranchingRandomWalk
