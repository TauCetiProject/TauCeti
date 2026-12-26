/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Reliability.CoherentSystem
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Probability.Reliability.PowerProduct

/-!
# The S-shape of the reliability function of a coherent system

For a coherent system `W` on a finite type `ι` with at least two components, the reliability
function at a common component probability `p`, namely `h p = reliability W (fun _ ↦ p)`, crosses
the diagonal `p ↦ p` at most once on `(0, 1)`, from below to above: there is a unique
`p₀ ∈ [0, 1]` such that `h p < p` for `0 < p < p₀` and `p < h p` for `p₀ < p < 1`. In particular,
the set of fixed points `{p ∈ (0, 1) | h p = p}` is a subsingleton.

More generally, the S-shape holds for any upper set `W` whose common-probability reliability
function is not identically `p ↦ p`. The crossing point can lie on the boundary: `p₀ = 1` for the
series system `{univ}` and `p₀ = 0` for the parallel system `parallelSystem ι`. For any monotone
system in which no singleton works and every complement of a singleton works, `p₀` lies strictly
inside `(0, 1)` and satisfies `h p₀ = p₀`; conversely, for a coherent system on at least two
components, a singleton working set forces `p₀ = 0` and a failing singleton complement forces
`p₀ = 1`. Both hypotheses of `reliability_sShape` are sharp: the one-component coherent system and
the two-component monotone dictatorship both satisfy `h p = p` identically.

## Implementation notes

The proof combines duality `reliability (dual W) p = 1 - reliability W (fun i ↦ 1 - p i)` with the
power inequality `TauCeti.Reliability.rpow_reliability_le`: for any upper set `W`,
`{p ∈ (0, 1] | p ≤ h p}` is closed upwards because `q = p ^ Real.logb p q` for `0 < p < q < 1`,
and by duality `{p ∈ [0, 1) | h p ≤ p}` is closed downwards. Thus the interior fixed points form an
interval. Representing `p ↦ h p` as a polynomial `reliabilityPoly W`, whenever `h` is not
identically `p`, `Polynomial.eq_of_infinite_eval_eq` forces the fixed-point interval to be a
subsingleton. For a coherent system on at least two components, either some singleton `{i}` works
— in which case `{i}ᶜ` also works by relevance of another component
(`TauCeti.Reliability.IsCoherent.compl_singleton_mem_of_singleton_mem`), giving `p < h p` on
`(0, 1)` — or no singleton works, in which case `h p ≤ |W| p ^ 2 < p` for small positive `p`;
either way `h` is not identically `p ↦ p`. Setting `p₀ = sInf {p ∈ (0, 1) | p ≤ h p}` (or `1` if
the set is empty) yields the S-shape.

## Main statements

* `TauCeti.Reliability.le_reliability_of_le`: for an upper set `W`, if `0 < p ≤ q ≤ 1` and
  `p ≤ reliability W (fun _ ↦ p)`, then `q ≤ reliability W (fun _ ↦ q)`.
* `TauCeti.Reliability.reliability_le_of_le`: dual downwards closure for `reliability W (fun _ ↦ q)
  ≤ q` when `0 ≤ p ≤ q < 1`.
* `TauCeti.Reliability.lt_reliability_of_isUpperSet`,
  `TauCeti.Reliability.reliability_lt_of_isUpperSet`: strict comparison of `reliability W p`
  against a single coordinate `p i` for an upper set `W` and arbitrary `p : ι → ℝ`.
* `TauCeti.Reliability.lt_reliability_of_singleton_mem`,
  `TauCeti.Reliability.reliability_lt_of_compl_singleton_notMem`: boundary crossing criteria for
  coherent systems (`p₀ = 0` when a singleton works, `p₀ = 1` when some singleton complement
  fails).
* `TauCeti.Reliability.exists_reliability_ne_self`: for a coherent system with at least two
  components, the common-probability reliability function is not identically `p ↦ p`.
* `TauCeti.Reliability.subsingleton_reliability_eq_self_of_isUpperSet`,
  `TauCeti.Reliability.reliability_sShape_of_isUpperSet`: uniqueness of interior fixed points and
  the S-shape theorem for any upper set with `∃ p, reliability W (fun _ ↦ p) ≠ p`.
* `TauCeti.Reliability.subsingleton_reliability_eq_self`,
  `TauCeti.Reliability.reliability_sShape`: the headline theorems for coherent systems with at
  least two components.
* `TauCeti.Reliability.reliability_sShape_unique`: uniqueness of the crossing point `p₀ ∈ [0, 1]`.
* `TauCeti.Reliability.reliability_eq_self_of_sShape`: an interior crossing point `p₀ ∈ (0, 1)` is
  a fixed point of the reliability function.
* `TauCeti.Reliability.reliability_sShape_interior`: for a monotone system in which no singleton
  works and every complement of a singleton works, the crossing point lies strictly in `(0, 1)`.

## References

* Z. W. Birnbaum, J. D. Esary, S. C. Saunders, *Multi-component systems and structures and their
  reliability*, Technometrics 3 (1961) 55–77.
* J. Brown, L. Mol, *The shape of node reliability*, arXiv:1703.10573v1, Section 1, p. 2.
-/

public section

open Finset Function Set

namespace TauCeti.Reliability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Monotonicity of the diagonal crossing sets -/

/-- For a system closed upwards, `{p ∈ (0, 1] | p ≤ h p}` is closed upwards: if `0 < p ≤ q ≤ 1`
and `p ≤ reliability W (fun _ ↦ p)`, then `q ≤ reliability W (fun _ ↦ q)`. -/
theorem le_reliability_of_le {W : Finset (Finset ι)} (hW : IsUpperSet (W : Set (Finset ι)))
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1)
    (h : p ≤ reliability W fun _ ↦ p) : q ≤ reliability W fun _ ↦ q := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact h
  rcases eq_or_lt_of_le hq with rfl | hq1
  · have hne : W.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, reliability_empty] at h
      linarith
    obtain ⟨s, hs⟩ := hne
    have huniv : Finset.univ ∈ W := mem_coe.mp (hW (Finset.subset_univ s) (mem_coe.mpr hs))
    have h1 : reliability W (fun _ ↦ (1 : ℝ)) = 1 := by
      have hind : (fun _ : ι ↦ (1 : ℝ)) = ((Finset.univ : Finset ι) : Set ι).indicator 1 := by
        funext i
        simp
      rw [hind, reliability_indicator_one]
      simp [huniv]
    linarith
  have hp1 : p < 1 := hlt.trans hq1
  have hlogp : Real.log p < 0 := Real.log_neg hp hp1
  have hlogq : Real.log q < 0 := Real.log_neg (hp.trans hlt) hq1
  set α : ℝ := Real.logb p q
  have hα0 : 0 < α := div_pos_of_neg_of_neg hlogq hlogp
  have hα1 : α ≤ 1 := ((div_lt_one_of_neg hlogp).mpr (Real.log_lt_log hp hlt)).le
  have hpα : p ^ α = q := Real.rpow_logb hp hp1.ne (hp.trans hlt)
  calc q = p ^ α := hpα.symm
    _ ≤ reliability W (fun _ ↦ p) ^ α := Real.rpow_le_rpow hp.le h hα0.le
    _ ≤ reliability W (fun _ ↦ p ^ α) :=
      rpow_reliability_le hW (fun _ ↦ ⟨hp.le, hp1.le⟩) hα0 hα1
    _ = reliability W fun _ ↦ q := by simp only [hpα]

/-- Dual to `le_reliability_of_le`: for a system closed upwards, if `0 ≤ p ≤ q < 1` and
`reliability W (fun _ ↦ q) ≤ q`, then `reliability W (fun _ ↦ p) ≤ p`. -/
theorem reliability_le_of_le {W : Finset (Finset ι)} (hW : IsUpperSet (W : Set (Finset ι)))
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < 1)
    (h : reliability W (fun _ ↦ q) ≤ q) : reliability W (fun _ ↦ p) ≤ p := by
  have hdual : 1 - p ≤ reliability (dual W) fun _ ↦ 1 - p := by
    refine le_reliability_of_le (isUpperSet_dual hW) (sub_pos.mpr hq) (by linarith) (by linarith) ?_
    rw [reliability_dual]
    simp only [sub_sub_cancel]
    linarith
  rw [reliability_dual] at hdual
  simp only [sub_sub_cancel] at hdual
  linarith

/-! ### Boundary crossing criteria and non-identity -/

/-- For a system closed upwards in which both `{i}` and `{i}ᶜ` work, `p i < reliability W p`
whenever `p i < 1` and `p j ∈ (0, 1]` for all `j ≠ i`. -/
theorem lt_reliability_of_isUpperSet {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) {i : ι} (hi : {i} ∈ W)
    (hi' : ({i} : Finset ι)ᶜ ∈ W) {p : ι → ℝ} (hpi : p i < 1)
    (hp : ∀ j ≠ i, p j ∈ Set.Ioc 0 1) : p i < reliability W p := by
  let D : Finset (Finset ι) := Finset.univ.filter fun s : Finset ι ↦ i ∈ s
  have hsub : D ⊆ W := fun s hs ↦
    mem_coe.mp (hW (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hs).right)
      (mem_coe.mpr hi))
  have hnotD : ({i} : Finset ι)ᶜ ∉ D := by simp [D]
  have hnonneg : ∀ s ∉ D, 0 ≤ (∏ j ∈ s, p j) * ∏ j ∈ sᶜ, (1 - p j) := by
    intro s hs
    have his : i ∉ s := by simpa [D] using hs
    refine mul_nonneg (Finset.prod_nonneg fun j hj ↦ ?_) (Finset.prod_nonneg fun j _ ↦ ?_)
    · exact (hp j fun h ↦ his (h ▸ hj)).left.le
    · rcases eq_or_ne j i with rfl | hji
      · exact (sub_pos.mpr hpi).le
      · exact sub_nonneg.mpr (hp j hji).right
  have hpos : 0 < (∏ j ∈ ({i} : Finset ι)ᶜ, p j) *
      ∏ j ∈ (({i} : Finset ι)ᶜ)ᶜ, (1 - p j) := by
    rw [compl_compl, Finset.prod_singleton]
    exact mul_pos (Finset.prod_pos fun j hj ↦ (hp j (by simpa using hj)).left)
      (sub_pos.mpr hpi)
  calc p i = reliability D p := (reliability_filter_mem i p).symm
    _ < reliability W p := by
      rw [reliability_def, reliability_def]
      exact Finset.sum_lt_sum_of_subset hsub hi' hnotD hpos fun s _ hs ↦ hnonneg s hs

/-- Dual to `lt_reliability_of_isUpperSet`: for a system closed upwards in which neither `{i}` nor
`{i}ᶜ` works, `reliability W p < p i` whenever `0 < p i` and `p j ∈ [0, 1)` for all `j ≠ i`. -/
theorem reliability_lt_of_isUpperSet {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) {i : ι} (hi : {i} ∉ W)
    (hi' : ({i} : Finset ι)ᶜ ∉ W) {p : ι → ℝ} (hpi : 0 < p i)
    (hp : ∀ j ≠ i, p j ∈ Set.Ico 0 1) : reliability W p < p i := by
  have hdual := lt_reliability_of_isUpperSet (isUpperSet_dual hW)
    (mem_dual.mpr hi') (by simpa [mem_dual] using hi) (p := fun j ↦ 1 - p j)
    (by linarith) fun j hji ↦ ⟨sub_pos.mpr (hp j hji).right, by linarith [(hp j hji).left]⟩
  rw [reliability_dual] at hdual
  have hsub : (fun j ↦ 1 - (1 - p j)) = p := funext fun _ ↦ sub_sub_cancel 1 _
  rw [hsub] at hdual
  linarith

/-- If a coherent system on at least two components has a singleton working set `{i}`, then
`p i < reliability W p` whenever `p i < 1` and `p j ∈ (0, 1]` for `j ≠ i` (in particular, the
common-probability crossing point is `p₀ = 0`). -/
theorem lt_reliability_of_singleton_mem {W : Finset (Finset ι)} (hW : IsCoherent W)
    (hι : 2 ≤ Fintype.card ι) {i : ι} (hi : {i} ∈ W) {p : ι → ℝ} (hpi : p i < 1)
    (hp : ∀ j ≠ i, p j ∈ Set.Ioc 0 1) : p i < reliability W p :=
  lt_reliability_of_isUpperSet hW.isUpperSet hi
    (hW.compl_singleton_mem_of_singleton_mem hι hi) hpi hp

/-- Dual to `lt_reliability_of_singleton_mem`: if a coherent system on at least two components
fails when some single component fails (`{i}ᶜ ∉ W`), then `reliability W p < p i` whenever
`0 < p i` and `p j ∈ [0, 1)` for `j ≠ i` (in particular, the common-probability crossing point
is `p₀ = 1`). -/
theorem reliability_lt_of_compl_singleton_notMem {W : Finset (Finset ι)} (hW : IsCoherent W)
    (hι : 2 ≤ Fintype.card ι) {i : ι} (hi : ({i} : Finset ι)ᶜ ∉ W) {p : ι → ℝ}
    (hpi : 0 < p i) (hp : ∀ j ≠ i, p j ∈ Set.Ico 0 1) : reliability W p < p i :=
  reliability_lt_of_isUpperSet hW.isUpperSet
    (by simpa [mem_dual] using
      (isCoherent_dual hW).compl_singleton_mem_of_singleton_mem hι (mem_dual.mpr hi))
    hi hpi hp

private theorem exists_lt_of_singleton_notMem {W : Finset (Finset ι)}
    (h0 : ∅ ∉ W) (h1 : ∀ i : ι, {i} ∉ W) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1, reliability W (fun _ ↦ p) < p := by
  have hle (p : ℝ) (hp : p ∈ Set.Ioo 0 1) : reliability W (fun _ ↦ p) ≤ W.card * p ^ 2 := by
    rw [reliability_def]
    calc ∑ s ∈ W, (∏ _ ∈ s, p) * ∏ _ ∈ sᶜ, (1 - p)
        ≤ ∑ _ ∈ W, p ^ 2 := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hcard : 2 ≤ s.card := by
            have hne0 : s.card ≠ 0 := fun hc ↦ h0 (Finset.card_eq_zero.mp hc ▸ hs)
            have hne1 : s.card ≠ 1 := by
              intro hc
              obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
              exact h1 i hs
            omega
          simp only [Finset.prod_const]
          have hpow : p ^ s.card ≤ p ^ 2 := pow_le_pow_of_le_one hp.left.le hp.right.le hcard
          have hcompl : (1 - p) ^ sᶜ.card ≤ 1 :=
            pow_le_one₀ (sub_nonneg.mpr hp.right.le) (by linarith [hp.left])
          calc p ^ s.card * (1 - p) ^ sᶜ.card ≤ p ^ 2 * 1 :=
              mul_le_mul hpow hcompl (pow_nonneg (sub_nonneg.mpr hp.right.le) _) (sq_nonneg p)
            _ = p ^ 2 := mul_one _
      _ = W.card * p ^ 2 := by simp
  set p : ℝ := 1 / (2 * (W.card + 1 : ℝ))
  have hcard0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg W.card
  have hden : 0 < 2 * (W.card + 1 : ℝ) := by linarith [hcard0]
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos one_pos hden, (div_lt_one hden).mpr (by linarith [hcard0])⟩
  refine ⟨p, hp, (hle p hp).trans_lt ?_⟩
  have hwp : (W.card : ℝ) * p < 1 := by
    rw [mul_one_div, div_lt_one hden]
    linarith [hcard0]
  nlinarith [hp.left]

/-- The common-probability reliability function of a coherent system with at least two components
is not identically equal to the identity `p ↦ p`. -/
theorem exists_reliability_ne_self {W : Finset (Finset ι)} (hW : IsCoherent W)
    (hι : 2 ≤ Fintype.card ι) : ∃ p : ℝ, reliability W (fun _ ↦ p) ≠ p := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_cases h : ∃ i : ι, {i} ∈ W
  · obtain ⟨i, hi⟩ := h
    exact ⟨1 / 2, (lt_reliability_of_singleton_mem hW hι hi (p := fun _ ↦ 1 / 2)
      (by norm_num) fun _ _ ↦ ⟨by norm_num, by norm_num⟩).ne'⟩
  · obtain ⟨p, _, hp⟩ := exists_lt_of_singleton_notMem hW.isMonotoneSystem.empty_notMem
      (not_exists.mp h)
    exact ⟨p, hp.ne⟩

/-! ### The S-shape theorem and its corollaries -/

/-- The univariate reliability polynomial `∑ s ∈ W, X ^ |s| * (1 - X) ^ |sᶜ|`. -/
private noncomputable def reliabilityPoly (W : Finset (Finset ι)) : Polynomial ℝ :=
  ∑ s ∈ W, Polynomial.X ^ s.card * (1 - Polynomial.X) ^ sᶜ.card

private theorem eval_reliabilityPoly (W : Finset (Finset ι)) (p : ℝ) :
    Polynomial.eval p (reliabilityPoly W) = reliability W fun _ ↦ p := by
  simp [reliabilityPoly, reliability_def, Polynomial.eval_finsetSum, Finset.prod_const]

/-- An upper set whose common-probability reliability function is not identically `p ↦ p` has at
most one interior fixed point. -/
theorem subsingleton_reliability_eq_self_of_isUpperSet {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) (hne : ∃ p : ℝ, reliability W (fun _ ↦ p) ≠ p) :
    Subsingleton {p ∈ Set.Ioo (0 : ℝ) 1 | reliability W (fun _ ↦ p) = p} := by
  rw [Set.subsingleton_coe]
  have hpoly : reliabilityPoly W ≠ Polynomial.X := by
    obtain ⟨p, hp⟩ := hne
    intro h
    exact hp (by rw [← eval_reliabilityPoly, h, Polynomial.eval_X])
  have hlt_imp : ∀ {a b : ℝ}, a ∈ Set.Ioo 0 1 → b ∈ Set.Ioo 0 1 →
      reliability W (fun _ ↦ a) = a → reliability W (fun _ ↦ b) = b → a < b → False := by
    intro a b ha hb hfa hfb hab
    refine hpoly (Polynomial.eq_of_infinite_eval_eq _ _ ?_)
    refine (Set.Ioo_infinite hab).mono fun x hx ↦ ?_
    have hge : x ≤ reliability W fun _ ↦ x :=
      le_reliability_of_le hW ha.left hx.left.le (hx.right.trans hb.right).le hfa.ge
    have hle : reliability W (fun _ ↦ x) ≤ x :=
      reliability_le_of_le hW (ha.left.trans hx.left).le hx.right.le hb.right hfb.le
    rw [Set.mem_ofPred_eq, eval_reliabilityPoly, Polynomial.eval_X]
    exact le_antisymm hle hge
  intro a ha b hb
  by_contra hab_ne
  rcases lt_or_gt_of_ne hab_ne with hab | hba
  · exact hlt_imp ha.left hb.left ha.right hb.right hab
  · exact hlt_imp hb.left ha.left hb.right ha.right hba

/-- **The S-shape theorem for upper sets.** For an upper set `W` whose common-probability
reliability function is not identically `p ↦ p`, there is `p₀ ∈ [0, 1]` with
`reliability W (fun _ ↦ p) < p` on `(0, p₀)` and `p < reliability W (fun _ ↦ p)` on `(p₀, 1)`. -/
theorem reliability_sShape_of_isUpperSet {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) (hne : ∃ p : ℝ, reliability W (fun _ ↦ p) ≠ p) :
    ∃ p₀ ∈ Set.Icc (0 : ℝ) 1, (∀ p ∈ Set.Ioo 0 p₀, reliability W (fun _ ↦ p) < p) ∧
      ∀ p ∈ Set.Ioo p₀ 1, p < reliability W fun _ ↦ p := by
  let A : Set ℝ := {p ∈ Set.Ioo (0 : ℝ) 1 | p ≤ reliability W fun _ ↦ p}
  by_cases hA : A.Nonempty
  · have hAbdd : BddBelow A := ⟨0, fun p hp ↦ hp.left.left.le⟩
    refine ⟨sInf A, ⟨le_csInf hA fun p hp ↦ hp.left.left.le, ?_⟩, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hA
      exact (csInf_le hAbdd ha).trans ha.left.right.le
    · intro p hp
      have hp1 : p < 1 := by
        obtain ⟨a, ha⟩ := hA
        exact hp.right.trans_le ((csInf_le hAbdd ha).trans ha.left.right.le)
      by_contra hge
      push Not at hge
      exact hp.right.not_ge (csInf_le hAbdd ⟨⟨hp.left, hp1⟩, hge⟩)
    · intro p hp
      obtain ⟨a, haA, hap⟩ := exists_lt_of_csInf_lt hA hp.left
      have hge : p ≤ reliability W fun _ ↦ p :=
        le_reliability_of_le hW haA.left.left hap.le hp.right.le haA.right
      refine lt_of_le_of_ne hge fun heq ↦ ?_
      obtain ⟨m, ham, hmp⟩ := exists_between hap
      have hm_mem : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨haA.left.left.trans ham, hmp.trans hp.right⟩
      have hm_ge : m ≤ reliability W fun _ ↦ m :=
        le_reliability_of_le hW haA.left.left ham.le hm_mem.right.le haA.right
      have hm_le : reliability W (fun _ ↦ m) ≤ m :=
        reliability_le_of_le hW hm_mem.left.le hmp.le hp.right heq.symm.le
      have hmeq : m = p := (Set.subsingleton_coe _).mp
        (subsingleton_reliability_eq_self_of_isUpperSet hW hne)
        ⟨hm_mem, le_antisymm hm_le hm_ge⟩ ⟨⟨haA.left.left.trans hap, hp.right⟩, heq.symm⟩
      exact hmp.ne hmeq
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_, fun p hp ↦ by linarith [hp.left, hp.right]⟩
    intro p hp
    by_contra hge
    push Not at hge
    exact hA ⟨p, hp, hge⟩

/-- A coherent system with at least two components has at most one interior fixed point of its
common-probability reliability function. -/
theorem subsingleton_reliability_eq_self {W : Finset (Finset ι)} (hW : IsCoherent W)
    (hι : 2 ≤ Fintype.card ι) :
    Subsingleton {p ∈ Set.Ioo (0 : ℝ) 1 | reliability W (fun _ ↦ p) = p} :=
  subsingleton_reliability_eq_self_of_isUpperSet hW.isUpperSet (exists_reliability_ne_self hW hι)

/-- **The S-shape theorem.** For a coherent system with at least two components and a common
component reliability `p`, there is `p₀ ∈ [0, 1]` with `reliability W (fun _ ↦ p) < p` on
`(0, p₀)` and `p < reliability W (fun _ ↦ p)` on `(p₀, 1)`. -/
theorem reliability_sShape {W : Finset (Finset ι)} (hW : IsCoherent W)
    (hι : 2 ≤ Fintype.card ι) :
    ∃ p₀ ∈ Set.Icc (0 : ℝ) 1, (∀ p ∈ Set.Ioo 0 p₀, reliability W (fun _ ↦ p) < p) ∧
      ∀ p ∈ Set.Ioo p₀ 1, p < reliability W fun _ ↦ p :=
  reliability_sShape_of_isUpperSet hW.isUpperSet (exists_reliability_ne_self hW hι)

/-- The crossing point `p₀ ∈ [0, 1]` in the S-shape theorem is unique. -/
theorem reliability_sShape_unique {W : Finset (Finset ι)} {p₀ p₁ : ℝ}
    (hp₀ : p₀ ∈ Set.Icc 0 1) (hp₁ : p₁ ∈ Set.Icc 0 1)
    (h₀ : (∀ p ∈ Set.Ioo 0 p₀, reliability W (fun _ ↦ p) < p) ∧
      ∀ p ∈ Set.Ioo p₀ 1, p < reliability W fun _ ↦ p)
    (h₁ : (∀ p ∈ Set.Ioo 0 p₁, reliability W (fun _ ↦ p) < p) ∧
      ∀ p ∈ Set.Ioo p₁ 1, p < reliability W fun _ ↦ p) : p₀ = p₁ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨m, hp₀m, hmp₁⟩ := exists_between hlt
    exact (h₁.left m ⟨hp₀.left.trans_lt hp₀m, hmp₁⟩).not_gt
      (h₀.right m ⟨hp₀m, hmp₁.trans_le hp₁.right⟩)
  · obtain ⟨m, hp₁m, hmp₀⟩ := exists_between hgt
    exact (h₀.left m ⟨hp₁.left.trans_lt hp₁m, hmp₀⟩).not_gt
      (h₁.right m ⟨hp₁m, hmp₀.trans_le hp₀.right⟩)

/-- Any crossing point `p₀` lying strictly inside `(0, 1)` is a fixed point of the reliability
function. -/
theorem reliability_eq_self_of_sShape {W : Finset (Finset ι)} {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo 0 1)
    (hlt : ∀ p ∈ Set.Ioo 0 p₀, reliability W (fun _ ↦ p) < p)
    (hgt : ∀ p ∈ Set.Ioo p₀ 1, p < reliability W fun _ ↦ p) :
    reliability W (fun _ ↦ p₀) = p₀ := by
  have hcont : Continuous fun p : ℝ ↦ reliability W fun _ ↦ p := by
    simpa only [← eval_reliabilityPoly] using (reliabilityPoly W).continuous
  refine le_antisymm ?_ ?_
  · exact ContinuousWithinAt.closure_le (s := Set.Ioo 0 p₀)
      (by rw [closure_Ioo hp₀.left.ne]; exact ⟨hp₀.left.le, le_rfl⟩)
      hcont.continuousWithinAt continuous_id.continuousWithinAt fun p hp ↦ (hlt p hp).le
  · exact ContinuousWithinAt.closure_le (s := Set.Ioo p₀ 1)
      (by rw [closure_Ioo hp₀.right.ne]; exact ⟨le_rfl, hp₀.right.le⟩)
      continuous_id.continuousWithinAt hcont.continuousWithinAt fun p hp ↦ (hgt p hp).le

/-- **Interior crossing criterion.** For a monotone system such that no singleton works and every
complement of a singleton works, the crossing point lies strictly in `(0, 1)` and is a fixed point
of the reliability function. -/
theorem reliability_sShape_interior {W : Finset (Finset ι)} (hW : IsMonotoneSystem W)
    (h1 : ∀ i : ι, {i} ∉ W) (h2 : ∀ i : ι, ({i} : Finset ι)ᶜ ∈ W) :
    ∃ p₀ ∈ Set.Ioo (0 : ℝ) 1, reliability W (fun _ ↦ p₀) = p₀ ∧
      (∀ p ∈ Set.Ioo 0 p₀, reliability W (fun _ ↦ p) < p) ∧
      ∀ p ∈ Set.Ioo p₀ 1, p < reliability W fun _ ↦ p := by
  obtain ⟨q, hq, hqlt⟩ := exists_lt_of_singleton_notMem hW.empty_notMem h1
  obtain ⟨p₀, hp₀, hlt, hgt⟩ :=
    reliability_sShape_of_isUpperSet hW.isUpperSet ⟨q, hqlt.ne⟩
  have h1dual : ∀ i : ι, {i} ∉ dual W := fun i ↦ by simp [h2 i]
  obtain ⟨r, hr, hrlt⟩ :=
    exists_lt_of_singleton_notMem (isMonotoneSystem_dual hW).empty_notMem h1dual
  have hrgt : 1 - r < reliability W fun _ ↦ 1 - r := by
    rw [reliability_dual] at hrlt
    linarith
  have hp₀0 : 0 < p₀ := by
    by_contra hle
    have hp₀_eq : p₀ = 0 := le_antisymm (not_lt.mp hle) hp₀.left
    subst hp₀_eq
    linarith [hgt q hq]
  have hp₀1 : p₀ < 1 := by
    by_contra hge
    have hp₀_eq : p₀ = 1 := le_antisymm hp₀.right (not_lt.mp hge)
    subst hp₀_eq
    have hmem : 1 - r ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hr.right, by linarith [hr.left]⟩
    linarith [hlt (1 - r) hmem]
  exact ⟨p₀, ⟨hp₀0, hp₀1⟩, reliability_eq_self_of_sShape ⟨hp₀0, hp₀1⟩ hlt hgt, hlt, hgt⟩

/-! ### Sharpness and boundary examples -/

private theorem not_sShape_of_eq_id {W : Finset (Finset ι)}
    (hid : ∀ p : ℝ, reliability W (fun _ ↦ p) = p) :
    ¬ ∃ p₀ ∈ Set.Icc (0 : ℝ) 1,
      (∀ p ∈ Set.Ioo 0 p₀, reliability W (fun _ ↦ p) < p) ∧
      ∀ p ∈ Set.Ioo p₀ 1, p < reliability W fun _ ↦ p := by
  rintro ⟨p₀, hp₀, hlt, hgt⟩
  by_cases h0 : p₀ = 0
  · subst h0
    exact (hgt (1 / 2) ⟨by norm_num, by norm_num⟩).ne' (hid _)
  · obtain ⟨m, hm0, hmp₀⟩ := exists_between (lt_of_le_of_ne hp₀.left (Ne.symm h0))
    exact (hlt m ⟨hm0, hmp₀⟩).ne (hid m)

private theorem not_subsingleton_of_eq_id {W : Finset (Finset ι)}
    (hid : ∀ p : ℝ, reliability W (fun _ ↦ p) = p) :
    ¬ Subsingleton {p ∈ Set.Ioo (0 : ℝ) 1 | reliability W (fun _ ↦ p) = p} := by
  intro hsub
  have h1 : (1 / 3 : ℝ) ∈ {p ∈ Set.Ioo (0 : ℝ) 1 | reliability W (fun _ ↦ p) = p} :=
    ⟨⟨by norm_num, by norm_num⟩, hid _⟩
  have h2 : (2 / 3 : ℝ) ∈ {p ∈ Set.Ioo (0 : ℝ) 1 | reliability W (fun _ ↦ p) = p} :=
    ⟨⟨by norm_num, by norm_num⟩, hid _⟩
  have heq : (1 / 3 : ℝ) = 2 / 3 := (Set.subsingleton_coe _).mp hsub h1 h2
  norm_num at heq

/-- Boundary example (`p₀ = 1`): the two-component series system is coherent and satisfies
`h p < p` on the entire interval `(0, 1)`. -/
example :
    IsCoherent ({Finset.univ} : Finset (Finset (Fin 2))) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        reliability ({Finset.univ} : Finset (Finset (Fin 2))) (fun _ ↦ p) < p := by
  refine ⟨isCoherent_singleton_univ, fun p hp ↦ ?_⟩
  rw [reliability_singleton_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  nlinarith [hp.left, hp.right]

/-- Boundary example (`p₀ = 0`): the two-component parallel system is coherent and satisfies
`p < h p` on the entire interval `(0, 1)`. -/
example :
    IsCoherent (parallelSystem (Fin 2)) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, p < reliability (parallelSystem (Fin 2)) (fun _ ↦ p) := by
  refine ⟨isCoherent_parallelSystem, fun p hp ↦ ?_⟩
  rw [reliability_parallelSystem, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  nlinarith [hp.left, hp.right]

/-- Sharpness of `2 ≤ Fintype.card ι`: on `Fin 1`, the coherent system `{univ}` has `h p = p`
identically, so both `reliability_sShape` and `subsingleton_reliability_eq_self` fail. -/
example :
    let W : Finset (Finset (Fin 1)) := {Finset.univ}
    IsCoherent W ∧ (∀ p : ℝ, reliability W (fun _ ↦ p) = p) ∧
      ¬ Subsingleton {p ∈ Set.Ioo (0 : ℝ) 1 | reliability W (fun _ ↦ p) = p} ∧
      ¬ ∃ p₀ ∈ Set.Icc (0 : ℝ) 1,
        (∀ p ∈ Set.Ioo 0 p₀, reliability W (fun _ ↦ p) < p) ∧
        ∀ p ∈ Set.Ioo p₀ 1, p < reliability W fun _ ↦ p := by
  intro W
  have hid : ∀ p : ℝ, reliability W (fun _ ↦ p) = p := fun p ↦ by
    rw [reliability_singleton_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
  exact ⟨isCoherent_singleton_univ, hid, not_subsingleton_of_eq_id hid, not_sShape_of_eq_id hid⟩

/-- Sharpness of relevance (`IsCoherent` vs `IsMonotoneSystem`): on `Fin 2`, the dictatorship
system `{s | 0 ∈ s}` is a monotone system on two components with `h p = p` identically, so both
`reliability_sShape` and `subsingleton_reliability_eq_self` fail without relevance. -/
example :
    let W : Finset (Finset (Fin 2)) := Finset.univ.filter fun s ↦ (0 : Fin 2) ∈ s
    IsMonotoneSystem W ∧ ¬ IsCoherent W ∧ (∀ p : ℝ, reliability W (fun _ ↦ p) = p) ∧
      ¬ Subsingleton {p ∈ Set.Ioo (0 : ℝ) 1 | reliability W (fun _ ↦ p) = p} ∧
      ¬ ∃ p₀ ∈ Set.Icc (0 : ℝ) 1,
        (∀ p ∈ Set.Ioo 0 p₀, reliability W (fun _ ↦ p) < p) ∧
        ∀ p ∈ Set.Ioo p₀ 1, p < reliability W fun _ ↦ p := by
  intro W
  have hmono : IsMonotoneSystem W := by
    rw [isMonotoneSystem_iff]
    refine ⟨?_, by simp [W], by simp [W]⟩
    intro s t hst hs
    rw [mem_coe, Finset.mem_filter] at hs ⊢
    exact ⟨Finset.mem_univ t, hst hs.right⟩
  have hnotCoh : ¬ IsCoherent W := by
    intro hcoh
    obtain ⟨s, _, hsW, h1sW⟩ := hcoh.exists_notMem_insert_mem (1 : Fin 2)
    have h0in : (0 : Fin 2) ∈ insert (1 : Fin 2) s := (Finset.mem_filter.mp h1sW).right
    have h0s : (0 : Fin 2) ∈ s := by simpa using h0in
    exact hsW (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h0s⟩)
  have hid : ∀ p : ℝ, reliability W (fun _ ↦ p) = p := fun p ↦ reliability_filter_mem 0 _
  exact ⟨hmono, hnotCoh, hid, not_subsingleton_of_eq_id hid, not_sShape_of_eq_id hid⟩

/-- Interior crossing example: the 2-out-of-3 system on `Fin 3` is coherent and crosses the
diagonal at `p₀ = 1 / 2`. -/
example :
    let W : Finset (Finset (Fin 3)) := Finset.univ.filter fun s ↦ 2 ≤ s.card
    IsCoherent W ∧
      (∀ p : ℝ, reliability W (fun _ ↦ p) = 3 * p ^ 2 - 2 * p ^ 3) ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2), reliability W (fun _ ↦ p) < p) ∧
      ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, p < reliability W fun _ ↦ p := by
  intro W
  have hcoh : IsCoherent W := by
    rw [isCoherent_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · intro s t hst hs
      rw [mem_coe, Finset.mem_filter] at hs ⊢
      exact ⟨Finset.mem_univ t, hs.right.trans (Finset.card_le_card hst)⟩
    · obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by decide : 1 < Fintype.card (Fin 3)) i
      refine ⟨{j}, by simp [Ne.symm hji], by simp [W], ?_⟩
      simp [W, Finset.card_insert_of_notMem (by simp [Ne.symm hji] : i ∉ ({j} : Finset (Fin 3)))]
  have hform : ∀ p : ℝ, reliability W (fun _ ↦ p) = 3 * p ^ 2 - 2 * p ^ 3 := by
    intro p
    have hW : W = {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
    rw [hW, reliability_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.prod_const, Finset.card_compl, Fintype.card_fin]
    have hcards : ({0, 1} : Finset (Fin 3)).card = 2 ∧ ({0, 2} : Finset (Fin 3)).card = 2 ∧
        ({1, 2} : Finset (Fin 3)).card = 2 ∧ ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
    rw [hcards.left, hcards.right.left, hcards.right.right.left, hcards.right.right.right]
    ring
  refine ⟨hcoh, hform, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hform]
    have hpos : 0 < p * (1 - p) * (1 - 2 * p) :=
      mul_pos (mul_pos hp.left (by linarith [hp.right])) (by linarith [hp.right])
    linarith
  · rw [hform]
    have hpos : 0 < p * (1 - p) * (2 * p - 1) :=
      mul_pos (mul_pos (by linarith [hp.left]) (by linarith [hp.right])) (by linarith [hp.left])
    linarith

end TauCeti.Reliability
