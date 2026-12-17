/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.MarkedFlag
public import TauCeti.MeasureTheory.Polynomial.Family

/-!
# A quantitative bound for unmarked times

We combine induction on the length of a flag with bisection of the time
interval. On each interval either one candidate stays below the upper
threshold or every candidate reaches the intermediate threshold on each
half. In the first case we add that candidate to the flag. In the second
case we bisect.

The proof works for outer measure. A countable exhaustion of the unmarked
set takes the place of a finiteness assumption on the small candidates.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace Set

variable {a b ε δ r ρ : ℝ}

/-- Bisection with a local lower bound on the length of admissible intervals
through each point of `K`. No measurability assumption is needed on `K`. -/
theorem volume_inter_Icc_le_of_local_bisection (K : Set ℝ) (P : ℝ → ℝ → Prop)
    (hlocal : ∀ t ∈ K, ∃ η : ℝ, 0 < η ∧
      ∀ c d, c < d → P c d → t ∈ Icc c d → η ≤ d - c)
    (hstep : ∀ c d, c < d → P c d →
      ENNReal.ofReal (ε * (d - c)) < volume (K ∩ Icc c d) →
      P c ((c + d) / 2) ∧ P ((c + d) / 2) d)
    (hp : P a b) :
    volume (K ∩ Icc a b) ≤ ENNReal.ofReal (ε * (b - a)) := by
  let E (n : ℕ) := {t ∈ K | ∀ c d, c < d → P c d → t ∈ Icc c d → 1 / (n + 1 : ℝ) ≤ d - c}
  have hm : Monotone (fun n ↦ E n ∩ Icc a b) := by
    intro m n h t ht
    refine ⟨⟨ht.1.1, fun c d hcd hP ht' ↦ ?_⟩, ht.2⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr h) 1)).trans (ht.1.2 c d hcd hP ht')
  have he : K ∩ Icc a b ⊆ ⋃ n, E n ∩ Icc a b := by
    intro t ht
    obtain ⟨η, hη, h⟩ := hlocal t ht.1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    exact mem_iUnion.mpr ⟨n, ⟨ht.1, fun c d hcd hP ht' ↦
      hn.le.trans (h c d hcd hP ht')⟩, ht.2⟩
  apply (measure_mono he).trans
  rw [hm.measure_iUnion]
  refine iSup_le fun n ↦ TauCeti.volume_inter_Icc_le_of_bisection (E n) P
    (show 0 < 1 / (n + 1 : ℝ) by positivity) ?_ ?_ hp
  · intro c d hcd hP hlen
    exact eq_empty_of_forall_notMem fun t ht ↦ hlen.not_ge (ht.1.2 c d hcd hP ht.2)
  intro c d hcd hP hv
  exact hstep c d hcd hP (hv.trans_le (measure_mono fun _ ht ↦ ⟨ht.1.1, ht.2⟩))

variable {J : Type*} {F : J → ℝ → ℝ} {S : Set J} {k : ℕ}

/-- Any member that reaches `ρ` is below `δ` for at most a fraction `ε` of the time. -/
def HasSublevelBound (S : Set J) (F : J → ℝ → ℝ) (δ ρ ε : ℝ) : Prop :=
  ∀ i ∈ S, ∀ {a b : ℝ}, a < b → (∃ t ∈ Icc a b, ρ ≤ F i t) →
    volume {t ∈ Icc a b | F i t < δ} ≤ ENNReal.ofReal (ε * (b - a))

theorem HasSublevelBound.mono {S' : Set J} (h : HasSublevelBound S F δ ρ ε)
    (hsub : S' ⊆ S) : HasSublevelBound S' F δ ρ ε :=
  fun i hi ↦ h i (hsub hi)

/-- A quarter bound on an interval gives a lower bound on every subinterval
of half its length. -/
theorem HasSublevelBound.half_interval (h : HasSublevelBound S F r ρ (1 / 4))
    {i : J} (hi : i ∈ S) (hab : a < b) (hbig : ∃ t ∈ Icc a b, ρ ≤ F i t)
    {c d : ℝ} (hsub : Icc c d ⊆ Icc a b) (hlen : (b - a) / 2 ≤ d - c) :
    ∃ t ∈ Icc c d, r ≤ F i t := by
  by_contra! hsmall
  have hv : volume (Icc c d) ≤ ENNReal.ofReal (1 / 4 * (b - a)) :=
    (measure_mono (show Icc c d ⊆ {t ∈ Icc a b | F i t < r} from
      fun t ht ↦ ⟨hsub ht, hsmall t ht⟩)).trans (h i hi hab hbig)
  rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hv
  linarith

variable [Preorder J]

/-- A flag of length at most `k` leaves at most a fraction `k * ε` unmarked.
The two sublevel estimates concern individual functions. The result
controls the whole family, even if infinitely many are small at once. -/
theorem volume_unmarked_le (hk : S.chainHeight (· ≤ ·) ≤ k) (hc : ∀ i ∈ S, Continuous (F i))
    (hε : 0 < ε) (hδ : δ < r) (hhalf : HasSublevelBound S F r ρ (1 / 4))
    (hsmall : HasSublevelBound S F δ r ε) (hab : a < b)
    (hreach : ∀ i ∈ S, ∃ t ∈ Icc a b, r ≤ F i t) :
    volume {t ∈ Icc a b | ¬IsMarked S F δ ρ t} ≤ ENNReal.ofReal (k * ε * (b - a)) := by
  induction k generalizing S a b with
  | zero =>
    simp only [Nat.cast_zero, nonpos_iff_eq_zero, chainHeight_eq_zero_iff] at hk
    have hall (t : ℝ) : IsMarked S F δ ρ t := isMarked_empty (by simp [hk])
    simp [hall]
  | succ k ih =>
    let P (c d : ℝ) := ∀ i ∈ S, ∃ t ∈ Icc c d, r ≤ F i t
    let K := {t | ¬IsMarked S F δ ρ t}
    rw [show {t ∈ Icc a b | ¬IsMarked S F δ ρ t} = K ∩ Icc a b from inter_comm (Icc a b) K]
    refine volume_inter_Icc_le_of_local_bisection K P ?_ ?_ hreach
    · intro t ht
      obtain ⟨i, hi, hsmall'⟩ := exists_lt_of_not_isMarked hk ht
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp
        (isOpen_lt (hc i hi) (continuous_const (y := r))) t (hsmall'.trans hδ)
      refine ⟨η, hη, ?_⟩
      intro c d _ hp ht'
      obtain ⟨u, hu, hu'⟩ := hp i hi
      by_contra! hlen
      apply hu'.not_gt
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨(sub_le_sub hu.2 ht'.1).trans_lt hlen, (sub_le_sub ht'.2 hu.1).trans_lt hlen⟩
    intro c d hcd hp hv
    have ht : ∀ i ∈ S, ∃ t ∈ Icc c d, ρ ≤ F i t := by
      intro i hi
      by_contra! hlow
      have hsub : comparableSet S i ⊆ S := fun _ h ↦ h.1
      have hrest := ih (chainHeight_comparableSet_le hk hi) (fun j hj ↦ hc j (hsub hj))
        (hhalf.mono hsub) (hsmall.mono hsub) hcd (fun j hj ↦ hp j (hsub hj))
      have hcover : K ∩ Icc c d ⊆ {t ∈ Icc c d | F i t < δ} ∪
          {t ∈ Icc c d | ¬IsMarked (comparableSet S i) F δ ρ t} := by
        intro t h
        by_cases ht' : F i t < δ
        · exact Or.inl ⟨h.2, ht'⟩
        exact Or.inr ⟨h.2, fun hm ↦ h.1 (hm.insert_of_comparable hi
          ⟨le_of_not_gt ht', (hlow t h.2).le⟩)⟩
      apply hv.not_ge
      apply ((measure_mono hcover).trans (measure_union_le _ _)).trans
      apply (add_le_add (hsmall i hi hcd (hp i hi)) hrest).trans
      have _hlen := sub_pos.mpr hcd
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), Nat.cast_succ]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    exact ⟨fun i hi ↦ hhalf.half_interval hi hcd (ht i hi)
        (Icc_subset_Icc le_rfl (by linarith)) (by linarith),
      fun i hi ↦ hhalf.half_interval hi hcd (ht i hi)
        (Icc_subset_Icc (by linarith) le_rfl) (by linarith)⟩

/-- Uniform bounds for a class of continuous real functions.
The lower threshold can depend on the required proportion and on the
upper threshold. It is uniform in the function and the interval. -/
structure UniformSublevelBounds (P : (ℝ → ℝ) → Prop) : Prop where
  continuous : ∀ f, P f → Continuous f
  sublevel : ∀ {ε ρ : ℝ}, 0 < ε → 0 < ρ → ∃ δ ∈ Ioo 0 ρ,
    ∀ f, P f → ∀ {a b : ℝ}, a < b → (∃ t ∈ Icc a b, ρ ≤ f t) →
      volume {t ∈ Icc a b | f t < δ} ≤ ENNReal.ofReal (ε * (b - a))

variable {P : (ℝ → ℝ) → Prop}

/-- The threshold for marking is uniform over all posets of bounded height
and all functions in the given class. -/
theorem UniformSublevelBounds.exists_unmarked_bound (h : UniformSublevelBounds P)
    (k : ℕ) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ δ ∈ Ioo 0 ρ, ∀ {J : Type*} [Preorder J] (S : Set J) (F : J → ℝ → ℝ),
      S.chainHeight (· ≤ ·) ≤ k → (∀ i ∈ S, P (F i)) → ∀ {a b : ℝ}, a < b →
      (∀ i ∈ S, ∃ t ∈ Icc a b, ρ ≤ F i t) →
      volume {t ∈ Icc a b | ¬IsMarked S F δ ρ t} ≤ ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨r, hr, hhalf⟩ := h.sublevel (by norm_num : (0 : ℝ) < 1 / 4) hρ
  have he : 0 < ε / (k + 1 : ℝ) := by positivity
  obtain ⟨δ, hδ, hsmall⟩ := h.sublevel he hr.1
  refine ⟨δ, ⟨hδ.1, hδ.2.trans hr.2⟩, ?_⟩
  intro J _ S F hk hF a b hab hreach
  apply (volume_unmarked_le hk (fun i hi ↦ h.continuous _ (hF i hi)) he hδ.2
    (ρ := ρ) (fun i hi ↦ hhalf _ (hF i hi)) (fun i hi ↦ hsmall _ (hF i hi)) hab
    (fun i hi ↦ (hreach i hi).imp fun _ ht ↦ ⟨ht.1, hr.2.le.trans ht.2⟩)).trans
  apply ENNReal.ofReal_mono
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab.le)
  calc
    _ ≤ (k + 1 : ℝ) * (ε / (k + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) he.le
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- If adjoining a short candidate to a flag element costs at most the
product of their values, small candidates occur for little time.
The distinguished set `D` can consist of the rank one subgroups. -/
theorem UniformSublevelBounds.exists_short_bound (h : UniformSublevelBounds P)
    (k : ℕ) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ α ∈ Ioo 0 ρ, ∀ {J : Type*} [SemilatticeSup J] (S D : Set J) (F : J → ℝ → ℝ),
      D ⊆ S → S.chainHeight (· ≤ ·) ≤ k → (∀ i ∈ S, P (F i)) → ∀ {a b : ℝ}, a < b →
      (∀ i ∈ S, ∃ t ∈ Icc a b, ρ ≤ F i t) →
      (∀ t ∈ Icc a b, ∀ j ∈ D, F j t ≤ ρ → ∀ i ∈ S, F i t ≤ ρ → ¬j ≤ i →
        i ⊔ j ∈ S ∧ F (i ⊔ j) t ≤ F i t * F j t) →
      volume {t ∈ Icc a b | ∃ j ∈ D, F j t < α} ≤ ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨δ, hδ, hm⟩ := h.exists_unmarked_bound k hε hρ
  have hd := hδ.1
  let α := min δ (δ / ρ)
  have hα : 0 < α := by unfold α; positivity
  have ha : α ≤ δ := min_le_left ..
  refine ⟨α, ⟨hα, ha.trans_lt hδ.2⟩, ?_⟩
  intro J _ S D F hD hk hF a b hab hreach hjoin
  apply (measure_mono _).trans (hm S F hk hF hab hreach)
  rintro t ⟨ht, j, hj, hs⟩
  have hs' := hs.trans_le ha
  refine ⟨ht, fun hmark ↦ hmark.not_lt_of_sup hδ.2.le (hD hj) hs' ?_⟩
  intro i hi hfi hji
  obtain ⟨hmem, hjb⟩ := hjoin t ht j hj (hs'.trans hδ.2).le i hi hfi.2 hji
  refine ⟨hmem, hjb.trans_lt ?_⟩
  apply (mul_lt_mul_of_pos_left hs (hd.trans_le hfi.1)).trans_le
  apply (mul_le_mul_of_nonneg_right hfi.2 hα.le).trans
  rw [mul_comm]
  exact (le_div_iff₀ hρ).mp (min_le_right ..)

end Set
