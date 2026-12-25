/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.MarkedFlag
public import TauCeti.MeasureTheory.Measure.Lebesgue.IntervalEstimates

/-!
# A quantitative bound for unmarked times

If each chain has at most `k` elements, `volume_unmarked_le` bounds the
fraction of unmarked times by `k * ε`. The proof uses two estimates of type
`HasSublevelBound` and induction on chain height. With `UniformSublevelBounds`,
one threshold works for all such families. The join condition in
`UniformSublevelBounds.exists_sublevel_bound_of_sup` then bounds the union of sublevel sets.

See D. Kleinbock, *An extension of quantitative nondivergence and applications
to Diophantine exponents*, Trans. Amer. Math. Soc. 360 (2008), §2.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {a b ε δ r ρ : ℝ}
variable {J : Type*} {F : J → ℝ → ℝ} {S : Set J} {k : ℕ}

/-- Any member that reaches `ρ` is below `δ` for at most a fraction `ε` of the time. -/
def HasSublevelBound (S : Set J) (F : J → ℝ → ℝ) (δ ρ ε : ℝ) : Prop :=
  ∀ i ∈ S, ∀ {a b : ℝ}, a < b → (∃ t ∈ Icc a b, ρ ≤ F i t) →
    volume {t ∈ Icc a b | F i t < δ} ≤ ENNReal.ofReal (ε * (b - a))

theorem hasSublevelBound_iff : HasSublevelBound S F δ ρ ε ↔
  ∀ i ∈ S, ∀ {a b : ℝ}, a < b → (∃ t ∈ Icc a b, ρ ≤ F i t) →
    volume {t ∈ Icc a b | F i t < δ} ≤ ENNReal.ofReal (ε * (b - a)) := Iff.rfl

theorem HasSublevelBound.mono {S' : Set J} (h : HasSublevelBound S F δ ρ ε)
    (hsub : S' ⊆ S) : HasSublevelBound S' F δ ρ ε :=
  fun i hi ↦ h i (hsub hi)

variable [Preorder J]

/-- If every chain in `S` has at most `k` elements, the unmarked times make up
at most a fraction `k * ε` of `[a, b]`.
The two sublevel estimates concern individual functions. The result
controls the whole family, even if infinitely many are small at once. -/
theorem volume_unmarked_le (hk : S.chainHeight (· ≤ ·) ≤ k) (hc : ∀ i ∈ S, Continuous (F i))
    (hε : 0 ≤ ε) (hδ : δ ≤ r) {θ : ℝ} (hθ : θ < 1 / 2)
    (hhalf : HasSublevelBound S F r ρ θ)
    (hsmall : HasSublevelBound S F δ r ε)
    (hreach : ∀ i ∈ S, ∃ t ∈ Icc a b, r ≤ F i t) :
    volume {t ∈ Icc a b | ¬IsMarked S F δ ρ t} ≤ ENNReal.ofReal (k * ε * (b - a)) := by
  induction k generalizing S a b with
  | zero =>
    have hall (t : ℝ) : IsMarked S F δ ρ t := isMarked_of_chainHeight_le_zero hk
    simp [hall]
  | succ k ih =>
    let P (c d : ℝ) := ∀ i ∈ S, ∃ t ∈ Icc c d, r ≤ F i t
    let K := {t | ¬IsMarked S F δ ρ t}
    rw [show {t ∈ Icc a b | ¬IsMarked S F δ ρ t} = K ∩ Icc a b by
      ext
      simp [K, and_comm]]
    refine volume_inter_Icc_le_of_local_bisection K P ?_ ?_ hreach
    · intro t ht
      obtain ⟨i, hi, hsmall'⟩ := exists_lt_of_not_isMarked hk ht
      obtain ⟨η, hη, hlen⟩ :=
        exists_pos_le_sub_of_continuousAt_of_lt (hc i hi).continuousAt (hsmall'.trans_le hδ)
      exact ⟨η, hη, fun c d _ hp ht' ↦ hlen c d ht' (hp i hi)⟩
    -- If a function stays below ρ, remove its index and use the lower height bound.
    intro c d hcd hp hv
    have ht : ∀ i ∈ S, ∃ t ∈ Icc c d, ρ ≤ F i t := by
      intro i hi
      by_contra! hlow
      have hsub : comparableSet S i ⊆ S := comparableSet_subset
      have hrest := ih (chainHeight_comparableSet_le hk hi) (fun j hj ↦ hc j (hsub hj))
        (hhalf.mono hsub) (hsmall.mono hsub) (fun j hj ↦ hp j (hsub hj))
      have hcover : K ∩ Icc c d ⊆ {t ∈ Icc c d | F i t < δ} ∪
          {t ∈ Icc c d | ¬IsMarked (comparableSet S i) F δ ρ t} := by
        intro t h
        by_cases ht' : F i t < δ
        · exact Or.inl ⟨h.2, ht'⟩
        exact Or.inr ⟨h.2, fun hm ↦ h.1 (hm.of_comparableSet hi
          ⟨le_of_not_gt ht', (hlow t h.2).le⟩)⟩
      apply hv.not_ge
      apply ((measure_mono hcover).trans (measure_union_le _ _)).trans
      apply (add_le_add (hsmall i hi hcd (hp i hi)) hrest).trans
      have _hlen := sub_pos.mpr hcd
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), Nat.cast_succ]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    -- A sublevel set of relative volume below one half cannot contain either half.
    have hlt : θ * (d - c) < (d - c) / 2 := by
      linarith [mul_lt_mul_of_pos_right hθ (sub_pos.mpr hcd)]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;>
      refine exists_le_of_volume_lt (f := F i) ((hhalf i hi hcd (ht i hi)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))) ?_
    · exact Icc_subset_Icc le_rfl (by linarith)
    · exact Icc_subset_Icc (by linarith) le_rfl

/-- Uniform bounds for a class of continuous real functions.
The lower threshold can depend on the required proportion and on the
upper threshold. It is uniform in the function and the interval. -/
structure UniformSublevelBounds (P : (ℝ → ℝ) → Prop) : Prop where
  continuous : ∀ f, P f → Continuous f
  sublevel : ∀ {ε ρ : ℝ}, 0 < ε → 0 < ρ → ∃ δ ∈ Ioo 0 ρ,
    ∀ f, P f → ∀ {a b : ℝ}, a < b → (∃ t ∈ Icc a b, ρ ≤ f t) →
      volume {t ∈ Icc a b | f t < δ} ≤ ENNReal.ofReal (ε * (b - a))

variable {P : (ℝ → ℝ) → Prop}

/-- For each height bound `k` and positive `ε` and `ρ`, choose `0 < δ < ρ`.
Let `S` be a set in a preorder with chain height at most `k`. If each function in the
family belongs to the class and reaches `ρ` on `[a,b]`, the volume of the unmarked
times at thresholds `δ` and `ρ` is at most `ε * (b - a)`. -/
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
  apply (volume_unmarked_le hk (fun i hi ↦ h.continuous _ (hF i hi)) he.le hδ.2.le
    (ρ := ρ) (by norm_num : (1 : ℝ) / 4 < 1 / 2) (fun i hi ↦ hhalf _ (hF i hi))
    (fun i hi ↦ hsmall _ (hF i hi))
    (fun i hi ↦ (hreach i hi).imp fun _ ht ↦ ⟨ht.1, hr.2.le.trans ht.2⟩)).trans
  apply ENNReal.ofReal_mono
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab.le)
  calc
    _ ≤ (k + 1 : ℝ) * (ε / (k + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) he.le
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- For the given class, choose `0 < α < ρ` using only `k`, `ε` and `ρ`.
Suppose `D ⊆ S`, the chain height of `S` is at most `k`, and each function indexed by
`S` belongs to the class and reaches `ρ` on `[a,b]`. At each time in this interval,
if `j ∈ D` and `i ∈ S` both have values at most `ρ` and `¬j ≤ i`, their join must
belong to `S` and have value at most the product of their values. Then the times
when some function indexed by `D` falls below `α` have volume at most `ε * (b - a)`. -/
theorem UniformSublevelBounds.exists_sublevel_bound_of_sup (h : UniformSublevelBounds P)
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
  refine ⟨ht, fun hmark ↦ hs'.not_ge (hmark.le_of_sup hδ.2.le (hD hj) ?_)⟩
  intro i hi hfi hji
  obtain ⟨hmem, hjb⟩ := hjoin t ht j hj (hs'.trans hδ.2).le i hi hfi.2 hji
  refine ⟨hmem, hjb.trans_lt ?_⟩
  have hprod : α * ρ ≤ δ := (le_div_iff₀ hρ).mp (min_le_right ..)
  calc
    F i t * F j t < F i t * α := mul_lt_mul_of_pos_left hs (hd.trans_le hfi.1)
    _ ≤ ρ * α := mul_le_mul_of_nonneg_right hfi.2 hα.le
    _ ≤ δ := by rwa [mul_comm]

/-- Suppose that every function in a family with uniform sublevel bounds reaches `ρ`
somewhere in the interval. For a suitable `δ`, the times when some value is below `δ`
and no value is in `[δ, ρ]` occupy at most a fraction `ε` of the interval. The choice of
`δ` is independent of the interval and of the size of the family. -/
theorem UniformSublevelBounds.exists_bound_of_gap (h : UniformSublevelBounds P)
    (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ δ ∈ Ioo 0 ρ, ∀ {J : Type*} (F : J → ℝ → ℝ), (∀ i, P (F i)) →
      ∀ {a b : ℝ}, a < b → (∀ i, ∃ t ∈ Icc a b, ρ ≤ F i t) →
      volume {t ∈ Icc a b | (∃ i, F i t < δ) ∧ ∀ i, F i t ≤ ρ → F i t < δ} ≤
        ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨δ, hδ, bound⟩ := h.exists_unmarked_bound 1 hε hρ
  refine ⟨δ, hδ, ?_⟩
  intro J F hf a b hab hreach
  let : Preorder J := { le := Eq, le_refl := fun _ ↦ rfl, le_trans := fun _ _ _ ↦ Eq.trans }
  have hk : (univ : Set J).chainHeight (· ≤ ·) ≤ ↑(1 : ℕ) := by
    apply chainHeight_le_natCast_iff.mpr
    intro C _ hc
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    by_contra hne
    exact (hc ha hb hne).elim hne (fun he ↦ hne (Eq.symm he))
  have hb := bound univ F hk (fun i _ ↦ hf i) hab (fun i _ ↦ hreach i)
  refine (measure_mono ?_).trans hb
  rintro t ⟨ht, ⟨j, hj⟩, hs⟩
  refine ⟨ht, ?_⟩
  intro hmark
  obtain ⟨C, _, _, hc, hl⟩ := isMarked_iff.mp hmark
  have hn (i) : i ∉ C := fun hi ↦ (hs i (hc i hi).2).not_ge (hc i hi).1
  exact (hj.trans hδ.2).not_ge (hl j (mem_univ _) (hn j) fun i hi ↦ (hn i hi).elim)

end TauCeti
