/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Almost maximal Rademacher sums and finite ℓ¹ embeddings

If every signed sum of a finite family nearly attains its triangle bound, norming
functionals for those sums give lower bounds for every real linear combination.
After normalizing the vectors, these bounds produce almost isometric embeddings of
finite real ℓ¹ spaces. This is the near-equality argument relating finite Rademacher
estimates to exclusion of finite ℓ¹ blocks.

If the finite real ℓ¹ space is not finitely representable in a real normed space,
one constant strictly below the square root of the number of coordinates bounds all
Rademacher second moments on the quadratic unit ball. No completeness is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.3.8.
-/

public noncomputable section

open Finset
open scoped BigOperators

namespace TauCeti

section Seminormed

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

omit [DecidableEq ι] in
/-- If all signed sums are within `δ` of their triangle bound, every real linear
combination has the corresponding weighted ℓ¹ lower bound. -/
theorem sum_abs_mul_norm_sub_le_norm_sum_smul (x : ι → E) {δ : ℝ}
    (hx : ∀ ε : ι → ℤˣ, (∑ i, ‖x i‖) - δ ≤ ‖∑ i, ε i • x i‖) (a : ι → ℝ) :
    (∑ i, |a i| * (‖x i‖ - δ)) ≤ ‖∑ i, a i • x i‖ := by
  let ε (i : ι) : ℤˣ := if 0 ≤ a i then 1 else -1
  obtain ⟨f, hf, heq⟩ := exists_dual_vector'' ℝ (∑ i, ε i • x i)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at heq
  have hfi (i : ι) : f (ε i • x i) ≤ ‖x i‖ := by
    calc
      _ ≤ ‖f (ε i • x i)‖ := Real.le_norm_self _
      _ ≤ ‖f‖ * ‖ε i • x i‖ := f.le_opNorm _
      _ ≤ ‖x i‖ := by simpa using mul_le_of_le_one_left (norm_nonneg (x i)) hf
  have hsum : ∑ i, (‖x i‖ - f (ε i • x i)) ≤ δ := by
    rw [sum_sub_distrib, ← map_sum, heq]
    linarith [hx ε]
  have hlo (i : ι) : ‖x i‖ - δ ≤ f (ε i • x i) := by
    have := (single_le_sum (fun j _ ↦ sub_nonneg.mpr (hfi j)) (mem_univ i)).trans hsum
    linarith
  have ha (i : ι) : a i • x i = |a i| • (ε i • x i) := by
    dsimp only [ε]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  calc
    _ ≤ ∑ i, |a i| * f (ε i • x i) :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hlo i) (abs_nonneg _)
    _ = f (∑ i, a i • x i) := by simp_rw [ha, map_sum, map_smul]; rfl
    _ ≤ ‖f (∑ i, a i • x i)‖ := Real.le_norm_self _
    _ ≤ ‖∑ i, a i • x i‖ := (f.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hf)

omit [DecidableEq ι] in
/-- Almost maximal signed sums of vectors of norms at least `t > 0` yield a
contractive ℓ¹ synthesis map with lower bound `1 - δ / t`. -/
theorem exists_l1_map_of_sum_norm_sub_le (x : ι → E) {t δ : ℝ}
    (ht : 0 < t) (htx : ∀ i, t ≤ ‖x i‖)
    (hx : ∀ ε : ι → ℤˣ, (∑ i, ‖x i‖) - δ ≤ ‖∑ i, ε i • x i‖) :
    ∃ T : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] E, ∀ a,
      (1 - δ / t) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ ‖a‖ := by
  have hδ : 0 ≤ δ := by
    have hb := hx (fun _ ↦ 1)
    simp only [one_smul] at hb
    linarith [norm_sum_le univ x]
  let y (i : ι) : E := ‖x i‖⁻¹ • x i
  let T : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] E :=
    (Fintype.linearCombination ℝ y).toContinuousLinearMap.comp
      (PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap
  have hnorm (i : ι) : 0 < ‖x i‖ := ht.trans_le (htx i)
  have hy (i : ι) : ‖y i‖ = 1 := by
    simp [y, norm_smul, (hnorm i).ne']
  have hT (a : PiLp 1 (fun _ : ι ↦ ℝ)) : T a = ∑ i, (a i / ‖x i‖) • x i := by
    simp [T, y, Fintype.linearCombination_apply, smul_smul, div_eq_mul_inv]
  refine ⟨T, fun a ↦ ⟨?_, ?_⟩⟩
  · rw [hT, PiLp.norm_eq_of_L1, mul_sum]
    refine (sum_le_sum fun i _ ↦ ?_).trans
      (sum_abs_mul_norm_sub_le_norm_sum_smul x hx (fun i ↦ a i / ‖x i‖))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hnorm i)]
    have hd : δ / ‖x i‖ ≤ δ / t := div_le_div_of_nonneg_left hδ ht (htx i)
    have he : |a i| / ‖x i‖ * (‖x i‖ - δ) = |a i| * (1 - δ / ‖x i‖) := by
      field_simp [(hnorm i).ne']
    rw [he, mul_comm (1 - δ / t)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  · calc
      ‖T a‖ = ‖∑ i, a i • y i‖ := by simp [T, Fintype.linearCombination_apply]
      _ ≤ ∑ i, ‖a i • y i‖ := norm_sum_le _ _
      _ = ‖a‖ := by simp [norm_smul, hy, PiLp.norm_eq_of_L1]

omit [DecidableEq ι] [NormedSpace ℝ E] in
private theorem norm_ge_of_near_triangle_bound (x : ι → E) {r t δ : ℝ}
    (ht : 0 < t) (hrt : 2 * r * t = 1) (hcard : 4 * (Fintype.card ι : ℝ) * t ^ 2 = 1)
    (hδ : δ ≤ t / 8) (hq : ∑ i, ‖x i‖ ^ 2 ≤ 1)
    (hL : r - δ < ∑ i, ‖x i‖) : ∀ i, t ≤ ‖x i‖ := by
  -- Near equality in Cauchy–Schwarz makes every length close to the common length `2t`.
  have hid : ∑ i, (‖x i‖ - 2 * t) ^ 2 =
      (∑ i, ‖x i‖ ^ 2) - 4 * t * (∑ i, ‖x i‖) + 1 := by
    calc
      _ = ∑ i, (‖x i‖ ^ 2 - 4 * t * ‖x i‖ + 4 * t ^ 2) := by
        congr 1; ext i; ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
          nsmul_eq_mul]
        nlinarith [hcard]
  have hv : ∑ i, (‖x i‖ - 2 * t) ^ 2 < 4 * t * δ := by
    rw [hid]
    have := mul_lt_mul_of_pos_left hL (by positivity : 0 < 4 * t)
    nlinarith
  intro i
  have hi := single_le_sum (fun j _ ↦ sq_nonneg (‖x j‖ - 2 * t)) (mem_univ i)
  have hd := mul_le_mul_of_nonneg_left hδ ht.le
  nlinarith [hv, norm_nonneg (x i)]

omit [NormedSpace ℝ E] in
private theorem signed_deficit_le_of_near_secondMoment (x : ι → E) {r δ : ℝ}
    (hr : 0 < r) (hδr : δ ≤ r / 2)
    (hL : (∑ i, ‖x i‖) ≤ r) (hR : r - δ < rademacherSecondMoment x)
    (ε : ι → ℤˣ) :
    (∑ i, ‖x i‖) - ‖∑ i, ε i • x i‖ ≤ 4 * Fintype.card (ι → ℤˣ) * δ := by
  let L := ∑ i, ‖x i‖
  let N (ε : ι → ℤˣ) := ‖∑ i, ε i • x i‖
  have hN (ε : ι → ℤˣ) : N ε ≤ L := by
    simpa [N, L] using (norm_sum_le univ (fun i ↦ ε i • x i))
  have hRle : rademacherSecondMoment x ≤ L := rademacherSecondMoment_le_sum_norm x
  have hR0 := rademacherSecondMoment_nonneg x
  have hδ : 0 ≤ δ := by linarith
  have hL0 : 0 ≤ L := sum_nonneg fun i _ ↦ norm_nonneg _
  -- Each squared deficit is nonnegative, so the total deficit controls every sign pattern.
  have htotal : ∑ ε : ι → ℤˣ, (L ^ 2 - N ε ^ 2) =
      Fintype.card (ι → ℤˣ) * (L ^ 2 - rademacherSecondMoment x ^ 2) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      rademacherSecondMoment_sq, mul_sub, Fintype.card_mul_expect]
  have hN0 (η : ι → ℤˣ) : 0 ≤ N η := norm_nonneg _
  have hi := single_le_sum (fun η _ ↦ sub_nonneg.mpr
    (sq_le_sq₀ (hN0 η) hL0 |>.2 (hN η))) (mem_univ ε)
  rw [htotal] at hi
  have hsq : L ^ 2 - rademacherSecondMoment x ^ 2 ≤ 2 * r * δ := by
    nlinarith [hR0, hδ]
  have hmul := mul_le_mul_of_nonneg_left hsq
    (Nat.cast_nonneg (Fintype.card (ι → ℤˣ)) : (0 : ℝ) ≤ _)
  have hfactor : r / 2 * (L - N ε) ≤ L ^ 2 - N ε ^ 2 := by
    have := mul_nonneg (by linarith [hN0 ε] : 0 ≤ L + N ε - r / 2)
      (sub_nonneg.mpr (hN ε))
    nlinarith
  have := mul_le_mul_of_nonneg_left (hfactor.trans (hi.trans hmul))
    (by positivity : 0 ≤ 2 / r)
  field_simp at this
  nlinarith

private theorem l1_embedding_of_near_secondMoment_aux (x : ι → E) {r t δ η : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hrt : 2 * r * t = 1)
    (hcard : 4 * (Fintype.card ι : ℝ) * t ^ 2 = 1)
    (hδt : δ ≤ t / 8) (hδr : δ ≤ r / 2)
    (hδη : 4 * Fintype.card (ι → ℤˣ) * δ ≤ η * t)
    (hq : ∑ i, ‖x i‖ ^ 2 ≤ 1) (hL : (∑ i, ‖x i‖) ≤ r)
    (hR : r - δ < rademacherSecondMoment x) :
    ∃ T : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] E, ∀ a,
      (1 - η) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ ‖a‖ := by
  have hlo := norm_ge_of_near_triangle_bound x ht hrt hcard hδt hq
    (hR.trans_le (rademacherSecondMoment_le_sum_norm x))
  have hdef (ε : ι → ℤˣ) : (∑ i, ‖x i‖) -
      4 * Fintype.card (ι → ℤˣ) * δ ≤ ‖∑ i, ε i • x i‖ := by
    linarith [signed_deficit_le_of_near_secondMoment x hr hδr hL hR ε]
  obtain ⟨T, hT⟩ := exists_l1_map_of_sum_norm_sub_le x ht hlo hdef
  refine ⟨T, fun a ↦ ⟨?_, (hT a).2⟩⟩
  exact (mul_le_mul_of_nonneg_right (by
    have := (div_le_iff₀ ht).2 hδη
    linarith) (norm_nonneg a)).trans (hT a).1

private theorem exists_threshold_l1_embedding [Nonempty ι] {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ c < √(Fintype.card ι) ∧
      ∀ x : ι → E, ‖WithLp.toLp 2 x‖ ≤ 1 → c < rademacherSecondMoment x →
        ∃ T : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] E, ∀ a,
          (1 - η) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ ‖a‖ := by
  let r : ℝ := √(Fintype.card ι)
  let t : ℝ := 1 / (2 * r)
  let K : ℝ := Fintype.card (ι → ℤˣ)
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  have ht : 0 < t := by positivity
  have hK : 0 < K := by
    dsimp only [K]
    exact_mod_cast (Fintype.card_pos (α := ι → ℤˣ))
  have hrt : 2 * r * t = 1 := by dsimp [t]; field_simp
  have hr2 : r ^ 2 = Fintype.card ι := Real.sq_sqrt (Nat.cast_nonneg _)
  have hcard : 4 * (Fintype.card ι : ℝ) * t ^ 2 = 1 := by
    nlinarith [sq_nonneg (2 * r * t - 1)]
  let δ := min (min (t / 8) (r / 2)) (η * t / (4 * K))
  have hδ : 0 < δ := by positivity
  have hδt : δ ≤ t / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδη : 4 * K * δ ≤ η * t := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * K)).1 (min_le_right _ _ : δ ≤ _)
    nlinarith
  refine ⟨r - δ, by linarith, by dsimp only [r] at *; linarith, ?_⟩
  intro x hx hR
  have hL : (∑ i, ‖x i‖) ≤ r :=
    (PiLp.sum_norm_le_sqrt_card_mul_norm (WithLp.toLp 2 x)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx hr.le)
  have hq : ∑ i, ‖x i‖ ^ 2 ≤ 1 := by
    have := sq_le_sq₀ (norm_nonneg (WithLp.toLp 2 x)) zero_le_one |>.2 hx
    simpa only [PiLp.norm_sq_eq_of_L2, one_pow] using this
  exact l1_embedding_of_near_secondMoment_aux x hr ht hrt hcard hδt hδr hδη hq hL hR

end Seminormed

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Excluding almost isometric copies of a finite real ℓ¹ space forces a strict
Rademacher second-moment bound on the quadratic unit ball. In particular the optimal
finite type-two constant is strictly less than the square root of the dimension. -/
theorem exists_rademacherSecondMoment_lt_sqrt_of_not_finitelyRepresentable
    (h : ¬ FinitelyRepresentable ℝ (PiLp 1 (fun _ : ι ↦ ℝ)) E) :
    ∃ c : ℝ, 0 ≤ c ∧ c < √(Fintype.card ι) ∧
      ∀ x : ι → E, ‖WithLp.toLp 2 x‖ ≤ 1 → rademacherSecondMoment x ≤ c := by
  classical
  by_contra! hgap
  apply h
  rw [finitelyRepresentable_iff]
  intro S _ η hη
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun a ↦ by simp [Subsingleton.elim a 0]⟩
  obtain ⟨c, hc, hcr, htest⟩ := exists_threshold_l1_embedding (ι := ι) (E := E) hη
  obtain ⟨x, hx, hxc⟩ := hgap c hc.le hcr
  obtain ⟨T, hT⟩ := htest x hx hxc
  refine ⟨T.comp S.subtypeL, fun a ↦ ⟨?_, ?_⟩⟩
  · simpa using (hT a.val).1
  · simpa using ((hT a.val).2.trans
      (le_mul_of_one_le_left (norm_nonneg a.val) (by linarith : 1 ≤ 1 + η)))

end TauCeti
