/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.FiniteType
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Almost isometric ℓ¹ blocks from extremal Rademacher type constants

If the length-`n` Rademacher type-two constant equals `√n`, the real space contains
almost isometric copies of real `ℓ¹` of dimension `n`. Consequently, excluding such
copies forces a strict gain in the finite type constant. This is the geometric input
for obtaining nontrivial type from the exclusion of finite ℓ¹ blocks.

Near equality in the second-moment bound forces every signed sum to be near its
triangle bound and the individual vector lengths to be nearly equal. Norming a signed
sum then gives simultaneous lower bounds on all signed coordinate evaluations.

The deterministic estimate `TauCeti.sub_mul_sum_norm_le_norm_sum_smul` combines a lower bound
`∑ ‖xᵢ‖ - d` for all unit-coefficient sums with a lower bound `c` on every vector length to
give a lower ℓ¹ bound with constant `c - d`, over real or complex scalars.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.3.8.
-/

public noncomputable section

open Finset
open scoped ENNReal NNReal BigOperators

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If every signed sum is within `δ` of its triangle bound, a real linear
combination loses at most `δ` times the sum of the absolute coefficients from its
weighted triangle bound. -/
theorem sum_abs_mul_norm_sub_le_norm_sum_smul (x : ι → E) {δ : ℝ}
    (hx : ∀ ε : ι → ℤˣ, (∑ i, ‖x i‖) - δ ≤ ‖∑ i, ε i • x i‖) (a : ι → ℝ) :
    (∑ i, |a i| * ‖x i‖) - δ * (∑ i, |a i|) ≤ ‖∑ i, a i • x i‖ := by
  classical
  let ε (i : ι) : ℤˣ := if 0 ≤ a i then 1 else -1
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' ℝ (∑ i, ε i • x i)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hfx
  have hle (i : ι) : f (ε i • x i) ≤ ‖x i‖ := by
    calc
      _ ≤ ‖f (ε i • x i)‖ := Real.le_norm_self _
      _ ≤ ‖f‖ * ‖ε i • x i‖ := f.le_opNorm _
      _ ≤ ‖x i‖ := by simpa only [norm_units_zsmul, one_mul] using
        mul_le_mul_of_nonneg_right hf (norm_nonneg (x i))
  have hsum : ∑ i, (‖x i‖ - f (ε i • x i)) ≤ δ := by
    rw [sum_sub_distrib, ← map_sum, hfx]
    linarith [hx ε]
  have hcoord (i : ι) : ‖x i‖ - δ ≤ f (ε i • x i) := by
    have := (single_le_sum (fun j _ ↦ sub_nonneg.mpr (hle j)) (mem_univ i)).trans hsum
    linarith
  have ha (i : ι) : |a i| * (‖x i‖ - δ) ≤ a i * f (x i) := by
    have h := mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg (a i))
    dsimp [ε] at h
    split_ifs at h with hi
    · simpa [abs_of_nonneg hi] using h
    · simpa [abs_of_neg (lt_of_not_ge hi)] using h
  calc
    _ = ∑ i, |a i| * (‖x i‖ - δ) := by
      simp only [mul_sub, sum_sub_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∑ i, a i * f (x i) := sum_le_sum fun i _ ↦ ha i
    _ = f (∑ i, a i • x i) := by simp
    _ ≤ ‖f (∑ i, a i • x i)‖ := Real.le_norm_self _
    _ ≤ ‖∑ i, a i • x i‖ := (f.le_opNorm _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (norm_nonneg _))

omit [NormedSpace ℝ E] in
/-- If every sum with unit coefficients has norm at least `∑ ‖xᵢ‖ - d` and every vector has
length at least `c`, then `(c - d) ∑ ‖aᵢ‖ ≤ ‖∑ aᵢ xᵢ‖` for all coefficients. -/
theorem sub_mul_sum_norm_le_norm_sum_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    {x : ι → E} {c d : ℝ} (hc : ∀ i, c ≤ ‖x i‖)
    (hd : ∀ θ : ι → 𝕜, (∀ i, ‖θ i‖ = 1) → ∑ i, ‖x i‖ - d ≤ ‖∑ i, θ i • x i‖)
    (a : ι → 𝕜) : (c - d) * ∑ i, ‖a i‖ ≤ ‖∑ i, a i • x i‖ := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  choose θ hθ hθa using fun i ↦ RCLike.exists_norm_mul_eq_self (a i)
  have hs := TauCeti.sum_abs_mul_norm_sub_le_norm_sum_smul (fun i ↦ θ i • x i)
    (δ := d) (fun ε ↦ by
      simpa only [norm_smul, hθ, one_mul, ← smul_comm (ε _), ← smul_assoc] using
        hd (fun i ↦ ε i • θ i) (fun i ↦ by simp [hθ])) (fun i ↦ ‖a i‖)
  simp only [abs_norm, norm_smul, hθ, one_mul] at hs
  have hlow : c * ∑ i, ‖a i‖ ≤ ∑ i, ‖a i‖ * ‖x i‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hc i, norm_nonneg (a i)]
  have heq : ∑ i, ‖a i‖ • θ i • x i = ∑ i, a i • x i := by
    congr 1
    funext i
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ← mul_smul, mul_comm _ (θ i), hθa i]
  rw [heq] at hs
  linarith

omit [NormedSpace ℝ E] in
private theorem length_deviation_sq_le {n : ℕ} (x : Fin n → E)
    (hx : ‖WithLp.toLp 2 x‖ ≤ 1) (i : Fin n) :
    (√n * ‖x i‖ - 1) ^ 2 ≤ 2 * ((n : ℝ) - rademacherSecondMoment x ^ 2) := by
  have hQ : ∑ j, ‖x j‖ ^ 2 ≤ 1 := by
    have heq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, WithLp.ofLp_toLp]
    nlinarith [norm_nonneg (WithLp.toLp 2 x)]
  have hS : ∑ j, ‖x j‖ ≤ √n :=
    (PiLp.sum_norm_le_sqrt_card_mul_norm (WithLp.toLp 2 x)).trans (by
      simpa using mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg (n : ℝ)))
  have hR := rademacherSecondMoment_le_sum_norm x
  have hS0 : 0 ≤ ∑ j, ‖x j‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR0 := rademacherSecondMoment_nonneg x
  have hRS : rademacherSecondMoment x ^ 2 ≤ √n * ∑ j, ‖x j‖ := by
    nlinarith
  have heq : ∑ j, (√n * ‖x j‖ - 1) ^ 2 =
      (n : ℝ) * (∑ j, ‖x j‖ ^ 2) - 2 * √n * (∑ j, ‖x j‖) + n := by
    simp only [sub_sq, mul_pow, mul_one, one_pow, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hi := single_le_sum (fun j (_ : j ∈ univ) ↦ sq_nonneg (√n * ‖x j‖ - 1))
    (mem_univ i)
  rw [heq] at hi
  nlinarith [mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) n)]

omit [NormedSpace ℝ E] in
private theorem signed_defect_sq_le {n : ℕ} (x : Fin n → E)
    (hx : ‖WithLp.toLp 2 x‖ ≤ 1) (ε : Fin n → ℤˣ) :
    (√n * ((∑ i, ‖x i‖) - ‖∑ i, ε i • x i‖)) ^ 2 ≤
      (n : ℝ) * Fintype.card (Fin n → ℤˣ) *
        ((n : ℝ) - rademacherSecondMoment x ^ 2) := by
  let S := ∑ i, ‖x i‖
  let t (η : Fin n → ℤˣ) := ‖∑ i, η i • x i‖
  have hS : S ≤ √n :=
    (PiLp.sum_norm_le_sqrt_card_mul_norm (WithLp.toLp 2 x)).trans (by
      simpa using mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg (n : ℝ)))
  have ht (η : Fin n → ℤˣ) : t η ≤ S :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ ↦ norm_units_zsmul _ _)
  have htn (η : Fin n → ℤˣ) : t η ^ 2 ≤ n := by
    have hη := (ht η).trans hS
    have hη0 : 0 ≤ t η := norm_nonneg _
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hsum : ∑ η, ((n : ℝ) - t η ^ 2) =
      Fintype.card (Fin n → ℤˣ) * ((n : ℝ) - rademacherSecondMoment x ^ 2) := by
    rw [rademacherSecondMoment_sq, Fintype.expect_eq_sum_div_card]
    simp only [t, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hi := single_le_sum (fun η (_ : η ∈ univ) ↦ sub_nonneg.mpr (htn η)) (mem_univ ε)
  rw [hsum] at hi
  have hd : (S - t ε) ^ 2 ≤ (n : ℝ) - t ε ^ 2 := by
    have := ht ε
    have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith [norm_nonneg (∑ i, ε i • x i),
      Real.sq_sqrt (Nat.cast_nonneg n)]
  simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_assoc] using
    mul_le_mul_of_nonneg_left (hd.trans hi) (Nat.cast_nonneg (α := ℝ) n)

omit [NormedSpace ℝ E] in
private theorem near_extremal_bounds {n : ℕ} (x : Fin n → E)
    (hx : ‖WithLp.toLp 2 x‖ ≤ 1) {δ ε : ℝ} (hε : 0 < ε)
    (hgap : (n : ℝ) - rademacherSecondMoment x ^ 2 < δ)
    (hδ₁ : 2 * δ ≤ ε ^ 2)
    (hδ₂ : (n : ℝ) * Fintype.card (Fin n → ℤˣ) * δ ≤ ε ^ 2) :
    (∀ i, |√n * ‖x i‖ - 1| ≤ ε) ∧
      ∀ η : Fin n → ℤˣ, √n * ((∑ i, ‖x i‖) - ‖∑ i, η i • x i‖) ≤ ε := by
  constructor
  · intro i
    have h := length_deviation_sq_le x hx i
    rw [abs_le]
    constructor <;> nlinarith
  · intro η
    have h := signed_defect_sq_le x hx η
    have hmul := mul_le_mul_of_nonneg_left hgap.le
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin n → ℤˣ))))
    nlinarith

omit [NormedSpace ℝ E] in
private theorem exists_near_extremal_family {n : ℕ}
    (h : rademacherTypeConstant E n = √n) {δ : ℝ} (hδ : 0 < δ) (hδn : δ < n) :
    ∃ x : Fin n → E, ‖WithLp.toLp 2 x‖ ≤ 1 ∧
      (n : ℝ) - rademacherSecondMoment x ^ 2 < δ := by
  have hlt : √((n : ℝ) - δ) < rademacherTypeConstant E n := by
    rw [h]
    exact Real.sqrt_lt_sqrt (sub_nonneg.mpr hδn.le) (by linarith)
  obtain ⟨x, hx, hlt'⟩ : ∃ x : Fin n → E,
      ‖WithLp.toLp 2 x‖ ≤ 1 ∧ √((n : ℝ) - δ) < rademacherSecondMoment x := by
    simpa only [not_forall, not_le, exists_prop] using
      mt rademacherTypeConstant_le_iff_of_norm_le_one.mpr hlt.not_ge
  refine ⟨x, hx, ?_⟩
  have := Real.sq_sqrt (sub_nonneg.mpr hδn.le)
  have := rademacherSecondMoment_nonneg x
  nlinarith [Real.sqrt_nonneg ((n : ℝ) - δ)]

private theorem exists_almost_l1_family {n : ℕ} (hn : 0 < n)
    (h : rademacherTypeConstant E n = √n) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ y : Fin n → E, (∀ i, 1 - ε ≤ ‖y i‖ ∧ ‖y i‖ ≤ 1 + ε) ∧
      ∀ η : Fin n → ℤˣ, (∑ i, ‖y i‖) - ε ≤ ‖∑ i, η i • y i‖ := by
  let K : ℝ := Fintype.card (Fin n → ℤˣ)
  let D : ℝ := 32 * ((n : ℝ) + 1) * (K + 1)
  let δ : ℝ := ε ^ 2 / D
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hD : 32 ≤ D := by dsimp [D]; nlinarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have heq : D * δ = ε ^ 2 := by dsimp [δ]; field_simp
  have hδn : δ < n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right hD hδ.le]
  obtain ⟨x, hx, hgap⟩ := exists_near_extremal_family h hδ hδn
  have hδ₁ : 2 * δ ≤ ε ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hD hδ.le]
  have hDK : (n : ℝ) * K ≤ D := by dsimp [D]; nlinarith
  have hδ₂ : (n : ℝ) * K * δ ≤ ε ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hDK hδ.le]
  obtain ⟨hlen, hsign⟩ := near_extremal_bounds x hx hε hgap hδ₁ hδ₂
  refine ⟨fun i ↦ √n • x i, ?_, ?_⟩
  · intro i
    simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact ⟨by linarith [(abs_le.mp (hlen i)).1], by linarith [(abs_le.mp (hlen i)).2]⟩
  · intro η
    have heq : (∑ i, η i • (√n • x i)) = √n • ∑ i, η i • x i := by
      rw [smul_sum]
      exact sum_congr rfl fun _ _ ↦ smul_comm _ _ _
    simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_sum, heq]
    linarith [hsign η]

private theorem l1_combination_bounds {n : ℕ} (y : Fin n → E) {ε : ℝ}
    (hy : ∀ i, 1 - ε ≤ ‖y i‖ ∧ ‖y i‖ ≤ 1 + ε)
    (hs : ∀ η : Fin n → ℤˣ, (∑ i, ‖y i‖) - ε ≤ ‖∑ i, η i • y i‖)
    (a : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    (1 - 2 * ε) * ‖a‖ ≤ ‖∑ i, a i • y i‖ ∧
      ‖∑ i, a i • y i‖ ≤ (1 + ε) * ‖a‖ := by
  have ha : ‖a‖ = ∑ i, |a i| := by
    simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs]
  have hlo : (1 - ε) * (∑ i, |a i|) ≤ ∑ i, |a i| * ‖y i‖ := by
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ by nlinarith [abs_nonneg (a i), (hy i).1]
  constructor
  · have hlow := sum_abs_mul_norm_sub_le_norm_sum_smul y hs (fun i ↦ a i)
    rw [ha]
    nlinarith
  · calc
      _ ≤ ∑ i, ‖a i • y i‖ := norm_sum_le _ _
      _ = ∑ i, |a i| * ‖y i‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i, |a i| * (1 + ε) := sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hy i).2 (abs_nonneg _)
      _ = (1 + ε) * ‖a‖ := by rw [← sum_mul, ha]; ring

/-- An extremal length-`n` type-two constant gives real linear maps from ℓ¹ of that
dimension with norm bounds `1 ± ε`. The target may be seminormed and incomplete. -/
theorem exists_piLp_one_map_of_rademacherTypeConstant_eq_sqrt {n : ℕ}
    (h : rademacherTypeConstant E n = √n) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] E,
      ∀ a, (1 - ε) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + ε) * ‖a‖ := by
  classical
  rcases n with _ | n
  · exact ⟨0, fun a ↦ by simp [Subsingleton.elim a 0]⟩
  let t := min (ε / 2) (1 / 2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htε : 2 * t ≤ ε := by dsimp [t]; linarith [min_le_left (ε / 2) (1 / 2)]
  obtain ⟨y, hy, hs⟩ := exists_almost_l1_family (Nat.succ_pos n) h ht ht1
  let T : PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ) →L[ℝ] E :=
    (Fintype.linearCombination ℝ y).toContinuousLinearMap.comp
      (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).toContinuousLinearMap
  have hT (a : PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ)) : T a = ∑ i, a i • y i := by
    simp [T, Fintype.linearCombination_apply]
  refine ⟨T, fun a ↦ ?_⟩
  rw [hT]
  obtain ⟨hlo, hup⟩ := l1_combination_bounds y hy hs a
  constructor <;> nlinarith [norm_nonneg a]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the finite type constant attains its maximal value, real ℓ¹ of that
finite dimension is finitely representable in the space. -/
theorem finitelyRepresentable_piLp_one_of_rademacherTypeConstant_eq_sqrt {n : ℕ}
    (h : rademacherTypeConstant E n = √n) :
    FinitelyRepresentable ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) E := by
  apply finitelyRepresentable_iff.mpr
  intro S _ ε hε
  obtain ⟨T, hT⟩ := exists_piLp_one_map_of_rademacherTypeConstant_eq_sqrt h hε
  refine ⟨T.comp S.subtypeL, fun a ↦ ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.norm_coe]
    using hT a

/-- Excluding almost isometric real ℓ¹ blocks of length `n` forces a strict gain
in the length-`n` Rademacher type-two constant. -/
theorem rademacherTypeConstant_lt_sqrt_of_not_finitelyRepresentable {n : ℕ}
    (h : ¬ FinitelyRepresentable ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) E) :
    rademacherTypeConstant E n < √n := by
  refine lt_of_le_of_ne (rademacherTypeConstant_le_sqrt n) ?_
  exact fun heq ↦ h (finitelyRepresentable_piLp_one_of_rademacherTypeConstant_eq_sqrt heq)

end TauCeti
