/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.Height.LatticeOverPairs.SpanningCompletion
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AuxiliaryDenominator
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# The covolume lower bound from auxiliary-form estimates

For an independent family missing at most a fraction `4 / b²` of the target dimension, the
separation of the two large cutoffs absorbs the cost of completing the family with auxiliary
vectors. The resulting lower bound uses the height of the determinant ratio for the chosen twists.

The completion budget is that of `New.Data.mul_completion_cost_le` and
`New.Data.integral_forms_long` in `New/Determinant/Twist/LongForms.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

namespace TauCeti.TwistedLattice

open Module PrimePadicIso Set

/-- At the near-spanning scales, the logarithmic squared-length and denominator costs of
auxiliary vectors are absorbed by `b` per target dimension via `hcost`. The determinant-ratio
height allowance is `dim V * (b + E - H)`. If `b ≤ E`, the original family's covolume plus
twice its index is at least `dim V * (H - 3 * E)`, independently of how the scales were chosen.
The scaled auxiliary lifts must be integral at both conjugate embeddings of each chosen twist. -/
theorem covolume_add_two_mul_index_ge_of_near_spanning {T C V I : Type*} [One T] [Fintype C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Fintype I] [DecidableEq I] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) {y : I → V} (hy : LinearIndependent ℂ y)
    {c δ b x₁ E H : ℝ} (hb : 0 ≤ b) (hcost : 4 / b ^ 2 * (2 * x₁ ^ 2 * b ^ 2 + b) ≤ b)
    (hE : b ≤ E) (hnear : (1 - 4 / b ^ 2) * (finrank ℂ V : ℝ) ≤ Fintype.card I)
    (hc : L.CovolumeLE y c) (hindex : IndexLe L.integralVectors y δ)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex)
    (γ : PrimePadicIso → ℂˣ) (href : Function.Injective (L.lift 1))
    (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    {A : Set V} (hspan : Submodule.span ℂ (range y ∪ A) = ⊤)
    (hconj : ∀ v ∈ A, ∀ ι,
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hint : ∀ v ∈ A, ∀ ι, L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι (ht ι))
    (hshort : ∀ v ∈ A, ∀ σ : ℂ ≃+* ℂ, L.normSqAt σ v ≤ Real.exp (2 * x₁ ^ 2 * b ^ 2))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) b)
    (hratio : HeightLe (fun ι ↦ (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ))
      (finrank ℂ V * (b + E - H))) :
    finrank ℂ V * (H - 3 * E) ≤ c + 2 * δ := by
  have hprod := hc.add_two_mul_index_nonneg_of_span_union_eq_top hindex hy hspan t ht γ href hinj
    (fun ι v hv ↦ ⟨hint v hv ι, hconj v hv ι⟩) (fun σ v hv ↦ hshort v hv σ) hdenom hratio
  have hmissing : (finrank ℂ V : ℝ) - Fintype.card I ≤ 4 / b ^ 2 * finrank ℂ V := by
    linarith only [hnear]
  have hbudget : ((finrank ℂ V : ℝ) - Fintype.card I) * (2 * x₁ ^ 2 * b ^ 2 + b) ≤
      finrank ℂ V * b := calc
    _ ≤ (4 / b ^ 2 * finrank ℂ V) * (2 * x₁ ^ 2 * b ^ 2 + b) :=
      mul_le_mul_of_nonneg_right hmissing (by positivity)
    _ = finrank ℂ V * (4 / b ^ 2 * (2 * x₁ ^ 2 * b ^ 2 + b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcost (by positivity)
  nlinarith only [hprod, hbudget, mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (finrank ℂ V))]

end TauCeti.TwistedLattice

namespace TauCeti.OneSidedBound

open Module PrimePadicIso Real
open scoped NNReal

/-- At the admissible scales, the inverse squared clearing modulus has height at most `b`
if its squared modulus is the square of a prime-to-residue-characteristic norm power times
at most `(2 ^ D.e)^2` products of at most `5 * 3 ^ D.e'` real ratios, each of inverse height
at most `x₁`. -/
theorem AdmissibleData.heightLe_inv_norm_sq_of_turn_factors
    {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
    {α β : Type*} {A : Finset α} {B : α → Finset β} {N : PrimePadicIso → ℕ}
    {γ : PrimePadicIso → ℂ} {ratio : α → β → PrimePadicIso → ℝ} {e : ℚ}
    (hA : A.card ≤ ((2 : ℕ) ^ D.e) ^ 2)
    (hB : ∀ a ∈ A, (B a).card ≤ 5 * (3 : ℕ) ^ D.e')
    (hN : ∀ ι : PrimePadicIso, ι.prime.Coprime (N ι))
    (hγ : ∀ ι, ‖γ ι‖ ^ 2 = ((N ι : ℝ) ^ (e : ℝ) * ∏ a ∈ A, ∏ j ∈ B a, ratio a j ι) ^ 2)
    (hratio : ∀ a ∈ A, ∀ j ∈ B a, HeightLe (fun ι ↦ (ratio a j ι : ℂ)⁻¹) D.x₁) :
    HeightLe (fun ι ↦ ((‖γ ι‖ ^ 2 : ℝ) : ℂ)⁻¹) D.b := by
  have hx : (2 : ℝ) ≤ x := calc
    _ ≤ log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
    _ ≤ log (D.b : ℝ) ^ (100 : ℕ) := le_self_pow₀
      (by linarith [D.sixty_four_le_log_b]) (by decide)
    _ ≤ x := D.log_b_pow_le
  have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hmReal : ((2 : ℝ) ^ D.e) ^ 2 ≤ 4 * (x : ℝ) := calc
    _ ≤ (2 * √(x : ℝ)) ^ 2 := by gcongr; exact D.length_mem.2
    _ = 4 * x := by rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)]; norm_num
  have hm : ((2 : ℕ) ^ D.e) ^ 2 ≤ 4 * x := by exact_mod_cast hmReal
  have hx' : 2 ≤ x := by exact_mod_cast hx
  have h := heightLe_auxiliary_inv_norm_sq e B ratio hN hA hB hratio hγ
    (hx'.trans hxx₁) hxx₁
    ((pow_le_pow_right₀ D.x₁_pos (by decide : 14 ≤ 10 ^ 6)).trans D.pow_x₁_le_b) hm D.rank_mem.2
  simpa only [Complex.ofReal_inv] using h

/-- The maximum auxiliary cost per target dimension fits within the large cutoff. -/
private theorem auxiliaryCompletionCost_le {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) :
    4 / (D.b : ℝ) ^ 2 * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) ≤ D.b := by
  have hb : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
  have hb' : (256 : ℝ) ≤ D.b := by
    have hlog : (8 : ℝ) ≤ log D.b := by linarith [D.sixty_four_le_log_b]
    have he := exp_le_exp.mpr hlog
    rw [exp_log hb] at he
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) exp_one_gt_two.le 8
    rw [← exp_natCast_mul] at h
    norm_num at h
    exact h.trans he
  have hx₄ : (D.x₁ : ℝ) ^ 4 ≤ D.b := by
    exact_mod_cast (pow_le_pow_right₀ D.x₁_pos (by decide : 4 ≤ 10 ^ 6)).trans D.pow_x₁_le_b
  have hx₂ : 16 * (D.x₁ : ℝ) ^ 2 ≤ D.b := by
    by_cases h : (D.x₁ : ℝ) ^ 2 ≤ 16
    · linarith
    · calc
        _ ≤ (D.x₁ : ℝ) ^ 2 * (D.x₁ : ℝ) ^ 2 := by gcongr; exact le_of_not_ge h
        _ ≤ _ := by rwa [← pow_add]
  have hdiv : 4 / (D.b : ℝ) ≤ D.b / 2 := by
    rw [div_le_iff₀ hb]
    nlinarith
  calc
    _ = 8 * (D.x₁ : ℝ) ^ 2 + 4 / (D.b : ℝ) := by field_simp; ring
    _ ≤ _ := by linarith

/-- Given short vectors that complete the span, local integrality of their scaled lifts, and two
height bounds, the covolume plus twice the index of a near-full-rank family is at least
`dim V * (H - 3 * E)`. Here `H` is the main amount and `E` is the fourth-power logarithmic
error scale of the data. -/
theorem AdmissibleData.finrank_mul_sub_le_covolume_add_two_mul_index
    {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
    {T C V n : Type*} [One T] [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {S : T → Type*} [∀ t, NormedAddCommGroup (S t)]
    [∀ t, InnerProductSpace ℂ (S t)] [Fintype n] [DecidableEq n]
    {L : TwistedLattice S C V} {y : n → V} {c δ H : ℝ} (hc : L.CovolumeLE y c)
    (hindex : IndexLe L.integralVectors y δ) (hy : LinearIndependent ℂ y)
    (hrank : (1 - 4 / (D.b : ℝ) ^ 2) * finrank ℂ V ≤ (Fintype.card n : ℝ))
    {A : Set V} (hA : Submodule.span ℂ (Set.range y ∪ A) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex)
    (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hint : ∀ ι z, z ∈ A →
      L.lift (t ι) ((γ ι : ℂ) • z) ∈ L.integral (t ι) ι (ht ι) ∧
      L.lift (t ι) ((γ ι : ℂ) • z) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hshort : ∀ (σ : ℂ ≃+* ℂ) z, z ∈ A →
      L.normSqAt σ z ≤ exp (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) D.b) :
    let E := (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 4
    HeightLe (fun ι ↦ (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ))
      (finrank ℂ V * (D.b + E - H)) →
    finrank ℂ V * (H - 3 * E) ≤ c + 2 * δ := by
  intro E hvolume
  have hlog : (1 : ℝ) ≤ log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
  have hx : (1 : ℝ) ≤ x := Nat.one_le_cast.mpr D.x_pos
  have hf : (1 : ℝ) ≤ Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ :=
    Nat.one_le_cast.mpr Fintype.card_pos
  have hbE : (D.b : ℝ) ≤ E := by
    calc
      _ = 1 * (1 * (D.b : ℝ)) * 1 := by ring
      _ ≤ E := by exact mul_le_mul (mul_le_mul hf (mul_le_mul_of_nonneg_right hx (by positivity))
        (by positivity) (by positivity)) (one_le_pow₀ hlog) (by positivity) (by positivity)
  exact L.covolume_add_two_mul_index_ge_of_near_spanning hy (by positivity)
    (auxiliaryCompletionCost_le D) hbE hrank hc hindex t ht γ href hinj hA
    (fun z hz ι ↦ (hint ι z hz).2) (fun z hz ι ↦ (hint ι z hz).1)
    (fun z hz σ ↦ hshort σ z hz) hdenom hvolume

end TauCeti.OneSidedBound
