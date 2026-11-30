/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.SpanningCompletion
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData

import TauCeti.NumberTheory.Height.RatioProducts
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# The lower covolume bound from auxiliary forms

To bound the covolume plus twice the index of a nearly complete family of target forms,
complete it with short forms whose twisted lifts can be made integral. The rank deficit pays
for the completion; the height of the ratio of determinants supplies the main term.

The comparison and its scales are those of `New.Data.integral_forms_long` and
`New.Data.mul_completion_cost_le` in
[lsernau/grh-lean, `New/Determinant/Twist/LongForms.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

open Module Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

open PrimePadicIso

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

-- The determinant-height and basis-completion estimates both use this scale separation.
private theorem secondCutoff_sq_budget (D : AdmissibleData P vacuumBound x) :
    128 * (D.x₁ : ℝ) ^ 2 ≤ D.b := by
  have hx : (2 : ℝ) ≤ x := calc
    _ ≤ log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
    _ ≤ log (D.b : ℝ) ^ (100 : ℕ) := le_self_pow₀ (by linarith [D.sixty_four_le_log_b]) (by decide)
    _ ≤ x := D.log_b_pow_le
  have hX : (2 : ℝ) ≤ D.x₁ :=
    hx.trans (by exact_mod_cast (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁)
  calc
    _ = (2 : ℝ) ^ 7 * (D.x₁ : ℝ) ^ 2 := by norm_num
    _ ≤ (D.x₁ : ℝ) ^ 7 * (D.x₁ : ℝ) ^ 2 := by gcongr
    _ = (D.x₁ : ℝ) ^ 9 := by ring
    _ ≤ (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ) := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ D.b := by exact_mod_cast D.pow_x₁_le_b

/-- The height of the inverse squared clearing factor is at most `b` when its modulus is
a prime-to-residue-characteristic norm power times at most `m²` products, each of at most
`5r` ratios of inverse height at most `x₁`. These products include the ratios attached to
the turns of the two-grid paths. -/
theorem heightLe_inv_norm_sq_of_turn_factors (D : AdmissibleData P vacuumBound x)
    {α β : Type*} {A : Finset α} {B : α → Finset β} {N : PrimePadicIso → ℕ}
    {γ : PrimePadicIso → ℂ} {ratio : α → β → PrimePadicIso → ℝ} {e : ℚ}
    (hA : A.card ≤ ((2 : ℕ) ^ D.e) ^ 2)
    (hB : ∀ a ∈ A, (B a).card ≤ 5 * (3 : ℕ) ^ D.e')
    (hN : ∀ ι : PrimePadicIso, ι.prime.Coprime (N ι))
    (hγ : ∀ ι, ‖γ ι‖ = (N ι : ℝ) ^ (e : ℝ) * ∏ a ∈ A, ∏ j ∈ B a, ratio a j ι)
    (hratio : ∀ a ∈ A, ∀ j ∈ B a, HeightLe (fun ι ↦ ((ratio a j ι)⁻¹ : ℝ)) D.x₁) :
    HeightLe (fun ι ↦ ((‖γ ι‖ ^ 2 : ℝ) : ℂ)⁻¹) D.b := by
  have h := heightLe_inv_rpow_mul_prod (f := fun a j ι ↦ (ratio a j ι : ℂ))
    (Nat.cast_nonneg D.x₁) hB
    (fun a ha j hj ↦ by simpa only [Complex.ofReal_inv] using hratio a ha j hj) hN e
  have hlength : ((2 : ℝ) ^ D.e) ^ 2 ≤ 4 * x := calc
    _ ≤ (2 * √(x : ℝ)) ^ 2 := by gcongr; exact D.length_mem.2
    _ = 4 * x := by rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)]; norm_num
  have hA' : (A.card : ℝ) ≤ ((2 : ℝ) ^ D.e) ^ 2 := by exact_mod_cast hA
  have hR : (3 : ℝ) ^ D.e' ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast D.rank_mem.2
  have hX : (x : ℝ) ^ 6 ≤ D.x₁ := by
    exact_mod_cast (pow_le_pow_right₀ D.x_pos (by decide : 6 ≤ 10 ^ 6)).trans D.pow_x_le_x₁
  refine (h.pow 2).mono ?_ (fun ι ↦ ?_)
  · calc
      _ ≤ 2 * ((4 * (x : ℝ)) * (5 * (3 * (x : ℝ) ^ 5)) * D.x₁) := by
        push_cast
        gcongr
        exact hA'.trans hlength
      _ = 120 * (x : ℝ) ^ 6 * D.x₁ := by ring
      _ ≤ 128 * (D.x₁ : ℝ) ^ 2 := by
        have hcoeff : 120 * (x : ℝ) ^ 6 ≤ 128 * D.x₁ := by gcongr; norm_num
        simpa only [mul_assoc, ← sq (D.x₁ : ℝ)] using
          mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg D.x₁)
      _ ≤ D.b := D.secondCutoff_sq_budget
  · simp only [Pi.pow_apply, ← Complex.ofReal_mul, ← Complex.ofReal_prod, ← hγ,
      Complex.ofReal_pow, inv_pow, le_refl]

/-- The total cost of a completion, including a denominator height of `b` per auxiliary form,
is at most `b` per target dimension when at most a fraction `4 / b²` of the basis is missing. -/
theorem completion_cost_le (D : AdmissibleData P vacuumBound x) {n d : ℕ}
    (hrank : (1 - 4 / (D.b : ℝ) ^ 2) * d ≤ n) :
    (↑(d - n) : ℝ) * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) ≤ (d : ℝ) * D.b := by
  have hb : 64 ≤ (D.b : ℝ) := D.sixty_four_le_log_b.trans (log_le_self (by positivity))
  have hX := D.secondCutoff_sq_budget
  have hdiff : (↑(d - n) : ℝ) ≤ 4 / (D.b : ℝ) ^ 2 * d := by
    by_cases h : n ≤ d
    · rw [Nat.cast_sub h]
      linarith only [hrank]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
      positivity
  calc
    _ ≤ (4 / (D.b : ℝ) ^ 2 * d) * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) := by gcongr
    _ = (d : ℝ) * (8 * (D.x₁ : ℝ) ^ 2 + 4 / D.b) := by field_simp; ring
    _ ≤ (d : ℝ) * D.b := by
      have hsmall : 4 / (D.b : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      gcongr
      linarith

/-- The lower covolume-plus-index comparison at admissible scales. A family of short
auxiliary forms spanning modulo `y` supplies the missing basis vectors. Use any allowed
choice of twist at each embedding with inverse squared clearing factor of height at most `b`
and with the indicated height bound on the ratio of Gram determinants. -/
theorem covolume_add_two_mul_index_ge_of_auxiliary_forms (D : AdmissibleData P vacuumBound x)
    {T C V n : Type*} [One T] [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {S : T → Type*} [∀ t, NormedAddCommGroup (S t)]
    [∀ t, InnerProductSpace ℂ (S t)] [Fintype n] [DecidableEq n]
    (L : TwistedLattice S C V) {y : n → V} {H c δ : ℝ}
    (hy : LinearIndependent ℂ y)
    (hrank : (1 - 4 / (D.b : ℝ) ^ 2) * finrank ℂ V ≤ (Fintype.card n : ℝ))
    (hc : L.CovolumeLE y c) (hindex : IndexLe L.integralVectors y δ)
    {U : Set V} (hspan : Submodule.span ℂ (Set.range y ∪ U) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex) (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hconj : ∀ v ∈ U, ∀ ι,
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hint : ∀ v ∈ U, ∀ ι, L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι (ht ι))
    (hshort : ∀ v ∈ U, ∀ σ, L.normSqAt σ v ≤ exp (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) D.b)
    (hvolume : HeightLe (fun ι ↦ (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ))
      (finrank ℂ V * (D.b + (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
        (x * (D.b : ℝ)) * log D.b ^ 4 - H))) :
    (finrank ℂ V : ℝ) * (H - 3 * ((Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
      (x * (D.b : ℝ)) * log D.b ^ 4)) ≤ c + 2 * δ := by
  have h := hc.add_two_mul_index_nonneg_of_span hindex hy hspan t ht γ href hinj
    hconj hint hshort hdenom hvolume
  let f : ℝ := Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ
  have hf : 1 ≤ f := by
    dsimp only [f]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := (ZMod (P.q₁ (22 * D.e)))ˣ)))
  have hx : 1 ≤ (x : ℝ) := by exact_mod_cast D.x_pos
  have hlog : 1 ≤ log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
  have hb : (D.b : ℝ) ≤ f * (x * (D.b : ℝ)) * log D.b ^ 4 := calc
    _ ≤ x * (D.b : ℝ) := le_mul_of_one_le_left (by positivity) hx
    _ ≤ f * (x * (D.b : ℝ)) := le_mul_of_one_le_left (by positivity) hf
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog)
  have hbudget := D.completion_cost_le hrank
  have habsorb := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (finrank ℂ V))
  dsimp only [f] at habsorb
  nlinarith only [h, hbudget, habsorb]

end TauCeti.OneSidedBound.AdmissibleData
