/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.DivisibilityNormalization
public import TauCeti.RepresentationTheory.Subrepresentation.ProjectedTranslate
import TauCeti.NumberTheory.Height.LatticeOverPairs.Seminorm
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ShortForms
import TauCeti.RepresentationTheory.BoundedCoefficient
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentCoefficients

/-!
# Short generators after normalizing projected theta lifts

At each conjugate, first sum the squared sizes of the projected translates over the free
level classes. Then multiply by the rational inverse gain factor: its logarithmic bound
cancels the log-weighted prime gains in the estimate before projection. A source generating
set with the pointwise estimate before projection therefore gives short generators for the
covolume comparison in the twisted lattice.

This is the transfer in `New.Data.span_short_integralRamified_eq_top` in
[`New/Reduction/ShortAndEnough.lean` of lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean
-/

public section

open Finset Real Representation
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
variable {G U W E C K T : Type*} [Group G] [Fintype G] [Fintype C] [Fintype K] [One T]
  [AddCommMonoid U] [Module ℂ U] [AddCommMonoid W] [Module ℂ W] [SeminormedAddCommGroup E]
  [Module ℂ E] [IsBoundedSMul ℂ E]
  {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
  {ρ : Representation ℂ G W} {e₀ : MonoidAlgebra ℂ G}
  (hc : e₀ ∈ Subring.center (MonoidAlgebra ℂ G))

local notation "f" => Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ
local notation "uE" => (f : ℝ) * ((x : ℝ) * D.b) * log (D.b : ℝ) ^ 3
local notation "gainLog" => ∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p : ℕ)

/-- The order-scaled central projection followed by rational gain normalization turns the
pointwise estimate on unprojected translates into a bound for the conjugated squared norm.
The map `A` is the Poincaré map divided by the nonzero seesaw constant in the application.
The maps `ev` observe its lifted values after conjugating coordinates by `σ`; on the projected
space their class sum bounds the twisted-lattice norm. The exponent `H` is the main amount less
the weighted prime remainder. -/
theorem normSqAt_normalizedProjectedTranslate_le
    (he : IsIdempotentElem e₀) (A : U →ₗ[ℂ] W) (loss : Nat.Primes → ℝ)
    (hloss : ∀ p ∈ insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁),
      loss p ≤ allowedLoss P.d D.x₁ (2 ^ D.e) D.N f (x * D.b) D.b p.val)
    (L : TwistedLattice S K (IntertwiningMap.centralAlgebraMul ρ hc).range.toSubmodule)
    (σ : ℂ ≃+* ℂ) (ev : C → W →ₛₗ[σ.toRingHom] E)
    (hclass : ∀ v, L.normSqAt σ v ≤ ∑ i, ‖ev i (v : W)‖ ^ 2)
    (hcost : log (Fintype.card C : ℝ) + 4 * log (Fintype.card G : ℝ) ≤ (x : ℝ) ^ 99)
    {H : ℝ} (v : U) (s : G)
    (hv : ∀ i g, ‖ev i (ρ g (A v))‖ ^ 2 ≤ exp (H + 2 * gainLog + 2 * uE)) :
    L.normSqAt σ ((IntertwiningMap.centralAlgebraMul ρ hc).normalizedProjectedTranslate A
      ((D.inverseGainFactor loss : ℂ) * (Fintype.card G : ℂ)) s v) ≤
        exp (H + (f : ℝ) * ((x : ℝ) * D.b) * log (D.b : ℝ) ^ 4) := by
  classical
  let w := (IntertwiningMap.centralAlgebraMul ρ hc).normalizedProjectedTranslate A
    (Fintype.card G : ℂ) s v
  have hw : L.normSqAt σ w ≤ exp (H + 2 * gainLog + 2 * uE + (x : ℝ) ^ 99) := by
    refine (hclass w).trans ?_
    have hb := ρ.sum_norm_sq_card_smul_asAlgebraHom_apply_le e₀ (A v) s univ ev
      (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (he.norm_map_coeff_le_one hc σ) (fun i _ ↦ hv i)
    have hsum : (∑ i, ‖ev i (w : W)‖ ^ 2) ≤ (Fintype.card G : ℝ) ^ 4 *
        ((Fintype.card C : ℝ) * exp (H + 2 * gainLog + 2 * uE)) := by
      rw [← IntertwiningMap.centralAlgebraMul_apply ρ hc (ρ s (A v))] at hb
      simpa only [w, IntertwiningMap.coe_normalizedProjectedTranslate_apply, Nat.cast_smul_eq_nsmul,
        one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] using hb
    refine hsum.trans ?_
    rcases isEmpty_or_nonempty C with hC | hC
    · simp [Fintype.card_eq_zero, exp_nonneg]
    · have hC₀ : (0 : ℝ) < Fintype.card C := by positivity
      have hG₀ : (0 : ℝ) < Fintype.card G := by positivity
      rw [← exp_log hC₀, ← exp_log hG₀, ← exp_natCast_mul, ← exp_add, ← exp_add, exp_le_exp]
      push_cast
      linarith only [hcost]
  have hscale : (IntertwiningMap.centralAlgebraMul ρ hc).normalizedProjectedTranslate A
      ((D.inverseGainFactor loss : ℂ) * (Fintype.card G : ℂ)) s v =
        (D.inverseGainFactor loss : ℂ) • w := by
    dsimp only [w]
    rw [IntertwiningMap.normalizedProjectedTranslate_eq_smul _ A
      ((D.inverseGainFactor loss : ℂ) * (Fintype.card G : ℂ)),
      IntertwiningMap.normalizedProjectedTranslate_eq_smul _ A (Fintype.card G : ℂ)]
    simp only [LinearMap.smul_apply, mul_smul]
  have hxb : x ^ 98 ≤ D.b := calc
    _ ≤ D.x₁ := (pow_le_pow_right₀ D.x_pos (by decide : 98 ≤ 10 ^ 6)).trans D.pow_x_le_x₁
    _ ≤ D.b := (Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b
  have hpos : (0 : ℝ) < (D.inverseGainFactor loss : ℝ) := by
    exact_mod_cast D.inverseGainFactor_pos loss
  have hlog := D.log_inverseGainFactor_le_of_le_allowedLoss loss hloss
  -- Use the real size of `w`, so no normed-space structure on the target of the chain is needed.
  have hf : 1 ≤ (f : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hxb' : (x : ℝ) ^ 98 ≤ (D.b : ℝ) := by exact_mod_cast hxb
  have hbound := norm_sq_smul_le_exp_of_prime_gain_bound
    (D.inverseGainFactor loss : ℝ) (√(L.normSqAt σ w)) hf (Nat.one_le_cast.mpr D.x_pos)
    hxb' (by linarith [D.sixty_four_le_log_b])
    (by simpa only [Real.norm_eq_abs, abs_of_pos hpos] using hlog)
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),
      sq_sqrt (L.normSqAt_nonneg σ w)] using hw)
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  rw [hscale, L.normSqAt_rat_smul, ← Rat.norm_cast_real]
  simpa only [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),
    sq_sqrt (L.normSqAt_nonneg σ w)] using hbound

/-- If integral source vectors satisfying the unprojected pointwise bound span the source, then
integral source vectors whose every normalized projected translate is short also span it.
Integrality here is the source condition `X`; the conclusion bounds the distinguished lift at
every complex field automorphism, without claiming that the normalized images are integral. -/
theorem span_short_normalizedProjectedTranslate_eq_top
    (he : IsIdempotentElem e₀) (A : U →ₗ[ℂ] W) (loss : Nat.Primes → ℝ)
    (hloss : ∀ p ∈ insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁),
      loss p ≤ allowedLoss P.d D.x₁ (2 ^ D.e) D.N f (x * D.b) D.b p.val)
    (L : TwistedLattice S K (IntertwiningMap.centralAlgebraMul ρ hc).range.toSubmodule)
    (ev : ∀ σ : ℂ ≃+* ℂ, C → W →ₛₗ[σ.toRingHom] E)
    (hclass : ∀ σ v, L.normSqAt σ v ≤ ∑ i, ‖ev σ i (v : W)‖ ^ 2)
    (hcost : log (Fintype.card C : ℝ) + 4 * log (Fintype.card G : ℝ) ≤ (x : ℝ) ^ 99)
    (X : Set U) {H : ℝ}
    (hspan : Submodule.span ℂ {v ∈ X | ∀ σ i g,
      ‖ev σ i (ρ g (A v))‖ ^ 2 ≤ exp (H + 2 * gainLog + 2 * uE)} = ⊤) :
    Submodule.span ℂ {v ∈ X | ∀ σ s,
      L.normSqAt σ ((IntertwiningMap.centralAlgebraMul ρ hc).normalizedProjectedTranslate A
        ((D.inverseGainFactor loss : ℂ) * (Fintype.card G : ℂ)) s v) ≤
          exp (H + (f : ℝ) * ((x : ℝ) * D.b) * log (D.b : ℝ) ^ 4)} = ⊤ := by
  refine top_unique (hspan ▸ Submodule.span_mono ?_)
  rintro v ⟨hv, hsize⟩
  exact ⟨hv, fun σ s ↦ D.normSqAt_normalizedProjectedTranslate_le hc he A loss hloss
    L σ (ev σ) (hclass σ) hcost v s (hsize σ)⟩

end TauCeti.OneSidedBound.AdmissibleData
