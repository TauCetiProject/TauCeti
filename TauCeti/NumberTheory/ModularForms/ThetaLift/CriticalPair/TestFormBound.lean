/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.Pigeonhole
public import TauCeti.GroupTheory.FiniteAbelian.UltrametricFourier
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# A test form whose pairing with the lift has a large absolute value

Let `G` be a commutative group with a subgroup `H` of finite index, `rep` a set of representatives
of `G ⧸ H`, `ι : ℂ →+* F` a ring homomorphism to an ultrametric normed field, and `P` a
sesquilinear pairing on `V`. Suppose that
* `Θ = κ • ∑_q K(rep q * z)` for every `z`: the lift is a class sum of the kernel forms `K g`;
* `ch : Ψ → (G →* ℂˣ)` reaches every character trivial on `H`, for a finite group `Ψ`;
* `L ^ #Ψ = ∏_ψ W₃(ψ) W₁(ψ)`;
* for all `ψ₃`, `ψ₁` some test form `Ξ` pairs with the kernel forms as
  `P(Ξ, K g) = a W₃(ψ₃) W₁(ψ₁) (ψ₃ ψ₁)(g) s(g)`.
If `B ≤ ‖ι c‖ ‖ι (s 1)‖`, then some test form `Ξ` has `‖ι (κ a N L)‖ B ≤ ‖ι c‖ ‖ι P(Ξ, Θ)‖`, where
`N` is the number of classes (`TauCeti.ThetaLift.exists_isTestForm_le_norm_pairing`), and if
moreover `κ a N m = c c₀ ρ` with `m` a natural number and `c ≠ 0`, then
`‖ι (c₀ L ρ)‖ B ≤ ‖ι P(Ξ, Θ)‖` (`TauCeti.ThetaLift.exists_isTestForm_le_norm_pairing_of_mul_eq`).

The average over translates and characters is main's
`Subgroup.exists_norm_le_norm_twistedClassSum`, the choice of `ψ₃`, `ψ₁` main's
`exists_mul_eq_norm_map_le_norm_map_mul`. This is the argument of §6.4 (b) of the roadmap
ShortGRH/NormsOfThetaLiftsAndExchangeIdentities, with the class sum of the lift, the block test
forms, the root of the product of the integral algebraic parts and the jet coefficient bound as
hypotheses.

Adapted from `New.Data.exists_isTestForm_le_norm_inner_trivialLift` in
`src/New/OneLift/HeckeValues/TwistedValueHeights.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the test forms, kernel forms, characters
and constants are those of a critical pair; here they are arbitrary.
-/

public section

open Finset

namespace TauCeti.ThetaLift

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (P : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
  {G : Type*} [CommGroup G] (H : Subgroup G) [Fintype (G ⧸ H)] (rep : G ⧸ H → G)
  (hrep : ∀ q, QuotientGroup.mk (rep q) = q)
  {F : Type*} [NormedField F] [IsUltrametricDist F] (ι : ℂ →+* F)

include hrep in
/-- **A test form with a large pairing with the lift.** If the lift is a class sum of kernel
forms and every product `W₃(ψ₃) W₁(ψ₁)` is realised by a test form, some test form `Ξ` has
`‖ι (κ a N L)‖ B ≤ ‖ι c‖ ‖ι P(Ξ, Θ)‖`, `N` the number of classes. -/
theorem exists_isTestForm_le_norm_pairing (IsTest : V → Prop) (Θ : V) (κ : ℂ) (K : G → V)
    (hΘ : ∀ z, Θ = κ • ∑ q, K (rep q * z)) (s : G → ℂ)
    {Ψ : Type*} [Group Ψ] [Fintype Ψ] (ch : Ψ → G →* ℂˣ)
    (hch : ∀ χ : G →* ℂˣ, H ≤ χ.ker → ∃ ψ, ch ψ = χ)
    (W₃ W₁ : Ψ → ℂ) {L : ℂ} (hL : L ^ Fintype.card Ψ = ∏ ψ, W₃ ψ * W₁ ψ) (a : ℂ)
    (htest : ∀ ψ₃ ψ₁ : Ψ, ∃ Ξ, IsTest Ξ ∧
      ∀ g, P Ξ (K g) = a * (W₃ ψ₃ * W₁ ψ₁) * ((ch (ψ₃ * ψ₁) g : ℂ) * s g))
    (c : ℂ) {B : ℝ} (hc : B ≤ ‖ι c‖ * ‖ι (s 1)‖) :
    ∃ Ξ, IsTest Ξ ∧
      ‖ι (κ * a * (Fintype.card (G ⧸ H) : ℂ) * L)‖ * B ≤ ‖ι c‖ * ‖ι (P Ξ Θ)‖ := by
  obtain ⟨z, χ, hχ, hs⟩ := H.exists_norm_le_norm_twistedClassSum ι rep hrep s 1
  obtain ⟨ψ, rfl⟩ := hch χ hχ
  obtain ⟨ψ₃, ψ₁, hmul, hLle⟩ := exists_mul_eq_norm_map_le_norm_map_mul ι hL ψ
  obtain ⟨Ξ, hT, hP⟩ := htest ψ₃ ψ₁
  refine ⟨Ξ, hT, ?_⟩
  set N : ℂ := (Fintype.card (G ⧸ H) : ℂ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set A : ℂ := N⁻¹ * ∑ q, (ch ψ (rep q * z) : ℂ) * s (rep q * z)
  have key : P Ξ Θ = κ * a * N * (W₃ ψ₃ * W₁ ψ₁) * A := by
    rw [hΘ z, map_smul, map_sum, smul_eq_mul]
    simp only [hP, hmul, ← mul_sum, A]
    field_simp
  rcases le_or_gt B 0 with hB0 | hB0
  · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hB0).trans (by positivity)
  have hB : ‖ι L‖ * B ≤ ‖ι (W₃ ψ₃ * W₁ ψ₁)‖ * (‖ι c‖ * ‖ι A‖) :=
    mul_le_mul hLle (hc.trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))) hB0.le
      (norm_nonneg _)
  calc ‖ι (κ * a * N * L)‖ * B = ‖ι (κ * a * N)‖ * (‖ι L‖ * B) := by
        rw [map_mul, norm_mul, mul_assoc]
    _ ≤ ‖ι (κ * a * N)‖ * (‖ι (W₃ ψ₃ * W₁ ψ₁)‖ * (‖ι c‖ * ‖ι A‖)) :=
        mul_le_mul_of_nonneg_left hB (norm_nonneg _)
    _ = ‖ι c‖ * ‖ι (P Ξ Θ)‖ := by
        rw [key]
        simp only [map_mul, norm_mul]
        ring

include hrep in
/-- The form of `exists_isTestForm_le_norm_pairing` used in §6.4 (b): if `κ a N m = c c₀ ρ` for a
natural number `m` and `c ≠ 0` (for a critical pair, `m = N³` and `ρ` the ratio of the auxiliary
pair `q₂`), some test form has `‖ι (c₀ L ρ)‖ B ≤ ‖ι P(Ξ, Θ)‖`. -/
theorem exists_isTestForm_le_norm_pairing_of_mul_eq (IsTest : V → Prop) (Θ : V) (κ : ℂ)
    (K : G → V) (hΘ : ∀ z, Θ = κ • ∑ q, K (rep q * z)) (s : G → ℂ)
    {Ψ : Type*} [Group Ψ] [Fintype Ψ] (ch : Ψ → G →* ℂˣ)
    (hch : ∀ χ : G →* ℂˣ, H ≤ χ.ker → ∃ ψ, ch ψ = χ)
    (W₃ W₁ : Ψ → ℂ) {L : ℂ} (hL : L ^ Fintype.card Ψ = ∏ ψ, W₃ ψ * W₁ ψ) (a : ℂ)
    (htest : ∀ ψ₃ ψ₁ : Ψ, ∃ Ξ, IsTest Ξ ∧
      ∀ g, P Ξ (K g) = a * (W₃ ψ₃ * W₁ ψ₁) * ((ch (ψ₃ * ψ₁) g : ℂ) * s g))
    {c : ℂ} (hc0 : c ≠ 0) {B : ℝ} (hc : B ≤ ‖ι c‖ * ‖ι (s 1)‖) (c₀ ρ : ℂ) (m : ℕ)
    (hconst : κ * a * (Fintype.card (G ⧸ H) : ℂ) * m = c * c₀ * ρ) :
    ∃ Ξ, IsTest Ξ ∧ ‖ι (c₀ * L * ρ)‖ * B ≤ ‖ι (P Ξ Θ)‖ := by
  obtain ⟨Ξ, hT, h⟩ := exists_isTestForm_le_norm_pairing P H rep hrep ι IsTest Θ κ K hΘ s ch hch
    W₃ W₁ hL a htest c hc
  refine ⟨Ξ, hT, ?_⟩
  have hιc : 0 < ‖ι c‖ := norm_pos_iff.2 ((map_ne_zero ι).2 hc0)
  rcases le_or_gt B 0 with hB0 | hB0
  · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hB0).trans (norm_nonneg _)
  refine le_of_mul_le_mul_left ?_ hιc
  calc ‖ι c‖ * (‖ι (c₀ * L * ρ)‖ * B)
      = ‖ι (m : ℂ)‖ * (‖ι (κ * a * (Fintype.card (G ⧸ H) : ℂ) * L)‖ * B) := by
        have : c * (c₀ * L * ρ) = (m : ℂ) * (κ * a * (Fintype.card (G ⧸ H) : ℂ) * L) := by
          linear_combination (-L) * hconst
        rw [← mul_assoc, ← norm_mul, ← map_mul, this, map_mul, norm_mul, mul_assoc]
    _ ≤ 1 * (‖ι c‖ * ‖ι (P Ξ Θ)‖) :=
        mul_le_mul (by rw [map_natCast]; exact IsUltrametricDist.norm_natCast_le_one F m) h
          (mul_nonneg (norm_nonneg _) hB0.le) zero_le_one
    _ = ‖ι c‖ * ‖ι (P Ξ Θ)‖ := one_mul _

end TauCeti.ThetaLift
