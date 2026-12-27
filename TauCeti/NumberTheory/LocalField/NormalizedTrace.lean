/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import TauCeti.NumberTheory.LocalField.Discriminant.LowerBound
public import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicNorm
public import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LocalField.DiscreteValuation
import TauCeti.NumberTheory.LocalField.RealAddValuation
import TauCeti.RingTheory.Valuation.Discrete.NormalizedTrace
import TauCeti.NumberTheory.Padics.Basic

/-!
# Bounds for normalized traces of local fields

For the norm bounds, the embedding of `K` into `E` is isometric and the norm on `E`
extends the usual norm on `ℚ_[p]`, so `‖p‖ = 1 / p` in both fields.

Write `D = [E : K]`, `e = ord_K(p)`, `δ = ord_K(disc(E/K))` and let `f` be the inertia
degree. If `(e · vₚ(D) + 1) · D ≤ δ + f + B · e · D`, the normalized trace has norm
at most `p^B`. The term `D - f` accounts for rounding in the trace of a fractional
ideal. The valuation bound needs no choice of norms.

For Galois extensions, assume the upper ramification group at `e * j` has at least
`p ^ (N - j)` elements for every `0 < j < N`, and `vₚ(D) ≤ N + C`. For fixed `C` across
levels, this gives the uniform bound `p ^ (C + 2)` independent of the sampling depth `N`.

The trace estimate uses the general discrete valuation bound
`Valuation.mul_normalizedTrace_le_of_different_loss`
and `TauCeti.discriminantExponent_eq_inertiaDegree_mul_differentExponent`.
For the trace-ideal formula see J.-P. Serre, *Corps Locaux*, Chapter III, §3,
Proposition 7. For trace estimates in towers see O. Brinon and B. Conrad,
*CMI Summer School Notes on p-adic Hodge Theory*, §13.1.
-/

public section

open ValuativeRel Module IsLocalRing TauCeti.LocalFieldsRamification

namespace TauCeti

attribute [local instance] finite_of_valuativeExtension

section Valuation

variable (p : ℕ) [Fact p.Prime] (K E : Type*) [Field K] [Field E]
    [ValuativeRel K] [ValuativeRel E] [TopologicalSpace K] [TopologicalSpace E]
    [IsNonarchimedeanLocalField K] [IsNonarchimedeanLocalField E] [FinitePadicExtension K p]
    [Algebra K E] [ValuativeExtension K E]

-- Cancelling the inertia degree converts D - f to the rounding term r - 1.
private theorem normalizedTrace_loss_le (B : ℕ) :
    letI := FinitePadicExtension.charZero K p
    (absoluteRamificationIndex K p * padicValNat p (finrank K E) + 1) * finrank K E ≤
      discriminantExponent K E + inertiaDegree K E +
        (B * absoluteRamificationIndex K p) * finrank K E →
    ramificationIndex K E * (absoluteRamificationIndex K p * padicValNat p (finrank K E)) +
      (ramificationIndex K E - 1) ≤ differentExponent K E +
        B * (ramificationIndex K E * absoluteRamificationIndex K p) := by
  have := FinitePadicExtension.charZero K p
  refine fun hdisc ↦ ?_
  let r := ramificationIndex K E
  let e := absoluteRamificationIndex K p
  let v := padicValNat p (finrank K E)
  have hd : r * (e * v) + r ≤ differentExponent K E + 1 + B * (r * e) := by
    apply Nat.le_of_mul_le_mul_right _ (inertiaDegree_pos (K := K) (L := E))
    calc
      _ = (e * v + 1) * finrank K E := by
        rw [← ramificationIndex_mul_inertiaDegree K E]
        unfold r
        ring
      _ ≤ discriminantExponent K E + inertiaDegree K E + (B * e) * finrank K E := hdisc
      _ = _ := by
        rw [discriminantExponent_eq_inertiaDegree_mul_differentExponent,
          ← ramificationIndex_mul_inertiaDegree K E]
        unfold r
        ring
  have hr : 0 < r := ramificationIndex_pos (K := K) (L := E)
  unfold r e v at hd
  unfold r at hr
  omega

/-- If the discriminant exponent beyond the inertia contribution `[E:K] - f`
absorbs all but `B` powers of `p` in the degree, multiplication by `p^B` makes the
normalized trace nonexpanding. This holds before choosing norms on either field. -/
theorem valuation_normalizedTrace_le_of_discriminantExponent (B : ℕ) :
    letI := FinitePadicExtension.charZero K p
    (absoluteRamificationIndex K p * padicValNat p (finrank K E) + 1) * finrank K E ≤
      discriminantExponent K E + inertiaDegree K E +
        (B * absoluteRamificationIndex K p) * finrank K E →
    ∀ x : E, valuation E ((p : E) ^ B * algebraMap K E (Algebra.normalizedTrace K E x)) ≤
      valuation E x := by
  have := FinitePadicExtension.charZero K p
  refine fun hdisc x ↦ ?_
  have hb := normalizedTrace_loss_le p K E B hdisc
  have hmap (n : ℕ) (hn : n ≠ 0) :
      (valuation E).normalizedRealAddVal (algebraMap K E (n : K)) =
        ((ramificationIndex K E * (absoluteRamificationIndex K p * padicValNat p n) : ℕ) :
          WithTop ℝ) := by
    rw [normalizedRealAddVal_valuation_algebraMap,
      normalizedRealAddVal_valuation_natCast n (Nat.cast_ne_zero.mpr hn),
      natCastValuation_eq_absoluteRamificationIndex_mul_padicValNat K p n hn, WithTop.map_coe]
    norm_cast
  have hp : (valuation E).normalizedRealAddVal ((p : E) ^ B) =
      ((B * (ramificationIndex K E * absoluteRamificationIndex K p) : ℕ) :
        WithTop ℝ) := by
    rw [← map_natCast (algebraMap K E), AddValuation.map_pow, hmap _ (Fact.out : p.Prime).ne_zero,
      Nat.padicValNat_def, Nat.Prime.multiplicity_self, mul_one]
    simpa only [smul_eq_mul, Nat.coe_castAddMonoidHom] using
      (map_nsmul (Nat.castAddMonoidHom (WithTop ℝ)) B
        (ramificationIndex K E * absoluteRamificationIndex K p)).symm
  have hD : finrank K E ≠ 0 := finrank_pos.ne'
  -- The valuation subrings extend the integer subrings on the same underlying subtypes.
  let : Module.Finite (valuation K).valuationSubring (valuation E).valuationSubring :=
    inferInstanceAs (Module.Finite 𝒪[K] 𝒪[E])
  have hcast := (Nat.cast_le (α := WithTop ℝ)).mpr hb
  rw [Nat.cast_add, Nat.cast_add] at hcast
  have hloss : (valuation E).normalizedRealAddVal (algebraMap K E (finrank K E : K)) +
      (ramificationIndex K E - 1 : ℕ) ≤ (differentExponent K E : WithTop ℝ) +
        (valuation E).normalizedRealAddVal (algebraMap K E ((p : K) ^ B)) := by
    rw [hmap _ hD, map_pow, map_natCast, hp]
    exact hcast
  simpa only [map_mul, map_pow, map_natCast] using
    Valuation.mul_normalizedTrace_le_of_different_loss (valuation K) (valuation E)
      ((p : K) ^ B) (by
        rw [ramificationIdx_valuation_eq_ramificationIndex,
          ← differentExponent_eq_multiplicity_valuationSubring K E]
        exact hloss) x

end Valuation

/-! ### Norm bounds -/

section Norm

variable (p : ℕ) [Fact p.Prime] (K E : Type*) [NormedField K] [NormedField E]
    [ValuativeRel K] [ValuativeRel E] [IsNonarchimedeanLocalField K]
    [IsNonarchimedeanLocalField E] [FinitePadicExtension K p]
    [NormedAlgebra K E] [hE : NormedAlgebra ℚ_[p] E]

/-- The normalized trace has norm at most `p^B` if `vₚ([E:K])` is bounded by the
discriminant per degree after subtracting the inertia contribution, in the `p`-normalization,
plus `B`. The norms agree on `K` and satisfy `‖p‖ = 1 / p` by compatibility with `ℚ_[p]`.
No Galois assumption is needed. -/
theorem norm_normalizedTrace_le_of_discriminantExponent (B : ℕ) :
    letI := FinitePadicExtension.charZero K p
    letI := ValuativeExtension.of_continuous_algebraMap (continuous_algebraMap K E)
    (absoluteRamificationIndex K p * padicValNat p (finrank K E) + 1) * finrank K E ≤
      discriminantExponent K E + inertiaDegree K E +
        (B * absoluteRamificationIndex K p) * finrank K E →
    ∀ x : E, ‖Algebra.normalizedTrace K E x‖ ≤ (p : ℝ) ^ B * ‖x‖ := by
  have := FinitePadicExtension.charZero K p
  have := ValuativeExtension.of_continuous_algebraMap (continuous_algebraMap K E)
  -- Use the algebra structure of the given normed extension. Searching for
  -- `Algebra ℚ_[p] E` at `continuous_algebraMap` otherwise times out.
  let : Algebra ℚ_[p] E := hE.toAlgebra
  have := ValuativeExtension.of_continuous_algebraMap (continuous_algebraMap ℚ_[p] E)
  have : Module.Finite ℚ_[p] E := finite_of_valuativeExtension ℚ_[p] E
  have : Algebra.IsAlgebraic ℚ_[p] E := Algebra.IsAlgebraic.of_finite ℚ_[p] E
  refine fun hdisc x ↦ ?_
  have hval := valuation_normalizedTrace_le_of_discriminantExponent p K E B hdisc x
  have hnorm (y : E) : ‖y‖ = @norm E (padicNormedField E p).toNorm y := by
    rw [padicNormedField_norm_def]
    exact norm_eq_algebraicExtensionNormedField_norm_padic (p := p) y
  have hh := (padicNormedField_norm_le_norm_iff p _ _).mpr hval
  rw [← hnorm, ← hnorm, norm_mul, norm_pow, norm_natCast_p (p := p) (K := E), inv_pow,
    norm_algebraMap'] at hh
  exact (inv_mul_le_iff₀ (pow_pos (natCast_p_pos (p := p)) _)).mp hh

/-- Suppose the upper group at `e * j` has size at least `p^(N-j)` for `0 < j < N`,
where `e = ord_K(p)`, and `vₚ([E:K]) ≤ N + C`. The normalized trace then has norm at
most `p^(C+2)`, independently of the depth `N` and the degree of the Galois extension.
The norm on `E` extends the norms on `K` and `ℚ_[p]`, so `‖p‖ = 1 / p` in both fields. -/
theorem norm_normalizedTrace_le_of_card_upperRamificationGroup [IsGalois K E] (N C : ℕ) :
    letI := FinitePadicExtension.charZero K p
    letI := ValuativeExtension.of_continuous_algebraMap (continuous_algebraMap K E)
    (∀ j, 0 < j → j < N → p ^ (N - j) ≤ Nat.card (upperRamificationGroup K E
      ⟨↑(absoluteRamificationIndex K p * j), Nat.cast_mem_ramificationIndexDomain _⟩)) →
    padicValNat p (finrank K E) ≤ N + C →
    ∀ x : E, ‖Algebra.normalizedTrace K E x‖ ≤ (p : ℝ) ^ (C + 2) * ‖x‖ := by
  have := FinitePadicExtension.charZero K p
  have := ValuativeExtension.of_continuous_algebraMap (continuous_algebraMap K E)
  refine fun h hdeg ↦ ?_
  have hd := mul_finrank_le_discriminantExponent_add_of_card_upperRamificationGroup K E
    (Fact.out : p.Prime).two_le h
  let e := absoluteRamificationIndex K p
  let D := finrank K E
  apply norm_normalizedTrace_le_of_discriminantExponent p K E (C + 2)
  calc
    _ ≤ (e * (N + C) + 1) * D :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hdeg) _)
    _ = (e * N + 1) * D + C * e * D := by ring
    _ ≤ discriminantExponent K E + inertiaDegree K E + (2 * e) * D + C * e * D :=
      Nat.add_le_add_right hd _
    _ = _ := by ring

end Norm

end TauCeti
