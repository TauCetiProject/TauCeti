/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Separation.Connected

/-!
# Complex powers of positive-valued characters

This file turns a continuous monoid homomorphism to the units of the nonnegative reals into a
complex-valued character by taking a fixed complex power.

## Main definitions

* `MonoidHom.cpowCharacter`: the character `x ↦ (f x) ^ s` associated to a continuous
  homomorphism `f : G →* ℝ≥0ˣ` and an exponent `s : ℂ`.
* `TauCeti.normCpowCharacter`: the character `x ↦ ‖x‖ ^ s` of the units of a seminormed ring
  with multiplicative norm.

## Main results

* `MonoidHom.finite_range_cpowCharacter_iff`: for surjective `f`, the character `x ↦ (f x) ^ s` has
  finite image only for `s = 0`.
-/

public section
noncomputable section

namespace TauCeti

open Complex
open scoped NNReal

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- The character `x ↦ (f x) ^ s` associated to a continuous positive-valued homomorphism
`f : G →* ℝ≥0ˣ` and a complex exponent `s`. -/
def _root_.MonoidHom.cpowCharacter (f : G →* ℝ≥0ˣ) (hf : Continuous f) (s : ℂ) : G →ₜ* ℂˣ where
  toFun x := Units.mk0 ((((f x : ℝ≥0) : ℝ) : ℂ) ^ s) <| by simp
  map_one' := Units.ext <| by simp
  map_mul' x y := Units.ext <| by
    simpa using ofReal_mul_cpow (f x : ℝ≥0).coe_nonneg _ s
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    (by fun_prop : Continuous fun x ↦ (((f x : ℝ≥0) : ℝ) : ℂ)).cpow continuous_const
      fun x ↦ ofReal_mem_slitPlane.2 <| NNReal.coe_pos.2 <| pos_iff_ne_zero.2 (f x).ne_zero

/-- Evaluating `f.cpowCharacter hf s` at `x` gives `(f x) ^ s`. -/
@[simp]
theorem _root_.MonoidHom.coe_cpowCharacter_apply (f : G →* ℝ≥0ˣ) (hf : Continuous f) (s : ℂ)
    (x : G) :
    (f.cpowCharacter hf s x : ℂ) = (((f x : ℝ≥0) : ℝ) : ℂ) ^ s :=
  (rfl)

/-- The absolute value of `f.cpowCharacter hf s` at `x` is `(f x) ^ re s`. -/
theorem _root_.MonoidHom.norm_coe_cpowCharacter_apply (f : G →* ℝ≥0ˣ) (hf : Continuous f)
    (s : ℂ) (x : G) :
    ‖(f.cpowCharacter hf s x : ℂ)‖ = ((f x : ℝ≥0) : ℝ) ^ s.re := by
  rw [MonoidHom.coe_cpowCharacter_apply,
    norm_cpow_eq_rpow_re_of_pos (NNReal.coe_pos.mpr (f x).ne_zero.bot_lt)]

/-- The exponent `0` gives the trivial character. -/
@[simp]
theorem _root_.MonoidHom.cpowCharacter_zero (f : G →* ℝ≥0ˣ) (hf : Continuous f) :
    f.cpowCharacter hf 0 = 1 :=
  ContinuousMonoidHom.ext fun _ ↦ Units.ext <| by simp

/-- Adding exponents multiplies the associated characters. -/
@[simp]
theorem _root_.MonoidHom.cpowCharacter_add (f : G →* ℝ≥0ˣ) (hf : Continuous f) (s t : ℂ) :
    f.cpowCharacter hf (s + t) = f.cpowCharacter hf s * f.cpowCharacter hf t :=
  ContinuousMonoidHom.ext fun x ↦ Units.ext <| by
    simp [cpow_add _ _ (ofReal_ne_zero.2 (NNReal.coe_ne_zero.mpr (f x).ne_zero))]

/-- Negating the exponent inverts the character. -/
@[simp]
theorem _root_.MonoidHom.cpowCharacter_neg (f : G →* ℝ≥0ˣ) (hf : Continuous f) (s : ℂ) :
    f.cpowCharacter hf (-s) = (f.cpowCharacter hf s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← MonoidHom.cpowCharacter_add, neg_add_cancel, MonoidHom.cpowCharacter_zero]

/-- A natural multiple of the exponent gives a power of the character. -/
@[simp]
theorem _root_.MonoidHom.cpowCharacter_natCast_mul (f : G →* ℝ≥0ˣ) (hf : Continuous f) (n : ℕ)
    (s : ℂ) : f.cpowCharacter hf (n * s) = f.cpowCharacter hf s ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_one_mul, MonoidHom.cpowCharacter_add, ih, pow_succ]

/-- For a surjective homomorphism `f` to the positive real numbers, the character `x ↦ (f x) ^ s`
has finite image only for `s = 0`, when it is trivial. -/
theorem _root_.MonoidHom.finite_range_cpowCharacter_iff (f : G →* ℝ≥0ˣ) (hf : Continuous f)
    (hsurj : Function.Surjective f) {s : ℂ} :
    (Set.range (f.cpowCharacter hf s)).Finite ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  -- The values `exp (r * s)` for `r : ℝ` form a finite connected set, so they are all `1`.
  have hsub : Set.range (fun r : ℝ ↦ exp (r * s)) ⊆
      Units.val '' Set.range (f.cpowCharacter hf s) := by
    rintro _ ⟨r, rfl⟩
    obtain ⟨x, hx⟩ := hsurj (.mk0 (Real.exp r).toNNReal (by simp [Real.exp_pos]))
    refine ⟨_, ⟨x, rfl⟩, ?_⟩
    rw [MonoidHom.coe_cpowCharacter_apply, hx, Units.val_mk0,
      Real.coe_toNNReal _ (Real.exp_pos r).le,
      cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_pos r).ne'),
      ← ofReal_log (Real.exp_pos r).le, Real.log_exp]
  have hone (r : ℝ) : exp (r * s) = 1 := by
    by_contra hr
    exact (isPreconnected_range (by fun_prop)).infinite_of_nontrivial
      ⟨_, ⟨r, rfl⟩, _, ⟨0, rfl⟩, by simpa using hr⟩ ((h.image _).subset hsub)
  -- For `s ≠ 0` and `r = π / ‖s‖` the number `r * s` has norm `π`, so it is not in `2πi ℤ`.
  by_contra hs
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (hone (Real.pi / ‖s‖))
  have hnorm : Real.pi = |(n : ℝ)| * (2 * Real.pi) := by
    simpa [hs, abs_of_pos Real.pi_pos] using congrArg norm hn
  have htwo : (1 : ℝ) = |(n : ℝ)| * 2 :=
    mul_right_cancel₀ Real.pi_ne_zero (by linear_combination hnorm)
  norm_cast at htwo
  lia

section NormCpow

variable (𝕜 : Type*) [SeminormedRing 𝕜] [NormOneClass 𝕜] [NormMulClass 𝕜]

/-- The character `x ↦ ‖x‖ ^ s` of the units of a seminormed ring with multiplicative norm, for
a complex exponent `s`. -/
def normCpowCharacter (s : ℂ) : 𝕜ˣ →ₜ* ℂˣ :=
  (Units.map nnNormHom.toMonoidHom).cpowCharacter
    (Units.isEmbedding_val₀.continuous_iff.mpr <| continuous_nnNorm.comp Units.continuous_val) s

/-- Evaluating `normCpowCharacter 𝕜 s` at `x` gives `‖x‖ ^ s`. -/
@[simp]
theorem coe_normCpowCharacter_apply (s : ℂ) (x : 𝕜ˣ) :
    (normCpowCharacter 𝕜 s x : ℂ) = (‖(x : 𝕜)‖ : ℂ) ^ s := by
  simp [normCpowCharacter]

/-- The absolute value of `normCpowCharacter 𝕜 s` at `x` is `‖x‖ ^ re s`. -/
theorem norm_coe_normCpowCharacter_apply (s : ℂ) (x : 𝕜ˣ) :
    ‖(normCpowCharacter 𝕜 s x : ℂ)‖ = ‖(x : 𝕜)‖ ^ s.re :=
  MonoidHom.norm_coe_cpowCharacter_apply _ _ s x

/-- The exponent `0` gives the trivial character. -/
@[simp]
theorem normCpowCharacter_zero : normCpowCharacter 𝕜 0 = 1 :=
  MonoidHom.cpowCharacter_zero _ _

/-- Adding exponents multiplies the characters. -/
@[simp]
theorem normCpowCharacter_add (s t : ℂ) :
    normCpowCharacter 𝕜 (s + t) = normCpowCharacter 𝕜 s * normCpowCharacter 𝕜 t :=
  MonoidHom.cpowCharacter_add _ _ s t

/-- Negating the exponent inverts the norm character. -/
@[simp]
theorem normCpowCharacter_neg (s : ℂ) :
    normCpowCharacter 𝕜 (-s) = (normCpowCharacter 𝕜 s)⁻¹ :=
  MonoidHom.cpowCharacter_neg _ _ s

end NormCpow

end TauCeti
