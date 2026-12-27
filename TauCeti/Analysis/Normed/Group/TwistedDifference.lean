/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Surjectivity of a twisted difference `φ - μ`

Let `V` be a complete normed additive group, `φ` a continuous additive automorphism of `V`, and
`μ` an additive automorphism that commutes with `φ` and scales the norm by a factor `0 < r < 1`.
Suppose every `y : V` splits as `a + b`, where the iterates `φ⁻ʲ⁻¹ a` are bounded and the
iterates `φʲ b` grow at most like `C * t ^ j` with `t < r`. Then `φ - μ` is surjective, and a
preimage of `y` is the sum of two convergent series,
`∑ μʲ (φ⁻ʲ⁻¹ a) - ∑ μ⁻ʲ⁻¹ (φʲ b)`.

In the theory of the Fargues–Fontaine curve, `φ` is the Frobenius of a period ring and `μ` is
multiplication by a positive power of a uniformizer `π`. The surjectivity of `φ - π ^ n` is the
vanishing of the first cohomology of a line bundle of positive slope.

## Main results

* `TauCeti.surjective_sub_of_norm_eq_mul`: surjectivity of `φ - μ` on a complete normed group.
* `TauCeti.surjective_sub_algebraMap_pow_mul`: surjectivity of `x ↦ φ x - π ^ n * x` on a complete
  normed algebra.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition II.2.5.
-/

public section

namespace TauCeti

/-- Let `φ` be a continuous additive automorphism of a complete normed group, and `μ` an additive
automorphism commuting with `φ` with `‖μ x‖ = r * ‖x‖`, where `0 < r < 1`. If every element
splits as `a + b` with `φ⁻ʲ⁻¹ a` bounded and `‖φʲ b‖ ≤ C * t ^ j` for some `0 ≤ t < r`, then
`x ↦ φ x - μ x` is surjective. -/
theorem surjective_sub_of_norm_eq_mul {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (φ μ : V ≃+ V) (hφ : Continuous φ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hμ : ∀ x, ‖μ x‖ = r * ‖x‖) (hcomm : Function.Commute φ μ)
    (h : ∀ y : V, ∃ a b : V, ∃ C t : ℝ, y = a + b ∧ 0 ≤ t ∧ t < r ∧
      (∀ j : ℕ, ‖φ.symm^[j + 1] a‖ ≤ C) ∧ ∀ j : ℕ, ‖φ^[j] b‖ ≤ C * t ^ j) :
    Function.Surjective fun x => φ x - μ x := by
  intro y
  obtain ⟨a, b, C, t, rfl, ht0, htr, ha, hb⟩ := h y
  have hμcont : Continuous μ :=
    AddMonoidHomClass.continuous_of_bound μ r fun x => (hμ x).le
  have hμsymm : ∀ x, ‖μ.symm x‖ = r⁻¹ * ‖x‖ := fun x => by
    have := hμ (μ.symm x)
    rw [μ.apply_symm_apply] at this
    rw [this, inv_mul_cancel_left₀ hr0.ne']
  have hcomm' : Function.Commute φ μ.symm := fun x =>
    μ.injective (by rw [← hcomm, μ.apply_symm_apply, μ.apply_symm_apply])
  -- the norms of the iterates of `μ` and of `μ.symm`
  have hpow : ∀ (j : ℕ) (x : V), ‖μ^[j] x‖ = r ^ j * ‖x‖ := by
    intro j x
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', hμ, ih, pow_succ', mul_assoc]
  have hpow' : ∀ (j : ℕ) (x : V), ‖μ.symm^[j] x‖ = r⁻¹ ^ j * ‖x‖ := by
    intro j x
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', hμsymm, ih, pow_succ', mul_assoc]
  -- the part `a` is solved by iterating `φ.symm`
  set f : ℕ → V := fun j => μ^[j] (φ.symm^[j] a) with hf
  have hfsucc : Summable fun j => f (j + 1) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left (r * C)) fun j => ?_
    calc ‖f (j + 1)‖ = r ^ (j + 1) * ‖φ.symm^[j + 1] a‖ := hpow _ _
      _ ≤ r ^ (j + 1) * C := by gcongr; exact ha j
      _ = r * C * r ^ j := by ring
  have hfsum : Summable f := (summable_nat_add_iff 1).1 hfsucc
  -- the part `b` is solved by iterating `φ`
  set g : ℕ → V := fun j => μ.symm^[j] (φ^[j] b) with hg
  have hgsum : Summable g := by
    have htr' : t / r < 1 := (div_lt_one hr0).2 htr
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (div_nonneg ht0 hr0.le) htr').mul_left C) fun j => ?_
    calc ‖g j‖ = r⁻¹ ^ j * ‖φ^[j] b‖ := hpow' _ _
      _ ≤ r⁻¹ ^ j * (C * t ^ j) := by gcongr; exact hb j
      _ = C * (t / r) ^ j := by rw [div_eq_inv_mul, mul_pow]; ring
  set u : ℕ → V := fun j => μ^[j] (φ.symm^[j + 1] a) with hu
  set v : ℕ → V := fun j => μ.symm^[j + 1] (φ^[j] b) with hv
  have hμu : ∀ j, μ (u j) = f (j + 1) := fun j => (Function.iterate_succ_apply' μ j _).symm
  have hφu : ∀ j, φ (u j) = f j := fun j => by
    simp only [hu, hf]
    rw [(hcomm.iterate_right j).eq, Function.iterate_succ_apply', φ.apply_symm_apply]
  have hμv : ∀ j, μ (v j) = g j := fun j => by
    simp only [hv, hg]
    rw [Function.iterate_succ_apply', μ.apply_symm_apply]
  have hφv : ∀ j, φ (v j) = g (j + 1) := fun j => by
    simp only [hv, hg]
    rw [(hcomm'.iterate_right (j + 1)).eq, Function.iterate_succ_apply' φ]
  have husum : Summable u := by
    have := hfsucc.map μ.symm (AddMonoidHomClass.continuous_of_bound μ.symm r⁻¹
      fun x => (hμsymm x).le)
    exact this.congr fun j => by simp [Function.comp_apply, ← hμu]
  have hvsum : Summable v := by
    have := hgsum.map μ.symm (AddMonoidHomClass.continuous_of_bound μ.symm r⁻¹
      fun x => (hμsymm x).le)
    exact this.congr fun j => by simp [Function.comp_apply, ← hμv]
  refine ⟨∑' j, u j - ∑' j, v j, ?_⟩
  have hφ' : φ (∑' j, u j - ∑' j, v j) = ∑' j, f j - ∑' j, g (j + 1) := by
    rw [map_sub, husum.map_tsum φ hφ, hvsum.map_tsum φ hφ, tsum_congr hφu, tsum_congr hφv]
  have hμ' : μ (∑' j, u j - ∑' j, v j) = ∑' j, f (j + 1) - ∑' j, g j := by
    rw [map_sub, husum.map_tsum μ hμcont, hvsum.map_tsum μ hμcont, tsum_congr hμu,
      tsum_congr hμv]
  have hf0 : f 0 = a := rfl
  have hg0 : g 0 = b := rfl
  simp only [hφ', hμ']
  rw [hfsum.tsum_eq_zero_add, hgsum.tsum_eq_zero_add, hf0, hg0]
  abel

/-- Let `B` be a complete normed algebra over a field `E`, `φ` a continuous `E`-algebra
automorphism of `B`, and `π` a unit of `E` with `‖π • x‖ = ρ * ‖x‖`, where `0 < ρ < 1`. Fix
`n > 0`. If every element splits as `a + b` with `φ⁻ʲ⁻¹ a` bounded and `‖φʲ b‖ ≤ C * t ^ j` for
some `0 ≤ t < ρ ^ n`, then `x ↦ φ x - π ^ n * x` is surjective. -/
theorem surjective_sub_algebraMap_pow_mul {E B : Type*} [Field E] [NormedRing B] [CompleteSpace B]
    [Algebra E B] (φ : B ≃ₐ[E] B) (hφ : Continuous φ) (π : Eˣ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hπ : ∀ x : B, ‖algebraMap E B π * x‖ = ρ * ‖x‖) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ y : B, ∃ a b : B, ∃ C t : ℝ, y = a + b ∧ 0 ≤ t ∧ t < ρ ^ n ∧
      (∀ j : ℕ, ‖φ.symm^[j + 1] a‖ ≤ C) ∧ ∀ j : ℕ, ‖φ^[j] b‖ ≤ C * t ^ j) :
    Function.Surjective fun x => φ x - algebraMap E B π ^ n * x := by
  let μ : B ≃+ B := DistribMulAction.toAddEquiv B (π ^ n)
  have hμ : ∀ x, μ x = algebraMap E B π ^ n * x := fun x => by
    change (π ^ n : Eˣ) • x = _
    rw [Units.smul_def, Algebra.smul_def, Units.val_pow_eq_pow_val, map_pow]
  have hnorm : ∀ (k : ℕ) (x : B), ‖algebraMap E B π ^ k * x‖ = ρ ^ k * ‖x‖ := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, hπ, ih, pow_succ', mul_assoc]
  have hcomm : Function.Commute φ μ := fun x => by
    simp only [hμ, map_mul, map_pow, AlgEquiv.commutes]
  have := surjective_sub_of_norm_eq_mul (φ : B ≃+ B) μ hφ (pow_pos hρ0 n)
    (pow_lt_one₀ hρ0.le hρ1 hn) (fun x => by rw [hμ, hnorm]) hcomm h
  simp only [hμ] at this
  exact this

end TauCeti
