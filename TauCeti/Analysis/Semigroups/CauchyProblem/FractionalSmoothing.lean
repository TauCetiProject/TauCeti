/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FractionalNorm
public import TauCeti.Analysis.Semigroups.Generator.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.Eigenbasis
import TauCeti.Analysis.Semigroups.Multiplication.Lp.Derivatives
import TauCeti.Analysis.SpecialFunctions.Exp.RpowMul

/-!
# Smoothing of a diagonal semigroup in fractional norms

Let `S` be a strongly continuous semigroup on a real Hilbert space whose generator has a Hilbert
basis `b` of eigenvectors with eigenvalues `-κ i ≤ 0`; informally, `S t = e^{-tA}` with
`A (b i) = κ i • b i`. At positive times the orbit `t ↦ S t f` of an arbitrary vector `f` is
differentiable to every order, and its `l`-th derivative has the coordinates
`(-κ i) ^ l * exp (-t κ i) * ⟪b i, f⟫`. Since `x ^ r exp (-t x) ≤ (r / (e t)) ^ r` for `x ≥ 0`,
comparing coordinates gives the **smoothing bound**

`|∂ₜˡ S(t) f|_q ≤ (r / (e t)) ^ r * |f|_s`, `r = (q - s) / 2 + l`,

between the fractional norms `|x|_s² = ∑ i, κ i ^ s ⟪b i, x⟫²`, for `t > 0` and all real orders
`s ≤ q`. The constant `(r / e) ^ r` only depends on `q - s` and `l`.

## Main results

* `StronglyContinuousSemigroup.differentiableAt_iteratedDeriv_realOperator_of_generator_eq_smul`:
  the orbits are differentiable to every order at positive times.
* `StronglyContinuousSemigroup.repr_iteratedDeriv_realOperator_of_generator_eq_smul`: the
  coordinates of the time derivatives.
* `StronglyContinuousSemigroup.fractionalENorm_iteratedDeriv_realOperator_le`: the smoothing bound.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Lemma 3.2 (the case of the heat equation with Dirichlet boundary conditions).
-/

public section

open Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S : StronglyContinuousSemigroup X} {b : HilbertBasis ι ℝ X} {κ : ι → ℝ≥0}

/-- The derivatives of an orbit are the images under `b.repr.symm` of those of the corresponding
orbit of the multiplication semigroup on `ℓ²`. -/
private theorem iteratedDeriv_realOperator_eq
    (hb : ∀ i, ∃ hi : b i ∈ S.generator.domain, S.generator ⟨b i, hi⟩ = (-(κ i : ℝ)) • b i)
    (f : X) (l : ℕ) :
    iteratedDeriv l (fun r ↦ S.realOperator r f) = b.repr.symm ∘ iteratedDeriv l fun r ↦
      (ContractionSemigroup.ofLpMultiplication (p := 2) (by norm_num) κ
        ).toStronglyContinuousSemigroup.realOperator r (b.repr f) := by
  have horbit : (fun r ↦ S.realOperator r f) = b.repr.symm.toContinuousLinearEquiv ∘ fun r ↦
      (ContractionSemigroup.ofLpMultiplication (p := 2) (by norm_num) κ
        ).toStronglyContinuousSemigroup.realOperator r (b.repr f) := by
    funext r
    rw [eq_similar_ofLpMultiplication_of_generator_eq_smul hb, similar_realOperator_apply]
    rfl
  funext r
  rw [horbit, Function.comp_apply, iteratedDeriv_eq_iteratedFDeriv,
    ContinuousLinearEquiv.iteratedFDeriv_comp_left, iteratedDeriv_eq_iteratedFDeriv]
  rfl

/-- If the generator has a Hilbert basis of eigenvectors with nonpositive eigenvalues, every orbit
is differentiable to every order at positive times. -/
theorem differentiableAt_iteratedDeriv_realOperator_of_generator_eq_smul
    (hb : ∀ i, ∃ hi : b i ∈ S.generator.domain, S.generator ⟨b i, hi⟩ = (-(κ i : ℝ)) • b i)
    (f : X) (l : ℕ) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (iteratedDeriv l fun r ↦ S.realOperator r f) t := by
  rw [iteratedDeriv_realOperator_eq hb]
  obtain ⟨_, hd, -⟩ := ContractionSemigroup.exists_hasDerivAt_ofLpMultiplication_iteratedDeriv
    (p := 2) (by norm_num) κ (b.repr f) l ht
  exact b.repr.symm.toContinuousLinearEquiv.differentiableAt.comp t hd.differentiableAt

/-- **The time derivatives of an orbit in coordinates.** If the generator has a Hilbert basis `b` of
eigenvectors with eigenvalues `-κ i ≤ 0`, then at every time `t > 0` the `l`-th derivative of
`t ↦ S t f` has the coordinates `(-κ i) ^ l * exp (-t κ i) * ⟪b i, f⟫`. -/
theorem repr_iteratedDeriv_realOperator_of_generator_eq_smul
    (hb : ∀ i, ∃ hi : b i ∈ S.generator.domain, S.generator ⟨b i, hi⟩ = (-(κ i : ℝ)) • b i)
    (f : X) (l : ℕ) {t : ℝ} (ht : 0 < t) (i : ι) :
    b.repr (iteratedDeriv l (fun r ↦ S.realOperator r f) t) i =
      (-(κ i : ℝ)) ^ l * Real.exp (-(t * κ i)) * b.repr f i := by
  rw [iteratedDeriv_realOperator_eq hb, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply,
    ContractionSemigroup.ofLpMultiplication_iteratedDeriv_apply _ _ _ _ ht]

/-- The multiplier estimate behind the smoothing bound, for a weight `k ≥ 0` which may vanish. -/
private theorem rpow_mul_ofReal_le {q s t : ℝ} (hsq : s ≤ q) (ht : 0 < t) (l : ℕ) (k : ℝ≥0) :
    (k : ℝ≥0∞) ^ (q / 2) * ENNReal.ofReal ((k : ℝ) ^ l * Real.exp (-(t * k))) ≤
      ENNReal.ofReal ((((q - s) / 2 + l) / (Real.exp 1 * t)) ^ ((q - s) / 2 + l)) *
        (k : ℝ≥0∞) ^ (s / 2) := by
  have hr : 0 ≤ (q - s) / 2 + l := by have := sub_nonneg.2 hsq; positivity
  rcases eq_or_ne k 0 with rfl | hk
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · rcases hsq.eq_or_lt with rfl | hlt
      · simp
      · rcases lt_or_ge 0 q with hq | hq
        · simp [ENNReal.zero_rpow_of_pos (half_pos hq)]
        · -- Here `s < q ≤ 0`, so the weight on the right is `0 ^ (s / 2) = ∞`.
          have : 0 < q - s := sub_pos.2 hlt
          rw [NNReal.coe_zero, ENNReal.coe_zero,
            ENNReal.zero_rpow_of_neg (by linarith : s / 2 < 0), ENNReal.mul_top]
          · exact le_top
          · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
            positivity
    · simp [hl.ne']
  · have hk0 : 0 < (k : ℝ) := by positivity
    have h := rpow_mul_exp_neg_mul_le ht hr hk0.le
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hk0, ENNReal.ofReal_rpow_of_pos hk0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (k : ℝ) ^ (q / 2) * ((k : ℝ) ^ l * Real.exp (-(t * k)))
        = (k : ℝ) ^ ((q - s) / 2 + l) * Real.exp (-(t * k)) * (k : ℝ) ^ (s / 2) := by
          rw [show q / 2 = (q - s) / 2 + s / 2 by ring, Real.rpow_add hk0, Real.rpow_add hk0,
            Real.rpow_natCast]
          ring
      _ ≤ _ := by gcongr

/-- **The smoothing bound for a diagonal semigroup.** If the generator of `S` has a Hilbert basis
`b` of eigenvectors with eigenvalues `-κ i ≤ 0`, then for `t > 0`, `l : ℕ` and real `s ≤ q`,

`|∂ₜˡ S(t) f|_q ≤ (r / (e t)) ^ r * |f|_s`, `r = (q - s) / 2 + l`,

in the fractional norms of `b` with weights `κ`. -/
theorem fractionalENorm_iteratedDeriv_realOperator_le
    (hb : ∀ i, ∃ hi : b i ∈ S.generator.domain, S.generator ⟨b i, hi⟩ = (-(κ i : ℝ)) • b i)
    {q s : ℝ} (hsq : s ≤ q) (l : ℕ) {t : ℝ} (ht : 0 < t) (f : X) :
    b.fractionalENorm κ q (iteratedDeriv l (fun r ↦ S.realOperator r f) t) ≤
      ENNReal.ofReal ((((q - s) / 2 + l) / (Real.exp 1 * t)) ^ ((q - s) / 2 + l)) *
        b.fractionalENorm κ s f := by
  refine HilbertBasis.fractionalENorm_le_mul_of_forall_repr_le fun i ↦ ?_
  have hcoeff : ‖(-(κ i : ℝ)) ^ l * Real.exp (-(t * κ i))‖ₑ =
      ENNReal.ofReal ((κ i : ℝ) ^ l * Real.exp (-(t * κ i))) := by
    rw [← ofReal_norm, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (κ i).coe_nonneg,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [repr_iteratedDeriv_realOperator_of_generator_eq_smul hb f l ht, eNorm_mul, hcoeff,
    ← mul_assoc, ← mul_assoc]
  gcongr ?_ * _
  exact rpow_mul_ofReal_le hsq ht l (κ i)

end TauCeti.Semigroups.StronglyContinuousSemigroup
