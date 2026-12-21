/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Eigenvector
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Cpow
import TauCeti.Topology.Algebra.GroupWithZero.DifferenceQuotient

/-!
# Complex negative powers of a strictly positive operator

Let `A` be a self-adjoint operator with compact resolvent on a complex Hilbert space whose
quadratic form is nonnegative, with Green operator `G`, so that `G = A⁻¹` when `A` is strictly
positive. The continuous functional calculus of `G` defines the **complex negative powers**

`A^{-s} = G ^ s` for `s ∈ ℂ` (`LinearPMap.negCpow`),

with the principal power `z ↦ z ^ s`, which is continuous on the spectrum `σ(G) ⊆ [0, ∞)` for
`0 < re s`. They are the negative powers of Seeley's construction, whose real exponents are the
spectral powers `LinearPMap.negPow`:

* at real exponents they are the spectral powers, `A^{-σ} = LinearPMap.negPow` for `σ ≥ 0`
  (`LinearPMap.negCpow_ofReal`), and `A^{-0} = 1` (`LinearPMap.negCpow_zero`);
* the adjoint of `A^{-s}` is `A^{-conj s}` (`LinearPMap.star_negCpow`), and the natural powers are
  the powers of the Green operator, `A^{-n} = G ^ n` (`LinearPMap.negCpow_natCast`), in particular
  `A^{-1} = G` (`LinearPMap.negCpow_one`);
* they satisfy the semigroup law `A^{-(s + t)} = A^{-s} A^{-t}` for `0 < re s` and `0 < re t`
  (`LinearPMap.negCpow_add`), so every complex negative power is a power in the strip
  `0 < re s ≤ 1` composed with an integer power of the Green operator,
  `A^{-(s + n)} = A^{-s} G ^ n` (`LinearPMap.negCpow_add_natCast`);
* for `0 < re s` they act on an eigenvector of `A` for the eigenvalue `λ > 0` as multiplication
  by `λ ^ (-s)` (`LinearPMap.negCpow_apply_of_apply_eq_smul`).

In the strip `0 < re s < 1` they are Seeley's contour integrals of the resolvent,
`LinearPMap.negCpow_eq_integral_Ioi_add_circleIntegral_resolvent` in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.Power.Contour`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §10.
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal ComplexConjugate

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent)

variable (A) in
/-- The **complex negative power** `A^{-s}`, for `s ∈ ℂ`, of a self-adjoint operator `A` with
compact resolvent: the image `G ^ s` of its Green operator `G` under the continuous functional
calculus of the principal power `z ↦ z ^ s`. When `A` has nonnegative quadratic form, it agrees with
the spectral power `LinearPMap.negPow` at real exponents `s ≥ 0`
(`LinearPMap.negCpow_ofReal`), and `z ↦ z ^ s` is continuous on the spectrum of `G` for
`0 < re s`. For `re s ≤ 0` and `s ≠ 0` the power is discontinuous at `0`, and the functional
calculus gives a junk value whenever `0` lies in the spectrum of `G`. -/
def negCpow (s : ℂ) : H →L[ℂ] H :=
  cfc (fun z : ℂ ↦ z ^ s) (A.greenOperator hA h)

variable {hA h}

theorem negCpow_def (s : ℂ) :
    A.negCpow hA h s = cfc (fun z : ℂ ↦ z ^ s) (A.greenOperator hA h) := (rfl)

/-- **The identity power.** `A^{-0} = 1`. -/
@[simp]
theorem negCpow_zero : A.negCpow hA h 0 = 1 := by
  simp only [negCpow_def, Complex.cpow_zero]
  exact cfc_const_one ℂ _ (isSelfAdjoint_greenOperator hA h).isStarNormal

/-- Natural powers: `A^{-n} = G ^ n`. -/
@[simp]
theorem negCpow_natCast (n : ℕ) : A.negCpow hA h n = A.greenOperator hA h ^ n := by
  simp only [negCpow_def, Complex.cpow_natCast]
  exact cfc_pow_id _ n (isSelfAdjoint_greenOperator hA h).isStarNormal

/-- **The first power.** `A^{-1} = G`. -/
@[simp]
theorem negCpow_one : A.negCpow hA h 1 = A.greenOperator hA h := by
  simpa using negCpow_natCast (hA := hA) (h := h) 1

variable (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ)
include hpos

/-- **Spectral and complex powers agree.** At a real exponent `σ ≥ 0`, the complex negative power
is the spectral power: `A^{-σ} = LinearPMap.negPow σ`. -/
theorem negCpow_ofReal (σ : ℝ≥0) : A.negCpow hA h ((σ : ℝ) : ℂ) = A.negPow hA h σ := by
  rw [negCpow_def, negPow_def, TauCeti.cfc_cpow_ofReal (greenOperator_nonneg hA h hpos)]

/-- The adjoint of `A^{-s}` is `A^{-conj s}`. -/
theorem star_negCpow (s : ℂ) : star (A.negCpow hA h s) = A.negCpow hA h (conj s) :=
  TauCeti.star_cfc_cpow (greenOperator_nonneg hA h hpos) s

/-- **The semigroup law** `A^{-(s + t)} = A^{-s} A^{-t}`, for `0 < re s` and `0 < re t`. -/
theorem negCpow_add {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    A.negCpow hA h (s + t) = A.negCpow hA h s * A.negCpow hA h t :=
  TauCeti.cfc_cpow_add (greenOperator_nonneg hA h hpos) hs ht

/-- **Integer composition.** `A^{-(s + n)} = A^{-s} G ^ n` for `0 < re s`: every complex negative
power is a power in the strip `0 < re s ≤ 1` composed with an integer power of the Green
operator. -/
theorem negCpow_add_natCast {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    A.negCpow hA h (s + n) = A.negCpow hA h s * A.greenOperator hA h ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, add_zero, pow_zero, mul_one]
  rw [negCpow_add hpos hs (by simpa using hn), negCpow_natCast]

open Filter Topology in
/-- On an eigenvector of `A` for the eigenvalue `λ > 0`, the complex negative power `A^{-s}`, for
`0 < re s`, acts as multiplication by `λ ^ (-s)`. -/
theorem negCpow_apply_of_apply_eq_smul {s : ℂ} (hs : 0 < s.re) (u : A.domain) {lam : ℝ}
    (hlam : 0 < lam) (hu : A u = (lam : ℂ) • (u : H)) :
    A.negCpow hA h s u = (lam : ℂ) ^ (-s) • (u : H) := by
  have hG := greenOperator_nonneg hA h hpos
  have hμ : (lam : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hlam.ne')
  have hGu : A.greenOperator hA h u = (lam : ℂ)⁻¹ • (u : H) :=
    A.greenOperator_apply_of_apply_eq_smul hA h u (Complex.ofReal_ne_zero.2 hlam.ne') hu
  -- The nonzero eigenvalue `λ⁻¹` is an isolated point of the spectrum of the compact operator `G`.
  have hiso : ∀ᶠ z in 𝓝 (lam : ℂ)⁻¹,
      z ∈ _root_.spectrum ℂ (A.greenOperator hA h) → z = (lam : ℂ)⁻¹ :=
    (not_frequently.1 fun hacc ↦ hμ (IsCompactOperator.eq_zero_of_accPt_spectrum
      (A.isCompactOperator_greenOperator hA h) (accPt_iff_frequently.2 hacc))).mono
      fun _ hz hmem ↦ not_not.1 fun hne ↦ hz ⟨hne, hmem⟩
  have halg (c : ℂ) : algebraMap ℂ (H →L[ℂ] H) c • (u : H) = c • (u : H) := by
    rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_def, _root_.smul_apply,
      one_apply_eq_self]
  have hm : A.greenOperator hA h • (u : H) = algebraMap ℂ (H →L[ℂ] H) (lam : ℂ)⁻¹ • (u : H) := by
    rw [ContinuousLinearMap.smul_def, hGu, halg]
  rw [negCpow_def, ← ContinuousLinearMap.smul_def, TauCeti.cfc_smul_of_smul_eq_algebraMap_smul _ hm
    ((TauCeti.continuousOn_cpow_const_spectrum hG hs).sub_div_sub_of_eventually_imp_eq hiso)
    hG.isSelfAdjoint.isStarNormal, halg, Complex.inv_cpow _ _ ?_, Complex.cpow_neg]
  rw [Complex.arg_ofReal_of_nonneg hlam.le]
  exact Real.pi_ne_zero.symm

end LinearPMap
