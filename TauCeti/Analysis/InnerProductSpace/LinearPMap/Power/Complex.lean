/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining
import TauCeti.Analysis.Normed.Operator.Compact.FunctionalCalculus
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Cpow.Basic

/-!
# Complex negative powers of a self-adjoint operator with compact resolvent

Let `A` be a self-adjoint operator with compact resolvent on a complex Hilbert space, with Green
operator `G`, which inverts `A` on `(ker A)ᗮ`, so that `G = A⁻¹` when `A` is injective. The
continuous functional calculus of `G` defines the **complex negative powers**

`A^{-s} = G ^ s` for `s ∈ ℂ` (`LinearPMap.negCpow`),

with the principal power `z ↦ z ^ s`. For `0 < re s` this power is continuous on the real line,
hence on the real spectrum `σ(G)` (`CFC.continuousOn_cpow_spectrum`). They are the negative powers
of Seeley's construction:

* `A^{-0} = 1` (`LinearPMap.negCpow_zero`), and the natural powers are the powers of the Green
  operator, `A^{-n} = G ^ n` (`LinearPMap.negCpow_natCast`), in particular
  `A^{-1} = G` (`LinearPMap.negCpow_one`);
* they satisfy the semigroup law `A^{-(s + t)} = A^{-s} A^{-t}` for `0 < re s` and `0 < re t`
  (`LinearPMap.negCpow_add`), so every complex negative power is a power in the strip
  `0 < re s ≤ 1` composed with an integer power of the Green operator,
  `A^{-(s + n)} = A^{-s} G ^ n` (`LinearPMap.negCpow_add_natCast`);
* for `0 < re s` they act on an eigenvector of `A` for the eigenvalue `λ > 0` as multiplication
  by `λ ^ (-s)` (`LinearPMap.negCpow_apply_of_apply_eq_smul`);
* a bounded operator commuting with `A` commutes with every `A^{-s}`
  (`LinearPMap.commute_negCpow`), and one intertwining `A` with another such operator `B`
  intertwines their powers for `0 < re s` (`LinearPMap.Intertwines.comp_negCpow`). In particular
  the powers of an operator invariant under a unitary group action are invariant.

Only two results need the quadratic form of `A` to be nonnegative, so that `σ(G) ⊆ [0, ∞)`: at
real exponents the complex powers are the spectral powers, `A^{-σ} = LinearPMap.negPow` for
`σ ≥ 0` (`LinearPMap.negCpow_ofReal`), and the adjoint of `A^{-s}` is `A^{-conj s}`
(`LinearPMap.star_negCpow`). For strictly positive `A`, in the strip `0 < re s < 1` they are
Seeley's contour integrals of the resolvent,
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
calculus of the principal power `z ↦ z ^ s`. For `0 < re s`, `z ↦ z ^ s` is continuous on the
real spectrum of `G` (`CFC.continuousOn_cpow_spectrum`). When `A` has nonnegative quadratic form,
`A^{-s}` agrees with the spectral power `LinearPMap.negPow` at real exponents `s ≥ 0`
(`LinearPMap.negCpow_ofReal`). For `re s ≤ 0` and `s ≠ 0` the power is discontinuous at `0`, and
the functional calculus gives a junk value whenever `0` lies in the spectrum of `G`. -/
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

/-- **The semigroup law** `A^{-(s + t)} = A^{-s} A^{-t}`, for `0 < re s` and `0 < re t`. -/
theorem negCpow_add {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    A.negCpow hA h (s + t) = A.negCpow hA h s * A.negCpow hA h t :=
  CFC.cfc_cpow_add (isSelfAdjoint_greenOperator hA h) hs ht

/-- **Integer composition.** `A^{-(s + n)} = A^{-s} G ^ n` for `0 < re s`: every complex negative
power is a power in the strip `0 < re s ≤ 1` composed with an integer power of the Green
operator. -/
theorem negCpow_add_natCast {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    A.negCpow hA h (s + n) = A.negCpow hA h s * A.greenOperator hA h ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, add_zero, pow_zero, mul_one]
  rw [negCpow_add hs (by simpa using hn), negCpow_natCast]

/-- On an eigenvector of `A` for the eigenvalue `λ > 0`, the complex negative power `A^{-s}`, for
`0 < re s`, acts as multiplication by `λ ^ (-s)`. -/
theorem negCpow_apply_of_apply_eq_smul {s : ℂ} (hs : 0 < s.re) (u : A.domain) {lam : ℝ}
    (hlam : 0 < lam) (hu : A u = (lam : ℂ) • (u : H)) :
    A.negCpow hA h s u = (lam : ℂ) ^ (-s) • (u : H) := by
  have hG := isSelfAdjoint_greenOperator hA h
  have hlam' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam.ne'
  rw [negCpow_def, (A.isCompactOperator_greenOperator hA h).cfc_complex_apply_of_apply_eq_smul _
    (inv_ne_zero hlam') (A.greenOperator_apply_of_apply_eq_smul hA h u hlam' hu)
    (CFC.continuousOn_cpow_spectrum hG hs) hG.isStarNormal,
    Complex.inv_cpow _ _ ?_, Complex.cpow_neg]
  rw [Complex.arg_ofReal_of_nonneg hlam.le]
  exact Real.pi_ne_zero.symm

/-! ### Intertwining and commuting operators -/

section Intertwines

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {B : K →ₗ.[ℂ] K} {hB : IsSelfAdjoint B} {h' : B.HasCompactResolvent} {X : H →L[ℂ] K}

/-- **Intertwiners of complex powers.** A bounded operator `X` with `X A ⊆ B X`, for self-adjoint
operators `A` and `B` with compact resolvent, intertwines their complex negative powers,
`X A^{-s} = B^{-s} X`, for `0 < re s`. Neither operator needs to be nonnegative or injective.
For `re s ≤ 0` and `s ≠ 0` the identity can fail: the functional calculus gives the junk value
`0` on one side when `0` is an accumulation point of the spectrum of one Green operator but not
of the other. -/
theorem Intertwines.comp_negCpow (hX : A.Intertwines B X) {s : ℂ} (hs : 0 < s.re) :
    X ∘L A.negCpow hA h s = B.negCpow hB h' s ∘L X := by
  rw [negCpow_def, negCpow_def]
  have hGA := isSelfAdjoint_greenOperator hA h
  have hGB := isSelfAdjoint_greenOperator hB h'
  have hXG : X ∘L A.greenOperator hA h = B.greenOperator hB h' ∘L X := hX.comp_greenOperator
  exact X.comp_cfc_eq_cfc_comp hXG (by rwa [hGA.star_eq, hGB.star_eq]) _
    (CFC.continuousOn_cpow_spectrum hGA hs) (CFC.continuousOn_cpow_spectrum hGB hs)
    hGA.isStarNormal hGB.isStarNormal

/-- **Equivariance of the complex powers.** A bounded operator preserving the domain of a
self-adjoint operator `A` with compact resolvent and commuting with `A` there commutes with every
complex negative power `A^{-s}`, for every `s ∈ ℂ`. -/
theorem commute_negCpow {U : H →L[ℂ] H} (hUdom : ∀ u ∈ A.domain, U u ∈ A.domain)
    (hUA : ∀ u : A.domain, A ⟨U u, hUdom u u.property⟩ = U (A u)) (s : ℂ) :
    Commute (A.negCpow hA h s) U := by
  rw [negCpow_def]
  exact IsSelfAdjoint.commute_cfc (isSelfAdjoint_greenOperator hA h)
    (commute_greenOperator hA h hUdom hUA) _

end Intertwines

variable (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ)
include hpos

/-- **Spectral and complex powers agree.** At a real exponent `σ ≥ 0`, the complex negative power
is the spectral power: `A^{-σ} = LinearPMap.negPow σ`. -/
theorem negCpow_ofReal (σ : ℝ≥0) : A.negCpow hA h ((σ : ℝ) : ℂ) = A.negPow hA h σ := by
  rw [negCpow_def, negPow_def, CFC.cfc_cpow_ofReal_eq_rpow (greenOperator_nonneg hA h hpos)]

/-- The adjoint of `A^{-s}` is `A^{-conj s}`. -/
theorem star_negCpow (s : ℂ) : star (A.negCpow hA h s) = A.negCpow hA h (conj s) :=
  CFC.star_cfc_cpow (greenOperator_nonneg hA h hpos) s

end LinearPMap
