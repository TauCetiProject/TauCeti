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
# Complex powers of a self-adjoint operator with compact resolvent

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
* for `0 < re s` they act on an eigenvector of `A` for the eigenvalue `λ ≥ 0` as multiplication
  by `λ ^ (-s)` (`LinearPMap.negCpow_apply_of_apply_eq_smul`).

Only two results on the negative powers need the quadratic form of `A` to be nonnegative, so
that `σ(G) ⊆ [0, ∞)`: at real exponents the complex powers are the spectral powers,
`A^{-σ} = LinearPMap.negPow` for `σ ≥ 0` (`LinearPMap.negCpow_ofReal`), and the adjoint of
`A^{-s}` is `A^{-conj s}` (`LinearPMap.star_negCpow`). For strictly positive `A`, in the strip
`0 < re s < 1` they are Seeley's contour integrals of the resolvent,
`LinearPMap.negCpow_eq_integral_Ioi_add_circleIntegral_resolvent` in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.Power.Contour`.

For a strictly positive `A` and `0 < re s`, the operator `A^{-s}` is injective
(`LinearPMap.negCpow_injective`), and its inverse, defined on its range, is the **complex positive
power** `A^s` (`LinearPMap.posCpow`), an unbounded operator:

* `A^s` inverts `A^{-s}` (`LinearPMap.posCpow_negCpow`, `LinearPMap.negCpow_posCpow`,
  `LinearPMap.posCpow_apply_eq_iff`); at real exponents it is the spectral power
  `LinearPMap.posPow` (`LinearPMap.posCpow_ofReal`, and `LinearPMap.posCpow_natCast` for natural
  exponents), with `A^0 = 1` and `A^1 = A` (`LinearPMap.posCpow_zero`, `LinearPMap.posCpow_one`);
* **integer composition**: for every natural number `k > re s`, the domain of `A^k` lies in that of
  `A^s`, and `A^s = A^{-(k - s)} A^k` there (`LinearPMap.posCpow_apply_eq_negCpow_posPow`), so the
  positive complex powers are the complex negative powers composed with integer powers of `A`;
* the semigroup law `A^s A^t = A^{s + t}` on the domain of `A^{s + t}`, and its converse
  (`LinearPMap.posCpow_posCpow`, `LinearPMap.posCpow_add_apply_eq_posCpow_apply_posCpow`);
* `A^s` acts on an eigenvector of `A` for the eigenvalue `λ` as multiplication by `λ ^ s`
  (`LinearPMap.posCpow_apply_of_apply_eq_smul`).

**Invariance.** For `0 < re s`, a bounded operator `X` with `X A ⊆ B X` intertwines the complex
negative powers, `X A^{-s} = B^{-s} X` (`LinearPMap.Intertwines.comp_negCpow`), and, when `A^{-s}`
and `B^{-s}` are both injective or both noninjective, the positive ones `A^s` and `B^s`
(`LinearPMap.Intertwines.posCpow`). In particular a bounded operator commuting with `A` commutes
with all its complex powers (`LinearPMap.commute_negCpow`, `LinearPMap.posCpow_apply_of_commute`),
as for the spectral powers (`LinearPMap.commute_negPow`, `LinearPMap.posPow_apply_of_commute`), so
the powers of an operator invariant under a unitary group action are invariant.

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

/-- On an eigenvector of `A` for the eigenvalue `λ ≥ 0`, the complex negative power `A^{-s}`, for
`0 < re s`, acts as multiplication by `λ ^ (-s)`. -/
theorem negCpow_apply_of_apply_eq_smul {s : ℂ} (hs : 0 < s.re) (u : A.domain) {lam : ℝ}
    (hlam : 0 ≤ lam) (hu : A u = (lam : ℂ) • (u : H)) :
    A.negCpow hA h s u = (lam : ℂ) ^ (-s) • (u : H) := by
  have hG := isSelfAdjoint_greenOperator hA h
  have hGu := A.greenOperator_apply_of_apply_eq_smul hA h u hu
  rw [negCpow_def]
  obtain rfl | hlam0 := hlam.eq_or_lt
  · have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    rw [Complex.ofReal_zero, inv_zero, zero_smul] at hGu
    rw [ContinuousLinearMap.cfc_apply_of_apply_eq_zero _ hGu
      (CFC.continuousOn_cpow_spectrum hG hs) hG.isStarNormal, Complex.ofReal_zero,
      Complex.zero_cpow hs0, Complex.zero_cpow (neg_ne_zero.2 hs0)]
  have hlam' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam0.ne'
  rw [(A.isCompactOperator_greenOperator hA h).cfc_complex_apply_of_apply_eq_smul _
    (inv_ne_zero hlam') hGu (CFC.continuousOn_cpow_spectrum hG hs) hG.isStarNormal,
    Complex.inv_cpow _ _ ?_, Complex.cpow_neg]
  rw [Complex.arg_ofReal_of_nonneg hlam]
  exact Real.pi_ne_zero.symm

section Nonneg

variable (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ)
include hpos

/-- **Spectral and complex powers agree.** At a real exponent `σ ≥ 0`, the complex negative power
is the spectral power: `A^{-σ} = LinearPMap.negPow σ`. -/
theorem negCpow_ofReal (σ : ℝ≥0) : A.negCpow hA h ((σ : ℝ) : ℂ) = A.negPow hA h σ := by
  rw [negCpow_def, negPow_def, CFC.cfc_cpow_ofReal_eq_rpow (greenOperator_nonneg hA h hpos)]

/-- The adjoint of `A^{-s}` is `A^{-conj s}`. -/
theorem star_negCpow (s : ℂ) : star (A.negCpow hA h s) = A.negCpow hA h (conj s) :=
  CFC.star_cfc_cpow (greenOperator_nonneg hA h hpos) s

variable (hker : A.ker = ⊥)
include hker

/-- For a strictly positive `A` and `0 < re s`, the complex negative power `A^{-s}` is
injective. -/
theorem negCpow_injective {s : ℂ} (hs : 0 < s.re) : Function.Injective (A.negCpow hA h s) := by
  -- `G ^ k = A^{-(k - s)} A^{-s}` for a natural number `k > re s`, and `G ^ k` is injective.
  obtain ⟨k, hk⟩ := exists_nat_gt s.re
  have hks : 0 < (k - s).re := by simpa using hk
  have hGk : Function.Injective (A.greenOperator hA h ^ k) := by
    rw [← negPow_natCast hpos]
    exact negPow_injective hpos hker k
  rw [← negCpow_natCast, ← sub_add_cancel (k : ℂ) s, negCpow_add hks hs,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp] at hGk
  exact hGk.of_comp

end Nonneg

/-! ### Positive complex powers -/

section PosCpow

variable (hA h) (A) in
/-- The **complex positive power** `A^s`, for `s ∈ ℂ`, of a self-adjoint operator `A` with compact
resolvent: the inverse of the complex negative power `A^{-s}`, defined on its range. For a strictly
positive `A` and `0 < re s` it inverts `A^{-s}` (`LinearPMap.posCpow_negCpow`,
`LinearPMap.negCpow_posCpow`), agrees with the spectral power `LinearPMap.posPow` at real exponents
(`LinearPMap.posCpow_ofReal`), and is given by Seeley's integer composition
`A^s = A^{-(k - s)} A^k` on the domain of `A^k` for every natural number `k > re s`
(`LinearPMap.posCpow_apply_eq_negCpow_posPow`). -/
def posCpow (s : ℂ) : H →ₗ.[ℂ] H :=
  ((A.negCpow hA h s : H →ₗ[ℂ] H).toPMap ⊤).inverse

theorem posCpow_def (s : ℂ) :
    A.posCpow hA h s = ((A.negCpow hA h s : H →ₗ[ℂ] H).toPMap ⊤).inverse := (rfl)

/-- The domain of `A^s` is the range of `A^{-s}`. -/
theorem posCpow_domain (s : ℂ) :
    (A.posCpow hA h s).domain = LinearMap.range (A.negCpow hA h s : H →ₗ[ℂ] H) := by
  ext f
  rw [posCpow, ContinuousLinearMap.mem_domain_inverse_toPMap_top_iff, LinearMap.mem_range]
  simp only [ContinuousLinearMap.coe_coe]

/-- Every value of `A^{-s}` lies in the domain of `A^s`. -/
theorem negCpow_mem_posCpow_domain (s : ℂ) (f : H) :
    A.negCpow hA h s f ∈ (A.posCpow hA h s).domain :=
  ContinuousLinearMap.apply_mem_domain_inverse_toPMap_top _ f

/-- **The identity power.** `A^0` is defined everywhere and is the identity. -/
@[simp]
theorem posCpow_zero : A.posCpow hA h 0 = (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤ := by
  rw [posCpow, negCpow_zero]
  exact ContinuousLinearMap.inverse_toPMap_top_one

variable (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ) (hker : A.ker = ⊥)
include hpos hker

/-- `A^s A^{-s} = 1`, for `0 < re s`. -/
theorem posCpow_negCpow {s : ℂ} (hs : 0 < s.re) (f : H) :
    A.posCpow hA h s ⟨A.negCpow hA h s f, negCpow_mem_posCpow_domain s f⟩ = f :=
  ContinuousLinearMap.inverse_toPMap_top_apply _ (negCpow_injective hpos hker hs) f

/-- `A^{-s} A^s = 1` on the domain of `A^s`, for `0 < re s`. -/
theorem negCpow_posCpow {s : ℂ} (hs : 0 < s.re) (u : (A.posCpow hA h s).domain) :
    A.negCpow hA h s (A.posCpow hA h s u) = u :=
  ContinuousLinearMap.apply_inverse_toPMap_top _ (negCpow_injective hpos hker hs) u

/-- If `A^{-s} f = v` with `0 < re s`, then `v` lies in the domain of `A^s` and `A^s v = f`. -/
theorem posCpow_apply_of_negCpow_apply_eq {s : ℂ} (hs : 0 < s.re) {f v : H}
    (hv : A.negCpow hA h s f = v) :
    ∃ hv' : v ∈ (A.posCpow hA h s).domain, A.posCpow hA h s ⟨v, hv'⟩ = f :=
  ContinuousLinearMap.inverse_toPMap_top_apply_of_apply_eq _ (negCpow_injective hpos hker hs) hv

/-- `A^s u = f` exactly when `u = A^{-s} f`, for `0 < re s`. -/
theorem posCpow_apply_eq_iff {s : ℂ} (hs : 0 < s.re) (u : (A.posCpow hA h s).domain) (f : H) :
    A.posCpow hA h s u = f ↔ (u : H) = A.negCpow hA h s f :=
  ContinuousLinearMap.inverse_toPMap_top_apply_eq_iff _ (negCpow_injective hpos hker hs) u f

omit hker in
/-- **Spectral and complex positive powers agree.** At a real exponent `σ ≥ 0`, the complex
positive power is the spectral power: `A^σ = LinearPMap.posPow σ`. -/
theorem posCpow_ofReal (σ : ℝ≥0) : A.posCpow hA h ((σ : ℝ) : ℂ) = A.posPow hA h σ := by
  rw [posCpow, posPow_def, negCpow_ofReal hpos]

omit hker in
/-- Natural powers: `A^n` is the spectral power `LinearPMap.posPow n`. -/
theorem posCpow_natCast (n : ℕ) : A.posCpow hA h n = A.posPow hA h n :=
  mod_cast posCpow_ofReal hpos n

omit hpos in
/-- **`A^1 = A`.** -/
theorem posCpow_one : A.posCpow hA h 1 = A := by
  rw [posCpow, negCpow_one]
  exact (eq_inverse_toPMap_top_greenOperator hA h hker).symm

/-- **Seeley's integer composition.** For `0 < re s` and a natural number `k > re s`, every `u` in
the domain of `A^k` lies in the domain of `A^s`, and `A^s u = A^{-(k - s)} A^k u`: the positive
complex powers are complex negative powers composed with integer powers of `A`. For the least such
`k`, the exponent `k - s` lies in the strip `0 < re ≤ 1`. -/
theorem posCpow_apply_eq_negCpow_posPow {s : ℂ} (hs : 0 < s.re) {k : ℕ} (hk : s.re < k)
    (u : (A.posPow hA h k).domain) :
    ∃ hu : (u : H) ∈ (A.posCpow hA h s).domain,
      A.posCpow hA h s ⟨u, hu⟩ = A.negCpow hA h (k - s) (A.posPow hA h k u) := by
  refine posCpow_apply_of_negCpow_apply_eq hpos hker hs ?_
  -- `A^{-s} A^{-(k - s)} A^k u = A^{-k} A^k u = u`.
  rw [← mul_apply_eq_comp, ← negCpow_add hs (by simpa using hk), add_sub_cancel,
    negCpow_natCast, ← negPow_natCast hpos]
  exact negPow_posPow hpos hker k u

/-- **The semigroup law for positive complex powers.** For `0 < re s` and `0 < re t`, on the
domain of `A^{s + t}` the power `A^t` takes values in the domain of `A^s`, and
`A^s A^t = A^{s + t}`. -/
theorem posCpow_posCpow {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re)
    (u : (A.posCpow hA h (s + t)).domain) :
    ∃ hu : (u : H) ∈ (A.posCpow hA h t).domain,
      ∃ hu' : A.posCpow hA h t ⟨u, hu⟩ ∈ (A.posCpow hA h s).domain,
        A.posCpow hA h s ⟨A.posCpow hA h t ⟨u, hu⟩, hu'⟩ = A.posCpow hA h (s + t) u :=
  ContinuousLinearMap.inverse_toPMap_top_apply_inverse_toPMap_top_of_eq_mul
    (negCpow_injective hpos hker hs) (negCpow_injective hpos hker ht)
    (by rw [add_comm, negCpow_add ht hs]) u

open ContinuousLinearMap in
/-- **Composing positive complex powers.** For `0 < re s` and `0 < re t`, if `u` lies in the domain
of `A^s` and `A^s u` in that of `A^t`, then `u` lies in the domain of `A^{s + t}` and
`A^{s + t} u = A^t A^s u`. This is the converse of `LinearPMap.posCpow_posCpow`. -/
theorem posCpow_add_apply_eq_posCpow_apply_posCpow {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re)
    (u : (A.posCpow hA h s).domain) (hu : (A.posCpow hA h s u : H) ∈ (A.posCpow hA h t).domain) :
    ∃ hu' : (u : H) ∈ (A.posCpow hA h (s + t)).domain,
      A.posCpow hA h (s + t) ⟨u, hu'⟩ = A.posCpow hA h t ⟨_, hu⟩ :=
  inverse_toPMap_top_apply_eq_inverse_toPMap_top_apply_inverse_toPMap_top_of_eq_mul
    (negCpow_injective hpos hker hs) (negCpow_injective hpos hker ht)
    (negCpow_add hs ht) u hu

/-- On an eigenvector of `A` for the eigenvalue `λ`, the positive complex power `A^s`, for
`0 < re s`, acts as multiplication by `λ ^ s`. -/
theorem posCpow_apply_of_apply_eq_smul {s : ℂ} (hs : 0 < s.re) (u : A.domain) {lam : ℝ}
    (hu : A u = (lam : ℂ) • (u : H)) :
    ∃ hu' : (u : H) ∈ (A.posCpow hA h s).domain,
      A.posCpow hA h s ⟨u, hu'⟩ = (lam : ℂ) ^ s • (u : H) := by
  refine posCpow_apply_of_negCpow_apply_eq hpos hker hs ?_
  -- `A^{-s} (λ ^ s u) = λ ^ s λ ^ (-s) u = u`, and `λ > 0` unless `u = 0`.
  obtain hu0 | hu0 := eq_or_ne (u : H) 0
  · simp [hu0]
  have hlam := pos_of_apply_eq_smul hpos hker hu0 hu
  have hlam' : (lam : ℂ) ^ s ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by rintro rfl; simp at hs)).2
      (Complex.ofReal_ne_zero.2 hlam.ne')
  rw [ContinuousLinearMap.map_smul, negCpow_apply_of_apply_eq_smul hs u hlam.le hu,
    smul_smul,
    Complex.cpow_neg, mul_inv_cancel₀ hlam', one_smul]

end PosCpow

/-! ### Intertwining operators -/

section Intertwines

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {B : K →ₗ.[ℂ] K} {hB : IsSelfAdjoint B} {h' : B.HasCompactResolvent} {X : H →L[ℂ] K}
  (hX : A.Intertwines B X)
include hX

/-- **Intertwiners of complex powers.** A bounded operator `X` with `X A ⊆ B X`, for self-adjoint
operators `A` and `B` with compact resolvent, intertwines their complex negative powers,
`X A^{-s} = B^{-s} X`, for `0 < re s`. Neither operator needs to be nonnegative or injective.
For `re s ≤ 0` and `s ≠ 0` the identity can fail: the functional calculus gives the junk value
`0` on one side when `0` is an accumulation point of the spectrum of one Green operator but not
of the other. -/
theorem Intertwines.comp_negCpow {s : ℂ} (hs : 0 < s.re) :
    X ∘L A.negCpow hA h s = B.negCpow hB h' s ∘L X := by
  have hGA := isSelfAdjoint_greenOperator hA h
  have hGB := isSelfAdjoint_greenOperator hB h'
  rw [negCpow_def, negCpow_def]
  exact X.comp_cfc_eq_cfc_comp hX.comp_greenOperator
    (by rw [hGA.star_eq, hGB.star_eq]; exact hX.comp_greenOperator) _
    (CFC.continuousOn_cpow_spectrum hGA hs) (CFC.continuousOn_cpow_spectrum hGB hs)
    hGA.isStarNormal hGB.isStarNormal

/-- **Intertwiners of positive complex powers.** Under the hypotheses of
`LinearPMap.Intertwines.comp_negCpow`, suppose that the complex negative powers at `s` are both
injective or both noninjective, as when `A` and `B` are strictly positive
(`LinearPMap.negCpow_injective`). Then `X` maps the domain of `A^s` into that of `B^s` and
`X A^s ⊆ B^s X`. -/
theorem Intertwines.posCpow {s : ℂ} (hs : 0 < s.re)
    (hinj : Function.Injective (A.negCpow hA h s) ↔ Function.Injective (B.negCpow hB h' s)) :
    (A.posCpow hA h s).Intertwines (B.posCpow hB h' s) X :=
  ContinuousLinearMap.intertwines_inverse_toPMap_top (hX.comp_negCpow hs) hinj

end Intertwines

/-! ### Operators commuting with `A` -/

section Commute

variable {U : H →L[ℂ] H} (hUdom : ∀ u ∈ A.domain, U u ∈ A.domain)
  (hUA : ∀ u : A.domain, A ⟨U u, hUdom u u.property⟩ = U (A u))
include hUA

/-- **Equivariance of the complex negative powers.** A bounded operator preserving the domain of
a self-adjoint operator `A` with compact resolvent and commuting with `A` there commutes with every
complex negative power `A^{-s}`. -/
theorem commute_negCpow (s : ℂ) : Commute (A.negCpow hA h s) U := by
  rw [negCpow_def]
  exact IsSelfAdjoint.commute_cfc (isSelfAdjoint_greenOperator hA h)
    (commute_greenOperator hA h hUdom hUA) _

/-- **Equivariance of the positive complex powers.** A bounded operator `U` preserving the domain
of a self-adjoint operator `A` with compact resolvent and commuting with `A` there preserves the
domain of every positive complex power `A^s` and commutes with `A^s` there. -/
theorem posCpow_apply_of_commute (s : ℂ) (u : (A.posCpow hA h s).domain) :
    ∃ hu : U u ∈ (A.posCpow hA h s).domain,
      A.posCpow hA h s ⟨U u, hu⟩ = U (A.posCpow hA h s u) := by
  have hX : (A.posCpow hA h s).Intertwines (A.posCpow hA h s) U :=
    ContinuousLinearMap.intertwines_inverse_toPMap_top (commute_negCpow hUdom hUA s).symm.eq
      Iff.rfl
  exact ⟨hX.mem_domain u, (hX.apply_eq u).symm⟩

end Commute

end LinearPMap
