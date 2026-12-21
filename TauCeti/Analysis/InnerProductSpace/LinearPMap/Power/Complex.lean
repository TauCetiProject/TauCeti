/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining
import TauCeti.Analysis.Normed.Operator.Compact.FunctionalCalculus
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Cpow.Basic

/-!
# Complex powers of a strictly positive operator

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

For a strictly positive `A` and `0 < re s`, the operator `A^{-s}` is injective
(`LinearPMap.negCpow_injective`), and its inverse, defined on its range, is the **complex positive
power** `A^s` (`LinearPMap.posCpow`), an unbounded operator:

* `A^s` inverts `A^{-s}` (`LinearPMap.posCpow_negCpow`, `LinearPMap.negCpow_posCpow`,
  `LinearPMap.posCpow_apply_eq_iff`); at real exponents it is the spectral power
  `LinearPMap.posPow` (`LinearPMap.posCpow_ofReal`), with `A^0 = 1` and `A^1 = A`
  (`LinearPMap.posCpow_zero`, `LinearPMap.posCpow_one`);
* **integer composition**: for every natural number `k > re s`, the domain of `A^k` lies in that of
  `A^s`, and `A^s = A^{-(k - s)} A^k` there (`LinearPMap.posCpow_apply_eq_negCpow_posPow`), so the
  positive complex powers are the complex negative powers composed with integer powers of `A`;
* the semigroup law `A^s A^t = A^{s + t}` on the domain of `A^{s + t}`, and its converse
  (`LinearPMap.posCpow_posCpow`, `LinearPMap.posCpow_add_apply_eq_posCpow_apply_posCpow`);
* `A^s` acts on an eigenvector of `A` for the eigenvalue `λ > 0` as multiplication by `λ ^ s`
  (`LinearPMap.posCpow_apply_of_apply_eq_smul`).

**Invariance.** A bounded operator `X` with `X A ⊆ B X` intertwines the complex negative powers,
`X A^{-s} = B^{-s} X` (`LinearPMap.Intertwines.comp_negCpow`), and, for strictly positive `A` and
`B`, the positive ones (`LinearPMap.Intertwines.posCpow`). In particular a bounded operator
commuting with `A` commutes with all its complex powers (`LinearPMap.commute_negCpow`,
`LinearPMap.posCpow_apply_of_commute`), as for the spectral powers
(`LinearPMap.Intertwines.comp_negPow`, `LinearPMap.Intertwines.posPow`).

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

/-- **The semigroup law** `A^{-(s + t)} = A^{-s} A^{-t}`, for `0 < re s` and `0 < re t`. -/
theorem negCpow_add {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    A.negCpow hA h (s + t) = A.negCpow hA h s * A.negCpow hA h t :=
  CFC.cfc_cpow_add (greenOperator_nonneg hA h hpos) hs ht

/-- **Integer composition.** `A^{-(s + n)} = A^{-s} G ^ n` for `0 < re s`: every complex negative
power is a power in the strip `0 < re s ≤ 1` composed with an integer power of the Green
operator. -/
theorem negCpow_add_natCast {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    A.negCpow hA h (s + n) = A.negCpow hA h s * A.greenOperator hA h ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, add_zero, pow_zero, mul_one]
  rw [negCpow_add hpos hs (by simpa using hn), negCpow_natCast]

/-- On an eigenvector of `A` for the eigenvalue `λ > 0`, the complex negative power `A^{-s}`, for
`0 < re s`, acts as multiplication by `λ ^ (-s)`. -/
theorem negCpow_apply_of_apply_eq_smul {s : ℂ} (hs : 0 < s.re) (u : A.domain) {lam : ℝ}
    (hlam : 0 < lam) (hu : A u = (lam : ℂ) • (u : H)) :
    A.negCpow hA h s u = (lam : ℂ) ^ (-s) • (u : H) := by
  have hG := greenOperator_nonneg hA h hpos
  have hlam' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam.ne'
  rw [negCpow_def, (A.isCompactOperator_greenOperator hA h).cfc_complex_apply_of_apply_eq_smul _
    (inv_ne_zero hlam') (A.greenOperator_apply_of_apply_eq_smul hA h u hlam' hu)
    (CFC.continuousOn_cpow_spectrum hG hs) hG.isSelfAdjoint.isStarNormal,
    Complex.inv_cpow _ _ ?_, Complex.cpow_neg]
  rw [Complex.arg_ofReal_of_nonneg hlam.le]
  exact Real.pi_ne_zero.symm

variable (hker : A.ker = ⊥)
include hker

/-- For a strictly positive `A` and `0 < re s`, the complex negative power `A^{-s}` is injective:
`G ^ k = A^{-(k - s)} A^{-s}` for a natural number `k > re s`, and the Green operator is
injective. -/
theorem negCpow_injective {s : ℂ} (hs : 0 < s.re) : Function.Injective (A.negCpow hA h s) := by
  obtain ⟨k, hk⟩ := exists_nat_gt s.re
  have hks : 0 < (k - s).re := by simpa using hk
  have hGk : Function.Injective (A.greenOperator hA h ^ k) := by
    rw [← negPow_natCast hpos]
    exact negPow_injective hpos hker k
  rw [← negCpow_natCast, ← sub_add_cancel (k : ℂ) s, negCpow_add hpos hks hs] at hGk
  exact .of_comp (f := A.negCpow hA h (k - s)) hGk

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
theorem posCpow_zero : A.posCpow hA h 0 = (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤ := by
  have hdom : (A.posCpow hA h 0).domain = ⊤ := by
    rw [posCpow_domain, negCpow_zero, LinearMap.range_eq_top]
    exact fun f ↦ ⟨f, by simp⟩
  have hinj : Function.Injective (A.negCpow hA h 0) := by
    rw [negCpow_zero]
    exact Function.injective_id
  refine LinearPMap.ext hdom fun x hx₁ hx₂ ↦ ?_
  -- `A^0 x = A^{-0} (A^0 x) = x`, as `A^{-0} = 1`.
  calc A.posCpow hA h 0 ⟨x, hx₁⟩ = A.negCpow hA h 0 (A.posCpow hA h 0 ⟨x, hx₁⟩) := by
        rw [negCpow_zero, one_apply_eq_self]
    _ = x := ContinuousLinearMap.apply_inverse_toPMap_top _ hinj _
    _ = (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤ ⟨x, hx₂⟩ :=
        (LinearMap.id_apply x).symm.trans (LinearMap.toPMap_apply _ ⊤ ⟨x, hx₂⟩).symm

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
    ∃ hv' : v ∈ (A.posCpow hA h s).domain, A.posCpow hA h s ⟨v, hv'⟩ = f := by
  subst hv
  exact ⟨negCpow_mem_posCpow_domain s f, posCpow_negCpow hpos hker hs f⟩

/-- `A^s u = f` exactly when `u = A^{-s} f`, for `0 < re s`. -/
theorem posCpow_apply_eq_iff {s : ℂ} (hs : 0 < s.re) (u : (A.posCpow hA h s).domain) (f : H) :
    A.posCpow hA h s u = f ↔ (u : H) = A.negCpow hA h s f := by
  constructor
  · rintro rfl
    exact (negCpow_posCpow hpos hker hs u).symm
  · intro hu
    rw [show u = ⟨A.negCpow hA h s f, negCpow_mem_posCpow_domain s f⟩ from Subtype.ext hu,
      posCpow_negCpow hpos hker hs]

/-- **Spectral and complex positive powers agree.** At a real exponent `σ ≥ 0`, the complex
positive power is the spectral power: `A^σ = LinearPMap.posPow σ`. -/
theorem posCpow_ofReal (σ : ℝ≥0) : A.posCpow hA h ((σ : ℝ) : ℂ) = A.posPow hA h σ := by
  refine LinearPMap.ext ?_ fun u hu hu' ↦ ?_
  · rw [posCpow_domain, posPow_domain, negCpow_ofReal hpos]
  -- Both values are sent to `u` by the injective operator `A^{-σ}`.
  have hinj : Function.Injective (A.negCpow hA h ((σ : ℝ) : ℂ)) := by
    rw [negCpow_ofReal hpos]
    exact negPow_injective hpos hker σ
  apply negPow_injective hpos hker σ
  rw [negPow_posPow hpos hker, ← negCpow_ofReal hpos]
  exact ContinuousLinearMap.apply_inverse_toPMap_top _ hinj ⟨u, hu⟩

omit hpos in
/-- **`A^1 = A`.** -/
theorem posCpow_one : A.posCpow hA h 1 = A := by
  rw [posCpow, negCpow_one]
  exact (eq_inverse_toPMap_top_greenOperator hA h hker).symm

/-- **Seeley's integer composition.** For `0 < re s` and a natural number `k > re s`, every `u` in
the domain of `A^k` lies in the domain of `A^s`, and `A^s u = A^{-(k - s)} A^k u`: the positive
complex powers are the complex negative powers in the strip `0 < re s ≤ 1` composed with integer
powers of `A`. -/
theorem posCpow_apply_eq_negCpow_posPow {s : ℂ} (hs : 0 < s.re) {k : ℕ} (hk : s.re < k)
    (u : (A.posPow hA h k).domain) :
    ∃ hu : (u : H) ∈ (A.posCpow hA h s).domain,
      A.posCpow hA h s ⟨u, hu⟩ = A.negCpow hA h (k - s) (A.posPow hA h k u) := by
  refine posCpow_apply_of_negCpow_apply_eq hpos hker hs ?_
  -- `A^{-s} A^{-(k - s)} A^k u = A^{-k} A^k u = u`.
  rw [← mul_apply_eq_comp, ← negCpow_add hpos hs (by simpa using hk), add_sub_cancel,
    negCpow_natCast, ← negPow_natCast hpos]
  exact negPow_posPow hpos hker k u

/-- **The semigroup law for positive complex powers.** For `0 < re s` and `0 < re t`, on the
domain of `A^{s + t}` the power `A^t` takes values in the domain of `A^s`, and
`A^s A^t = A^{s + t}`. -/
theorem posCpow_posCpow {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re)
    (u : (A.posCpow hA h (s + t)).domain) :
    ∃ hu : (u : H) ∈ (A.posCpow hA h t).domain,
      ∃ hu' : A.posCpow hA h t ⟨u, hu⟩ ∈ (A.posCpow hA h s).domain,
        A.posCpow hA h s ⟨A.posCpow hA h t ⟨u, hu⟩, hu'⟩ = A.posCpow hA h (s + t) u := by
  -- `u = A^{-t} (A^{-s} f)` for `f = A^{s + t} u`.
  have hst : 0 < (s + t).re := by simpa using add_pos hs ht
  have hneg : A.negCpow hA h t (A.negCpow hA h s (A.posCpow hA h (s + t) u)) = u := by
    rw [← mul_apply_eq_comp, ← negCpow_add hpos ht hs, add_comm, negCpow_posCpow hpos hker hst]
  obtain ⟨hu, htu⟩ := posCpow_apply_of_negCpow_apply_eq hpos hker ht hneg
  refine ⟨hu, ?_⟩
  simp_rw [htu]
  exact ⟨negCpow_mem_posCpow_domain s _, posCpow_negCpow hpos hker hs _⟩

/-- **Composing positive complex powers.** For `0 < re s` and `0 < re t`, if `u` lies in the domain
of `A^s` and `A^s u` in that of `A^t`, then `u` lies in the domain of `A^{s + t}` and
`A^{s + t} u = A^t A^s u`. This is the converse of `LinearPMap.posCpow_posCpow`. -/
theorem posCpow_add_apply_eq_posCpow_apply_posCpow {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re)
    (u : (A.posCpow hA h s).domain) (hu : (A.posCpow hA h s u : H) ∈ (A.posCpow hA h t).domain) :
    ∃ hu' : (u : H) ∈ (A.posCpow hA h (s + t)).domain,
      A.posCpow hA h (s + t) ⟨u, hu'⟩ = A.posCpow hA h t ⟨_, hu⟩ := by
  refine posCpow_apply_of_negCpow_apply_eq hpos hker (by simpa using add_pos hs ht) ?_
  -- `A^{-(s + t)} A^t A^s u = A^{-s} A^{-t} A^t A^s u = A^{-s} A^s u = u`.
  rw [negCpow_add hpos hs ht, mul_apply_eq_comp, negCpow_posCpow hpos hker ht]
  exact negCpow_posCpow hpos hker hs u

/-- On an eigenvector of `A` for the eigenvalue `λ > 0`, the positive complex power `A^s`, for
`0 < re s`, acts as multiplication by `λ ^ s`. -/
theorem posCpow_apply_of_apply_eq_smul {s : ℂ} (hs : 0 < s.re) (u : A.domain) {lam : ℝ}
    (hlam : 0 < lam) (hu : A u = (lam : ℂ) • (u : H)) :
    ∃ hu' : (u : H) ∈ (A.posCpow hA h s).domain,
      A.posCpow hA h s ⟨u, hu'⟩ = (lam : ℂ) ^ s • (u : H) := by
  refine posCpow_apply_of_negCpow_apply_eq hpos hker hs ?_
  -- `A^{-s} (λ ^ s u) = λ ^ s λ ^ (-s) u = u`.
  have hlam' : (lam : ℂ) ^ s ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by rintro rfl; simp at hs)).2
      (Complex.ofReal_ne_zero.2 hlam.ne')
  rw [ContinuousLinearMap.map_smul, negCpow_apply_of_apply_eq_smul hpos hs u hlam hu, smul_smul,
    Complex.cpow_neg, mul_inv_cancel₀ hlam', one_smul]

end PosCpow

/-! ### Intertwining operators -/

section Intertwines

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {B : K →ₗ.[ℂ] K} {hB : IsSelfAdjoint B} {h' : B.HasCompactResolvent} {X : H →L[ℂ] K}
  (hX : A.Intertwines B X) (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ)
  (hBpos : ∀ u : B.domain, 0 ≤ RCLike.re ⟪B u, (u : K)⟫_ℂ)
include hX hpos hBpos

/-- **Intertwiners of complex negative powers.** If a bounded operator `X` satisfies `X A ⊆ B X`
for self-adjoint operators with compact resolvent and nonnegative quadratic forms, then
`X A^{-s} = B^{-s} X` for every `s` with `0 < re s`. Neither operator needs to be injective. -/
theorem Intertwines.comp_negCpow {s : ℂ} (hs : 0 < s.re) :
    X ∘L A.negCpow hA h s = B.negCpow hB h' s ∘L X := by
  have hGA := greenOperator_nonneg hA h hpos
  have hGB := greenOperator_nonneg hB h' hBpos
  rw [negCpow_def, negCpow_def]
  exact X.comp_cfc_eq_cfc_comp hX.comp_greenOperator
    (by rw [hGA.isSelfAdjoint.star_eq, hGB.isSelfAdjoint.star_eq]; exact hX.comp_greenOperator) _
    (CFC.continuousOn_cpow_spectrum hGA hs) (CFC.continuousOn_cpow_spectrum hGB hs)
    hGA.isSelfAdjoint.isStarNormal hGB.isSelfAdjoint.isStarNormal

/-- **Intertwiners of positive complex powers.** Under the hypotheses of
`LinearPMap.Intertwines.comp_negCpow`, for strictly positive operators `X` maps the domain of `A^s`
into that of `B^s` and `X A^s ⊆ B^s X`, for every `s` with `0 < re s`. -/
theorem Intertwines.posCpow (hker : A.ker = ⊥) (hBker : B.ker = ⊥) {s : ℂ} (hs : 0 < s.re) :
    (A.posCpow hA h s).Intertwines (B.posCpow hB h' s) X := by
  have hneg := (ContinuousLinearMap.intertwines_toPMap_top_iff _ _ _).mpr
    (hX.comp_negCpow (hA := hA) (h := h) (hB := hB) (h' := h') hpos hBpos hs)
  refine hneg.inverse ?_
  rw [LinearMap.toPMap_ker, LinearMap.toPMap_ker, top_inf_eq, top_inf_eq, LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot]
  exact iff_of_true (negCpow_injective hpos hker hs) (negCpow_injective hBpos hBker hs)

end Intertwines

/-! ### Operators commuting with `A` -/

section Commute

variable {U : H →L[ℂ] H} (hUdom : ∀ u ∈ A.domain, U u ∈ A.domain)
  (hUA : ∀ u : A.domain, A ⟨U u, hUdom u u.property⟩ = U (A u))
  (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ)
include hUA hpos

/-- **Equivariance of the complex negative powers.** A bounded operator preserving the domain of
a self-adjoint operator `A` with compact resolvent and nonnegative quadratic form, and commuting
with `A` there, commutes with every complex negative power `A^{-s}`, `0 < re s`. -/
theorem commute_negCpow {s : ℂ} (hs : 0 < s.re) : Commute (A.negCpow hA h s) U :=
  (Intertwines.comp_negCpow ⟨fun u ↦ hUdom u u.property, fun u ↦ (hUA u).symm⟩ hpos hpos hs).symm

/-- **Equivariance of the positive complex powers.** A bounded operator `U` preserving the domain
of a strictly positive self-adjoint operator `A` with compact resolvent and commuting with `A` there
preserves the domain of every positive complex power `A^s`, `0 < re s`, and commutes with `A^s`
there. -/
theorem posCpow_apply_of_commute (hker : A.ker = ⊥) {s : ℂ} (hs : 0 < s.re)
    (u : (A.posCpow hA h s).domain) :
    ∃ hu : U u ∈ (A.posCpow hA h s).domain,
      A.posCpow hA h s ⟨U u, hu⟩ = U (A.posCpow hA h s u) := by
  have hX : (A.posCpow hA h s).Intertwines (A.posCpow hA h s) U :=
    Intertwines.posCpow ⟨fun u ↦ hUdom u u.property, fun u ↦ (hUA u).symm⟩ hpos hpos hker hker hs
  exact ⟨hX.mem_domain u, (hX.apply_eq u).symm⟩

end Commute

end LinearPMap
