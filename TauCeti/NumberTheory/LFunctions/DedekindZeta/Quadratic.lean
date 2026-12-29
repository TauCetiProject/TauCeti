/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.NonpositiveIntegers
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# The quadratic factorization of the continued Dedekind zeta function

Let `K` be a quadratic number field of discriminant `D`, and let `χ_D` be the primitive quadratic
Dirichlet character of conductor `|D|` (`TauCeti.Multiquadratic.fundamentalDiscriminantChar`),
regarded as a complex character. On the half-plane `Re s > 1` of absolute convergence the
Dedekind zeta function factors as `ζ_K(s) = ζ(s) L(s, χ_D)`
(`TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction`), an identity of Dirichlet
coefficients. The right side is meromorphic on the whole plane and analytic away from `s = 1`:
`ζ` is meromorphic (`TauCeti.meromorphic_riemannZeta`) and analytic off `s = 1`, and `L(s, χ_D)`
is entire because `χ_D` is not the trivial character. So the product is a meromorphic
continuation of `ζ_K`, and the factorization holds for the continued Dedekind zeta function
`TauCeti.LFunctions.dedekindZetaC K`.

At the nonpositive integers `s = 1 - k` the factorization evaluates the continued Dedekind zeta
function in closed form: `ζ(1 - k) = -B'ₖ / k` and `L(1 - k, χ_D) = -Bₖ,χ_D / k`, so
`ζ_K(1 - k) = B'ₖ Bₖ,χ_D / k²`, a rational number. At `s = -1` this reads
`ζ_K(-1) = B₂,χ_D / 24`.
For a real quadratic field this is the value entering the volume of the Hilbert modular group
and Siegel's formula for `ζ_K(-1)`; for an imaginary quadratic field `χ_D` is odd, so
`B₂,χ_D = 0` and the value is a trivial zero.

Both sides have a pole at `s = 1`, where the values of the total functions carry no meaning, so
the factorization of the continued function is stated as an equality of punctured germs at every
point of the plane and as an equality of values away from `s = 1`.

## Main results

* `TauCeti.LFunctions.dedekindZetaC_eventuallyEq_riemannZeta_mul_LFunction`: the continued
  Dedekind zeta function of a quadratic field has the punctured germ of `ζ(s) L(s, χ_D)` at every
  point.
* `TauCeti.LFunctions.meromorphicOrderAt_dedekindZetaC_of_finrank_eq_two`: the signed order
  of the product is the sum of the two orders, including at shared zeros.
* `TauCeti.LFunctions.dedekindZetaC_eq_riemannZeta_mul_LFunction`:
  `dedekindZetaC K s = ζ(s) L(s, χ_D)` for every `s ≠ 1`.
* `TauCeti.LFunctions.dedekindZetaC_one_sub_natCast`: `ζ_K(1 - k) = B'ₖ Bₖ,χ_D / k²` for
  `k ≥ 1`, with `Bₖ,χ_D` the rational generalized Bernoulli number of `χ_D`.
* `TauCeti.LFunctions.dedekindZetaC_neg_one`: `ζ_K(-1) = B₂,χ_D / 24`.

## References

* H. Davenport, *Multiplicative Number Theory*, Chapter 6.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5.
* L. C. Washington, *Introduction to Cyclotomic Fields*, Theorem 4.2.
* D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic
  field*, Enseign. Math. (2) **22** (1976), 55–95.
-/

public section

open Filter Module NumberField TauCeti.Multiquadratic
open scoped Topology
open NumberField.QuadraticField (isFundamentalDiscr_discr)

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
include hK

/-- The product `ζ(s) L(s, χ_D)` is analytic away from `s = 1`. -/
private theorem analyticAt_riemannZeta_mul_LFunction {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (fun z ↦ riemannZeta z * DirichletCharacter.LFunction
      ((fundamentalDiscriminantChar (discr K) (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)) z) s :=
  (analyticOn_riemannZeta s hs).mul ((DirichletCharacter.differentiable_LFunction
    (ringHomComp_fundamentalDiscriminantChar_discr_ne_one hK)).analyticAt s)

/-- The product `ζ(s) L(s, χ_D)` is meromorphic on the plane. -/
private theorem meromorphic_riemannZeta_mul_LFunction :
    Meromorphic fun z ↦ riemannZeta z * DirichletCharacter.LFunction
      ((fundamentalDiscriminantChar (discr K) (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)) z := fun z ↦
  (meromorphic_riemannZeta z).mul ((DirichletCharacter.differentiable_LFunction
    (ringHomComp_fundamentalDiscriminantChar_discr_ne_one hK)).analyticAt z).meromorphicAt

/-- The product `ζ(s) L(s, χ_D)` is analytic on the half-plane `Re s > 1`. -/
private theorem analyticOnNhd_riemannZeta_mul_LFunction :
    AnalyticOnNhd ℂ (fun z ↦ riemannZeta z * DirichletCharacter.LFunction
      ((fundamentalDiscriminantChar (discr K) (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)) z) {s | 1 < s.re} := fun s hs ↦
  analyticAt_riemannZeta_mul_LFunction hK fun h ↦ by simp [h] at hs

/-- The product `ζ(s) L(s, χ_D)` agrees with `ζ_K` on the half-plane `Re s > 1`. -/
private theorem eqOn_riemannZeta_mul_LFunction :
    Set.EqOn (fun z ↦ riemannZeta z * DirichletCharacter.LFunction
      ((fundamentalDiscriminantChar (discr K) (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)) z) (dedekindZeta K) {s | 1 < s.re} := fun _ hs ↦
  (NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction hK hs).symm

/-- **The quadratic factorization of the continued Dedekind zeta function, as germs.** If `K` is
a quadratic field of discriminant `D`, then at every point of the plane, including the pole
`s = 1`, the continued Dedekind zeta function has the punctured germ of `ζ(s) L(s, χ_D)`, where
`χ_D` is the complex quadratic character of `D`. -/
theorem dedekindZetaC_eventuallyEq_riemannZeta_mul_LFunction (s : ℂ) :
    dedekindZetaC K =ᶠ[𝓝[≠] s] fun z ↦ riemannZeta z * DirichletCharacter.LFunction
      ((fundamentalDiscriminantChar (discr K) (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)) z := by
  rw [dedekindZetaC_def]
  exact meromorphicContinuation_eventuallyEq (meromorphic_riemannZeta_mul_LFunction hK)
    (analyticOnNhd_riemannZeta_mul_LFunction hK) (eqOn_riemannZeta_mul_LFunction hK) s

/-- The orders of the Riemann zeta function and of the quadratic factor add
at every point, including the pole and any shared zero. -/
theorem meromorphicOrderAt_dedekindZetaC_of_finrank_eq_two (s : ℂ) :
    meromorphicOrderAt (dedekindZetaC K) s = meromorphicOrderAt riemannZeta s +
      meromorphicOrderAt (DirichletCharacter.LFunction
        (fundamentalDiscriminantCharCast ℂ (discr K)
          (@isFundamentalDiscr_discr K _ _ ⟨hK⟩))) s := by
  rw [meromorphicOrderAt_congr (dedekindZetaC_eventuallyEq_riemannZeta_mul_LFunction hK s),
    ← fundamentalDiscriminantCharCast_int, fundamentalDiscriminantCharCast_ringHomComp]
  exact meromorphicOrderAt_mul (meromorphic_riemannZeta s)
    (DirichletCharacter.meromorphic_LFunction _ s)

/-- **The quadratic factorization of the continued Dedekind zeta function.** If `K` is a
quadratic field of discriminant `D`, then `dedekindZetaC K s = ζ(s) L(s, χ_D)` at every `s ≠ 1`,
where `χ_D` is the complex quadratic character of `D`. At `s = 1` both sides have a pole, and
`dedekindZetaC_eventuallyEq_riemannZeta_mul_LFunction` compares their germs there. -/
theorem dedekindZetaC_eq_riemannZeta_mul_LFunction {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s = riemannZeta s * DirichletCharacter.LFunction
      ((fundamentalDiscriminantChar (discr K) (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)) s := by
  rw [dedekindZetaC_def]
  exact meromorphicContinuation_apply (meromorphic_riemannZeta_mul_LFunction hK)
    (analyticOnNhd_riemannZeta_mul_LFunction hK) (eqOn_riemannZeta_mul_LFunction hK)
    (analyticAt_riemannZeta_mul_LFunction hK hs)

/-- **The values of a quadratic Dedekind zeta function at the nonpositive integers.** If `K` is
a quadratic field of discriminant `D` and `k ≥ 1`, then the continued Dedekind zeta function
satisfies `ζ_K(1 - k) = B'ₖ Bₖ,χ_D / k²`, where `B'ₖ` is the Bernoulli number with the
positive-first convention (`bernoulli'`, equal to `bernoulli k` for `k ≠ 1`) and `Bₖ,χ_D` is the
generalized Bernoulli number of the rational-valued quadratic character `χ_D`. In particular every
such value is rational. It is the product of `ζ(1 - k) = -B'ₖ / k` and
`L(1 - k, χ_D) = -Bₖ,χ_D / k`. -/
theorem dedekindZetaC_one_sub_natCast {k : ℕ} (hk : k ≠ 0) :
    dedekindZetaC K (1 - k) =
      ((bernoulli' k * (fundamentalDiscriminantCharCast ℚ (discr K)
        (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)).generalizedBernoulli k / k ^ 2 : ℚ) : ℂ) := by
  have hD := @isFundamentalDiscr_discr K _ _ ⟨hK⟩
  have := hD.neZero_natAbs
  have hζ : riemannZeta (1 - k) = -(bernoulli' k : ℂ) / k := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
    rw [show (1 : ℂ) - (n + 1 : ℕ) = -(n : ℂ) by push_cast; ring,
      riemannZeta_neg_nat_eq_bernoulli', Nat.cast_succ]
  rw [dedekindZetaC_eq_riemannZeta_mul_LFunction hK (by simpa [sub_eq_self] using hk),
    ← fundamentalDiscriminantCharCast_int hD, fundamentalDiscriminantCharCast_ringHomComp,
    ← fundamentalDiscriminantCharCast_ringHomComp hD (Algebra.ofId ℚ ℂ : ℚ →+* ℂ),
    DirichletCharacter.algebraicDirichletValue_complex _ _ hk,
    DirichletCharacter.algebraicDirichletValue_eq_neg_div, hζ, Algebra.ofId_apply, eq_ratCast]
  push_cast
  ring

/-- **The value of a quadratic Dedekind zeta function at `-1`.** If `K` is a quadratic field of
discriminant `D`, then the continued Dedekind zeta function satisfies `ζ_K(-1) = B₂,χ_D / 24`,
where `B₂,χ_D` is the second generalized Bernoulli number of the rational-valued quadratic
character `χ_D`. In particular `ζ_K(-1)` is rational. For imaginary `K` the character `χ_D` is
odd, so the right side vanishes. This is the case `k = 2` of `dedekindZetaC_one_sub_natCast`. -/
theorem dedekindZetaC_neg_one :
    dedekindZetaC K (-1) =
      (((fundamentalDiscriminantCharCast ℚ (discr K)
        (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)).generalizedBernoulli 2 / 24 : ℚ) : ℂ) := by
  rw [show (-1 : ℂ) = 1 - (2 : ℕ) by norm_num, dedekindZetaC_one_sub_natCast hK two_ne_zero,
    bernoulli'_two]
  congr 1
  ring

end TauCeti.LFunctions
