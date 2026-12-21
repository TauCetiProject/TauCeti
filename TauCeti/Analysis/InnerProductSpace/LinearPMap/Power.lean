/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Inverse
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.FunctionalCalculus
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Spectral powers of a strictly positive operator with compact resolvent

Let `A` be a self-adjoint partial linear map with compact resolvent on a complex Hilbert space
`H` which is *strictly positive*: `0 ≤ re ⟪A u, u⟫` on its domain and `ker A = 0`. The typical
example is `L = 1 + ∇*∇` on a closed manifold. Its Green operator `G = A⁻¹`
(`LinearPMap.greenOperator`) is then a compact, injective, positive bounded operator, and the
continuous functional calculus of `G` defines the **negative powers**

`A^{-s} = G ^ s` for real `s ≥ 0` (`LinearPMap.negPow`),

and the **positive powers** `A^s` as the inverses of these injective operators, with domain the
range of `A^{-s}` (`LinearPMap.posPow`). On an eigenvector `u` of `A` for the eigenvalue `λ`, the
power `A^{-s}` acts as multiplication by `λ^{-s}` and `A^s` as multiplication by `λ^s`, so that
for a Hilbert basis `(b k)` of eigenvectors, with `A (b k) = λ k b k`, `A^{-s}` has the
eigen-expansion `A^{-s} f = ∑ λ k ^ (-s) ⟪b k, f⟫ b k`
(`LinearPMap.hasSum_negPow_apply`). The identity power is treated separately from the other
powers: `A^{-0} = A^0 = 1` (`LinearPMap.negPow_zero`, `LinearPMap.posPow_zero`), and `A^1 = A`.

For instance, on the circle `L = 1 - ∂²` has the eigenvalues `1 + k²`, and `L^{-1/2}` multiplies
the mode `exp(i k x)` by `(1 + k²)^{-1/2}`, which is `1` at `k = 0`.

The same powers are integrals of the resolvent. For `t ≥ 0`, `(A + t)⁻¹ = G (1 + t G)⁻¹`, and for
`0 < σ < 1`

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) (A + t)⁻¹ dt`,

Balakrishnan's real-axis form of the resolvent integral. Classically it is the contour integral
`(i / 2π) ∫_Γ λ ^ (-σ) (A - λ)⁻¹ dλ` around the spectrum collapsed onto the negative real axis, the
form in which a parametrix for `A - λ` describes `A^{-σ}` as a pseudodifferential operator; the
contour integral itself is not formalized here.

A parametrix computes the powers up to an explicit correction. If bounded operators `B t` invert
`A + t` up to remainders `R t`, that is `(A + t) B t = 1 + R t` for `t > 0`, then
`(A + t)⁻¹ = B t - (A + t)⁻¹ R t`. If `R` is a.e. strongly measurable and essentially bounded in
operator norm on `(0, ∞)`, then

`A^{-σ} = (sin (π σ) / π) (∫₀^∞ t ^ (-σ) B t dt - ∫₀^∞ t ^ (-σ) (A + t)⁻¹ R t dt)`.

The correction inherits the regularity of the remainders. If `R t = A^{-s} R' t` for `s ≥ 0`,
with `R'` a.e. strongly measurable and essentially bounded on `(0, ∞)`, the correction is
`A^{-s}` times a bounded operator since the resolvents and the powers commute.

A parametrix is often available only for large spectral parameters `t > T ≥ 0`. Below `T` the
resolvent is expanded in the integer powers of the Green operator,

`(A + t)⁻¹ = ∑_{k < K} (-t) ^ k A^{-(k + 1)} + (-t) ^ K A^{-K} (A + t)⁻¹`,

so `∫₀^T t ^ (-σ) (A + t)⁻¹ dt` is the combination `∑_{k < K} c_k A^{-(k + 1)}` with
`c_k = (-1) ^ k T ^ (k + 1 - σ) / (k + 1 - σ)`, up to `A^{-K}` times a bounded operator. For
remainders `A^{-s} R' t` with `R'` a.e. strongly measurable and essentially bounded on `(T, ∞)`,
and natural `K ≥ s`, this gives

`A^{-σ} = (sin (π σ) / π) (∫_T^∞ t ^ (-σ) B t dt + ∑_{k < K} c_k A^{-(k + 1)}) - A^{-s} S`

for a bounded `S`.

## Main definitions and results

* `LinearPMap.negPow`: the negative power `A^{-s}`, a positive (`LinearPMap.negPow_nonneg`),
  injective (`LinearPMap.negPow_injective`) bounded operator, with `A^{-0} = 1`
  (`LinearPMap.negPow_zero`), `A^{-1} = G` (`LinearPMap.negPow_one`) and the semigroup law
  `A^{-(s + t)} = A^{-s} A^{-t}` (`LinearPMap.negPow_add`), so any two of them commute
  (`LinearPMap.commute_negPow_negPow`). It is compact for every `s > 0`
  (`LinearPMap.isCompactOperator_negPow`).
* `LinearPMap.negPow_eq_zero_of_not_nonneg`: if the Green operator fails to be nonnegative,
  the functional calculus gives `A^{-s} = 0` for every `s ≥ 0`.
* `LinearPMap.negPow_apply_of_apply_eq_smul`: `A^{-s} u = λ^{-s} u` on eigenvectors.
* `LinearPMap.continuous_negPow`: along a family of operators with nonnegative quadratic forms
  whose Green operators depend continuously on a parameter in operator norm, so do the negative
  powers.
* `LinearPMap.inv_rpow_smul_negPow_le_negPow`: the Löwner–Heinz comparison. If `D(A) ⊆ D(B)` and
  `re ⟪B u, u⟫ ≤ c re ⟪A u, u⟫` on `D(A)`, for a strictly positive `B` (nonnegative form,
  `ker B = 0`), then `c^{-s} A^{-s} ≤ B^{-s}` for `0 ≤ s ≤ 1`.
* `LinearPMap.range_negPow_eq_of_le_one`: the ranges of all `A^{-s}` follow from those of order
  `s ≤ 1` and the action of the integer powers on a scale of subspaces.
* `LinearPMap.exists_continuousLinearEquiv_eq_negPow_of_negPow_eq`,
  `LinearPMap.negPow_mem_range_iff_of_negPow_eq`: if `A^{-τ}` and `A^{-(σ + τ)}` map `H`
  isomorphically onto normed spaces `X` and `Y`, then `A^{-σ}` maps `X` isomorphically onto `Y`.
* `LinearPMap.nonneg_and_ker_eq_bot_of_denseRange_negPow`: for any self-adjoint operator with
  compact resolvent, dense range of `A^{-s}` implies nonnegativity of the quadratic form and,
  for `s > 0`, triviality of the kernel.
* `LinearPMap.posPow`: the positive power `A^s`, a self-adjoint operator
  (`LinearPMap.isSelfAdjoint_posPow`) inverse to `A^{-s}`
  (`LinearPMap.posPow_negPow`, `LinearPMap.negPow_posPow`), with `A^1 = A`
  (`LinearPMap.posPow_one`) and `A^s u = λ^s u` on eigenvectors
  (`LinearPMap.posPow_apply_of_apply_eq_smul`). Its domains decrease in `s`
  (`LinearPMap.posPow_domain_antitone`), and `A^s A^t = A^{s + t}` on the domain of `A^{s + t}`
  (`LinearPMap.posPow_posPow`). Conversely `A^{s + t} u = A^t A^s u` whenever `A^s u` lies in the
  domain of `A^t` (`LinearPMap.posPow_add_apply_eq_posPow_apply_posPow`), and in particular
  `A^{s + 1} u = A A^s u` whenever `A^s u` lies in the domain of `A`
  (`LinearPMap.posPow_add_one_apply_eq_apply_posPow`).
* `LinearPMap.re_inner_apply_eq_norm_posPow_half_sq`: the domain of `A` lies in that of `A^{1/2}`,
  and `re ⟪A u, u⟫ = ‖A^{1/2} u‖²` there.
* `LinearPMap.norm_sq_le_of_smul_negPow_le`: if `(1 - ε) A^{-θ} ≤ N ≤ (1 + ε) A^{-θ}` and
  `A^{-θ/2} z = (N - A^{-θ}) f`, then `‖z‖² ≤ ε ‖A^{-θ/2} f‖²`.
* `LinearPMap.re_inner_apply_eq_norm_posPow_half_sq`: the domain of `A` lies in that of `A^{1/2}`,
  and `re ⟪A u, u⟫ = ‖A^{1/2} u‖²` there.
* `LinearPMap.exists_norm_le_mul_norm_posPow_of_negPow_eq`: a normed space that `A^{-s}` maps `H`
  isomorphically onto carries a norm equivalent to `‖A^s ·‖`.
* `LinearPMap.neg_ofReal_mem_continuousResolventSet`: for `t ≥ 0`, `-t` is a resolvent point, and
  `LinearPMap.resolvent_neg_eq_neg_cfc`: the resolvent at `-t` is
  `-(A + t)⁻¹ = -G (1 + t G)⁻¹`.
* `LinearPMap.posPow_apply_eq_apply_negPow`: for `σ ≤ 1`, `A^σ f = A A^{-(1 - σ)} f` whenever
  `A^{-(1 - σ)} f` lies in the domain of `A`, which puts `f` in the domain of `A^σ`.
* `LinearPMap.negPow_eq_integral_resolvent`: the resolvent integral of `A^{-σ}` for `0 < σ < 1`,
  and `LinearPMap.posPow_apply_eq_integral_resolvent`: on the domain of `A`,
  `A^σ u = (sin (π σ) / π) ∫₀^∞ t ^ (σ - 1) A (A + t)⁻¹ u dt`.
* `LinearPMap.negPow_eq_integral_sub_integral`: the resolvent integral of `A^{-σ}` computed with
  approximate resolvents `B t`, corrected by the integral of `t ^ (-σ) (A + t)⁻¹ R t`, and
  `LinearPMap.exists_negPow_eq_integral_sub_negPow_mul`: for remainders `A^{-s} R' t`, the
  correction is `A^{-s} S` for a bounded `S`.
* `LinearPMap.exists_negPow_eq_integral_sub_comp_of_negPow_eq`: the same for remainders in a
  normed space `X` that `A^{-s}` maps `H` isomorphically onto, such as a Sobolev space, and
  `LinearPMap.exists_negPow_eq_integral_sub_comp_of_continuousOn`: its form for remainders that
  are continuous and bounded in `t`.
* `LinearPMap.neg_resolvent_neg_eq_sum_add`: the expansion of `(A + t)⁻¹` in the integer powers
  `A^{-(k + 1)}`, and `LinearPMap.integral_Ioc_rpow_neg_smul_neg_resolvent`: the resolvent
  integral over `(0, T]` as a combination of these powers up to `A^{-K}` times a bounded operator.
* `LinearPMap.exists_negPow_eq_integral_Ioi_add_sum_sub_negPow_mul`: `A^{-σ}` from approximate
  resolvents given only for `t > T`, and its forms
  `LinearPMap.exists_negPow_eq_integral_Ioi_add_sum_sub_comp_of_negPow_eq` and
  `LinearPMap.exists_negPow_eq_integral_Ioi_add_sum_sub_comp_of_continuousOn` for remainders in a
  normed space `X` that `A^{-s}` maps `H` isomorphically onto.
* `LinearPMap.commute_negPow` and `LinearPMap.posPow_apply_of_commute`: a bounded operator
  commuting with `A` commutes with all its Green powers and their graph inverses, even when
  `A` has nontrivial kernel.
* `LinearPMap.Intertwines.comp_negPow` and `LinearPMap.Intertwines.posPow`: a bounded operator
  intertwining two strictly positive operators also intertwines their powers. More generally
  it suffices that their Green operators agree on whether they are nonnegative and, for the
  graph inverses, that the Green powers agree on whether they are injective.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §10.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Chapter 5.
* A. V. Balakrishnan, *Fractional powers of closed operators and the semigroups generated by
  them*, Pacific J. Math. 10 (1960), 419–437.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Chapter 2, §2.6.
* K. Löwner, *Über monotone Matrixfunktionen*, Math. Z. **38** (1934), 177–216, and E. Heinz,
  *Beiträge zur Störungstheorie der Spektralzerlegung*, Math. Ann. **123** (1951), 415–438
  (operator monotonicity of `t ↦ t ^ s` for `0 ≤ s ≤ 1`).
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent)

/-! ### Negative powers -/

section NegPow

variable (A) in
/-- The **negative power** `A^{-s}`, for real `s ≥ 0`, of a self-adjoint operator `A` with
compact resolvent: the power `G ^ s` of its Green operator `G` in the continuous functional
calculus. When `A` is strictly positive, `G = A⁻¹`, and `A^{-s}` acts on an eigenvector of `A`
for the eigenvalue `λ` as multiplication by `λ^{-s}` (`LinearPMap.negPow_apply_of_apply_eq_smul`).
When `A` has nonnegative quadratic form, the identity power `A^{-0}` is the identity operator
(`LinearPMap.negPow_zero`). Otherwise the Green operator fails to be nonnegative and the
functional calculus gives `A^{-s} = 0` (`LinearPMap.negPow_eq_zero_of_not_nonneg`). -/
def negPow (s : ℝ≥0) : H →L[ℂ] H :=
  A.greenOperator hA h ^ (s : ℝ)

variable {hA h}

theorem negPow_def (s : ℝ≥0) : A.negPow hA h s = A.greenOperator hA h ^ (s : ℝ) := (rfl)

/-- If the Green operator is not nonnegative, the functional calculus gives `A^{-s} = 0`
for every real `s ≥ 0`, including `s = 0`. -/
theorem negPow_eq_zero_of_not_nonneg (hG : ¬ 0 ≤ A.greenOperator hA h) (s : ℝ≥0) :
    A.negPow hA h s = 0 := by
  rw [negPow_def, CFC.rpow_def, cfc_apply_of_not_predicate _ hG]

/-- The negative powers are positive operators. -/
theorem negPow_nonneg (s : ℝ≥0) : 0 ≤ A.negPow hA h s :=
  CFC.rpow_nonneg

/-- The negative powers are self-adjoint. -/
theorem isSelfAdjoint_negPow (s : ℝ≥0) : IsSelfAdjoint (A.negPow hA h s) :=
  (negPow_nonneg s).isSelfAdjoint

variable (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ)
include hpos

/-- **The identity power.** `A^{-0} = 1`. -/
theorem negPow_zero : A.negPow hA h 0 = 1 :=
  CFC.rpow_zero _ (greenOperator_nonneg hA h hpos)

/-- `A^{-1}` is the Green operator. -/
theorem negPow_one : A.negPow hA h 1 = A.greenOperator hA h :=
  CFC.rpow_one _ (greenOperator_nonneg hA h hpos)

/-- **The semigroup law** `A^{-(s + t)} = A^{-s} A^{-t}`. -/
theorem negPow_add (s t : ℝ≥0) : A.negPow hA h (s + t) = A.negPow hA h s * A.negPow hA h t := by
  rcases eq_zero_or_pos s with rfl | hs
  · rw [zero_add, negPow_zero hpos, one_mul]
  rcases eq_zero_or_pos t with rfl | ht
  · rw [add_zero, negPow_zero hpos, mul_one]
  simp only [negPow_def]
  rw [← CFC.nnrpow_eq_rpow hs, ← CFC.nnrpow_eq_rpow ht, ← CFC.nnrpow_eq_rpow (add_pos hs ht),
    CFC.nnrpow_add hs ht]

/-- The negative powers commute: `A^{-s} A^{-t} = A^{-t} A^{-s}`. -/
theorem commute_negPow_negPow (s t : ℝ≥0) : Commute (A.negPow hA h s) (A.negPow hA h t) := by
  rw [Commute, SemiconjBy, ← negPow_add hpos, ← negPow_add hpos, add_comm]

/-- The square root of a negative power: `A^{-s/2} (A^{-s/2} f) = A^{-s} f`. -/
theorem negPow_half_apply_negPow_half_apply (s : ℝ≥0) (f : H) :
    A.negPow hA h (s / 2) (A.negPow hA h (s / 2) f) = A.negPow hA h s f := by
  rw [← mul_apply_eq_comp, ← negPow_add hpos, add_halves]

/-- The quadratic form of a negative power is a square norm:
`re ⟪A^{-s} f, f⟫ = ‖A^{-s/2} f‖²`. -/
theorem re_inner_negPow_apply_eq_norm_sq (s : ℝ≥0) (f : H) :
    RCLike.re ⟪A.negPow hA h s f, f⟫_ℂ = ‖A.negPow hA h (s / 2) f‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← negPow_half_apply_negPow_half_apply hpos s f]
  exact congrArg RCLike.re ((isSelfAdjoint_negPow (s / 2)).isSymmetric _ _)

/-- Powers of negative powers: `(A^{-s})^t = A^{-s t}`. -/
theorem negPow_rpow (s : ℝ≥0) (t : ℝ≥0) : A.negPow hA h s ^ (t : ℝ) = A.negPow hA h (s * t) := by
  simp only [negPow_def, NNReal.coe_mul]
  exact CFC.rpow_rpow_of_exponent_nonneg _ _ _ s.val_nonneg t.val_nonneg
      (greenOperator_nonneg hA h hpos)

/-- Natural powers: `A^{-n} = G ^ n`. -/
theorem negPow_natCast (n : ℕ) : A.negPow hA h n = A.greenOperator hA h ^ n := by
  rw [negPow_def, NNReal.coe_natCast]
  exact CFC.rpow_natCast _ n (greenOperator_nonneg hA h hpos)

/-- On an eigenvector of `A` for the eigenvalue `λ > 0`, the negative power `A^{-s}` acts as
multiplication by `λ ^ (-s)`. -/
theorem negPow_apply_of_apply_eq_smul (s : ℝ≥0) (u : A.domain) {lam : ℝ} (hlam : 0 < lam)
    (hu : A u = (lam : ℂ) • (u : H)) :
    A.negPow hA h s u = ((lam ^ (-(s : ℝ)) : ℝ) : ℂ) • (u : H) := by
  have hG := greenOperator_nonneg hA h hpos
  have hGu : A.greenOperator hA h u = ((lam⁻¹ : ℝ) : ℂ) • (u : H) := by
    rw [A.greenOperator_apply_of_apply_eq_smul hA h u (by exact_mod_cast hlam.ne') hu,
      Complex.ofReal_inv]
  rw [negPow_def, CFC.rpow_eq_cfc_real hG]
  refine ((A.isCompactOperator_greenOperator hA h).cfc_apply_of_apply_eq_smul
    (fun x : ℝ ↦ x ^ (s : ℝ)) (inv_ne_zero hlam.ne') hGu
    (Real.continuous_rpow_const s.val_nonneg).continuousOn hG.isSelfAdjoint).trans ?_
  rw [Real.inv_rpow hlam.le, Real.rpow_neg hlam.le]

/-- The negative powers of a strictly positive operator are injective. -/
theorem negPow_injective (hker : A.ker = ⊥) (s : ℝ≥0) : Function.Injective (A.negPow hA h s) := by
  obtain ⟨n, hn⟩ := exists_nat_ge s
  -- `A^{-n} = A^{-(n - s)} A^{-s}` and `A^{-n} = G ^ n` is injective.
  have hfac : A.negPow hA h n = A.negPow hA h (n - s) * A.negPow hA h s := by
    rw [← negPow_add hpos, tsub_add_cancel_of_le hn]
  have hinj : Function.Injective (A.negPow hA h n) := by
    rw [negPow_natCast hpos, FunLike.coe_pow_eq_iterate]
    exact (A.greenOperator_injective hA h hker).iterate n
  rw [hfac, ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp] at hinj
  exact hinj.of_comp

/-- **Compactness.** For `s > 0` the negative power `A^{-s}` is a compact operator. -/
theorem isCompactOperator_negPow {s : ℝ≥0} (hs : 0 < s) :
    IsCompactOperator (A.negPow hA h s) := by
  -- For `s ≥ 1` this follows from `A^{-s} = A^{-(s - 1)} G`; smaller `s` reduce to larger ones,
  -- since a self-adjoint operator is compact when its square is.
  have key : ∀ n : ℕ, ∀ s : ℝ≥0, (1 / 2 : ℝ≥0) ^ n ≤ s →
      IsCompactOperator (A.negPow hA h s) := by
    intro n
    induction n with
    | zero =>
      intro s hs1
      rw [pow_zero] at hs1
      rw [← tsub_add_cancel_of_le hs1, negPow_add hpos, negPow_one hpos,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp]
      exact (A.isCompactOperator_greenOperator hA h).clm_comp _
    | succ n ih =>
      intro s hsn
      have h2 : (1 / 2 : ℝ≥0) ^ n ≤ s + s := by
        calc (1 / 2 : ℝ≥0) ^ n = (1 / 2) ^ (n + 1) + (1 / 2) ^ (n + 1) := by ring
          _ ≤ s + s := add_le_add hsn hsn
      have hsq := ih (s + s) h2
      rw [negPow_add hpos, ContinuousLinearMap.mul_def] at hsq
      refine IsCompactOperator.of_adjoint_comp_self ?_
      rwa [(isSelfAdjoint_negPow s).adjoint_eq]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs (by norm_num : (1 / 2 : ℝ≥0) < 1)
  exact key n s hn.le

/-- **The eigen-expansion of the negative powers.** If `b` is a Hilbert basis of eigenvectors of
`A`, with `A (b k) = λ k b k`, then `A^{-s} f = ∑ λ k ^ (-s) ⟪b k, f⟫ b k`. -/
theorem hasSum_negPow_apply (hker : A.ker = ⊥) (s : ℝ≥0) {κ : Type*} (b : HilbertBasis κ ℂ H)
    {lam : κ → ℝ} (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k) (f : H) :
    HasSum (fun k ↦ ((lam k ^ (-(s : ℝ)) : ℝ) : ℂ) • b.repr f k • b k) (A.negPow hA h s f) := by
  refine ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul _ b _ (fun k ↦ ?_) f
  obtain ⟨hk, hAk⟩ := hb k
  have hb0 : b k ≠ 0 := b.orthonormal.ne_zero k
  exact negPow_apply_of_apply_eq_smul hpos s ⟨b k, hk⟩
    (pos_of_apply_eq_smul hpos hker (u := ⟨b k, hk⟩) hb0 hAk) hAk

/-- **The ranges of the real powers from those of order at most one.** Let `Y r`, `r ≥ 0`, be
subspaces of `H`, such as Sobolev spaces, such that the range of `A^{-θ}` is `Y θ` for `θ ≤ 1`, and
such that for `k : ℕ` and `θ ≤ 1`, `Y (k + θ)` lies in the range of `A^{-k}`, and `A^{-k} f` lies
in `Y (k + θ)` exactly when `f` lies in `Y θ`. Then the range of `A^{-s}` is `Y s` for every
`s ≥ 0`, since `s = k + θ` with `k = ⌊s⌋` and `A^{-s} = A^{-k} A^{-θ}`. -/
theorem range_negPow_eq_of_le_one {Y : ℝ≥0 → Submodule ℂ H}
    (hY : ∀ θ ≤ 1, LinearMap.range (A.negPow hA h θ : H →ₗ[ℂ] H) = Y θ)
    (hle : ∀ (k : ℕ) θ, θ ≤ 1 → Y (k + θ) ≤ LinearMap.range (A.negPow hA h k : H →ₗ[ℂ] H))
    (hmem : ∀ (k : ℕ) θ, θ ≤ 1 → ∀ f, A.negPow hA h k f ∈ Y (k + θ) ↔ f ∈ Y θ) (s : ℝ≥0) :
    LinearMap.range (A.negPow hA h s : H →ₗ[ℂ] H) = Y s := by
  obtain ⟨k, θ, hθ, rfl⟩ : ∃ (k : ℕ) (θ : ℝ≥0), θ ≤ 1 ∧ s = k + θ :=
    ⟨⌊s⌋₊, s - ⌊s⌋₊, tsub_le_iff_left.2 (Nat.lt_floor_add_one s).le,
      (add_tsub_cancel_of_le (Nat.floor_le (by positivity))).symm⟩
  ext x
  rw [LinearMap.mem_range]
  simp only [ContinuousLinearMap.coe_coe, negPow_add hpos, mul_apply_eq_comp]
  constructor
  · rintro ⟨g, rfl⟩
    exact (hmem k θ hθ _).2 (hY θ hθ ▸ LinearMap.mem_range_self _ g)
  · intro hx
    -- `x = A^{-k} g` with `g ∈ Y θ`, the range of `A^{-θ}`.
    obtain ⟨g, rfl⟩ := LinearMap.mem_range.1 (hle k θ hθ hx)
    obtain ⟨g', hg'⟩ := LinearMap.mem_range.1 ((hY θ hθ).symm ▸ (hmem k θ hθ g).1 hx)
    simp only [ContinuousLinearMap.coe_coe] at hg'
    exact ⟨g', by rw [hg', ContinuousLinearMap.coe_coe]⟩

/-- **Isomorphisms carried by `A^{-σ}`.** If `A^{-τ}` and `A^{-(σ + τ)}`, read in `H` through maps
`ιX : X → H` and `ιY : Y → H`, are isomorphisms `L : H ≃ X` and `L' : H ≃ Y`, then `A^{-σ}`, read
in `H`, is an isomorphism `X ≃ Y`. For an elliptic operator of order `m`, this is `A^{-σ}` mapping
`H^{τ m}` onto `H^{(σ + τ) m}`. -/
theorem exists_continuousLinearEquiv_eq_negPow_of_negPow_eq {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ιX : X → H} {ιY : Y → H}
    {σ τ : ℝ≥0} (L : H ≃L[ℂ] X) (hL : ∀ f, ιX (L f) = A.negPow hA h τ f) (L' : H ≃L[ℂ] Y)
    (hL' : ∀ f, ιY (L' f) = A.negPow hA h (σ + τ) f) :
    ∃ e : X ≃L[ℂ] Y, ∀ x, ιY (e x) = A.negPow hA h σ (ιX x) := by
  -- `e = L' ∘ L⁻¹`, and `A^{-(σ + τ)} = A^{-σ} A^{-τ}`.
  refine ⟨L.symm.trans L', fun x ↦ ?_⟩
  rw [ContinuousLinearEquiv.trans_apply, hL', negPow_add hpos, mul_apply_eq_comp, ← hL,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **`A^{-σ}` gains exactly the difference of two levels.** If `A^{-τ}` and `A^{-(σ + τ)}`, read in
`H` through maps `ιX : X → H` and `ιY : Y → H`, are isomorphisms `L : H ≃ X` and `L' : H ≃ Y`, then
`A^{-σ} f` lies in the image of `Y` exactly when `f` lies in the image of `X`. -/
theorem negPow_mem_range_iff_of_negPow_eq (hker : A.ker = ⊥) {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ιX : X → H} {ιY : Y → H}
    {σ τ : ℝ≥0} (L : H ≃L[ℂ] X) (hL : ∀ f, ιX (L f) = A.negPow hA h τ f) (L' : H ≃L[ℂ] Y)
    (hL' : ∀ f, ιY (L' f) = A.negPow hA h (σ + τ) f) (f : H) :
    A.negPow hA h σ f ∈ Set.range ιY ↔ f ∈ Set.range ιX := by
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_eq_negPow_of_negPow_eq hpos L hL L' hL'
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, negPow_injective (hA := hA) (h := h) hpos hker σ ?_⟩
    rw [← he, ContinuousLinearEquiv.apply_symm_apply, hy]
  · rintro ⟨x, rfl⟩
    exact ⟨e x, he x⟩

end NegPow

/-! ### Continuity of the negative powers in the operator -/

section Continuity

variable {Y : Type*} [TopologicalSpace Y] {B : Y → H →ₗ.[ℂ] H} {hB : ∀ y, IsSelfAdjoint (B y)}
  {hBc : ∀ y, (B y).HasCompactResolvent}

/-- **The negative powers depend continuously on the operator.** Let `B y` be a family of
self-adjoint operators with compact resolvent and nonnegative quadratic forms, indexed by a
topological space, whose Green operators depend continuously on `y` in operator norm. Then every
negative power `(B y)^{-s}` depends continuously on `y` in operator norm. -/
theorem continuous_negPow
    (hpos : ∀ y, ∀ u : (B y).domain, 0 ≤ RCLike.re ⟪B y u, (u : H)⟫_ℂ)
    (hG : Continuous fun y ↦ (B y).greenOperator (hB y) (hBc y)) (s : ℝ≥0) :
    Continuous fun y ↦ (B y).negPow (hB y) (hBc y) s := by
  rcases eq_zero_or_pos s with rfl | hs
  · simp_rw [negPow_zero (hpos _)]
    exact continuous_const
  -- For `s > 0`, `G ^ (s : ℝ) = G ^ s` is continuous on the positive operators.
  simp_rw [negPow_def, ← CFC.nnrpow_eq_rpow hs]
  exact (CFC.continuousOn_nnrpow s).comp_continuous hG
    fun y ↦ greenOperator_nonneg (hB y) (hBc y) (hpos y)

end Continuity

/-! ### Comparison of the negative powers -/

section Comparison

variable {hA h} {B : H →ₗ.[ℂ] H} {hB : IsSelfAdjoint B} {hBc : B.HasCompactResolvent}

/-- **The Löwner–Heinz comparison of the negative powers.** Let `A` and `B` be self-adjoint
operators with compact resolvent, `B` with nonnegative quadratic form and trivial kernel, such
that `D(A) ⊆ D(B)` and `re ⟪B u, u⟫ ≤ c re ⟪A u, u⟫` on `D(A)` for some `c > 0`. Then
`c^{-s} A^{-s} ≤ B^{-s}` for `0 ≤ s ≤ 1`. For `s = 1` this is the comparison `c⁻¹ G_A ≤ G_B` of
the Green operators (`LinearPMap.inv_smul_greenOperator_le_greenOperator`); for `s < 1` it follows
since `t ↦ t ^ s` is operator monotone on positive operators (`CFC.rpow_le_rpow`). -/
theorem inv_rpow_smul_negPow_le_negPow
    (hBpos : ∀ u : B.domain, 0 ≤ RCLike.re ⟪B u, (u : H)⟫_ℂ) (hBker : B.ker = ⊥)
    (hdom : A.domain ≤ B.domain) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u : A.domain, RCLike.re ⟪B (Submodule.inclusion hdom u), (u : H)⟫_ℂ ≤
      c * RCLike.re ⟪A u, (u : H)⟫_ℂ) {s : ℝ≥0} (hs : s ≤ 1) :
    c⁻¹ ^ (s : ℝ) • A.negPow hA h s ≤ B.negPow hB hBc s := by
  -- The form of `A` is nonnegative, since it dominates `c⁻¹` times that of `B`.
  have hpos (u : A.domain) : 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ :=
    nonneg_of_mul_nonneg_right ((hBpos _).trans (hle u)) hc
  rw [negPow_def, negPow_def,
    ← CFC.smul_rpow (inv_nonneg.2 hc.le) _ _ (greenOperator_nonneg hA h hpos)]
  exact CFC.rpow_le_rpow ⟨s.coe_nonneg, mod_cast hs⟩
    (inv_smul_greenOperator_le_greenOperator hA h hB hBc hBpos hBker hdom hc hle)

end Comparison

/-! ### Positive powers -/

section PosPow

variable (A) in
/-- The **positive power** `A^s`, for real `s ≥ 0`, of a strictly positive self-adjoint operator
`A` with compact resolvent: the inverse of the negative power `A^{-s}`, defined on its range. It is
self-adjoint (`LinearPMap.isSelfAdjoint_posPow`), equal to `A` for `s = 1`
(`LinearPMap.posPow_one`), and acts on an eigenvector of `A` for the eigenvalue `λ` as
multiplication by `λ^s` (`LinearPMap.posPow_apply_of_apply_eq_smul`).

More generally, the domain is always the range of the Green power. If that power is
noninjective, the graph inverse acts as zero on its domain
(`LinearPMap.inverse_apply_eq_zero_of_ker_ne_bot`). This convention differs from the usual spectral
power on the orthogonal complement of a nontrivial kernel. -/
def posPow (s : ℝ≥0) : H →ₗ.[ℂ] H :=
  ((A.negPow hA h s : H →ₗ[ℂ] H).toPMap ⊤).inverse

variable {hA h}

/-- The domain of `A^s` is the range of `A^{-s}`. -/
theorem posPow_domain (s : ℝ≥0) :
    (A.posPow hA h s).domain = LinearMap.range (A.negPow hA h s : H →ₗ[ℂ] H) := by
  ext f
  rw [posPow, ContinuousLinearMap.mem_domain_inverse_toPMap_top_iff, LinearMap.mem_range]
  simp only [ContinuousLinearMap.coe_coe]

/-- Every value of `A^{-s}` lies in the domain of `A^s`. -/
theorem negPow_mem_posPow_domain (s : ℝ≥0) (f : H) :
    A.negPow hA h s f ∈ (A.posPow hA h s).domain :=
  ContinuousLinearMap.apply_mem_domain_inverse_toPMap_top _ f

/-- **Nesting of domains.** For `s ≤ t`, the reduced domain of `A^t` lies in that of `A^s`,
even for a nontrivial kernel. Outside the nonnegative cone both domains are zero. -/
theorem posPow_domain_antitone : Antitone fun s ↦ (A.posPow hA h s).domain := by
  intro s t hst
  dsimp only
  rw [posPow_domain, posPow_domain]
  by_cases hG : 0 ≤ A.greenOperator hA h
  case neg => rw [negPow_eq_zero_of_not_nonneg hG, negPow_eq_zero_of_not_nonneg hG]
  have hpos := (greenOperator_nonneg_iff hA h).mp hG
  rintro _ ⟨f, rfl⟩
  -- `A^{-t} f = A^{-s} (A^{-(t - s)} f)`.
  refine ⟨A.negPow hA h (t - s) f, ?_⟩
  simp only [ContinuousLinearMap.coe_coe]
  rw [← mul_apply_eq_comp, ← negPow_add hpos, add_tsub_cancel_of_le hst]

/-- For a self-adjoint operator with compact resolvent, dense range of a Green power forces
nonnegativity of the quadratic form. A positive exponent also forces the kernel to be trivial.
The exponent restriction is sharp since the zeroth power of any nonnegative operator is the
identity, even in the presence of a kernel. -/
theorem nonneg_and_ker_eq_bot_of_denseRange_negPow {σ : ℝ≥0}
    (hσd : DenseRange (A.negPow hA h σ)) :
    (∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ) ∧ (0 < σ → A.ker = ⊥) := by
  -- If the Green operator were not nonnegative, its real power would vanish.
  have hG : 0 ≤ A.greenOperator hA h := by
    by_contra hG
    have hall (f : H) : f = 0 := by
      refine hσd.induction_on f (isClosed_eq continuous_id continuous_const) fun g ↦ ?_
      rw [negPow_eq_zero_of_not_nonneg hG, _root_.zero_apply]
    exact hG (le_of_eq (ContinuousLinearMap.ext fun f ↦ (hall _).symm))
  have hpos := (greenOperator_nonneg_iff hA h).mp hG
  refine ⟨hpos, fun hσ ↦ ?_⟩
  have hnd (n : ℕ) : DenseRange (A.negPow hA h (n * σ)) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, negPow_zero hpos]
      exact Function.surjective_id.denseRange
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul, negPow_add hpos]
      exact ih.comp hσd (ContinuousLinearMap.continuous _)
  -- A sufficiently high iterate has dense range contained in the range of `G`.
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / σ)
  rw [← Submodule.orthogonal_eq_top_iff, Submodule.eq_top_iff']
  intro f
  refine (hnd n).induction_on f A.ker.isClosed_orthogonal fun g ↦ ?_
  have hmem := posPow_domain_antitone (hA := hA) (h := h)
    ((div_le_iff₀ hσ).1 hn) (negPow_mem_posPow_domain _ g)
  dsimp only at hmem
  rw [posPow_domain, negPow_one hpos, range_greenOperator] at hmem
  exact hmem.2

/-- **The identity power.** `A^0` is defined everywhere and is the identity. -/
theorem posPow_zero (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ) :
    A.posPow hA h 0 = (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤ := by
  have hdom : (A.posPow hA h 0).domain = ⊤ := by
    rw [posPow_domain, negPow_zero hpos, LinearMap.range_eq_top]
    exact fun f ↦ ⟨f, by simp⟩
  have hinj : Function.Injective (A.negPow hA h 0) := by
    rw [negPow_zero hpos]
    exact Function.injective_id
  refine LinearPMap.ext hdom fun x hx₁ hx₂ ↦ ?_
  -- `A^0 x = A^{-0} (A^0 x) = x`, as `A^{-0} = 1`.
  calc A.posPow hA h 0 ⟨x, hx₁⟩ = A.negPow hA h 0 (A.posPow hA h 0 ⟨x, hx₁⟩) := by
        rw [negPow_zero hpos, one_apply_eq_self]
    _ = x := ContinuousLinearMap.apply_inverse_toPMap_top _ hinj _
    _ = (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤ ⟨x, hx₂⟩ :=
        (LinearMap.id_apply x).symm.trans (LinearMap.toPMap_apply _ ⊤ ⟨x, hx₂⟩).symm

variable (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ) (hker : A.ker = ⊥)
include hpos hker

/-- `A^s A^{-s} = 1`. -/
theorem posPow_negPow (s : ℝ≥0) (f : H) :
    A.posPow hA h s ⟨A.negPow hA h s f, negPow_mem_posPow_domain s f⟩ = f :=
  ContinuousLinearMap.inverse_toPMap_top_apply _ (negPow_injective hpos hker s) f

/-- `A^{-s} A^s = 1` on the domain of `A^s`. -/
theorem negPow_posPow (s : ℝ≥0) (u : (A.posPow hA h s).domain) :
    A.negPow hA h s (A.posPow hA h s u) = u :=
  ContinuousLinearMap.apply_inverse_toPMap_top _ (negPow_injective hpos hker s) u

/-- If `A^{-s} f = v`, then `v` lies in the domain of `A^s` and `A^s v = f`. -/
theorem posPow_apply_of_negPow_apply_eq {s : ℝ≥0} {f v : H} (hv : A.negPow hA h s f = v) :
    ∃ hv' : v ∈ (A.posPow hA h s).domain, A.posPow hA h s ⟨v, hv'⟩ = f := by
  subst hv
  exact ⟨negPow_mem_posPow_domain s f, posPow_negPow hpos hker s f⟩

/-- `A^s u = f` exactly when `u = A^{-s} f`. -/
theorem posPow_apply_eq_iff (s : ℝ≥0) (u : (A.posPow hA h s).domain) (f : H) :
    A.posPow hA h s u = f ↔ (u : H) = A.negPow hA h s f := by
  constructor
  · rintro rfl
    exact (negPow_posPow hpos hker s u).symm
  · intro hu
    rw [show u = ⟨A.negPow hA h s f, negPow_mem_posPow_domain s f⟩ from Subtype.ext hu,
      posPow_negPow hpos hker]

/-- **The quadratic form of `A` is the square norm of `A^{1/2}`.** Every `u` in the domain of `A`
lies in the domain of `A^{1/2}`, and `re ⟪A u, u⟫ = ‖A^{1/2} u‖²`. -/
theorem re_inner_apply_eq_norm_posPow_half_sq (u : A.domain) :
    ∃ hu : (u : H) ∈ (A.posPow hA h (1 / 2)).domain,
      RCLike.re ⟪A u, (u : H)⟫_ℂ = ‖A.posPow hA h (1 / 2) ⟨u, hu⟩‖ ^ 2 := by
  -- `u = A^{-1} (A u) = A^{-1/2} (A^{-1/2} (A u))`.
  have hu : A.negPow hA h 1 (A u) = u := by
    rw [negPow_one hpos, A.greenOperator_apply_apply_of_ker_eq_bot hA h hker]
  obtain ⟨hu', hA'⟩ := posPow_apply_of_negPow_apply_eq hpos hker
    ((negPow_half_apply_negPow_half_apply hpos 1 (A u)).trans hu)
  refine ⟨hu', ?_⟩
  rw [hA', ← re_inner_negPow_apply_eq_norm_sq hpos, hu, ← inner_conj_symm, RCLike.conj_re]

/-- **Norms equivalent to the graph norm of `A^s`.** If `A^{-s}`, read through a map `ι : X → H`,
is an isomorphism `L` of `H` onto a normed space `X`, that is `ι (L f) = A^{-s} f`, then the norm
of `x ∈ X` is equivalent to `‖A^s (ι x)‖`. This is how a concrete description of the domain of
`A^s`, such as a Sobolev space, comes with an equivalent norm. -/
theorem exists_norm_le_mul_norm_posPow_of_negPow_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {s : ℝ≥0} {ι : X → H} (L : H ≃L[ℂ] X)
    (hL : ∀ f, ι (L f) = A.negPow hA h s f) :
    ∃ C, ∀ x (hx : ι x ∈ (A.posPow hA h s).domain),
      ‖x‖ ≤ C * ‖A.posPow hA h s ⟨ι x, hx⟩‖ ∧ ‖A.posPow hA h s ⟨ι x, hx⟩‖ ≤ C * ‖x‖ := by
  refine ⟨max ‖(L : H →L[ℂ] X)‖ ‖(L.symm : X →L[ℂ] H)‖, fun x hx ↦ ?_⟩
  -- `A^s (ι x)` is `L⁻¹ x`, since `ι x = ι (L (L⁻¹ x)) = A^{-s} (L⁻¹ x)`.
  have hx' : A.posPow hA h s ⟨ι x, hx⟩ = L.symm x := by
    rw [posPow_apply_eq_iff hpos hker, ← hL, ContinuousLinearEquiv.apply_symm_apply]
  rw [hx']
  constructor
  · calc ‖x‖ = ‖L (L.symm x)‖ := by rw [ContinuousLinearEquiv.apply_symm_apply]
      _ ≤ ‖(L : H →L[ℂ] X)‖ * ‖L.symm x‖ := (L : H →L[ℂ] X).le_opNorm _
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc ‖L.symm x‖ ≤ ‖(L.symm : X →L[ℂ] H)‖ * ‖x‖ := (L.symm : X →L[ℂ] H).le_opNorm _
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **The semigroup law for positive powers.** On the domain of `A^{s + t}`, the power `A^t` takes
values in the domain of `A^s`, and `A^s A^t = A^{s + t}`. -/
theorem posPow_posPow (s t : ℝ≥0) (u : (A.posPow hA h (s + t)).domain) :
    ∃ hu : (u : H) ∈ (A.posPow hA h t).domain,
      ∃ hu' : A.posPow hA h t ⟨u, hu⟩ ∈ (A.posPow hA h s).domain,
        A.posPow hA h s ⟨A.posPow hA h t ⟨u, hu⟩, hu'⟩ = A.posPow hA h (s + t) u := by
  -- `u = A^{-t} (A^{-s} f)` for `f = A^{s + t} u`.
  have hneg : A.negPow hA h t (A.negPow hA h s (A.posPow hA h (s + t) u)) = u := by
    rw [← mul_apply_eq_comp, ← negPow_add hpos, add_comm, negPow_posPow hpos hker]
  obtain ⟨hu, htu⟩ := posPow_apply_of_negPow_apply_eq hpos hker hneg
  refine ⟨hu, ?_⟩
  simp_rw [htu]
  exact ⟨negPow_mem_posPow_domain s _, posPow_negPow hpos hker s _⟩

/-- **Composing positive powers.** If `u` lies in the domain of `A^s` and `A^s u` in that of `A^t`,
then `u` lies in the domain of `A^{s + t}` and `A^{s + t} u = A^t A^s u`. This is the converse of
`LinearPMap.posPow_posPow`. -/
theorem posPow_add_apply_eq_posPow_apply_posPow (s t : ℝ≥0) (u : (A.posPow hA h s).domain)
    (hu : (A.posPow hA h s u : H) ∈ (A.posPow hA h t).domain) :
    ∃ hu' : (u : H) ∈ (A.posPow hA h (s + t)).domain,
      A.posPow hA h (s + t) ⟨u, hu'⟩ = A.posPow hA h t ⟨_, hu⟩ := by
  refine posPow_apply_of_negPow_apply_eq hpos hker ?_
  -- `A^{-(s + t)} A^t A^s u = A^{-s} A^{-t} A^t A^s u = A^{-s} A^s u = u`.
  rw [negPow_add hpos, mul_apply_eq_comp, negPow_posPow hpos hker t]
  exact negPow_posPow hpos hker s u

/-- The positive powers are self-adjoint. -/
theorem isSelfAdjoint_posPow (s : ℝ≥0) : IsSelfAdjoint (A.posPow hA h s) :=
  ContinuousLinearMap.isSelfAdjoint_inverse_toPMap_top _ (isSelfAdjoint_negPow s)
    (negPow_injective hpos hker s)

/-- **`A^1 = A`.** -/
theorem posPow_one : A.posPow hA h 1 = A := by
  have hdom : (A.posPow hA h 1).domain = A.domain := by
    rw [posPow_domain, negPow_one hpos, A.range_greenOperator_of_ker_eq_bot hA h hker]
  refine LinearPMap.ext hdom fun x hx₁ hx₂ ↦ ?_
  rw [posPow_apply_eq_iff hpos hker, negPow_one hpos,
    A.greenOperator_apply_apply_of_ker_eq_bot hA h hker]

/-- **Raising a positive power by one.** If `u` lies in the domain of `A^s` and `A^s u` in that of
`A`, then `u` lies in the domain of `A^{s + 1}` and `A^{s + 1} u = A A^s u`. -/
theorem posPow_add_one_apply_eq_apply_posPow (s : ℝ≥0) (u : (A.posPow hA h s).domain)
    (hu : (A.posPow hA h s u : H) ∈ A.domain) :
    ∃ hu' : (u : H) ∈ (A.posPow hA h (s + 1)).domain,
      A.posPow hA h (s + 1) ⟨u, hu'⟩ = A ⟨A.posPow hA h s u, hu⟩ := by
  have hA1 := LinearPMap.ext_iff.1 (posPow_one hpos hker (hA := hA) (h := h))
  obtain ⟨hu', hpow⟩ := posPow_add_apply_eq_posPow_apply_posPow hpos hker s 1 u (hA1.1 ▸ hu)
  exact ⟨hu', hpow.trans (hA1.2 (hg := hu))⟩

/-- On an eigenvector of `A` for the eigenvalue `λ > 0`, the positive power `A^s` acts as
multiplication by `λ ^ s`. -/
theorem posPow_apply_of_apply_eq_smul (s : ℝ≥0) (u : A.domain) {lam : ℝ} (hlam : 0 < lam)
    (hu : A u = (lam : ℂ) • (u : H)) :
    ∃ hu' : (u : H) ∈ (A.posPow hA h s).domain,
      A.posPow hA h s ⟨u, hu'⟩ = ((lam ^ (s : ℝ) : ℝ) : ℂ) • (u : H) := by
  -- `u = A^{-s} (λ^s u)`.
  have hneg : A.negPow hA h s (((lam ^ (s : ℝ) : ℝ) : ℂ) • (u : H)) = u := by
    rw [ContinuousLinearMap.map_smul, negPow_apply_of_apply_eq_smul hpos s u hlam hu]
    simp [smul_smul, ← Real.rpow_add hlam]
  exact posPow_apply_of_negPow_apply_eq hpos hker hneg

/-- **A relative perturbation estimate for the negative powers.** Let `N` be a bounded operator
with `(1 - ε) A^{-θ} ≤ N ≤ (1 + ε) A^{-θ}` for some `ε ≤ 1`. If `z` lies in the domain of
`A^{θ/2}` and `A^{-θ/2} z = (N - A^{-θ}) f`, then `‖z‖² ≤ ε ‖A^{-θ/2} f‖²`. -/
theorem norm_sq_le_of_smul_negPow_le {N : H →L[ℂ] H} {θ : ℝ≥0} {ε : ℝ} (hε : ε ≤ 1)
    (h₁ : (1 - ε) • A.negPow hA h θ ≤ N) (h₂ : N ≤ (1 + ε) • A.negPow hA h θ) {f z : H}
    (hz : z ∈ (A.posPow hA h (θ / 2)).domain)
    (hSz : A.negPow hA h (θ / 2) z = (N - A.negPow hA h θ) f) :
    ‖z‖ ^ 2 ≤ ε * ‖A.negPow hA h (θ / 2) f‖ ^ 2 := by
  set S := A.negPow hA h (θ / 2)
  set N₀ := A.negPow hA h θ
  -- With `z'' = A^{θ/2} z`, `S z'' = z` and `‖z‖² = re ⟪z'', (N - N₀) f⟫`.
  set z'' := A.posPow hA h (θ / 2) ⟨z, hz⟩
  have hSz'' : S z'' = z := negPow_posPow hpos hker _ _
  have hzz : ‖z‖ ^ 2 = RCLike.re ⟪z'', (N - N₀) f⟫_ℂ := by
    have hsymm : ⟪S z'', z⟫_ℂ = ⟪z'', S z⟫_ℂ := (isSelfAdjoint_negPow (θ / 2)).isSymmetric _ _
    rw [← hSz, ← hsymm, hSz'', inner_self_eq_norm_sq]
  -- The comparison `-ε N₀ ≤ N - N₀ ≤ ε N₀` bounds `re ⟪z'', (N - N₀) f⟫`.
  have hK₁ : (((ε • N₀ : H →L[ℂ] H) : H →ₗ[ℂ] H) +
      ((N - N₀ : H →L[ℂ] H) : H →ₗ[ℂ] H)).IsPositive := by
    rw [← ContinuousLinearMap.toLinearMap_add,
      show ε • N₀ + (N - N₀) = N - (1 - ε) • N₀ by rw [sub_smul, one_smul]; abel]
    exact (ContinuousLinearMap.le_def.1 h₁).toLinearMap
  have hK₂ : (((ε • N₀ : H →L[ℂ] H) : H →ₗ[ℂ] H) -
      ((N - N₀ : H →L[ℂ] H) : H →ₗ[ℂ] H)).IsPositive := by
    rw [← ContinuousLinearMap.toLinearMap_sub,
      show ε • N₀ - (N - N₀) = (1 + ε) • N₀ - N by rw [add_smul, one_smul]; abel]
    exact (ContinuousLinearMap.le_def.1 h₂).toLinearMap
  -- `2 |re ⟪z'', (N - N₀) f⟫| ≤ ε (‖S z''‖² + ‖S f‖²) = ε (‖z‖² + ‖S f‖²)`.
  have hK := LinearMap.two_mul_abs_re_inner_le_of_isPositive_add_of_isPositive_sub hK₁ hK₂ z'' f
  have hN (g : H) : RCLike.re ⟪g, N₀ g⟫_ℂ = ‖S g‖ ^ 2 := by
    rw [← re_inner_negPow_apply_eq_norm_sq hpos, ← inner_conj_symm, RCLike.conj_re]
  simp only [ContinuousLinearMap.coe_coe, _root_.smul_apply, inner_smul_right_eq_smul,
    RCLike.smul_re, hN, hSz''] at hK
  have habs := le_abs_self (RCLike.re ⟪z'', (N - N₀) f⟫_ℂ)
  nlinarith [sq_nonneg ‖S f‖, sq_nonneg ‖z‖]

end PosPow

/-! ### The resolvent integral of the powers -/

section ResolventIntegral

open MeasureTheory Set

variable {hA h} (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ) (hker : A.ker = ⊥)
include hpos hker

/-- **The resolvent on the negative half-line.** For `t ≥ 0`, the point `-t` is a resolvent point
of a strictly positive operator `A`, and `(A + t)⁻¹ = G (1 + t G)⁻¹` for the Green operator
`G = A⁻¹`. As `LinearPMap.resolvent A z = (z - A)⁻¹`, the resolvent at `-t` is
`-cfc (fun x ↦ x / (1 + t x)) G`. -/
theorem isResolventAt_neg_neg_cfc {t : ℝ} (ht : 0 ≤ t) :
    IsResolventAt A (-(t : ℂ)) (-cfc (fun x : ℝ ↦ x / (1 + t * x)) (A.greenOperator hA h)) := by
  set G := A.greenOperator hA h
  have hG : 0 ≤ G := greenOperator_nonneg hA h hpos
  set K := cfc (fun x : ℝ ↦ x / (1 + t * x)) G
  -- `K + t G K = G` and `K + t K G = G`: `K` is `G (1 + t G)⁻¹`.
  have hKG : K + t • (G * K) = G ∧ K + t • (K * G) = G := by
    have h₁ := CFC.one_add_smul_mul_cfc_div_one_add_mul hG ht
    have h₂ := CFC.cfc_div_one_add_mul_mul_one_add_smul hG ht
    rw [add_mul, one_mul, smul_mul_assoc] at h₁
    rw [mul_add, mul_one, mul_smul_comm] at h₂
    exact ⟨h₁, h₂⟩
  -- Hence `-K y = G (-(y - t K y))` lies in the domain, with `A (-K y) = -(y - t K y)`.
  have hK (y : H) : (-K) y = G (-(y - t • K y)) := by
    have := congr($(hKG.1) y)
    rw [_root_.add_apply, _root_.smul_apply, mul_apply_eq_comp] at this
    rw [_root_.neg_apply, G.map_neg, G.map_sub, G.map_smul_of_tower, ← this]
    abel
  have hmem (y : H) : (-K) y ∈ A.domain := hK y ▸ A.greenOperator_mem_domain hA h _
  refine ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩
  · have e : (⟨(-K) y, hmem y⟩ : A.domain) =
        ⟨G (-(y - t • K y)), A.greenOperator_mem_domain hA h _⟩ := Subtype.ext (hK y)
    rw [e, A.apply_greenOperator_of_ker_eq_bot hA h hker, _root_.neg_apply, _root_.neg_smul,
      Complex.coe_smul]
    module
  · -- `x = G (A x)`, so `(-K) (-t x - A x) = (K + t K G) (A x) = G (A x) = x`.
    have hx : G (A x) = x := A.greenOperator_apply_apply_of_ker_eq_bot hA h hker x
    have := congr($(hKG.2) (A x))
    rw [_root_.add_apply, _root_.smul_apply, mul_apply_eq_comp, hx] at this
    rw [_root_.neg_apply, K.map_sub, K.map_smul]
    linear_combination (norm := module) this

variable (hA h) in
include hA h in
/-- For `t ≥ 0`, the point `-t` lies in the resolvent set of a strictly positive operator. -/
theorem neg_ofReal_mem_continuousResolventSet {t : ℝ} (ht : 0 ≤ t) :
    -(t : ℂ) ∈ A.continuousResolventSet :=
  (isResolventAt_neg_neg_cfc (hA := hA) (h := h) hpos hker ht).mem_continuousResolventSet

/-- For `t ≥ 0`, the resolvent `(-t - A)⁻¹ = -(A + t)⁻¹` of a strictly positive operator is
`-G (1 + t G)⁻¹`, for the Green operator `G = A⁻¹`. -/
theorem resolvent_neg_eq_neg_cfc {t : ℝ} (ht : 0 ≤ t) :
    A.resolvent (-(t : ℂ)) = -cfc (fun x : ℝ ↦ x / (1 + t * x)) (A.greenOperator hA h) :=
  resolvent_eq_of_isResolventAt (isResolventAt_neg_neg_cfc hpos hker ht)

variable (hA h) in
include hA h in
/-- For `0 < σ < 1`, the integrand `t ^ (-σ) (A + t)⁻¹` of the resolvent integral of `A^{-σ}` is
integrable on `(0, ∞)` in operator norm. -/
theorem integrableOn_rpow_neg_smul_neg_resolvent {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-σ) • -A.resolvent (-(t : ℂ))) (Ioi 0) := by
  refine (CFC.integrableOn_rpow_neg_smul_cfc_div_one_add_mul (greenOperator_nonneg hA h hpos)
    hσ hσ1).congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [resolvent_neg_eq_neg_cfc hpos hker ht.le, neg_neg]

/-- **The resolvent integral of the negative powers.** For a strictly positive operator `A` with
compact resolvent and `0 < σ < 1`,

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) (A + t)⁻¹ dt`,

a Bochner integral in operator norm; here `(A + t)⁻¹ = -LinearPMap.resolvent A (-t)`. Classically
this real-axis integral is the contour integral `(i / 2π) ∫_Γ λ ^ (-σ) (A - λ)⁻¹ dλ` around the
spectrum collapsed onto the negative real axis; only the real-axis form is proved here. Other
powers follow from the semigroup law `LinearPMap.negPow_add`. -/
theorem negPow_eq_integral_resolvent {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    A.negPow hA h σ = (Real.sin (Real.pi * σ) / Real.pi) •
      ∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) • -A.resolvent (-(t : ℂ)) := by
  rw [negPow_def, CFC.rpow_eq_integral_cfc_div_one_add_mul (greenOperator_nonneg hA h hpos)
    (NNReal.coe_pos.2 hσ) (NNReal.coe_lt_one.2 hσ1)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [resolvent_neg_eq_neg_cfc hpos hker ht.le, neg_neg]

/-- On the domain of `A`, the positive power `A^σ` is `A^{-(1 - σ)} A`, for `σ ≤ 1`. -/
theorem posPow_apply_eq_negPow_apply {σ : ℝ≥0} (hσ1 : σ ≤ 1) (u : A.domain) :
    ∃ hu : (u : H) ∈ (A.posPow hA h σ).domain,
      A.posPow hA h σ ⟨u, hu⟩ = A.negPow hA h (1 - σ) (A u) := by
  refine posPow_apply_of_negPow_apply_eq hpos hker ?_
  rw [← mul_apply_eq_comp, ← negPow_add hpos, add_tsub_cancel_of_le hσ1, negPow_one hpos,
    A.greenOperator_apply_apply_of_ker_eq_bot hA h hker]

/-- **The positive powers as `A A^{-(1 - σ)}`.** For `σ ≤ 1`, if `A^{-(1 - σ)} f` lies in the
domain of `A`, then `f` lies in the domain of `A^σ` and `A^σ f = A A^{-(1 - σ)} f`. -/
theorem posPow_apply_eq_apply_negPow {σ : ℝ≥0} (hσ1 : σ ≤ 1) {f : H}
    (hf : A.negPow hA h (1 - σ) f ∈ A.domain) :
    ∃ hf' : f ∈ (A.posPow hA h σ).domain,
      A.posPow hA h σ ⟨f, hf'⟩ = A ⟨A.negPow hA h (1 - σ) f, hf⟩ := by
  refine posPow_apply_of_negPow_apply_eq hpos hker
    (negPow_injective (hA := hA) (h := h) hpos hker (1 - σ) ?_)
  -- `A^{-(1 - σ)} A^{-σ} = A^{-1}` is the Green operator, a left inverse of `A`.
  rw [← mul_apply_eq_comp, ← negPow_add hpos, tsub_add_cancel_of_le hσ1, negPow_one hpos,
    A.greenOperator_apply_apply_of_ker_eq_bot hA h hker]

/-- **The resolvent integral of the positive powers.** For a strictly positive operator `A` with
compact resolvent, `0 < σ < 1` and `u` in the domain of `A`,

`A^σ u = (sin (π σ) / π) ∫₀^∞ t ^ (σ - 1) A (A + t)⁻¹ u dt`,

where `A (A + t)⁻¹ u = u + t LinearPMap.resolvent A (-t) u`. -/
theorem posPow_apply_eq_integral_resolvent {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) (u : A.domain) :
    ∃ hu : (u : H) ∈ (A.posPow hA h σ).domain,
      A.posPow hA h σ ⟨u, hu⟩ = (Real.sin (Real.pi * σ) / Real.pi) •
        ∫ t in Ioi (0 : ℝ), t ^ ((σ : ℝ) - 1) • ((u : H) + (t : ℂ) • A.resolvent (-(t : ℂ)) u) := by
  obtain ⟨hu, hAu⟩ := posPow_apply_eq_negPow_apply hpos hker hσ1.le u
  refine ⟨hu, ?_⟩
  have h1σ : 0 < 1 - σ := tsub_pos_of_lt hσ1
  have h1σ1 : 1 - σ < 1 := tsub_lt_self one_pos hσ
  have hcoe : ((1 - σ : ℝ≥0) : ℝ) = 1 - σ := by rw [NNReal.coe_sub hσ1.le, NNReal.coe_one]
  have hsin : Real.sin (Real.pi * (1 - σ)) = Real.sin (Real.pi * σ) := by
    rw [mul_one_sub, Real.sin_pi_sub]
  rw [hAu, negPow_eq_integral_resolvent hpos hker h1σ h1σ1, _root_.smul_apply,
    ContinuousLinearMap.integral_apply (integrableOn_rpow_neg_smul_neg_resolvent hA h hpos hker
      (NNReal.coe_pos.2 h1σ) (NNReal.coe_lt_one.2 h1σ1)), hcoe, hsin]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  -- `-(-t - A)⁻¹ A u = -A (-t - A)⁻¹ u = u + t (-t - A)⁻¹ u`.
  have hmem := neg_ofReal_mem_continuousResolventSet hA h hpos hker ht.le
  rw [_root_.smul_apply, _root_.neg_apply, resolvent_apply_comm hmem, apply_resolvent hmem,
    neg_sub]
  congr 1
  module

end ResolventIntegral

/-! ### Approximate resolvents -/

section ApproximateResolvent

open MeasureTheory Set

variable {hA h} (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ) (hker : A.ker = ⊥)
include hpos hker

variable (hA h) in
include hA h in
/-- The resolvent `(A + t)⁻¹ = -LinearPMap.resolvent A (-t)` on the negative half-line, from an
inverse `B` of `A + t` up to a remainder `R`: if `(A + t) B = 1 + R`, then
`(A + t)⁻¹ = B - (A + t)⁻¹ R`. -/
private theorem neg_resolvent_neg_eq_sub_mul {t : ℝ} (ht : 0 ≤ t) {B R : H →L[ℂ] H}
    (hBR : ∀ f, ∃ hf : B f ∈ A.domain, A ⟨B f, hf⟩ + (t : ℂ) • B f = f + R f) :
    -A.resolvent (-(t : ℂ)) = B - -A.resolvent (-(t : ℂ)) * R := by
  ext f
  obtain ⟨hf, hBf⟩ := hBR f
  -- `-B f` solves `(-t - A) x = f` up to the error `R f`.
  have hB := resolvent_apply_eq_sub_of_smul_sub_apply_eq
    (neg_ofReal_mem_continuousResolventSet hA h hpos hker ht) (-⟨B f, hf⟩) (y := f) (z := R f)
    (by rw [A.map_neg, Submodule.coe_neg, ← hBf]; module)
  simp only [_root_.sub_apply, _root_.neg_apply, mul_apply_eq_comp, hB, Submodule.coe_neg]
  abel

/-- The negative powers `A^{-s}` commute with the resolvents `(A + t)⁻¹` on the negative
half-line, both being functions of the Green operator. -/
theorem commute_negPow_neg_resolvent (s : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    Commute (A.negPow hA h s) (-A.resolvent (-(t : ℂ))) := by
  rw [resolvent_neg_eq_neg_cfc hpos hker ht, neg_neg, negPow_def, CFC.rpow_def]
  exact ((Commute.refl _).cfc_real _).symm.cfc_nnreal _

variable (hA h) in
include hA h in
/-- For `0 < σ < 1` and remainders `R t` that are a.e. strongly measurable and essentially bounded
on `(0, ∞)`, the remainder term `t ↦ t ^ (-σ) (A + t)⁻¹ R t` of the resolvent integral is integrable
on `(0, ∞)` in operator norm. -/
theorem integrableOn_rpow_neg_smul_neg_resolvent_mul {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    {R : ℝ → H →L[ℂ] H} (hRm : AEStronglyMeasurable R (volume.restrict (Ioi 0))) {C : ℝ}
    (hRC : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖R t‖ ≤ C) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-σ) • (-A.resolvent (-(t : ℂ)) * R t)) (Ioi 0) := by
  have hint := (integrableOn_rpow_neg_smul_neg_resolvent hA h hpos hker hσ hσ1).mul_bdd hRm hRC
  simp only [smul_mul_assoc] at hint
  exact hint

variable (hA h) in
include hA h in
/-- For `0 < σ < 1`, if `B t` inverts `A + t` up to remainders `R t`, for `t > 0`, which are a.e.
strongly measurable and essentially bounded on `(0, ∞)`, then `t ↦ t ^ (-σ) B t` is integrable on
`(0, ∞)` in operator norm, like `t ↦ t ^ (-σ) (A + t)⁻¹`. -/
theorem integrableOn_rpow_neg_smul_of_apply_add_smul_eq {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    {B R : ℝ → H →L[ℂ] H}
    (hBR : ∀ t > 0, ∀ f, ∃ hf : B t f ∈ A.domain, A ⟨B t f, hf⟩ + (t : ℂ) • B t f = f + R t f)
    (hRm : AEStronglyMeasurable R (volume.restrict (Ioi 0))) {C : ℝ}
    (hRC : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖R t‖ ≤ C) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-σ) • B t) (Ioi 0) := by
  -- `B t = (A + t)⁻¹ + (A + t)⁻¹ R t`.
  refine ((integrableOn_rpow_neg_smul_neg_resolvent hA h hpos hker hσ hσ1).add
    (integrableOn_rpow_neg_smul_neg_resolvent_mul hA h hpos hker hσ hσ1 hRm hRC)).congr_fun
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [Pi.add_apply, ← smul_add,
    eq_sub_iff_add_eq.1 (neg_resolvent_neg_eq_sub_mul hA h hpos hker ht.le (hBR t ht))]

/-- **Negative powers from approximate resolvents.** Let `A` be a strictly positive operator with
compact resolvent and `0 < σ < 1`. Suppose that for every `t > 0` the bounded operator `B t` inverts
`A + t` up to a remainder `R t`: it takes its values in the domain of `A`, and
`(A + t) B t = 1 + R t`. If the remainders are a.e. strongly measurable and essentially bounded on
`(0, ∞)`, then Balakrishnan's resolvent integral of `A^{-σ}`
(`LinearPMap.negPow_eq_integral_resolvent`) can be computed with `B t` in place of `(A + t)⁻¹`, up
to an explicit correction:

`A^{-σ} = (sin (π σ) / π) (∫₀^∞ t ^ (-σ) B t dt - ∫₀^∞ t ^ (-σ) (A + t)⁻¹ R t dt)`.

Both integrals converge in operator norm (`integrableOn_rpow_neg_smul_of_apply_add_smul_eq`,
`integrableOn_rpow_neg_smul_neg_resolvent_mul`). This is how a resolvent parametrix `B t`
describes the power `A^{-σ}`; the correction inherits the regularity of the remainders
(`LinearPMap.integral_rpow_neg_smul_neg_resolvent_mul_negPow_mul`). -/
theorem negPow_eq_integral_sub_integral {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1)
    {B R : ℝ → H →L[ℂ] H}
    (hBR : ∀ t > 0, ∀ f, ∃ hf : B t f ∈ A.domain, A ⟨B t f, hf⟩ + (t : ℂ) • B t f = f + R t f)
    (hRm : AEStronglyMeasurable R (volume.restrict (Ioi 0))) {C : ℝ}
    (hRC : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖R t‖ ≤ C) :
    A.negPow hA h σ = (Real.sin (Real.pi * σ) / Real.pi) •
      ((∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) • B t) -
        ∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) • (-A.resolvent (-(t : ℂ)) * R t)) := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hσ1' : (σ : ℝ) < 1 := NNReal.coe_lt_one.2 hσ1
  rw [negPow_eq_integral_resolvent hpos hker hσ hσ1, ← integral_sub
    (integrableOn_rpow_neg_smul_of_apply_add_smul_eq hA h hpos hker hσ' hσ1' hBR hRm hRC)
    (integrableOn_rpow_neg_smul_neg_resolvent_mul hA h hpos hker hσ' hσ1' hRm hRC)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [← smul_sub, ← neg_resolvent_neg_eq_sub_mul hA h hpos hker ht.le (hBR t ht)]

/-- **The correction term inherits the regularity of the remainders.** If the remainders gain
`s` orders, `R t = A^{-s} R' t`, so does the correction term of
`LinearPMap.negPow_eq_integral_sub_integral`:

`∫₀^∞ t ^ (-σ) (A + t)⁻¹ A^{-s} R' t dt = A^{-s} ∫₀^∞ t ^ (-σ) (A + t)⁻¹ R' t dt`,

because the resolvents `(A + t)⁻¹ = G (1 + t G)⁻¹` and the powers `A^{-s} = G ^ s` are both
functions of the Green operator `G`, and so commute. -/
theorem integral_rpow_neg_smul_neg_resolvent_mul_negPow_mul (s : ℝ≥0) {σ : ℝ} (hσ : 0 < σ)
    (hσ1 : σ < 1) {R : ℝ → H →L[ℂ] H} (hRm : AEStronglyMeasurable R (volume.restrict (Ioi 0)))
    {C : ℝ} (hRC : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖R t‖ ≤ C) :
    ∫ t in Ioi (0 : ℝ), t ^ (-σ) • (-A.resolvent (-(t : ℂ)) * (A.negPow hA h s * R t)) =
      A.negPow hA h s * ∫ t in Ioi (0 : ℝ), t ^ (-σ) • (-A.resolvent (-(t : ℂ)) * R t) := by
  have hcomm := (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (A.negPow hA h s)).integral_comp_comm
    (integrableOn_rpow_neg_smul_neg_resolvent_mul hA h hpos hker hσ hσ1 hRm hRC)
  simp only [ContinuousLinearMap.mul_apply'] at hcomm
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, (commute_negPow_neg_resolvent hpos hker s ht.le).eq]

/-- **Negative powers from approximate resolvents with smoothing remainders.** In the setting of
`LinearPMap.negPow_eq_integral_sub_integral`, if the remainders gain `s` orders,
`(A + t) B t = 1 + A^{-s} R' t` with `R' t` a.e. strongly measurable and essentially bounded on
`(0, ∞)`, then `A^{-σ}` is the Balakrishnan integral of the approximate resolvents up to an operator
that also gains `s` orders: there is a bounded `S` with

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) B t dt - A^{-s} S`. -/
theorem exists_negPow_eq_integral_sub_negPow_mul (s : ℝ≥0) {σ : ℝ≥0} (hσ : 0 < σ)
    (hσ1 : σ < 1) {B R : ℝ → H →L[ℂ] H}
    (hBR : ∀ t > 0, ∀ f, ∃ hf : B t f ∈ A.domain,
      A ⟨B t f, hf⟩ + (t : ℂ) • B t f = f + A.negPow hA h s (R t f))
    (hRm : AEStronglyMeasurable R (volume.restrict (Ioi 0))) {C : ℝ}
    (hRC : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖R t‖ ≤ C) :
    ∃ S : H →L[ℂ] H, A.negPow hA h σ = (Real.sin (Real.pi * σ) / Real.pi) •
      (∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) • B t) - A.negPow hA h s * S := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hσ1' : (σ : ℝ) < 1 := NNReal.coe_lt_one.2 hσ1
  refine ⟨(Real.sin (Real.pi * σ) / Real.pi) •
    ∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) • (-A.resolvent (-(t : ℂ)) * R t), ?_⟩
  rw [negPow_eq_integral_sub_integral hpos hker hσ hσ1 (R := fun t ↦ A.negPow hA h s * R t) hBR
      (aestronglyMeasurable_const.mul hRm) (C := ‖A.negPow hA h s‖ * C)
      (hRC.mono fun t ht ↦ (norm_mul_le _ _).trans (by gcongr)),
    integral_rpow_neg_smul_neg_resolvent_mul_negPow_mul hpos hker s hσ' hσ1' hRm hRC, smul_sub,
    mul_smul_comm]

/-! ### Approximate resolvents for large spectral parameters -/

/-- **The Neumann expansion of the resolvent in the Green operator.** For `t ≥ 0` and every `K`,
the resolvent `(A + t)⁻¹ = -LinearPMap.resolvent A (-t)` of a strictly positive operator expands
in the integer negative powers of `A`:

`(A + t)⁻¹ = ∑_{k < K} (-t) ^ k A^{-(k + 1)} + (-t) ^ K A^{-K} (A + t)⁻¹`.

This is the identity `(A + t)⁻¹ = G - t G (A + t)⁻¹` for the Green operator `G = A^{-1}`, iterated
`K` times. So the remainder lies in the range of `A^{-K}`, with a factor `(-t) ^ K` that is bounded
for `t` in a bounded set. -/
theorem neg_resolvent_neg_eq_sum_add (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    -A.resolvent (-(t : ℂ)) = ∑ k ∈ Finset.range K, (-t) ^ k • A.negPow hA h (k + 1) +
      (-t) ^ K • (A.negPow hA h K * -A.resolvent (-(t : ℂ))) := by
  set N := -A.resolvent (-(t : ℂ))
  set G := A.greenOperator hA h
  -- `N + t G N = G`: the resolvent is `G (1 + t G)⁻¹`.
  have hN : N = G - t • (G * N) := by
    have := CFC.one_add_smul_mul_cfc_div_one_add_mul (greenOperator_nonneg hA h hpos) ht
    rw [add_mul, one_mul, smul_mul_assoc] at this
    rw [← neg_neg (cfc _ _), ← resolvent_neg_eq_neg_cfc hpos hker ht] at this
    exact eq_sub_of_add_eq this
  have hpow (k : ℕ) : A.negPow hA h k = G ^ k := negPow_natCast hpos k
  have hpow' (k : ℕ) : A.negPow hA h (k + 1) = G ^ (k + 1) := by
    simpa using hpow (k + 1)
  simp only [hpow, hpow']
  induction K with
  | zero => simp
  | succ K ih =>
    -- `G^K N = G^(K + 1) - t G^(K + 1) N`.
    have hstep : G ^ K * N = G ^ (K + 1) - t • (G ^ (K + 1) * N) := by
      conv_lhs => rw [hN]
      rw [mul_sub, mul_smul_comm, ← mul_assoc, ← pow_succ]
    conv_lhs => rw [ih, hstep]
    rw [Finset.sum_range_succ, pow_succ (-t) K, mul_smul]
    module

variable (hA h) in
include hA h in
/-- For `σ < 1` and every `T`, the integrand `t ^ (-σ) (A + t)⁻¹` of the resolvent integral is
integrable on `(0, T]` in operator norm. Unlike on `(0, ∞)`, no lower bound on `σ` is needed. -/
theorem integrableOn_Ioc_rpow_neg_smul_neg_resolvent {σ : ℝ} (hσ1 : σ < 1) (T : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-σ) • -A.resolvent (-(t : ℂ))) (Ioc 0 T) := by
  -- It is `t ^ (σ' - σ) t ^ (-σ') (A + t)⁻¹` for `σ' = max σ (1 / 2)`, a bounded multiple of a
  -- function integrable on `(0, ∞)`.
  set σ' := max σ (1 / 2)
  have hσσ' : 0 ≤ σ' - σ := sub_nonneg.2 (le_max_left _ _)
  refine IntegrableOn.congr_fun (IntegrableOn.mono_set (integrableOn_rpow_neg_smul_neg_resolvent
    hA h hpos hker (lt_max_of_lt_right one_half_pos) (max_lt hσ1 (by norm_num)))
    Ioc_subset_Ioi_self |>.bdd_smul (T ^ (σ' - σ)) (φ := fun t : ℝ ↦ t ^ (σ' - σ))
    (Real.continuous_rpow_const hσσ').aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_))) (fun t ht ↦ ?_)
    measurableSet_Ioc
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact Real.rpow_le_rpow ht.1.le ht.2 hσσ'
  · rw [Pi.smul_apply', smul_smul, ← Real.rpow_add ht.1]
    congr 2
    ring

/-- **The resolvent integral below a threshold.** For `σ < 1`, `T ≥ 0` and every `K`, the part
`∫₀^T t ^ (-σ) (A + t)⁻¹ dt` of the resolvent integral of `A^{-σ}` is a combination of the integer
negative powers `A^{-(k + 1)}`, `k < K`, up to `A^{-K}` times a bounded operator:

`∫₀^T t ^ (-σ) (A + t)⁻¹ dt = ∑_{k < K} c_k A^{-(k + 1)} + A^{-K} J`

with the bounded operator `J = ∫₀^T (-t) ^ K t ^ (-σ) (A + t)⁻¹ dt` and the coefficients
`c_k = ∫₀^T (-t) ^ k t ^ (-σ) dt = (-1) ^ k T ^ (k + 1 - σ) / (k + 1 - σ)`. It integrates the
Neumann expansion `LinearPMap.neg_resolvent_neg_eq_sum_add`. -/
theorem integral_Ioc_rpow_neg_smul_neg_resolvent (K : ℕ) {σ : ℝ} (hσ1 : σ < 1) {T : ℝ}
    (hT : 0 ≤ T) :
    ∫ t in Ioc 0 T, t ^ (-σ) • -A.resolvent (-(t : ℂ)) =
      ∑ k ∈ Finset.range K, ((-1) ^ k * T ^ ((k : ℝ) + 1 - σ) / ((k : ℝ) + 1 - σ)) •
          A.negPow hA h (k + 1) +
        A.negPow hA h K * ∫ t in Ioc 0 T, ((-t) ^ K * t ^ (-σ)) • -A.resolvent (-(t : ℂ)) := by
  have hF := integrableOn_Ioc_rpow_neg_smul_neg_resolvent hA h hpos hker hσ1 T
  -- The scalar coefficients: `(-t) ^ k t ^ (-σ) = (-1) ^ k t ^ (k - σ)` for `t > 0`.
  have hcoe (k : ℕ) {t : ℝ} (ht : 0 < t) :
      (-t) ^ k * t ^ (-σ) = (-1) ^ k * t ^ ((k : ℝ) - σ) := by
    rw [neg_pow, ← Real.rpow_natCast t k, mul_assoc, ← Real.rpow_add ht, sub_eq_add_neg]
  have hk (k : ℕ) : -1 < (k : ℝ) - σ := by have := k.cast_nonneg (α := ℝ); linarith
  have hcoef (k : ℕ) : IntegrableOn (fun t : ℝ ↦ (-t) ^ k * t ^ (-σ)) (Ioc 0 T) :=
    IntegrableOn.congr_fun (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1
      (intervalIntegral.intervalIntegrable_rpow' (hk k))).const_mul ((-1) ^ k))
      (fun t ht ↦ (hcoe k ht.1).symm) measurableSet_Ioc
  have hcoef_eq (k : ℕ) : ∫ t in Ioc 0 T, (-t) ^ k * t ^ (-σ) =
      (-1) ^ k * T ^ ((k : ℝ) + 1 - σ) / ((k : ℝ) + 1 - σ) := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hcoe k ht.1, integral_const_mul,
      ← intervalIntegral.integral_of_le hT, integral_rpow (Or.inl (hk k)),
      Real.zero_rpow (by linarith [hk k]), sub_add_eq_add_sub]
    ring
  -- The remainder `(-t) ^ K t ^ (-σ) (A + t)⁻¹` is integrable, as `|(-t) ^ K| ≤ T ^ K` there.
  have hrem : IntegrableOn (fun t : ℝ ↦ ((-t) ^ K * t ^ (-σ)) • -A.resolvent (-(t : ℂ)))
      (Ioc 0 T) := by
    refine IntegrableOn.congr_fun (hF.bdd_smul (T ^ K) (φ := fun t : ℝ ↦ (-t) ^ K) (by fun_prop)
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_)))
      (fun t _ ↦ by rw [Pi.smul_apply', smul_smul]) measurableSet_Ioc
    rw [norm_pow, norm_neg, Real.norm_of_nonneg ht.1.le]
    exact pow_le_pow_left₀ ht.1.le ht.2 K
  -- Integrate the Neumann expansion term by term.
  have hpt : ∀ t ∈ Ioc (0 : ℝ) T, t ^ (-σ) • -A.resolvent (-(t : ℂ)) =
      ∑ k ∈ Finset.range K, ((-t) ^ k * t ^ (-σ)) • A.negPow hA h (k + 1) +
        A.negPow hA h K * (((-t) ^ K * t ^ (-σ)) • -A.resolvent (-(t : ℂ))) := by
    intro t ht
    conv_lhs => rw [neg_resolvent_neg_eq_sum_add (hA := hA) (h := h) hpos hker K ht.1.le]
    rw [smul_add, Finset.smul_sum, smul_smul, mul_smul_comm, mul_comm (t ^ (-σ))]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]
  have hsum (k : ℕ) : IntegrableOn
      (fun t : ℝ ↦ ((-t) ^ k * t ^ (-σ)) • A.negPow hA h (k + 1)) (Ioc 0 T) :=
    (hcoef k).smul_const _
  have hcomm := (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (A.negPow hA h K)).integral_comp_comm hrem
  simp only [ContinuousLinearMap.mul_apply'] at hcomm
  rw [setIntegral_congr_fun measurableSet_Ioc hpt,
    integral_add (integrable_finsetSum _ fun k _ ↦ hsum k) (hrem.const_mul _),
    integral_finsetSum _ fun k _ ↦ hsum k, hcomm]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_smul_const, hcoef_eq k]

omit hpos hker in
/-- For the threshold `T = 0` the combination `∑_{k < K} c_k A^{-(k + 1)}` of
`LinearPMap.integral_Ioc_rpow_neg_smul_neg_resolvent` vanishes: for `σ < 1` every coefficient
`c_k = (-1) ^ k 0 ^ (k + 1 - σ) / (k + 1 - σ)` is `0`. -/
theorem sum_range_zero_rpow_smul_negPow_eq_zero (K : ℕ) {σ : ℝ} (hσ1 : σ < 1) :
    ∑ k ∈ Finset.range K, ((-1) ^ k * (0 : ℝ) ^ ((k : ℝ) + 1 - σ) / ((k : ℝ) + 1 - σ)) •
      A.negPow hA h (k + 1) = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have : (0 : ℝ) < k + 1 - σ := by have := k.cast_nonneg (α := ℝ); linarith
  rw [Real.zero_rpow this.ne', mul_zero, zero_div, zero_smul]

/-- Approximate resolvents of `A + t` given for `t > T`, completed by the resolvent itself for
`0 < t ≤ T`, with remainder `0` there, are approximate resolvents for every `t > 0`. -/
private theorem apply_add_smul_eq_of_forall_gt (s : ℝ≥0) {T : ℝ} {B R : ℝ → H →L[ℂ] H}
    (hBR : ∀ t > T, ∀ f, ∃ hf : B t f ∈ A.domain,
      A ⟨B t f, hf⟩ + (t : ℂ) • B t f = f + A.negPow hA h s (R t f)) :
    ∀ t > 0, ∀ f, ∃ hf : (if T < t then B t else -A.resolvent (-(t : ℂ))) f ∈ A.domain,
      A ⟨_, hf⟩ + (t : ℂ) • (if T < t then B t else -A.resolvent (-(t : ℂ))) f =
        f + A.negPow hA h s ((Ioi T).indicator R t f) := by
  intro t ht f
  by_cases htT : T < t
  · simpa only [htT, ↓reduceIte, indicator_of_mem (show t ∈ Ioi T from htT)] using hBR t htT f
  have hmem := neg_ofReal_mem_continuousResolventSet hA h hpos hker ht.le
  simp only [htT, ↓reduceIte, _root_.neg_apply]
  refine ⟨A.domain.neg_mem (resolvent_mem_domain hmem f), ?_⟩
  have hA' : A ⟨-A.resolvent (-(t : ℂ)) f, A.domain.neg_mem (resolvent_mem_domain hmem f)⟩ =
      -A ⟨A.resolvent (-(t : ℂ)) f, resolvent_mem_domain hmem f⟩ := by
    rw [← A.map_neg]
    congr 1
  rw [hA', apply_resolvent hmem, indicator_of_notMem (show t ∉ Ioi T from htT), _root_.zero_apply,
    (A.negPow hA h s).map_zero, add_zero]
  module

/-- **Negative powers from approximate resolvents for large spectral parameters.** Let `A` be a
strictly positive operator with compact resolvent, `0 < σ < 1`, `T ≥ 0` and `s ≤ K` with `K`
natural. Suppose that only for `t > T` the bounded operator `B t` inverts `A + t` up to a remainder
gaining `s` orders, `(A + t) B t = 1 + A^{-s} R t`, with `R` a.e. strongly measurable and
essentially bounded on `(T, ∞)`. Then

`A^{-σ} = (sin (π σ) / π) (∫_T^∞ t ^ (-σ) B t dt + ∑_{k < K} c_k A^{-(k + 1)}) - A^{-s} S`

for a bounded `S`, with `c_k = (-1) ^ k T ^ (k + 1 - σ) / (k + 1 - σ)`. The resolvent integral is
split at `T`: above `T` the approximate resolvents replace `(A + t)⁻¹` as in
`LinearPMap.exists_negPow_eq_integral_sub_negPow_mul`, and below `T` the resolvent integral is the
combination of integer powers of `LinearPMap.integral_Ioc_rpow_neg_smul_neg_resolvent`, up to
`A^{-K}` times a bounded operator.

This is how a resolvent parametrix that is only available for large spectral parameters `λ = -t`,
as in the weakly parametric calculus of a positive elliptic operator of any order, describes
`A^{-σ}`: the small parameters contribute the integer powers `A^{-(k + 1)}`. For `T = 0` the
coefficients `c_k` vanish. -/
theorem exists_negPow_eq_integral_Ioi_add_sum_sub_negPow_mul (s : ℝ≥0) {K : ℕ} (hsK : s ≤ K)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) {T : ℝ} (hT : 0 ≤ T) {B R : ℝ → H →L[ℂ] H}
    (hBR : ∀ t > T, ∀ f, ∃ hf : B t f ∈ A.domain,
      A ⟨B t f, hf⟩ + (t : ℂ) • B t f = f + A.negPow hA h s (R t f))
    (hRm : AEStronglyMeasurable R (volume.restrict (Ioi T))) {C : ℝ}
    (hRC : ∀ᵐ t ∂volume.restrict (Ioi T), ‖R t‖ ≤ C) :
    ∃ S : H →L[ℂ] H, A.negPow hA h σ = (Real.sin (Real.pi * σ) / Real.pi) •
      ((∫ t in Ioi T, t ^ (-(σ : ℝ)) • B t) +
        ∑ k ∈ Finset.range K, ((-1) ^ k * T ^ ((k : ℝ) + 1 - σ) / ((k : ℝ) + 1 - σ)) •
          A.negPow hA h (k + 1)) - A.negPow hA h s * S := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hσ1' : (σ : ℝ) < 1 := NNReal.coe_lt_one.2 hσ1
  -- Up to `T`, take the resolvent itself as approximate resolvent, with remainder `0`.
  have hBR' := apply_add_smul_eq_of_forall_gt (hA := hA) (h := h) hpos hker s hBR
  set B' : ℝ → H →L[ℂ] H := fun t ↦ if T < t then B t else -A.resolvent (-(t : ℂ))
  set R' : ℝ → H →L[ℂ] H := (Ioi T).indicator R with hR'
  have hRm' : AEStronglyMeasurable R' (volume.restrict (Ioi 0)) := by
    rw [hR', aestronglyMeasurable_indicator_iff measurableSet_Ioi, Measure.restrict_restrict
      measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_left.2 hT]
    exact hRm
  have hRC' : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖R' t‖ ≤ max C 0 := by
    refine ae_restrict_of_ae (((ae_restrict_iff' measurableSet_Ioi).1 hRC).mono fun t ht ↦ ?_)
    by_cases htT : t ∈ Ioi T
    · rw [hR', indicator_of_mem htT]
      exact (ht htT).trans (le_max_left _ _)
    · rw [hR', indicator_of_notMem htT, norm_zero]
      exact le_max_right _ _
  obtain ⟨S, hS⟩ := exists_negPow_eq_integral_sub_negPow_mul hpos hker s hσ hσ1 hBR' hRm' hRC'
  -- Split the integral at `T`.
  have hint := integrableOn_rpow_neg_smul_of_apply_add_smul_eq hA h hpos hker hσ' hσ1'
    (R := fun t ↦ A.negPow hA h s * R' t) hBR' (aestronglyMeasurable_const.mul hRm')
    (C := ‖A.negPow hA h s‖ * max C 0) (hRC'.mono fun t ht ↦ (norm_mul_le _ _).trans (by gcongr))
  have hsplit : ∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) • B' t =
      (∫ t in Ioc 0 T, t ^ (-(σ : ℝ)) • -A.resolvent (-(t : ℂ))) +
        ∫ t in Ioi T, t ^ (-(σ : ℝ)) • B t := by
    rw [← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hT))]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      simp only [not_lt.2 ht.2, ↓reduceIte]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : T < t) ↦ ?_
      simp only [ht, ↓reduceIte]
  set J := ∫ t in Ioc 0 T, ((-t) ^ K * t ^ (-(σ : ℝ))) • -A.resolvent (-(t : ℂ))
  have hK : A.negPow hA h K = A.negPow hA h s * A.negPow hA h (K - s) := by
    rw [← negPow_add hpos, add_tsub_cancel_of_le hsK]
  refine ⟨S - (Real.sin (Real.pi * σ) / Real.pi) • (A.negPow hA h (K - s) * J), ?_⟩
  rw [hS, hsplit,
    integral_Ioc_rpow_neg_smul_neg_resolvent (hA := hA) (h := h) hpos hker K hσ1' hT, hK,
    mul_sub, mul_smul_comm, ← mul_assoc]
  module

/-- **Negative powers from approximate resolvents for large spectral parameters, with remainders
in a space carried by `A^{-s}`.** In the setting of
`LinearPMap.exists_negPow_eq_integral_Ioi_add_sum_sub_negPow_mul`, let `A^{-s}`, read in `H`
through a bounded map `ι : X → H`, be an isomorphism `L : H ≃ X`. If for `t > T` the remainders
take values in `X`, `(A + t) B t = 1 + ι R t` with `R t : H → X` a.e. strongly measurable and
essentially bounded on `(T, ∞)`, then there is a bounded `S : H → X` with

`A^{-σ} = (sin (π σ) / π) (∫_T^∞ t ^ (-σ) B t dt + ∑_{k < K} c_k A^{-(k + 1)}) - ι S`,

`c_k = (-1) ^ k T ^ (k + 1 - σ) / (k + 1 - σ)`. For an elliptic operator of order `m`, `X` is the
Sobolev space `H^{s m}` and `ι` its inclusion into `L²`. -/
theorem exists_negPow_eq_integral_Ioi_add_sum_sub_comp_of_negPow_eq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (s : ℝ≥0) {K : ℕ} (hsK : s ≤ K) {σ : ℝ≥0}
    (hσ : 0 < σ) (hσ1 : σ < 1) {T : ℝ} (hT : 0 ≤ T) (ι : X →L[ℂ] H) (L : H ≃L[ℂ] X)
    (hL : ∀ f, ι (L f) = A.negPow hA h s f) {B : ℝ → H →L[ℂ] H} {R : ℝ → H →L[ℂ] X}
    (hBR : ∀ t > T, ∀ f, ∃ hf : B t f ∈ A.domain,
      A ⟨B t f, hf⟩ + (t : ℂ) • B t f = f + ι (R t f))
    (hRm : AEStronglyMeasurable R (volume.restrict (Ioi T))) {C : ℝ}
    (hRC : ∀ᵐ t ∂volume.restrict (Ioi T), ‖R t‖ ≤ C) :
    ∃ S : H →L[ℂ] X, A.negPow hA h σ = (Real.sin (Real.pi * σ) / Real.pi) •
      ((∫ t in Ioi T, t ^ (-(σ : ℝ)) • B t) +
        ∑ k ∈ Finset.range K, ((-1) ^ k * T ^ ((k : ℝ) + 1 - σ) / ((k : ℝ) + 1 - σ)) •
          A.negPow hA h (k + 1)) - ι ∘L S := by
  -- `ι R t = A^{-s} L⁻¹ R t`, the form of `exists_negPow_eq_integral_Ioi_add_sum_sub_negPow_mul`.
  set L' : X →L[ℂ] H := L.symm.toContinuousLinearMap
  obtain ⟨S, hS⟩ := exists_negPow_eq_integral_Ioi_add_sum_sub_negPow_mul hpos hker s hsK hσ hσ1
    hT (R := fun t ↦ L'.comp (R t)) (fun t ht f ↦ by simpa [L', ← hL] using hBR t ht f)
    ((ContinuousLinearMap.compL ℂ _ _ _ L').continuous.comp_aestronglyMeasurable hRm)
    (C := ‖L'‖ * C) (hRC.mono fun t ht ↦ (L'.opNorm_comp_le _).trans (by gcongr))
  refine ⟨(L : H →L[ℂ] X).comp S, ?_⟩
  rw [hS]
  congr 1
  ext f : 1
  simp [hL]

/-- **Negative powers from continuous approximate resolvents for large spectral parameters.** The
form of `LinearPMap.exists_negPow_eq_integral_Ioi_add_sum_sub_comp_of_negPow_eq` for remainders
`R t : H → X` that depend continuously on `t > T` and are bounded uniformly there, as the
remainders of a continuous family of resolvent parametrices are. -/
theorem exists_negPow_eq_integral_Ioi_add_sum_sub_comp_of_continuousOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (s : ℝ≥0) {K : ℕ} (hsK : s ≤ K) {σ : ℝ≥0}
    (hσ : 0 < σ) (hσ1 : σ < 1) {T : ℝ} (hT : 0 ≤ T) (ι : X →L[ℂ] H) (L : H ≃L[ℂ] X)
    (hL : ∀ f, ι (L f) = A.negPow hA h s f) {B : ℝ → H →L[ℂ] H} {R : ℝ → H →L[ℂ] X}
    (hBR : ∀ t > T, ∀ f, ∃ hf : B t f ∈ A.domain,
      A ⟨B t f, hf⟩ + (t : ℂ) • B t f = f + ι (R t f))
    (hRc : ContinuousOn R (Ioi T)) {C : ℝ} (hRC : ∀ t > T, ‖R t‖ ≤ C) :
    ∃ S : H →L[ℂ] X, A.negPow hA h σ = (Real.sin (Real.pi * σ) / Real.pi) •
      ((∫ t in Ioi T, t ^ (-(σ : ℝ)) • B t) +
        ∑ k ∈ Finset.range K, ((-1) ^ k * T ^ ((k : ℝ) + 1 - σ) / ((k : ℝ) + 1 - σ)) •
          A.negPow hA h (k + 1)) - ι ∘L S :=
  exists_negPow_eq_integral_Ioi_add_sum_sub_comp_of_negPow_eq hpos hker s hsK hσ hσ1 hT ι L hL hBR
    (hRc.aestronglyMeasurable measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi hRC)

/-- **Negative powers from approximate resolvents with remainders in a space carried by
`A^{-s}`.** In the setting of `LinearPMap.exists_negPow_eq_integral_sub_negPow_mul`, let `A^{-s}`,
read in `H` through a bounded map `ι : X → H`, be an isomorphism `L : H ≃ X`. If the remainders
take values in `X`, `(A + t) B t = 1 + ι R t` with `R t : H → X` a.e. strongly measurable and
essentially bounded on `(0, ∞)`, then there is a bounded `S : H → X` with

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) B t dt - ι S`.

For an elliptic operator of order `m`, `X` is the Sobolev space `H^{s m}` and `ι` its inclusion
into `L²`. This is the case `T = 0` of
`LinearPMap.exists_negPow_eq_integral_Ioi_add_sum_sub_comp_of_negPow_eq`, where the integer powers
drop out. -/
theorem exists_negPow_eq_integral_sub_comp_of_negPow_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (s : ℝ≥0) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) (ι : X →L[ℂ] H)
    (L : H ≃L[ℂ] X) (hL : ∀ f, ι (L f) = A.negPow hA h s f) {B : ℝ → H →L[ℂ] H}
    {R : ℝ → H →L[ℂ] X}
    (hBR : ∀ t > 0, ∀ f, ∃ hf : B t f ∈ A.domain,
      A ⟨B t f, hf⟩ + (t : ℂ) • B t f = f + ι (R t f))
    (hRm : AEStronglyMeasurable R (volume.restrict (Ioi 0))) {C : ℝ}
    (hRC : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖R t‖ ≤ C) :
    ∃ S : H →L[ℂ] X, A.negPow hA h σ = (Real.sin (Real.pi * σ) / Real.pi) •
      (∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) • B t) - ι ∘L S := by
  obtain ⟨S, hS⟩ := exists_negPow_eq_integral_Ioi_add_sum_sub_comp_of_negPow_eq hpos hker s
    (Nat.le_ceil s) hσ hσ1 le_rfl ι L hL hBR hRm hRC
  rw [sum_range_zero_rpow_smul_negPow_eq_zero ⌈s⌉₊ (NNReal.coe_lt_one.2 hσ1), add_zero] at hS
  exact ⟨S, hS⟩

/-- **Negative powers from continuous approximate resolvents.** The form of
`LinearPMap.exists_negPow_eq_integral_sub_comp_of_negPow_eq` for remainders `R t : H → X` that
depend continuously on `t > 0` and are bounded uniformly there, as the remainders of a continuous
family of resolvent parametrices are. -/
theorem exists_negPow_eq_integral_sub_comp_of_continuousOn {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (s : ℝ≥0) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) (ι : X →L[ℂ] H)
    (L : H ≃L[ℂ] X) (hL : ∀ f, ι (L f) = A.negPow hA h s f) {B : ℝ → H →L[ℂ] H}
    {R : ℝ → H →L[ℂ] X}
    (hBR : ∀ t > 0, ∀ f, ∃ hf : B t f ∈ A.domain,
      A ⟨B t f, hf⟩ + (t : ℂ) • B t f = f + ι (R t f))
    (hRc : ContinuousOn R (Ioi 0)) {C : ℝ} (hRC : ∀ t > 0, ‖R t‖ ≤ C) :
    ∃ S : H →L[ℂ] X, A.negPow hA h σ = (Real.sin (Real.pi * σ) / Real.pi) •
      (∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) • B t) - ι ∘L S :=
  exists_negPow_eq_integral_sub_comp_of_negPow_eq hpos hker s hσ hσ1 ι L hL hBR
    (hRc.aestronglyMeasurable measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi hRC)

end ApproximateResolvent

/-! ### Intertwining operators -/

section Intertwines

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {hA h} {B : K →ₗ.[ℂ] K} {hB : IsSelfAdjoint B} {h' : B.HasCompactResolvent} {X : H →L[ℂ] K}

/-- **Intertwiners of Green powers.** Suppose `X A ⊆ B X` for self-adjoint operators with
compact resolvent. If both Green operators are nonnegative then `X G_A^s = G_B^s X` for
every real `s ≥ 0`, even with nontrivial kernels. If neither is nonnegative, both powers
are zero by convention and the same identity holds. -/
theorem Intertwines.comp_negPow (hX : A.Intertwines B X)
    (hG : 0 ≤ A.greenOperator hA h ↔ 0 ≤ B.greenOperator hB h') (s : ℝ≥0) :
    X ∘L A.negPow hA h s = B.negPow hB h' s ∘L X := by
  by_cases hGA : 0 ≤ A.greenOperator hA h
  case neg =>
    rw [negPow_eq_zero_of_not_nonneg hGA, negPow_eq_zero_of_not_nonneg (mt hG.mpr hGA),
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  have hGB := hG.mp hGA
  have hXG : X ∘L A.greenOperator hA h = B.greenOperator hB h' ∘L X := hX.comp_greenOperator
  rw [negPow_def, negPow_def, CFC.rpow_eq_cfc_real hGA, CFC.rpow_eq_cfc_real hGB,
    cfc_real_eq_complex _ hGA.isSelfAdjoint, cfc_real_eq_complex _ hGB.isSelfAdjoint]
  exact X.comp_cfc_eq_cfc_comp hXG
    (by rwa [hGA.isSelfAdjoint.star_eq, hGB.isSelfAdjoint.star_eq]) _

/-- **Intertwiners of positive powers.** Under the hypotheses of
`LinearPMap.Intertwines.comp_negPow`, suppose that the two Green powers at `s` are both injective
or both noninjective. Then `X` maps the reduced domain of `A^s` into that of `B^s` and intertwines
the graph inverses there. For strictly positive operators the powers are always injective.
In the noninjective case the graph inverses both act as zero on their domains. -/
theorem Intertwines.posPow (hX : A.Intertwines B X)
    (hG : 0 ≤ A.greenOperator hA h ↔ 0 ≤ B.greenOperator hB h') (s : ℝ≥0)
    (hinj : Function.Injective (A.negPow hA h s) ↔ Function.Injective (B.negPow hB h' s)) :
    (A.posPow hA h s).Intertwines (B.posPow hB h' s) X := by
  have hneg := (ContinuousLinearMap.intertwines_toPMap_top_iff _ _ _).mpr (hX.comp_negPow hG s)
  unfold LinearPMap.posPow
  apply hneg.inverse
  rw [LinearMap.toPMap_ker, LinearMap.toPMap_ker, top_inf_eq, top_inf_eq,
    LinearMap.ker_eq_bot, LinearMap.ker_eq_bot]
  exact hinj

end Intertwines

/-! ### Operators commuting with `A` -/

section Commute

variable {hA h} {U : H →L[ℂ] H} (hUdom : ∀ u ∈ A.domain, U u ∈ A.domain)
  (hUA : ∀ u : A.domain, A ⟨U u, hUdom u u.property⟩ = U (A u))
include hUA

/-- **Equivariance of the negative powers.** A bounded operator preserving the domain of
a self-adjoint operator `A` with compact resolvent and commuting with `A` there commutes with
every Green power `A^{-s}`, even when `A` has nontrivial kernel. -/
theorem commute_negPow (s : ℝ≥0) : Commute (A.negPow hA h s) U :=
  (Intertwines.comp_negPow ⟨fun u ↦ hUdom u u.property, fun u ↦ (hUA u).symm⟩ Iff.rfl s).symm

/-- **Equivariance of the positive powers.** A bounded operator `U` preserving the domain of
a self-adjoint operator `A` with compact resolvent and commuting with `A` there preserves the
reduced domain of every positive power and commutes with its action. This uses the graph
inverse convention of `LinearPMap.posPow`, including for noninjective Green powers. -/
theorem posPow_apply_of_commute (s : ℝ≥0) (u : (A.posPow hA h s).domain) :
    ∃ hu : U u ∈ (A.posPow hA h s).domain,
      A.posPow hA h s ⟨U u, hu⟩ = U (A.posPow hA h s u) := by
  have hX : (A.posPow hA h s).Intertwines (A.posPow hA h s) U :=
    Intertwines.posPow ⟨fun u ↦ hUdom u u.property, fun u ↦ (hUA u).symm⟩ Iff.rfl s Iff.rfl
  exact ⟨hX.mem_domain u, (hX.apply_eq u).symm⟩

end Commute

end LinearPMap
