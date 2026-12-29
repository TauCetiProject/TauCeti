/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Parametrix

/-!
# The Balakrishnan integrals of the truncated parametrices of an expansion

Let `p` be a symbol of order `d` with values in the operators on a complex Hilbert space,
parameter-elliptic on a set `R` of reciprocal spectral parameters `r = 1 / λ` containing the open
negative real axis and homogeneous of degree `d` above a radius `ρ`, and let `aₗ` be symbols of
orders `d - (l + 1)`, homogeneous of these degrees above `ρ`, so that `p + a₀ + a₁ + ⋯` is the
expansion of a classical symbol around its principal part. Seeley's construction of the negative
power `A^{-σ}`, `0 < σ < 1`, of a positive elliptic operator `A` with this symbol integrates
parametrices of the normalized resolvent `(1 - r A)⁻¹` along the negative real axis, by
Balakrishnan's formula (`TauCeti.WeakParameterSymbol.balakrishnanIntegral`). The parametrices
that enter operator identities with remainders of finite order are the truncations
`Bₙ = ∑_{j < N} qⱼ` of the formal right or left parametrix of the expansion
`1 - r (p + a₀ + a₁ + ⋯)`
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`,
`TauCeti.WeakParameterSymbol.expansionLeftNormalizedResolventParametrix`), which invert
`1 - r (p + a₀ + ⋯ + a_{K-2} + e)` up to order `-min N K`
(`exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add` in the
namespace `TauCeti.WeakParameterSymbol`).

This file shows that their Balakrishnan integrals are classical up to any order, with one classical
symbol serving all truncations:

* **The symbol of the negative power.** There is a classical symbol `c` of order `-d σ` such that
  for every `N` the Balakrishnan integral of `Bₙ` is `c` up to a symbol of order `-N - d σ`. The
  homogeneous terms of `c` are the integrals of the `qⱼ` at large frequencies, and its principal
  symbol at nonzero frequencies of norm at least `ρ` is the integral of the normalized resolvent
  `(1 - r p)⁻¹`, which is `p(x, ξ) ^ (-σ)` where `p(x, ξ)` is strictly positive
  (`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`), and
  `T A ^ (-σ) T⁻¹` where `p(x, ξ) = T A T⁻¹` for a strictly positive `A` read through an
  isomorphism `T` of Hilbert spaces
  (`coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow` in the
  namespace `TauCeti.WeakParameterSymbol`).
* **Cut off in the position.** For a smooth real function `ψ` of the position, the Balakrishnan
  integral of `ψ Bₙ` is, up to a symbol of order `-N - d σ` vanishing where `ψ = 0`, one classical
  symbol of order `-d σ` that vanishes where `ψ = 0` and whose principal symbol is `ψ` times the
  integral of the normalized resolvent. These are the symbols whose quantizations, between the
  cutoffs of a chart, make up the integral of the patched resolvent parametrices of an operator on
  a manifold.

The lower-order terms `aₗ` enter only through the recursion of the `qⱼ`, which keeps them
quasi-homogeneous (`isQuasiHomogeneousAbove_expansionRightNormalizedResolventTerms` in the
namespace `TauCeti.WeakParameterSymbol`), so that `p` alone has to be parameter-elliptic. Both
statements are instances of the general results for truncations of terms that decay in the
parameter and are quasi-homogeneous
(`TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub`,
`exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub` in the namespace
`TauCeti.WeakParameterSymbol`).

## Main results

* `exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionRight` and
  `exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionLeft`, in the namespace
  `TauCeti.WeakParameterSymbol`: one classical symbol of order `-d σ` is the Balakrishnan integral
  of every truncated right (left) parametrix of the expansion up to order `-N - d σ`.
* `exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight` and
  `exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionLeft`, in the
  namespace `TauCeti.WeakParameterSymbol`: the same for the truncations cut off by a smooth function
  of the position.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §§9–11.
-/

public section

noncomputable section

open scoped ContDiff

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {d σ ρ : ℝ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [CompleteSpace V]
  (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)
  {p : Symbol n V V d} (hp : p.IsParameterElliptic R)
  {a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))}

/-! ### The right parametrix -/

/-- **The Balakrishnan integrals of the truncated right parametrices of an expansion are classical
up to any order.** Let `p` be parameter-elliptic on a set of reciprocal parameters containing the
open negative real axis and homogeneous of degree `d` above `ρ`, let each `aₗ` be homogeneous of
degree `d - (l + 1)` above `ρ`, and let `0 < σ < 1`. There is a classical symbol `c` of order
`-d σ` such that for every `N` the Balakrishnan integral of the truncation `Bₙ = ∑_{j < N} qⱼ` of
the formal right parametrix of `1 - r (p + a₀ + a₁ + ⋯)` is `c` minus a symbol of order `-N - d σ`.
The homogeneous term of `c` of degree `-d σ - j` is the integral of `qⱼ` at frequencies of norm at
least any radius larger than `ρ`, and its principal symbol at nonzero frequencies of norm at least
`ρ` is the integral of the normalized resolvent of `p`: `p(x, ξ) ^ (-σ)` where `p(x, ξ)` is strictly
positive. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionRight
    (hpd : p.IsHomogeneousAbove d ρ)
    (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (c.term j).coefficient (x, ξ) = (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_expansionRightNormalizedResolventTerms hp a j)).coefficient (x, ξ)) ∧
      (∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ)) ∧
      ∀ N : ℕ, ∃ e : Symbol n V V (-N - d * σ),
        balakrishnanIntegral hR hσ0 hσ1
            (hasParameterDecay_expansionRightNormalizedResolventParametrix (hp := hp) (a := a) N) =
          c.toSymbol - Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) N]) e :=
  exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub hR hσ0 hσ1 hp
    (hasParameterDecay_expansionRightNormalizedResolventTerms hp a)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_expansionRightNormalizedResolventTerms hpd had hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_expansionRightNormalizedResolventTerms_zero q r) hpd
    hasParameterDecay_expansionRightNormalizedResolventParametrix
    coefficient_expansionRightNormalizedResolventParametrix

/-- **The truncated right parametrices of an expansion, cut off in the position.** In the setting
of `exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionRight` (namespace
`TauCeti.WeakParameterSymbol`), let `ψ` be a smooth real function of the position. There is a
classical symbol `c` of order `-d σ`, vanishing at the positions where `ψ = 0`, whose principal
symbol at nonzero frequencies of norm at least `ρ` is `ψ(x)` times the integral of the normalized
resolvent of `p`, such that for every `N` the Balakrishnan integral of `ψ Bₙ`, `ψ` times the
truncation `Bₙ = ∑_{j < N} qⱼ` of the formal right parametrix of `1 - r (p + a₀ + a₁ + ⋯)`, is `c`
minus a symbol of order `-N - d σ` vanishing where `ψ = 0`. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight
    (hpd : p.IsHomogeneousAbove d ρ)
    (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      (∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) = ψ x •
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ)) ∧
      (∀ x, ψ x = 0 → ∀ ξ, c.toSymbol.coefficient (x, ξ) = 0) ∧
      ∀ N : ℕ, ∃ e : Symbol n V V (-N - d * σ),
        (∀ x, ψ x = 0 → ∀ ξ, e.coefficient (x, ξ) = 0) ∧
        (balakrishnanIntegral hR hσ0 hσ1 (HasParameterDecay.comp_right
          (ofSymbol (Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
            (hψ.smul contDiff_const)))
          (hasParameterDecay_expansionRightNormalizedResolventParametrix (hp := hp) (a := a)
            N))).coefficient =
          c.toSymbol.coefficient - e.coefficient :=
  exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub hR hσ0 hσ1 hp
    (hasParameterDecay_expansionRightNormalizedResolventTerms hp a)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_expansionRightNormalizedResolventTerms hpd had hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_expansionRightNormalizedResolventTerms_zero q r) hpd
    hasParameterDecay_expansionRightNormalizedResolventParametrix
    coefficient_expansionRightNormalizedResolventParametrix hψ

/-! ### The left parametrix -/

/-- **The Balakrishnan integrals of the truncated left parametrices of an expansion are classical
up to any order.** The counterpart of
`exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionRight` (namespace
`TauCeti.WeakParameterSymbol`) for the truncations `Bₙ = ∑_{j < N} qⱼ` of the formal left
parametrix of `1 - r (p + a₀ + a₁ + ⋯)`: one classical symbol `c` of order `-d σ`, with homogeneous
terms the integrals of the `qⱼ` at large frequencies and principal symbol the integral of the
normalized resolvent of `p` at nonzero frequencies of norm at least `ρ`, is the Balakrishnan
integral of every `Bₙ` up to a symbol of order `-N - d σ`. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionLeft
    (hpd : p.IsHomogeneousAbove d ρ)
    (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (c.term j).coefficient (x, ξ) = (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_expansionLeftNormalizedResolventTerms hp a j)).coefficient (x, ξ)) ∧
      (∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ)) ∧
      ∀ N : ℕ, ∃ e : Symbol n V V (-N - d * σ),
        balakrishnanIntegral hR hσ0 hσ1
            (hasParameterDecay_expansionLeftNormalizedResolventParametrix (hp := hp) (a := a) N) =
          c.toSymbol - Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) N]) e :=
  exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub hR hσ0 hσ1 hp
    (hasParameterDecay_expansionLeftNormalizedResolventTerms hp a)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_expansionLeftNormalizedResolventTerms hpd had hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_expansionLeftNormalizedResolventTerms_zero q r) hpd
    hasParameterDecay_expansionLeftNormalizedResolventParametrix
    coefficient_expansionLeftNormalizedResolventParametrix

/-- **The truncated left parametrices of an expansion, cut off in the position.** The counterpart
of `exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight`
(namespace `TauCeti.WeakParameterSymbol`) for the truncations `Bₙ` of the formal left parametrix of
`1 - r (p + a₀ + a₁ + ⋯)`: for a smooth real function `ψ` of the position, one classical symbol `c`
of order `-d σ`, vanishing where `ψ = 0` and with principal symbol `ψ(x)` times the integral of the
normalized resolvent of `p` at nonzero frequencies of norm at least `ρ`, is the Balakrishnan
integral of every `ψ Bₙ` up to a symbol of order `-N - d σ` vanishing where `ψ = 0`. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionLeft
    (hpd : p.IsHomogeneousAbove d ρ)
    (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      (∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) = ψ x •
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ)) ∧
      (∀ x, ψ x = 0 → ∀ ξ, c.toSymbol.coefficient (x, ξ) = 0) ∧
      ∀ N : ℕ, ∃ e : Symbol n V V (-N - d * σ),
        (∀ x, ψ x = 0 → ∀ ξ, e.coefficient (x, ξ) = 0) ∧
        (balakrishnanIntegral hR hσ0 hσ1 (HasParameterDecay.comp_right
          (ofSymbol (Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
            (hψ.smul contDiff_const)))
          (hasParameterDecay_expansionLeftNormalizedResolventParametrix (hp := hp) (a := a)
            N))).coefficient =
          c.toSymbol.coefficient - e.coefficient :=
  exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub hR hσ0 hσ1 hp
    (hasParameterDecay_expansionLeftNormalizedResolventTerms hp a)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_expansionLeftNormalizedResolventTerms hpd had hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_expansionLeftNormalizedResolventTerms_zero q r) hpd
    hasParameterDecay_expansionLeftNormalizedResolventParametrix
    coefficient_expansionLeftNormalizedResolventParametrix hψ

end WeakParameterSymbol

end TauCeti
