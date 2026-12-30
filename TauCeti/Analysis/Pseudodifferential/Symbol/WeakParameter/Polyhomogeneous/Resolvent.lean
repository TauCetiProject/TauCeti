/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Polyhomogeneous.Basic

/-!
# The resolvent parametrix is weakly polyhomogeneous

Let `p + a₀ + a₁ + ⋯` be the expansion of the symbol of an elliptic operator `A` of order `d`, with
`p` parameter-elliptic and homogeneous of degree `d` at large frequencies and `aₗ` homogeneous of
degree `d - (l + 1)` there. The formal right and left parametrices of `1 - r A`, `r = 1 / λ`
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventTerms`,
`TauCeti.WeakParameterSymbol.expansionLeftNormalizedResolventTerms`) have terms quasi-homogeneous of
degrees `-k`. So every symbol with one of these expansions is weakly polyhomogeneous of degree `0`
(`TauCeti.WeakParameterSymbol.IsPolyhomogeneous`). These are the symbols of the normalized resolvent
`(1 - r A)⁻¹` in a chart, and the reason for considering weakly homogeneous expansions.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [CompleteSpace V] {d ρ : ℝ} {p : Symbol n V V d} {hp : p.IsParameterElliptic R}
  {a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))}

/-- **The right parametrix of the normalized resolvent is weakly polyhomogeneous** of degree `0`,
for an expansion `p + a₀ + a₁ + ⋯` into homogeneous terms. -/
theorem isPolyhomogeneous_of_isAsymptoticSum_expansionRightNormalizedResolventTerms
    (hpd : p.IsHomogeneousAbove d ρ) (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ)
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsAsymptoticSum (expansionRightNormalizedResolventTerms p hp a)) :
    b.IsPolyhomogeneous 0 :=
  hb.isPolyhomogeneous (fun k ↦ by simp)
    (fun k ↦ (isQuasiHomogeneousAbove_expansionRightNormalizedResolventTerms hpd had
      (lt_add_one ρ) k).congr_degree (by simp)) rfl

/-- **The left parametrix of the normalized resolvent is weakly polyhomogeneous** of degree `0`,
for an expansion `p + a₀ + a₁ + ⋯` into homogeneous terms. -/
theorem isPolyhomogeneous_of_isAsymptoticSum_expansionLeftNormalizedResolventTerms
    (hpd : p.IsHomogeneousAbove d ρ) (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ)
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsAsymptoticSum (expansionLeftNormalizedResolventTerms p hp a)) :
    b.IsPolyhomogeneous 0 :=
  hb.isPolyhomogeneous (fun k ↦ by simp)
    (fun k ↦ (isQuasiHomogeneousAbove_expansionLeftNormalizedResolventTerms hpd had
      (lt_add_one ρ) k).congr_degree (by simp)) rfl

end WeakParameterSymbol

end TauCeti
