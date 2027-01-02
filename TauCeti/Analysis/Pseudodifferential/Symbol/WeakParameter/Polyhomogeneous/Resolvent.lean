/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Parametrix
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Polyhomogeneous.Basic

/-!
# The resolvent parametrix is weakly polyhomogeneous

Let `p + a₀ + a₁ + ⋯` be the expansion of the symbol of an elliptic operator `A` of order `d`, with
`p` parameter-elliptic and homogeneous of degree `d` at large frequencies and `aₗ` homogeneous of
degree `d - (l + 1)` there. The formal right and left parametrices of `1 - r A`, `r = 1 / λ`
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventTerms`,
`TauCeti.WeakParameterSymbol.expansionLeftNormalizedResolventTerms`) have terms quasi-homogeneous of
degrees `-k`. So every symbol with one of these expansions is weakly polyhomogeneous of degree `0`
(`TauCeti.WeakParameterSymbol.IsPolyhomogeneous`). These are the symbols of parametrices of
`1 - r A` in a chart. The symbol `b` of a right parametrix can be chosen such that `r b` is weakly
polyhomogeneous of degree `-d`, with the corresponding orders of the remainders
(`exists_isPolyhomogeneous_sub_expansionRightNormalizedResolventParametrix_eq` in the namespace
`TauCeti.WeakParameterSymbol`). Their comparison with the normalized resolvent `(1 - r A)⁻¹` itself
is not made here.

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

/-- **The right parametrix of `1 - r A` is weakly polyhomogeneous** of degree `0`, for an
expansion `p + a₀ + a₁ + ⋯` into homogeneous terms. -/
theorem isPolyhomogeneous_of_isAsymptoticSum_expansionRightNormalizedResolventTerms
    (hpd : p.IsHomogeneousAbove d ρ) (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ)
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsAsymptoticSum (expansionRightNormalizedResolventTerms p hp a)) :
    b.IsPolyhomogeneous 0 :=
  hb.isPolyhomogeneous (fun k ↦ by simp)
    (fun k ↦ (isQuasiHomogeneousAbove_expansionRightNormalizedResolventTerms hpd had
      (lt_add_one ρ) k).congr_degree (by simp)) rfl

/-- **The left parametrix of `1 - r A` is weakly polyhomogeneous** of degree `0`, for an
expansion `p + a₀ + a₁ + ⋯` into homogeneous terms. -/
theorem isPolyhomogeneous_of_isAsymptoticSum_expansionLeftNormalizedResolventTerms
    (hpd : p.IsHomogeneousAbove d ρ) (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ)
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsAsymptoticSum (expansionLeftNormalizedResolventTerms p hp a)) :
    b.IsPolyhomogeneous 0 :=
  hb.isPolyhomogeneous (fun k ↦ by simp)
    (fun k ↦ (isQuasiHomogeneousAbove_expansionLeftNormalizedResolventTerms hpd had
      (lt_add_one ρ) k).congr_degree (by simp)) rfl

variable (hp) in
/-- **The full right parametrix of `1 - r A` and of the resolvent.** For an expansion
`p + a₀ + a₁ + ⋯` into homogeneous terms, there is a weakly polyhomogeneous symbol `b` of frequency
order and degree `0`, for which `b' = r b` is weakly polyhomogeneous of frequency order and degree
`-d`, such that for every `N` the difference `c` of `b` and the right parametrix truncated to `N`
terms (`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`) has frequency
order `-N`, and `r c` has frequency order `-d - N`. -/
theorem exists_isPolyhomogeneous_sub_expansionRightNormalizedResolventParametrix_eq
    (hpd : p.IsHomogeneousAbove d ρ)
    (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ) :
    ∃ (b : WeakParameterSymbol n R V V d 0) (b' : WeakParameterSymbol n R V V d (-d)),
      b.IsPolyhomogeneous 0 ∧ b'.IsPolyhomogeneous (-d) ∧
      (∀ q r, b'.coefficient q r = r • b.coefficient q r) ∧
      ∀ N : ℕ, ∃ (c : WeakParameterSymbol n R V V d (-N))
        (c' : WeakParameterSymbol n R V V d (-d - N)),
        b.coefficient - (expansionRightNormalizedResolventParametrix p hp a N).coefficient =
          c.coefficient ∧
        ∀ q r, c'.coefficient q r = r • c.coefficient q r := by
  -- The remainders `c N` of the decaying sum `b`, with `c' N = r c N`, and the terms `t k = r qₖ`.
  obtain ⟨b, hb⟩ :=
    exists_isDecayingAsymptoticSum_expansionRightNormalizedResolventTerms (hp := hp) (a := a)
  choose c hcd hc using isDecayingAsymptoticSum_iff.1 hb
  choose c' hc' using fun N ↦ hasParameterDecay_iff.1 (hcd N)
  choose t ht using fun k ↦
    hasParameterDecay_iff.1 (hasParameterDecay_expansionRightNormalizedResolventTerms hp a k)
  have hq k := (isQuasiHomogeneousAbove_expansionRightNormalizedResolventTerms (hp := hp) hpd had
    (lt_add_one ρ) k)
  have hb0 : b.coefficient = (c 0).coefficient := by simpa using hc 0
  have hb' : IsAsymptoticSum (m := fun k : ℕ ↦ -(k : ℝ) - d) (c' 0) t :=
    isAsymptoticSum_iff.2 fun N ↦ ⟨c' N, funext fun q ↦ funext fun r ↦ by
      simp [hc', ht, ← hb0, ← hc N, smul_sub, Finset.smul_sum]⟩
  exact ⟨inclusion (by simp) le_rfl b, inclusion (by simp) le_rfl (c' 0),
    (isPolyhomogeneous_of_isAsymptoticSum_expansionRightNormalizedResolventTerms hpd had
      hb.isAsymptoticSum).inclusion _,
    hb'.isPolyhomogeneous (fun k ↦ by linarith) (fun k ↦
      ((hq k).of_coefficient_eq_smul (ht k)).congr_degree (by ring)) (by simp),
    by simp [hc', hb0], fun N ↦ ⟨c N, inclusion (by linarith) le_rfl (c' N),
      by simpa using hc N, by simpa using hc' N⟩⟩

end WeakParameterSymbol

end TauCeti
