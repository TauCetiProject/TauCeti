/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Composition
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Parametrix
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Polyhomogeneous.Basic

/-!
# The composition of weakly polyhomogeneous symbols

The composition `b # a` of weakly parameter-dependent symbols
(`TauCeti.WeakParameterSymbol.sharp`) is the symbol of `Op(b(r)) ∘ Op(a(r))` at each reciprocal
spectral parameter `r = 1 / λ`. This file proves that it preserves the weakly homogeneous expansions
of Grubb and Seeley (`TauCeti.WeakParameterSymbol.IsPolyhomogeneous`): if `b ∼ ∑ᵢ sᵢ` and
`a ∼ ∑ⱼ tⱼ`, with `sᵢ` and `tⱼ` quasi-homogeneous of degrees `μ' - i` and `μ - j` under the
dilations `(ξ, r) ↦ (t ξ, t ^ (-d) r)` at large frequencies, then `b # a` has the expansion with the
terms

`∑_{i + j + l = k} ((-i)^l / l!) ∑_{|w| = l} ∂_ξ^w sᵢ ∘ ∂_x^w tⱼ`,

quasi-homogeneous of degrees `μ' + μ - k` (`TauCeti.WeakParameterSymbol.sharpTerms`,
`TauCeti.WeakParameterSymbol.IsAsymptoticSum.sharp`). Its leading term is the pointwise composition
`s₀ ∘ t₀` (`TauCeti.WeakParameterSymbol.coefficient_sharpTerms_zero`).

So both the frequency orders and the degrees add up under composition. For instance, let `p` be a
classical symbol of order `d` and `c(r) = r b(r)` a compactly supported symbol of frequency order
and degree `-d`, as for a localized parametrix `b` of `1 - r Op(p)`. Then the symbol `p # c` of
`r Op(p) ∘ Op(b(r))` is weakly polyhomogeneous of degree `0`.

Each of the `l` frequency derivatives in a term lowers the degree by `1`, and a derivative is
quasi-homogeneous only above a larger radius. The radius can nevertheless be taken to be the same
for all terms, since any radius larger than that of the `sᵢ` and `tⱼ` is enough, whatever the number
of derivatives.

## Main results

* `TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.sharpTerms`: the terms of the formal
  composition of two expansions are quasi-homogeneous.
* `TauCeti.WeakParameterSymbol.IsPolyhomogeneous.sharpTerm`: the terms `sharpTerm b a k` of the
  composition expansion of weakly polyhomogeneous symbols of degrees `μ'` and `μ` are weakly
  polyhomogeneous of degree `μ' + μ - k`.
* `TauCeti.WeakParameterSymbol.IsPolyhomogeneous.sharp`: the composition `b # a` is weakly
  polyhomogeneous of degree `μ' + μ`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), §2.
-/

public section

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W U : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U] {d m m' μ μ' ρ ρ' : ℝ}

/-- **Quasi-homogeneity of the formal composition.** If `sᵢ` and `tⱼ` are quasi-homogeneous of
degrees `μ' - i` and `μ - j` above the radius `ρ`, the term `cₖ` of `sharpTerms s t` is
quasi-homogeneous of degree `μ' + μ - k` above every larger radius `ρ'`. -/
theorem IsQuasiHomogeneousAbove.sharpTerms {s : ∀ i : ℕ, WeakParameterSymbol n R W U d (m' - i)}
    {t : ∀ j : ℕ, WeakParameterSymbol n R V W d (m - j)}
    (hs : ∀ i, (s i).IsQuasiHomogeneousAbove (μ' - i) ρ)
    (ht : ∀ j, (t j).IsQuasiHomogeneousAbove (μ - j) ρ) (hρ : ρ < ρ') (k : ℕ) :
    (sharpTerms s t k).IsQuasiHomogeneousAbove (μ' + μ - k) ρ' := by
  refine isQuasiHomogeneousAbove_iff.2 fun x ξ hξ r hr u hu hur ↦ ?_
  simp only [coefficient_sharpTerms, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · exact isQuasiHomogeneousAbove_iff.1 (((hs i).sharpTerm (ht j) hρ _).congr_degree
      (by rw [Nat.cast_sub h]; push_cast; ring)) x ξ hξ r hr u hu hur
  · rw [smul_zero]

/-- **The terms of the composition expansion of weakly polyhomogeneous symbols** of degrees `μ'` and
`μ` are weakly polyhomogeneous: `sharpTerm b a k` has degree `μ' + μ - k`. -/
theorem IsPolyhomogeneous.sharpTerm {b : WeakParameterSymbol n R W U d m'}
    {a : WeakParameterSymbol n R V W d m} (hb : b.IsPolyhomogeneous μ')
    (ha : a.IsPolyhomogeneous μ) (k : ℕ) : (b.sharpTerm a k).IsPolyhomogeneous (μ' + μ - k) := by
  obtain ⟨ρ', s, hs, hbs⟩ := isPolyhomogeneous_iff.1 hb
  obtain ⟨ρ, t, ht, hat⟩ := isPolyhomogeneous_iff.1 ha
  exact isPolyhomogeneous_iff.2 ⟨max ρ' ρ + 1, _, isQuasiHomogeneousAbove_diagonalTerms fun i j ↦
    ((((hs i).mono (le_max_left _ _)).sharpTerm ((ht j).mono (le_max_right _ _)) (lt_add_one _) k
      ).inclusion _).congr_degree (by ring), hbs.sharpTerm_diagonalTerms hat k⟩

/-- **The composition of weakly polyhomogeneous symbols is weakly polyhomogeneous.** If `b` and `a`
are weakly polyhomogeneous of degrees `μ'` and `μ`, and `a` has compact spatial support, then the
symbol `b # a` of the operators `Op(b(r)) ∘ Op(a(r))` is weakly polyhomogeneous of degree
`μ' + μ`. -/
theorem IsPolyhomogeneous.sharp {b : WeakParameterSymbol n R W U d m'}
    {a : WeakParameterSymbol n R V W d m} (hb : b.IsPolyhomogeneous μ')
    (ha : a.IsPolyhomogeneous μ) (hac : a.HasCompactSpatialSupport) :
    (b.sharp a hac).IsPolyhomogeneous (μ' + μ) := by
  obtain ⟨ρ', s, hs, hbs⟩ := isPolyhomogeneous_iff.1 hb
  obtain ⟨ρ, t, ht, hat⟩ := isPolyhomogeneous_iff.1 ha
  exact isPolyhomogeneous_iff.2 ⟨max ρ' ρ + 1, _,
    IsQuasiHomogeneousAbove.sharpTerms (fun i ↦ (hs i).mono (le_max_left _ _))
      (fun j ↦ (ht j).mono (le_max_right _ _)) (lt_add_one _), hbs.sharp hat hac⟩

end WeakParameterSymbol

end TauCeti
