/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Parametrix
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.OperatorParametrix
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.ParameterOrder.Basic

/-!
# The orders of the error of a parameter-elliptic parametrix

Let `p` be a symbol of order `d` which is parameter-elliptic on an open set `R` of reciprocal
spectral parameters `r = 1 / λ`, and let `B` be a right parametrix of `1 - r p` in the weakly
parametric calculus which decays in the parameter, such as the truncated parametrix
`Bₙ = ∑_{j < N} qⱼ` of an expansion `p + a₀ + a₁ + ⋯` with principal part `p`. Let `ψ`, `ψ₁` be
smooth cutoffs in the position, `ψ₁` compactly supported and equal to `1` near the support of `ψ`.
This file determines both orders of the error `E` in the symbol identity

`ψ ((1 - r p) # (ψ₁ B(r))) = ψ + E(r)`.

It is a weakly parameter-dependent symbol which vanishes at the positions outside the support of
`ψ`, and it lies in two of the classes `S^{m, δ}` of frequency order `m` and parameter order `δ`
(`TauCeti.weakParameterSymbols`): if the composition terms of `1 - r p` with `B` leave a remainder
`r σ(r)` with `σ` of frequency order `M`, then

`E ∈ S^{M, -1} ∩ S^{M - d, 0}`.

So `E` is `O(|λ| ^ (-1))` as a symbol of order `M`, and `O(1)`, uniformly in all of `R`, as a symbol
of order `M - d`: one parameter order is worth `d` frequency orders. For the truncated parametrix of
an expansion, `M = d - min N K` is as negative as desired.

If `ψ` has compact support, then the powers `Op(E(r)) ^ j` are quantizations of symbols in
`S^{j M, -j} ∩ S^{j (M - d), 0}` by `TauCeti.exists_quantizeUniformCLM_eq_pow`. These are the errors
of arbitrary polynomial decay in the spectral parameter which the partial sums of the Neumann series
of `1 + Op(E(r))` leave over.

## Main results

* `TauCeti.WeakParameterSymbol.exists_smul_coefficient_sharp_eq_smul_add_of_sum_sharpTerm_eq`: the
  error of any decaying right parametrix and its orders.
* `exists_smul_coefficient_sharp_expansionRightNormalizedResolventParametrix_eq_smul_add`, in the
  namespace `TauCeti.WeakParameterSymbol`: the same for the truncated right parametrix of an
  expansion.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), §2.
-/

public section

noncomputable section

open Finset Filter
open scoped ContDiff Topology

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [CompleteSpace V] {d : ℝ} {p : Symbol n V V d} {ψ ψ₁ : CoordinateSpace n → ℝ}

/-- **The orders of the error of a decaying right parametrix.** Let `B` be a weakly
parameter-dependent symbol of frequency order `0` whose first `K ≥ 1` composition terms with
`1 - r p` add up to the identity plus `r σ(r)`, for a weakly parameter-dependent symbol `σ` of
frequency order `M ≥ d - K`, where `B` and `σ` decay in the parameter
(`TauCeti.WeakParameterSymbol.HasParameterDecay`). Let `ψ`, `ψ₁` be smooth real functions of the
position, `ψ₁` compactly supported and equal to `1` near the support of `ψ`. Then for every `r ∈ R`
and every symbol `a` with coefficient `1 - r p`

`ψ (a # (ψ₁ B(r))) = ψ + E(r)`

with a weakly parameter-dependent symbol `E` of frequency order `M - d`, an element of
`S^{M - d, 0}`, which also lies in `S^{M, -1}` and vanishes at the positions outside the support of
`ψ`. -/
theorem exists_smul_coefficient_sharp_eq_smul_add_of_sum_sharpTerm_eq
    {B : WeakParameterSymbol n R V V d 0} (hB : B.HasParameterDecay) {K : ℕ} (hK : K ≠ 0) {M : ℝ}
    (hM : d - K ≤ M) {σ : WeakParameterSymbol n R V V d M} (hσd : σ.HasParameterDecay)
    (hσ : ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {a : Symbol n V V μ},
      a.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
      ∀ q : CoordinateSpace n × CoordinateSpace n,
        ∑ k ∈ range K, (a.sharpTerm (B.toSymbol hr) k).coefficient q =
          ContinuousLinearMap.id ℂ V + r • σ.coefficient q r)
    (hψ : ContDiff ℝ ∞ ψ) (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₁c : HasCompactSupport ψ₁)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ E : WeakParameterSymbol n R V V d (M - d),
      E.coefficient ∈ weakParameterSymbols n R V V d M (-1) ∧
      (∀ x ∉ tsupport ψ, ∀ ξ r, E.coefficient (x, ξ) r = 0) ∧
      ∀ {r : ℂ} (hr : r ∈ R) {μ : ℝ} {a : Symbol n V V μ},
        a.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
        ∀ (hc : (((ofSymbol (Symbol.ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V)
            (hψ₁.smul contDiff_const))).comp B).toSymbol hr).HasCompactSpatialSupport)
          (x ξ : CoordinateSpace n),
          (ψ x : ℂ) • (a.sharp _ hc).coefficient (x, ξ) =
            (ψ x : ℂ) • ContinuousLinearMap.id ℂ V + E.coefficient (x, ξ) r := by
  obtain ⟨τ, hτd, hτ⟩ :=
    exists_smul_coefficient_sharp_eq_of_sum_sharpTerm_eq hψ₁ B hK hM σ hσ hψ hψ₁c hψψ₁
  -- The decay witness `E = r ψ τ` of `ψ τ`.
  obtain ⟨E, hE⟩ := hasParameterDecay_iff.1 ((hτd hB hσd).comp_right (ofSymbol (Symbol.ofSpatial
    (n := n) (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const))))
  refine ⟨inclusion (by simp) le_rfl E, ?_, fun x hx ξ r ↦ ?_, fun {r} hr {μ a} ha hc x ξ ↦ ?_⟩
  · have h : E.coefficient ∈ weakParameterSymbols n R V V d (0 + M) ((-1 : ℤ) : ℝ) :=
      mem_weakParameterSymbols_intCast_iff.2 ⟨_, fun q r ↦ by rw [hE, neg_neg, zpow_one]⟩
    simpa using h
  · rw [coefficient_inclusion, hE,
      coefficient_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport hψ τ hx ξ r, smul_zero]
  · rw [hτ hr ha hc, smul_add, coefficient_inclusion, hE, ← coefficient_toSymbol _ hr,
      ← coefficient_toSymbol _ hr]
    simp [smul_comm r]

/-- **The orders of the error of the truncated right parametrix of an expansion.** Let `p` be
parameter-elliptic on `R`, let `aₗ` be symbols of orders `d - (l + 1)`, `N, K ≥ 1`, and `e` a symbol
of order `d - min N K`. Let `ψ`, `ψ₁` be smooth real functions of the position, `ψ₁` compactly
supported and equal to `1` near the support of `ψ`, and let `Bₙ` be the sum of the first `N` terms
of the formal right parametrix of the expansion `1 - r (p + a₀ + a₁ + ⋯)`. Then for every `r ∈ R`
and every symbol `c` with coefficient `1 - r (p + a₀ + ⋯ + a_{K-2} + e)`

`ψ (c # (ψ₁ Bₙ(r))) = ψ + E(r)`

with a weakly parameter-dependent symbol `E` which lies in `S^{-min N K, 0}` and in
`S^{d - min N K, -1}`, and vanishes at the positions outside the support of `ψ`. -/
theorem exists_smul_coefficient_sharp_expansionRightNormalizedResolventParametrix_eq_smul_add
    (hp : p.IsParameterElliptic R) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)))
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ)))
    (hψ : ContDiff ℝ ∞ ψ) (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₁c : HasCompactSupport ψ₁)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ E : WeakParameterSymbol n R V V d (-((min N K : ℕ) : ℝ)),
      E.coefficient ∈ weakParameterSymbols n R V V d (d - ((min N K : ℕ) : ℝ)) (-1) ∧
      (∀ x ∉ tsupport ψ, ∀ ξ r, E.coefficient (x, ξ) r = 0) ∧
      ∀ {r : ℂ} (hr : r ∈ R) {μ : ℝ} {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - r • (p.coefficient q +
          ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q)) →
        ∀ (hc : (((ofSymbol (Symbol.ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V)
            (hψ₁.smul contDiff_const))).comp (expansionRightNormalizedResolventParametrix p hp a
              N)).toSymbol hr).HasCompactSpatialSupport) (x ξ : CoordinateSpace n),
          (ψ x : ℂ) • (c.sharp _ hc).coefficient (x, ξ) =
            (ψ x : ℂ) • ContinuousLinearMap.id ℂ V + E.coefficient (x, ξ) r := by
  -- The symbol `X = p + a₀ + ⋯ + a_{K-2} + e` of order `d`.
  set X : Symbol n V V d :=
    p + ∑ l ∈ range (K - 1), Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) (a l) +
      Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) e
  have hX (q : CoordinateSpace n × CoordinateSpace n) : X.coefficient q =
      p.coefficient q + ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q := by
    simp [X, Symbol.coefficient_sum]
  obtain ⟨σ, hσd, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add
      (hp := hp) (a := a) hN hK e
  simp_rw [← hX] at hσ ⊢
  obtain ⟨E, hE, hE0, h⟩ := exists_smul_coefficient_sharp_eq_smul_add_of_sum_sharpTerm_eq
    (hasParameterDecay_expansionRightNormalizedResolventParametrix N) hK
    (sub_le_sub_left (by exact_mod_cast Nat.min_le_right N K) d) hσd hσ hψ hψ₁ hψ₁c hψψ₁
  exact ⟨inclusion (by simp) le_rfl E, by simpa using hE, by simpa using hE0,
    fun hr _ _ hc hcs x ξ ↦ by rw [h hr hc hcs, coefficient_inclusion]⟩

end WeakParameterSymbol

end TauCeti
