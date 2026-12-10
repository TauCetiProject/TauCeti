/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Parametrix
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.OperatorParametrix
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization

/-!
# The right parametrix of an expansion as an operator, in the weakly parametric calculus

Let `p` be a symbol of order `d`, parameter-elliptic on an open set `R` of reciprocal spectral
parameters `r = 1 / λ`, and `aₗ` symbols of orders `d - (l + 1)`, so that `p + a₀ + a₁ + ⋯` is an
expansion such as that of a classical symbol with principal part `p`. Seeley's construction of the
complex powers inverts only the leading term `1 - r p` and takes the lower-order terms into account
through the recursion of the formal parametrix of the expansion
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventTerms`). So only `p` has to be
parameter-elliptic, which a positive model of the principal symbol is on a whole sector
(`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add`), whereas the full
symbol may fail to be at low frequencies, as `‖ξ‖ ^ 2 - 5` does. The truncations
`Bₙ = ∑_{j < N} qⱼ` of that parametrix satisfy the symbol identity
`∑_{k < K} sharpTerm c Bₙ(r) k = 1 + r σ(r)` for every symbol `c` with coefficient
`1 - r (p + a₀ + ⋯ + a_{K-2} + e)`, where `e` has order `d - min N K`
(`exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add`, in the
namespace `TauCeti.WeakParameterSymbol`). This file turns it into an identity of operators.

Let `ψ` and `ψ₁` be smooth cutoffs in the position, `ψ₁` compactly supported and equal to `1` near
the support of `ψ`. Then there are symbols `τ(r)` of order `d - min N K`, `r ∈ R`, whose
seminorms are bounded uniformly in `r`, such that for every Schwartz function `u`, with
`w = ψ₁ · Op(Bₙ(r)) u`,

`ψ · Op(c) w = ψ · u + r Op(ψ τ(r)) u`

(`exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add`, in the
namespace `TauCeti.WeakParameterSymbol`). If moreover `ψ` has compact support, then the operators
`Op(ψ τ(r)) : H^s → H^{s + min N K - d}` are bounded uniformly in `r ∈ R`, for every `s`
(`exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add`, in the
same namespace). Since `r = 1 / λ`, the localized parametrix of the expansion thus inverts
`Op(c) = 1 - r Op(p + a₀ + ⋯ + a_{K-2} + e)` near the support of `ψ` up to an error of size
`O(‖λ‖⁻¹)` from `H^s` to `H^{s + min N K - d}`, at every `λ` with `1 / λ ∈ R`.

Both are instances of the operator identities for a weakly parametric symbol whose first `K`
composition terms with `1 - r X` add up to `1 + r σ(r)`
(`TauCeti.WeakParameterSymbol.exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`,
`TauCeti.WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq`),
applied to the symbol `X = p + a₀ + ⋯ + a_{K-2} + e` of order `d`. The remainder is
`τ(r) = σ(r) - R_K(X, ψ₁ Bₙ(r))`, where `R_K` is the remainder of the composition expansion after
`K` terms. These are the counterparts for expansions of the operator identities of the truncated
right parametrix of `1 - r p`
(`exists_smul_quantizeSchwartzValue_rightNormalizedResolventParametrix_eq_add` and
`exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add`, in the namespace
`TauCeti.WeakParameterSymbol`).

## Uniformity for large parameters

The remainder `r Op(ψ τ(r))` above is small for small `r`, but grows like `‖r‖` when `R` is
unbounded. Since only `p` has to be parameter-elliptic, `R` may contain all large reciprocal
parameters `r`, that is all spectral parameters `λ` near `0`, as the whole negative real axis
`λ = -t`, `t > 0`, of Balakrishnan's formula `A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) (A + t)⁻¹ dt`
requires. So this file also proves the operator identity with a remainder bounded **uniformly in
all of `R`**: there are symbols `τ(r)` of order `-min N K`, with every seminorm bounded uniformly
in `r ∈ R`, such that

`ψ · Op(c) w = ψ · u + Op(ψ τ(r)) u`

(`exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add_global`,
in the namespace `TauCeti.WeakParameterSymbol`), and for compactly supported `ψ` the operators
`Op(ψ τ(r)) : H^s → H^{s + min N K}` are bounded uniformly in `r ∈ R`
(`exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_global`,
in the same namespace).

Here the factor `r` is absorbed by the decay of the parametrix in the parameter
(`TauCeti.WeakParameterSymbol.HasParameterDecay`). The remainder `σ` of the symbol identity
decays, so `r σ(r) = ρ(r)` for a weakly parameter-dependent `ρ` of frequency order `-min N K`.
The remainder of the composition expansion `X # (ψ₁ Bₙ(r))` after `K` terms,
`X = p + a₀ + ⋯ + e`, enters multiplied by `r`. It is linear in its right factor, and
`r ψ₁ Bₙ(r)` is a weakly parameter-dependent symbol of frequency order `-d`, since `Bₙ` decays.
So `r R_K(X, ψ₁ Bₙ(r)) = R_K(X, r ψ₁ Bₙ(r))` is a symbol of order `-K` whose seminorms are bounded
uniformly in `r ∈ R`
(`TauCeti.WeakParameterSymbol.bddAbove_seminorm_sharpRemainder_toSymbol_right`).
The remainder is `τ(r) = ρ(r) - R_K(X, r ψ₁ Bₙ(r))`. The Balakrishnan integral of the full right
parametrix of the expansion is a classical symbol of order `-d σ`
(`exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionRight`, in the
namespace `TauCeti.WeakParameterSymbol`).

## Main results

* `exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add`: the
  right parametrix operator identity of an expansion, with uniformly bounded remainder symbols.
* `exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add`: for
  compactly supported `ψ`, the remainder operators are bounded `H^s → H^{s + min N K - d}`
  uniformly in `r ∈ R`.
* `exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add_global`:
  the same operator identity with a remainder `Op(ψ τ(r))` of order `-min N K`, without the factor
  `r`, bounded uniformly in all of `R`.
* `exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_global`:
  for compactly supported `ψ`, these remainder operators are bounded `H^s → H^{s + min N K}`
  uniformly in `r ∈ R`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
-/

public section

noncomputable section

open Finset Filter TopologicalSpace
open scoped ContDiff Topology SchwartzMap

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : Opens ℂ} {d : ℝ}

/-- The symbol `p + a₀ + ⋯ + a_{K-2} + e` of order `d`. -/
private def expansionSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (p : Symbol n V V d) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (K : ℕ) {M : ℕ}
    (e : Symbol n V V (d - (M : ℝ))) : Symbol n V V d :=
  p + ∑ l ∈ range (K - 1), Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) (a l) +
    Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) e

private theorem coefficient_expansionSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (p : Symbol n V V d) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (K : ℕ) {M : ℕ}
    (e : Symbol n V V (d - (M : ℝ))) (q : CoordinateSpace n × CoordinateSpace n) :
    (expansionSum p a K e).coefficient q =
      p.coefficient q + ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q := by
  simp [expansionSum, Symbol.coefficient_sum]

private theorem sub_le_sub_min {N K : ℕ} : d - (K : ℝ) ≤ d - ((min N K : ℕ) : ℝ) :=
  sub_le_sub_left (by exact_mod_cast Nat.min_le_right N K) d

section Parametrix

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {p : Symbol n V V d}

/-- The symbol identity of the truncated right parametrix of the expansion, for the symbols with
coefficient `1 - r (p + a₀ + ⋯ + a_{K-2} + e)` written through `expansionSum`. -/
private theorem exists_sum_coefficient_sharpTerm_expansionSum_eq_add
    (hp : p.IsParameterElliptic R) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)))
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ))) :
    ∃ σ : WeakParameterSymbol n R V V d (d - ((min N K : ℕ) : ℝ)),
      ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - r • (expansionSum p a K e).coefficient q) →
        ∀ q : CoordinateSpace n × CoordinateSpace n,
          ∑ k ∈ range K, (c.sharpTerm
              ((expansionRightNormalizedResolventParametrix p hp a N).toSymbol hr)
                k).coefficient q =
            ContinuousLinearMap.id ℂ V + r • σ.coefficient q r := by
  obtain ⟨σ, -, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add
      (hp := hp) (a := a) hN hK e
  refine ⟨σ, fun hr _ hc ↦ hσ hr ?_⟩
  simpa only [coefficient_expansionSum] using hc

/-- **The right parametrix of an expansion as an operator identity.** Let `p` be
parameter-elliptic on `R`, let `aₗ` be symbols of orders `d - (l + 1)`, `N, K ≥ 1`, and `e` a
symbol of order `d - min N K`. Let `ψ`, `ψ₁` be smooth real functions of the position, `ψ₁`
compactly supported and equal to `1` near the support of `ψ`. There are symbols `τ(r)` of order
`d - min N K`, `r ∈ R`, each of whose seminorms is bounded uniformly in `r`, such that for every
`r ∈ R`, every symbol `c` with coefficient `1 - r (p + a₀ + ⋯ + a_{K-2} + e)` and every Schwartz
function `u`, with `w = ψ₁ · Op(Bₙ(r)) u`, where `Bₙ = ∑_{j < N} qⱼ` is the truncated right
parametrix of the expansion,

`ψ · Op(c) w = ψ · u + r Op(ψ τ(r)) u`.

If moreover `ψ` has compact support, the operators `Op(ψ τ(r))` are bounded
`H^s → H^{s + min N K - d}` uniformly in `r ∈ R`
(`exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add`). -/
theorem exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add
    (hp : p.IsParameterElliptic R) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)))
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ)))
    {ψ ψ₁ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hψ₁c : HasCompactSupport ψ₁) (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (d - ((min N K : ℕ) : ℝ)),
      (∀ (L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
        ∃ C, ∀ r, Symbol.seminorm L α β (τ r) ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - (r : ℂ) • (p.coefficient q +
          ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q)) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              (expansionRightNormalizedResolventParametrix p hp a N)).toSymbol
                r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue c.coefficient w x =
            (ψ x : ℂ) • u x + (r : ℂ) • quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  obtain ⟨σ, hσ⟩ := exists_sum_coefficient_sharpTerm_expansionSum_eq_add hp a hN hK e
  obtain ⟨τ, hτ, hid⟩ := exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq hψ₁ _ hK
    sub_le_sub_min σ hσ hψ hψ₁c hψψ₁
  simp only [coefficient_expansionSum] at hid
  exact ⟨τ, hτ, hid⟩

/-- The coefficients of the remainder `R_N(X, b)` of the composition expansion only depend on those
of the right factor `b`, whatever its order. -/
private theorem coefficient_sharpRemainder_congr {μ m₁ m₂ : ℝ} (X : Symbol n V V μ)
    {b₁ : Symbol n V V m₁} {b₂ : Symbol n V V m₂} (hb₁ : b₁.HasCompactSpatialSupport)
    (hb₂ : b₂.HasCompactSpatialSupport) (h : b₁.coefficient = b₂.coefficient) (N : ℕ) :
    (X.sharpRemainder b₁ hb₁ N).coefficient = (X.sharpRemainder b₂ hb₂ N).coefficient := by
  funext ⟨x, ξ⟩
  simp only [Symbol.coefficient_sharpRemainder, Pi.sub_apply, Finset.sum_apply,
    Symbol.coefficient_sharp, Symbol.coefficient_sharpTerm, h]

/-- **The composition with a decaying symbol.** Let `Qd = r Q` be a decay witness of `Q`
(`TauCeti.WeakParameterSymbol.HasParameterDecay`). If the first `K ≥ 1` composition terms of a
symbol `c` with coefficient `1 - r X` with `Q(r)` are `1 + r S` after multiplication by a scalar
`t`, then `t (c # Q(r)) = t (1 + r S - R_K(X, Qd(r)))`: the factor `r` of the remainder of the
composition expansion is absorbed by `Qd`. -/
private theorem smul_coefficient_sharp_toSymbol_eq_add_sub {μ μ' : ℝ} {X : Symbol n V V d}
    {Q : WeakParameterSymbol n R V V d μ'} {Qd : WeakParameterSymbol n R V V d (μ' - d)}
    (hQd : ∀ q r, Qd.coefficient q r = r • Q.coefficient q r) {r : ℂ} (hr : r ∈ R)
    (hQ : (Q.toSymbol hr).HasCompactSpatialSupport)
    (hQdc : (Qd.toSymbol hr).HasCompactSpatialSupport) {c : Symbol n V V μ}
    (hc : c.coefficient = fun q ↦ 1 - r • X.coefficient q) {K : ℕ} (hK : K ≠ 0) {t : ℂ}
    {q : CoordinateSpace n × CoordinateSpace n} {S : V →L[ℂ] V}
    (h : t • ∑ k ∈ range K, (c.sharpTerm (Q.toSymbol hr) k).coefficient q =
      t • (ContinuousLinearMap.id ℂ V + r • S)) :
    t • (c.sharp (Q.toSymbol hr) hQ).coefficient q = t • (ContinuousLinearMap.id ℂ V +
      (r • S - (X.sharpRemainder (Qd.toSymbol hr) hQdc K).coefficient q)) := by
  have hR : r • (X.sharpRemainder (Q.toSymbol hr) hQ K).coefficient q =
      (X.sharpRemainder (Qd.toSymbol hr) hQdc K).coefficient q := by
    rw [← Pi.smul_apply, ← Symbol.coefficient_smul, ← Symbol.sharpRemainder_smul]
    refine congrFun (coefficient_sharpRemainder_congr X _ _ (funext fun q ↦ ?_) K) q
    rw [Symbol.coefficient_smul, Pi.smul_apply, coefficient_toSymbol, coefficient_toSymbol, hQd]
  rw [smul_coefficient_sharp_toSymbol_eq hr hQ hc hK h, smul_sub, hR]

/-- The truncated right parametrix `Bₙ` of an expansion cut off by `ψ₁` decays in the parameter:
`r ψ₁ Bₙ(r) = Qd(r)` for a weakly parameter-dependent symbol `Qd` of frequency order `-d`, which
vanishes at the positions outside the support of `ψ₁`. -/
private theorem exists_decay_cutoff (hp : p.IsParameterElliptic R)
    (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) {ψ₁ : CoordinateSpace n → ℝ}
    (hψ₁ : ContDiff ℝ ∞ ψ₁) (N : ℕ) :
    ∃ Qd : WeakParameterSymbol n R V V d (0 + 0 - d),
      (∀ q r, Qd.coefficient q r = r • ((ofSymbol (Symbol.ofSpatial
        (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
          (expansionRightNormalizedResolventParametrix p hp a N)).coefficient q r) ∧
      ∀ x ∉ tsupport ψ₁, ∀ ξ, ∀ r ∈ R, Qd.coefficient (x, ξ) r = 0 := by
  obtain ⟨Qd, hQd⟩ := hasParameterDecay_iff.1
    ((hasParameterDecay_expansionRightNormalizedResolventParametrix (hp := hp) (a := a)
      N).comp_right (ofSymbol (Symbol.ofSpatial (n := n)
        (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))))
  refine ⟨Qd, hQd, fun x hx ξ r hr ↦ ?_⟩
  rw [hQd, ← coefficient_toSymbol _ hr,
    coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport hψ₁ _ hr hx ξ,
    smul_zero]

/-- **The right parametrix of an expansion as an operator identity, uniformly in the parameter.**
Let `p` be parameter-elliptic on `R`, `aₗ` symbols of orders `d - (l + 1)`, `N, K ≥ 1` and `e` a
symbol of order `d - min N K`. Let `ψ`, `ψ₁` be smooth real functions of the position, `ψ₁`
compactly supported and equal to `1` near the support of `ψ`. There are symbols `τ(r)` of order
`-min N K`, `r ∈ R`, each of whose seminorms is bounded uniformly in `r`, such that for every
`r ∈ R`, every symbol `c` with coefficient `1 - r (p + a₀ + ⋯ + a_{K-2} + e)` and every Schwartz
function `u`, with `w = ψ₁ · Op(Bₙ(r)) u`, where `Bₙ` is the truncated right parametrix of the
expansion (`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`),

`ψ · Op(c) w = ψ · u + Op(ψ τ(r)) u`.

Unlike `exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add`, the
remainder carries no factor `r`, so it stays bounded for large `r` when `R` is unbounded. -/
theorem exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add_global
    (hp : p.IsParameterElliptic R) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)))
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ)))
    {ψ ψ₁ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hψ₁c : HasCompactSupport ψ₁) (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (-((min N K : ℕ) : ℝ)),
      (∀ (L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
        ∃ C, ∀ r, Symbol.seminorm L α β (τ r) ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - (r : ℂ) • (p.coefficient q +
          ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q)) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              (expansionRightNormalizedResolventParametrix p hp a N)).toSymbol
                r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue c.coefficient w x =
            (ψ x : ℂ) • u x + quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  -- The cut-off parametrix `Q = ψ₁ Bₙ` and the decay witness `Qd = r ψ₁ Bₙ` of order `-d`.
  obtain ⟨Qd, hQd, hQd0⟩ := exists_decay_cutoff hp a hψ₁ N
  have hQ (r : R) := hasCompactSpatialSupport_toSymbol_ofSymbol_ofSpatial_comp hψ₁ hψ₁c
    (expansionRightNormalizedResolventParametrix p hp a N) r.property
  have hQdc (r : R) : (Qd.toSymbol r.property).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport ψ₁, hψ₁c, fun x hx ξ ↦ by
      rw [coefficient_toSymbol]; exact hQd0 x hx ξ r r.property⟩
  -- The symbol identity, with `r σ(r) = ρ(r)` of order `-min N K`.
  obtain ⟨σ, hσd, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add
      (hp := hp) (a := a) hN hK e
  obtain ⟨ρ, hρ⟩ := hasParameterDecay_iff.1 hσd
  -- The expansion `X = p + a₀ + ⋯ + a_{K-2} + e`, as a symbol of order `d`.
  obtain ⟨X, hX⟩ : ∃ X : Symbol n V V d, X.coefficient = fun q ↦ p.coefficient q +
      ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q :=
    ⟨expansionSum p a K e, funext (coefficient_expansionSum p a K e)⟩
  have hρo : d - ((min N K : ℕ) : ℝ) - d ≤ -((min N K : ℕ) : ℝ) := by linarith
  have hRo : d + (0 + 0 - d) - (K : ℝ) ≤ -((min N K : ℕ) : ℝ) := by
    have : ((min N K : ℕ) : ℝ) ≤ K := by exact_mod_cast min_le_right N K
    linarith
  refine ⟨fun r ↦ Symbol.inclusion hρo (ρ.toSymbol r.property) -
    Symbol.inclusion hRo (X.sharpRemainder (Qd.toSymbol r.property) (hQdc r) K),
    fun L α β ↦ ?_, ?_⟩
  · -- `ρ(r)` and `R_K(X, Qd(r))` have seminorms bounded uniformly in `r`.
    obtain ⟨C₁, hC₁⟩ := bddAbove_def.1 (ρ.bddAbove_seminorm_toSymbol L α β)
    obtain ⟨C₂, hC₂⟩ := bddAbove_def.1 (bddAbove_seminorm_sharpRemainder_toSymbol_right X Qd
      (L := ⟨tsupport ψ₁, hψ₁c⟩) hQd0 hQdc K L α β)
    exact ⟨C₁ + C₂, fun r ↦ (map_sub_le_add _ _ _).trans (add_le_add
      ((Symbol.seminorm_inclusion_le _ L α β _).trans (hC₁ _ ⟨r, rfl⟩))
      ((Symbol.seminorm_inclusion_le _ L α β _).trans (hC₂ _ ⟨r, rfl⟩)))⟩
  · intro r μ c hc u w hw x
    -- The symbol identity `ψ (c # Q(r)) = ψ (1 + τ(r))` at `x`.
    have hsharp (ξ : CoordinateSpace n) := smul_coefficient_sharp_toSymbol_eq_add_sub hQd
      r.property (hQ r) (hQdc r) (by rw [hc, hX]) hK (t := ψ x) (q := (x, ξ))
      (S := σ.coefficient (x, ξ) r) (by
        rw [Finset.smul_sum]
        simp_rw [smul_coefficient_sharpTerm_comp_ofSpatial hψ₁ hψ hψψ₁
          (expansionRightNormalizedResolventParametrix p hp a N) r.property c _ x ξ]
        rw [← Finset.smul_sum, hσ r.property hc (x, ξ)])
    -- `w` is `Op(Q(r)) u`, so the operator identity follows from the symbol identity.
    have hw' : w = ((hQ r).hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
        (Symbol.contDiff_quantizeSchwartzValue _ u) :=
      SchwartzMap.ext fun y ↦ by rw [hw, HasCompactSupport.toSchwartzMap_toFun]
    rw [hw', Symbol.smul_quantizeSchwartzValue_sharp_eq_add (hQ r) _ hψ u x fun ξ ↦
      (hsharp ξ).trans ?_]
    rw [← hρ]
    simp

end Parametrix

section Sobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {p : Symbol n V V d}

/-- **The localized right parametrix of an expansion, with a uniformly bounded remainder.** Let `p`
be parameter-elliptic on `R`, let `aₗ` be symbols of orders `d - (l + 1)`, `N, K ≥ 1`, and `e` a
symbol of order `d - min N K`. Let `ψ`, `ψ₁` be compactly supported smooth real functions of the
position, `ψ₁` equal to `1` near the support of `ψ`. There are symbols `τ(r)` of order
`d - min N K`, `r ∈ R`, such that the operators `Op(ψ τ(r)) : H^s → H^{s + min N K - d}` are
bounded uniformly in `r ∈ R`, for every `s`, and such that for every `r ∈ R`, every symbol `c` with
coefficient `1 - r (p + a₀ + ⋯ + a_{K-2} + e)` and every Schwartz function `u`, with
`w = ψ₁ · Op(Bₙ(r)) u`, where `Bₙ` is the truncated right parametrix of the expansion,

`ψ · Op(c) w = ψ · u + r Op(ψ τ(r)) u`. -/
theorem exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add
    (hp : p.IsParameterElliptic R) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)))
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ)))
    {ψ ψ₁ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₁c : HasCompactSupport ψ₁)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (d - ((min N K : ℕ) : ℝ)),
      (∀ s : ℝ, ∃ C, ∀ r, ∀ hc : ((Symbol.ofSpatial
        (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
          (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hc s‖ ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - (r : ℂ) • (p.coefficient q +
          ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q)) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              (expansionRightNormalizedResolventParametrix p hp a N)).toSymbol
                r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue c.coefficient w x =
            (ψ x : ℂ) • u x + (r : ℂ) • quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  obtain ⟨σ, hσ⟩ := exists_sum_coefficient_sharpTerm_expansionSum_eq_add hp a hN hK e
  obtain ⟨τ, hτ, hid⟩ := exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq _ hK
    sub_le_sub_min σ hσ hψ hψc hψ₁ hψ₁c hψψ₁
  simp only [coefficient_expansionSum] at hid
  exact ⟨τ, hτ, hid⟩

/-- **The localized right parametrix of an expansion with a remainder bounded uniformly in the
parameter.** Let `p` be parameter-elliptic on `R`, `aₗ` symbols of orders `d - (l + 1)`,
`N, K ≥ 1` and `e` a symbol of order `d - min N K`. Let `ψ`, `ψ₁` be compactly supported smooth
real functions of the position, `ψ₁` equal to `1` near the support of `ψ`. There are symbols
`τ(r)` of order `-min N K`, `r ∈ R`, such that the operators `Op(ψ τ(r)) : H^s → H^{s + min N K}`
are bounded uniformly in `r ∈ R`, for every `s`, and such that for every `r ∈ R`, every symbol `c`
with coefficient `1 - r (p + a₀ + ⋯ + a_{K-2} + e)` and every Schwartz function `u`, with
`w = ψ₁ · Op(Bₙ(r)) u`, where `Bₙ` is the truncated right parametrix of the expansion,

`ψ · Op(c) w = ψ · u + Op(ψ τ(r)) u`. -/
theorem exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_global
    (hp : p.IsParameterElliptic R) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)))
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ)))
    {ψ ψ₁ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₁c : HasCompactSupport ψ₁)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (-((min N K : ℕ) : ℝ)),
      (∀ s : ℝ, ∃ C, ∀ r, ∀ hc : ((Symbol.ofSpatial
        (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
          (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hc s‖ ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - (r : ℂ) • (p.coefficient q +
          ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q)) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              (expansionRightNormalizedResolventParametrix p hp a N)).toSymbol
                r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue c.coefficient w x =
            (ψ x : ℂ) • u x + quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  obtain ⟨τ, hτ, hid⟩ :=
    exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add_global
      hp a hN hK e hψ hψ₁ hψ₁c hψψ₁
  exact ⟨τ, Symbol.exists_norm_quantizeSobolev_ofSpatial_comp_le hτ hψ hψc, hid⟩

end Sobolev

end WeakParameterSymbol

end TauCeti
