/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Parametrix
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization

/-!
# The right and left parametrices of `1 - r A` as operators, in the weakly parametric calculus

Let `p` be a symbol of order `d` with values in the endomorphisms of `V`, the symbol of an operator
`A`, which is parameter-elliptic on an open set `R` of reciprocal spectral parameters `r = 1 / λ`
(`TauCeti.Symbol.IsParameterElliptic`). The truncations `Bₙ = ∑_{j < N} qⱼ` of the formal right
parametrix of `1 - r p` (`TauCeti.WeakParameterSymbol.rightNormalizedResolventParametrix`) are
weakly parameter-dependent symbols of frequency order `0` whose first composition terms with
`1 - r p` add up to the identity plus `r σ(r)`, with `σ` of frequency order `d - N`
(`WeakParameterSymbol.exists_sum_coefficient_sharpTerm_rightNormalizedResolventParametrix_eq_add`).
This file turns that symbol identity into an identity of operators, whose remainder is `r` times
a family of operators of order `d - N` bounded uniformly in `r ∈ R`: the form of estimate needed to
compare the parametrix with the normalized resolvent `(1 - r A)⁻¹ = -λ (A - λ)⁻¹` along a contour
of spectral parameters.

Let `ψ` and `ψ₁` be smooth cutoffs in the position, `ψ₁` compactly supported and equal to `1` near
the support of `ψ`. Then there are symbols `τ(r)` of order `d - N`, `r ∈ R`, whose seminorms are
bounded uniformly in `r`, such that for every Schwartz function `u`, with `w = ψ₁ · Op(Bₙ(r)) u`,

`ψ · Op(1 - r p) w = ψ · u + r Op(ψ τ(r)) u`

(`WeakParameterSymbol.exists_smul_quantizeSchwartzValue_rightNormalizedResolventParametrix_eq_add`).
If moreover `ψ` has compact support, then the operators `Op(ψ τ(r)) : H^s → H^{s + N - d}` are
bounded uniformly in `r ∈ R`, for every `s`
(`exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add`).
Since `r = 1 / λ`, the localized parametrix thus inverts `1 - r A` near the support of `ψ` up to
an error of size `O(‖λ‖⁻¹)` from `H^s` to `H^{s + N - d}`.

The argument only uses the symbol identity of the truncated parametrix, so it is stated for any
weakly parameter-dependent symbol `B` of frequency order `0` whose first `K ≥ 1` composition terms
with `1 - r p` add up to `1 + r σ(r)`, with `σ` of frequency order `M ≥ d - K`
(`TauCeti.WeakParameterSymbol.exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`,
`TauCeti.WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq`). The
truncated right parametrix of `1 - r p` is one instance; the truncated right parametrix of an
expansion `p + a₀ + a₁ + ⋯`, which inverts only `1 - r p`, is another
(`TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.OperatorParametrix`).

## The remainder

Unlike for the strongly parametric right parametrix of a differential operator
(`TauCeti.ParameterSymbol.smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq` applied to
`TauCeti.ParameterSymbol.sum_coefficient_sharpTerm_rightParametrix`), `p` is a general
symbol, so the composition expansion of `p # (ψ₁ Bₙ(r))` does not stop: it is the sum of its first
`N` terms plus the remainder `R_N(p, ψ₁ Bₙ(r))` of order `d - N`
(`TauCeti.Symbol.sharp_eq_sum_sharpTerm_add_sharpRemainder`). The seminorms of that remainder are
controlled by finitely many seminorms of `p` and of `ψ₁ Bₙ(r)`
(`TauCeti.Symbol.exists_seminorm_sharpRemainder_le`), and those of `ψ₁ Bₙ(r)` are bounded
uniformly in `r`, since `ψ₁ Bₙ` is weakly parameter-dependent
(`TauCeti.WeakParameterSymbol.bddAbove_seminorm_toSymbol`). The constant `1` composes exactly
(`TauCeti.Symbol.coefficient_sharp_of_coefficient_eq_one_sub_smul`), so `(1 - r p) # (ψ₁ Bₙ(r))` is
the sum of its first `N` composition terms plus `-r R_N(p, ψ₁ Bₙ(r))`.
Near the support of `ψ` the cutoff `ψ₁` is `1`, so it disappears from the composition terms, which
add up to `1 + r σ(r)`. Hence `τ(r) = σ(r) - R_N(p, ψ₁ Bₙ(r))`. It is a family of ordinary symbols
of order `d - N` with uniformly bounded seminorms; the remainder of the composition expansion is not
known to be holomorphic in `r`, so `τ` is not stated to be weakly parameter-dependent.

## The left parametrix

Suppose moreover that `p` vanishes at the positions outside a compact set. Then the normalized
resolvent of the operator `A = Op(p)` is also approximated by the quantization of a left
parametrix of `1 - r p`: the truncation `Bₙ = ∑_{j < N} qⱼ` of its formal left parametrix
(`TauCeti.WeakParameterSymbol.leftNormalizedResolventParametrix`), or an asymptotic sum `b` of all
its terms `qⱼ`, both weakly parameter-dependent symbols of frequency order `0`. This file also turns
the left parametrix symbol identities of
`TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Parametrix` into identities of operators
on Schwartz functions, with remainders controlled uniformly in the parameter: for every `r ∈ R`,

`Op(Bₙ(r)) (u - r Op(p) u) = u + r Op(T(r)) u`,

where the symbols `T(r)` of order `d - N` have every seminorm bounded uniformly in `r ∈ R`, and
similarly `Op(b(r)) (u - r Op(p) u) = u + Op(ρ(r)) u + r Op(T(r)) u` with `ρ` weakly
parameter-dependent of frequency order `-K` and `T(r)` of order `d - K`. When `V` is a Hilbert
space and `ψ` is a smooth function of compact support in the position, the remainder operators
`Op(ψ T(r)) : H^s → H^{s + N - d}` have norms bounded uniformly in `r ∈ R`
(`TauCeti.Symbol.exists_norm_quantizeSobolev_smulLeft_le`): the localized error `r Op(ψ T(r))` of
the truncated parametrix is `O(‖r‖) = O(‖λ‖⁻¹)` as an operator `H^s → H^{s + N - d}`.

Two expansions enter. The composition `Op(Bₙ(r)) Op(p) = Op(Bₙ(r) # p)` is expanded to `N` terms
with the remainder `R_N(Bₙ(r), p)` of order `d - N`. Its seminorms are bounded by products of
seminorms of `Bₙ(r)` and of `p` (`TauCeti.Symbol.exists_seminorm_sharpRemainder_le`), hence
uniformly in `r` (`TauCeti.WeakParameterSymbol.bddAbove_seminorm_sharpRemainder_toSymbol`). The
first `N` terms of the expansion of `Bₙ(r)` with the symbol `1 - r p` add up to `1 + r σ(r)` for a
weakly parameter-dependent `σ` of frequency order `d - N`, and only the term without derivatives
sees the constant `1`. The remainder symbol is `T(r) = σ(r) - R_N(Bₙ(r), p)`.

## Main results

* `TauCeti.WeakParameterSymbol.exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`,
  `TauCeti.WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq`: the
  right parametrix operator identity for any weakly parametric symbol satisfying the symbol
  identity of a right parametrix, with uniformly bounded remainders.
* `WeakParameterSymbol.exists_smul_quantizeSchwartzValue_rightNormalizedResolventParametrix_eq_add`:
  the right parametrix operator identity, with uniformly bounded remainder symbols.
* `exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add`:
  for compactly supported `ψ`, the remainder operators are bounded `H^s → H^{s + N - d}` uniformly
  in `r ∈ R`.
* `exists_quantizeSchwartzValue_leftNormalizedResolventParametrix_eq_add`, in the namespace
  `TauCeti.WeakParameterSymbol`: the truncated left parametrix identity, with a remainder of order
  `d - N` bounded uniformly in the parameter.
* `exists_quantizeSchwartzValue_eq_add_of_isAsymptoticSum_leftNormalizedResolventTerms`, in the
  namespace `TauCeti.WeakParameterSymbol`: the same for an asymptotic sum of the terms of the
  formal left parametrix.
* `TauCeti.Symbol.exists_coefficient_eq_one_sub_smul`: the symbol `1 - r p`, whose quantization
  is `u ↦ u - r Op(p) u`.
* `hasCompactSpatialSupport_toSymbol_ofSymbol_ofSpatial_comp`, in the namespace
  `TauCeti.WeakParameterSymbol`: a weakly parameter-dependent symbol cut off on the output by a
  compactly supported `ψ` has compact spatial support at every parameter.
* `TauCeti.Symbol.exists_norm_quantizeSobolev_ofSpatial_comp_le`: localized quantizations of a
  family of symbols with uniformly bounded seminorms are uniformly bounded between Sobolev spaces.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1 (the parametrix of a
  parameter-elliptic family).
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), §2.
-/

public section

noncomputable section

open Finset Filter TopologicalSpace
open scoped ContDiff Topology SchwartzMap

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : Opens ℂ}

/-! ### A cutoff on the output -/

section OutputSupport

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {d m : ℝ}

/-- A weakly parameter-dependent symbol `ψ(x) B(r, x, ξ)` vanishes at the positions outside the
support of `ψ`, at every parameter. -/
theorem coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (B : WeakParameterSymbol n R V W d m)
    {r : ℂ} (hr : r ∈ R) {x : CoordinateSpace n} (hx : x ∉ tsupport ψ) (ξ : CoordinateSpace n) :
    (((ofSymbol (Symbol.ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ W)
      (hψ.smul contDiff_const))).comp B).toSymbol hr).coefficient (x, ξ) = 0 := by
  simp [toSymbol_comp, toSymbol_ofSymbol, image_eq_zero_of_notMem_tsupport hx]

/-- A weakly parameter-dependent symbol `ψ(x) B(r, x, ξ)` cut off by a compactly supported `ψ` has
compact spatial support at every parameter. -/
theorem hasCompactSpatialSupport_toSymbol_ofSymbol_ofSpatial_comp
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (B : WeakParameterSymbol n R V W d m) {r : ℂ} (hr : r ∈ R) :
    (((ofSymbol (Symbol.ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ W)
      (hψ.smul contDiff_const))).comp B).toSymbol hr).HasCompactSpatialSupport :=
  Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport ψ, hψc, fun _ hx ξ ↦
    coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport hψ B hr hx ξ⟩

end OutputSupport

section Parametrix

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {d : ℝ}
  {p : Symbol n V V d}

/-- The composition `(1 - r p) # c(r)` of `1 - r p` with the value of a weakly
parameter-dependent symbol `c` with compact spatial support is `1 + r (S - R_N(p, c(r)))`, after
multiplication by a scalar `t`, as soon as its first `N ≥ 1` composition terms are `1 + r S`. -/
theorem smul_coefficient_sharp_toSymbol_eq {μ μ' : ℝ}
    {c : WeakParameterSymbol n R V V d μ'} {r : ℂ} (hr : r ∈ R)
    (hc : (c.toSymbol hr).HasCompactSpatialSupport) {a : Symbol n V V μ}
    (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q) {N : ℕ} (hN : N ≠ 0) {t : ℂ}
    {q : CoordinateSpace n × CoordinateSpace n} {S : V →L[ℂ] V}
    (h : t • ∑ k ∈ range N, (a.sharpTerm (c.toSymbol hr) k).coefficient q =
      t • (ContinuousLinearMap.id ℂ V + r • S)) :
    t • (a.sharp (c.toSymbol hr) hc).coefficient q = t • (ContinuousLinearMap.id ℂ V +
      r • (S - (p.sharpRemainder (c.toSymbol hr) hc N).coefficient q)) := by
  have hsum := sum_coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_left c hr ha hN q
  simp only [← coefficient_toSymbol _ hr, toSymbol_sharpTerm, toSymbol_ofSymbol] at hsum
  rw [hsum] at h
  -- The expansion of `p # c(r)` after `N` terms.
  have hpc : (p.sharp (c.toSymbol hr) hc).coefficient q =
      ∑ k ∈ range N, (p.sharpTerm (c.toSymbol hr) k).coefficient q +
        (p.sharpRemainder (c.toSymbol hr) hc N).coefficient q := by
    rw [Symbol.sharp_eq_sum_sharpTerm_add_sharpRemainder hc N]
    simp only [Symbol.coefficient_add, Symbol.coefficient_sum, Symbol.coefficient_inclusion,
      Pi.add_apply, Finset.sum_apply]
  rw [Symbol.coefficient_sharp_of_coefficient_eq_one_sub_smul ha hc, hpc]
  calc _ = t • ((c.toSymbol hr).coefficient q -
          r • ∑ k ∈ range N, (p.sharpTerm (c.toSymbol hr) k).coefficient q) +
        t • ((-r) • (p.sharpRemainder (c.toSymbol hr) hc N).coefficient q) := by module
    _ = _ := by
      rw [h]
      module

variable {ψ₁ : CoordinateSpace n → ℝ} (hψ₁ : ContDiff ℝ ∞ ψ₁)

/-- A weakly parameter-dependent symbol `B` cut off by `ψ₁`, the weakly parameter-dependent
symbol `ψ₁ B`. -/
private def cutoffParametrix (B : WeakParameterSymbol n R V V d 0) :
    WeakParameterSymbol n R V V d (0 + 0) :=
  (ofSymbol (Symbol.ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V)
    (hψ₁.smul contDiff_const))).comp B

omit [CompleteSpace V] in
/-- A symbol cut off by `ψ₁` vanishes at the positions outside the support of `ψ₁`. -/
private theorem coefficient_cutoffParametrix_eq_zero (B : WeakParameterSymbol n R V V d 0)
    {r : ℂ} (hr : r ∈ R) {x : CoordinateSpace n} (hx : x ∉ tsupport ψ₁) (ξ : CoordinateSpace n) :
    ((cutoffParametrix hψ₁ B).toSymbol hr).coefficient (x, ξ) = 0 :=
  coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport hψ₁ B hr hx ξ

omit [CompleteSpace V] in
/-- A symbol cut off by a compactly supported `ψ₁` has compact spatial support. -/
private theorem hasCompactSpatialSupport_cutoffParametrix (B : WeakParameterSymbol n R V V d 0)
    (hψ₁c : HasCompactSupport ψ₁) {r : ℂ} (hr : r ∈ R) :
    ((cutoffParametrix hψ₁ B).toSymbol hr).HasCompactSpatialSupport :=
  hasCompactSpatialSupport_toSymbol_ofSymbol_ofSpatial_comp hψ₁ hψ₁c B hr

/-- The remainders `R_K(p, ψ₁ B(r))` of the composition expansion have seminorms bounded uniformly
in `r ∈ R`, since those of `ψ₁ B(r)` are. -/
private theorem exists_seminorm_sharpRemainder_cutoffParametrix_le
    (B : WeakParameterSymbol n R V V d 0) (hψ₁c : HasCompactSupport ψ₁) (K : ℕ)
    (L : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    ∃ C, ∀ r : R, Symbol.seminorm L α β (p.sharpRemainder
      ((cutoffParametrix hψ₁ B).toSymbol r.property)
      (hasCompactSpatialSupport_cutoffParametrix hψ₁ B hψ₁c r.property) K) ≤ C :=
  (bddAbove_def.1 (bddAbove_seminorm_sharpRemainder_toSymbol_right p (cutoffParametrix hψ₁ B)
    (L := ⟨tsupport ψ₁, hψ₁c⟩) (fun x hx ξ r hr ↦ by
      simpa using coefficient_cutoffParametrix_eq_zero hψ₁ B hr hx ξ) _ K L α β)).imp
    fun _ hC r ↦ hC _ ⟨r, rfl⟩

omit [CompleteSpace V] in
/-- Near the support of `ψ` the cutoff `ψ₁` is `1`, so after multiplication by `ψ` it disappears
from the composition terms of a symbol `a` with the value `ψ₁ B(r)` of a weakly
parameter-dependent symbol `B` cut off by `ψ₁`. -/
theorem smul_coefficient_sharpTerm_comp_ofSpatial {ψ : CoordinateSpace n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) {m : ℝ}
    (B : WeakParameterSymbol n R V V d m) {r : ℂ} (hr : r ∈ R) {μ : ℝ} (a : Symbol n V V μ)
    (k : ℕ) (x ξ : CoordinateSpace n) :
    (ψ x : ℂ) • (a.sharpTerm (((ofSymbol (Symbol.ofSpatial
      (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp B).toSymbol
        hr) k).coefficient (x, ξ) =
      (ψ x : ℂ) • (a.sharpTerm (B.toSymbol hr) k).coefficient (x, ξ) := by
  have hQB : ∀ᶠ y in 𝓝ˢ (tsupport fun y ↦ (ψ y : ℂ)), ∀ ξ,
      (((ofSymbol (Symbol.ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V)
        (hψ₁.smul contDiff_const))).comp B).toSymbol hr).coefficient (y, ξ) =
        (B.toSymbol hr).coefficient (y, ξ) := by
    have hts : tsupport (fun y ↦ (ψ y : ℂ)) = tsupport ψ := by
      simp [tsupport, Function.support]
    rw [hts]
    filter_upwards [hψψ₁] with y hy ξ
    simp [hy]
  -- `ψ a`, as the left factor of the composition terms.
  have hΨA (y ξ : CoordinateSpace n) :
      ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
        (hψ.smul contDiff_const)).comp a).coefficient (y, ξ) =
        (ψ y : ℂ) • a.coefficient (y, ξ) := by
    simp [ContinuousLinearMap.smul_comp, Complex.coe_smul]
  rw [← Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq hΨA
      (.of_forall fun _ _ ↦ rfl) k x ξ,
    Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq hΨA hQB k x ξ]

/-- **A right parametrix of `1 - r p` as an operator identity.** Let `B` be a weakly
parameter-dependent symbol of frequency order `0` whose first `K ≥ 1` composition terms with
`1 - r p` add up to the identity plus `r σ(r)`, for a weakly parameter-dependent symbol `σ` of
frequency order `M ≥ d - K`, at every parameter `r ∈ R`. Let `ψ`, `ψ₁` be smooth real functions
of the position, `ψ₁` compactly supported and equal to `1` near the support of `ψ`. There are
symbols `τ(r)` of order `M`, `r ∈ R`, each of whose seminorms is bounded uniformly in `r`, such
that for every `r ∈ R`, every symbol `a` with coefficient `1 - r p` and every Schwartz function
`u`, with `w = ψ₁ · Op(B(r)) u`,

`ψ · Op(a) w = ψ · u + r Op(ψ τ(r)) u`.

The remainder is `τ(r) = σ(r) - R_K(p, ψ₁ B(r))`, where `R_K` is the remainder of the
composition expansion after `K` terms. The truncated right parametrices of `1 - r p`
(`exists_smul_quantizeSchwartzValue_rightNormalizedResolventParametrix_eq_add`) and of an
expansion `p + a₀ + a₁ + ⋯` with principal part `p`
(`exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add`) are
instances. -/
theorem exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq
    (B : WeakParameterSymbol n R V V d 0) {K : ℕ} (hK : K ≠ 0) {M : ℝ} (hM : d - K ≤ M)
    (σ : WeakParameterSymbol n R V V d M)
    (hσ : ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {a : Symbol n V V μ},
      a.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
      ∀ q : CoordinateSpace n × CoordinateSpace n,
        ∑ k ∈ range K, (a.sharpTerm (B.toSymbol hr) k).coefficient q =
          ContinuousLinearMap.id ℂ V + r • σ.coefficient q r)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₁c : HasCompactSupport ψ₁)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V M,
      (∀ (L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
        ∃ C, ∀ r, Symbol.seminorm L α β (τ r) ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {a : Symbol n V V μ},
        a.coefficient = (fun q ↦ 1 - (r : ℂ) • p.coefficient q) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              B).toSymbol r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue a.coefficient w x =
            (ψ x : ℂ) • u x + (r : ℂ) • quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  have hQ (r : R) := hasCompactSpatialSupport_cutoffParametrix hψ₁ B hψ₁c r.property
  have hord : d + (0 + 0) - (K : ℝ) ≤ M := by simpa using hM
  -- The remainder: `σ(r)` minus the remainder of the expansion of `p # (ψ₁ B(r))` after `K` terms.
  refine ⟨fun r ↦ σ.toSymbol r.property -
    Symbol.inclusion hord (p.sharpRemainder _ (hQ r) K), fun L α β ↦ ?_, ?_⟩
  · obtain ⟨C₁, hC₁⟩ := bddAbove_def.1 (σ.bddAbove_seminorm_toSymbol L α β)
    obtain ⟨C₂, hC₂⟩ := exists_seminorm_sharpRemainder_cutoffParametrix_le hψ₁ B hψ₁c K L α β
    exact ⟨C₁ + C₂, fun r ↦ (map_sub_le_add _ _ _).trans (add_le_add (hC₁ _ ⟨r, rfl⟩)
      ((Symbol.seminorm_inclusion_le _ L α β _).trans (hC₂ r)))⟩
  · intro r μ a ha u w hw x
    -- The symbol identity `ψ (a # (ψ₁ B(r))) = ψ (1 + r τ(r))` at `x`.
    have hsharp (ξ : CoordinateSpace n) := smul_coefficient_sharp_toSymbol_eq r.property (hQ r) ha
      hK (t := ψ x) (q := (x, ξ)) (S := σ.coefficient (x, ξ) r) (by
        rw [Finset.smul_sum]
        simp_rw [cutoffParametrix, smul_coefficient_sharpTerm_comp_ofSpatial hψ₁ hψ hψψ₁ B
          r.property a _ x ξ]
        rw [← Finset.smul_sum, hσ r.property ha (x, ξ)])
    -- `w` is `Op(ψ₁ B(r)) u`, so the operator identity follows from the symbol identity.
    have hw' : w = ((hQ r).hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
        (Symbol.contDiff_quantizeSchwartzValue _ u) :=
      SchwartzMap.ext fun y ↦ by rw [hw, HasCompactSupport.toSchwartzMap_toFun]; rfl
    rw [hw', Symbol.smul_quantizeSchwartzValue_sharp_eq_add (hQ r) ((r : ℂ) •
        (σ.toSymbol r.property - Symbol.inclusion hord (p.sharpRemainder _ (hQ r) K))) hψ u x
        fun ξ ↦ (hsharp ξ).trans (by simp),
      Symbol.comp_smul, Symbol.coefficient_smul, quantizeSchwartzValue_smul_left]

/-- **The right parametrix of `1 - r p` as an operator identity.** Let `p` be parameter-elliptic
on `R`, and `N ≥ 1`. Let `ψ`, `ψ₁` be smooth real functions of the position, `ψ₁` compactly
supported and equal to `1` near the support of `ψ`. There are symbols `τ(r)` of order `d - N`,
`r ∈ R`, each of whose seminorms is bounded uniformly in `r`, such that for every `r ∈ R`, every
symbol `a` with coefficient `1 - r p` and every Schwartz function `u`, with
`w = ψ₁ · Op(Bₙ(r)) u`, where `Bₙ = ∑_{j < N} qⱼ` is the truncated right parametrix of `1 - r p`,

`ψ · Op(a) w = ψ · u + r Op(ψ τ(r)) u`.

If moreover `ψ` has compact support, the operators `Op(ψ τ(r))` are bounded
`H^s → H^{s + N - d}` uniformly in `r ∈ R`
(`exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add`). -/
theorem exists_smul_quantizeSchwartzValue_rightNormalizedResolventParametrix_eq_add
    (hp : p.IsParameterElliptic R) {N : ℕ} (hN : N ≠ 0) {ψ : CoordinateSpace n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ₁c : HasCompactSupport ψ₁)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (d - N),
      (∀ (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
        ∃ C, ∀ r, Symbol.seminorm K α β (τ r) ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {a : Symbol n V V μ},
        a.coefficient = (fun q ↦ 1 - (r : ℂ) • p.coefficient q) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              (rightNormalizedResolventParametrix p hp N)).toSymbol r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue a.coefficient w x =
            (ψ x : ℂ) • u x + (r : ℂ) • quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  obtain ⟨σ, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_rightNormalizedResolventParametrix_eq_add (hp := hp) hN hN
  exact exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq hψ₁ _ hN le_rfl
    (inclusion (by simp) le_rfl σ) (fun hr _ ha q ↦ by simpa using hσ hr ha q) hψ hψ₁c hψψ₁

end Parametrix

section Sobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {d : ℝ}
  {p : Symbol n V V d}

/-- Let `τ(i)` be symbols of order `M` each of whose seminorms is bounded uniformly in `i`, and `ψ`
a compactly supported smooth real function of the position. Then the localized operators
`Op(ψ τ(i)) : H^s → H^{s - M}` are bounded uniformly in `i`, for every `s`. -/
theorem _root_.TauCeti.Symbol.exists_norm_quantizeSobolev_ofSpatial_comp_le {ι : Type*} {M : ℝ}
    {τ : ι → Symbol n V V M}
    (hτ : ∀ (L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
      ∃ C, ∀ i, Symbol.seminorm L α β (τ i) ≤ C)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (s : ℝ) :
    ∃ C, ∀ i, ∀ hc : ((Symbol.ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
      (hψ.smul contDiff_const)).comp (τ i)).HasCompactSpatialSupport,
        ‖Symbol.quantizeSobolev _ hc s‖ ≤ C := by
  set L : Compacts (CoordinateSpace n) := ⟨tsupport ψ, hψc⟩
  set Ψ := Symbol.ofSpatial (n := n) (fun x => ψ x • ContinuousLinearMap.id ℂ V)
    (hψ.smul contDiff_const)
  obtain ⟨t, C, hC0, hop⟩ := Symbol.exists_norm_quantizeSobolev_le_sum_seminorm
    (V := V) (W := V) (m := 0 + M) L s
  choose D hD using fun α : List (Fin n) ↦ Symbol.exists_seminorm_comp_le L (b := fun _ : ι ↦ Ψ)
    (a := τ) (fun _ _ ↦ ⟨_, fun _ ↦ le_rfl⟩) (hτ L) α []
  refine ⟨C * ∑ α ∈ t, D α, fun i hc ↦ (hop _ hc fun x hx ξ ↦ ?_).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hD α i) hC0)⟩
  simp [Ψ, image_eq_zero_of_notMem_tsupport hx]

/-- **A localized right parametrix of `1 - r A` with a uniformly bounded remainder.** Let `B` be a
weakly parameter-dependent symbol of frequency order `0` whose first `K ≥ 1` composition terms with
`1 - r p` add up to the identity plus `r σ(r)`, for a weakly parameter-dependent symbol `σ` of
frequency order `M ≥ d - K`, at every parameter `r ∈ R`. Let `ψ`, `ψ₁` be compactly supported
smooth real functions of the position, `ψ₁` equal to `1` near the support of `ψ`. There are
symbols `τ(r)` of order `M`, `r ∈ R`, such that the operators `Op(ψ τ(r)) : H^s → H^{s - M}` are
bounded uniformly in `r ∈ R`, for every `s`, and such that for every `r ∈ R`, every symbol `a`
with coefficient `1 - r p` and every Schwartz function `u`, with `w = ψ₁ · Op(B(r)) u`,

`ψ · Op(a) w = ψ · u + r Op(ψ τ(r)) u`. -/
theorem exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq
    (B : WeakParameterSymbol n R V V d 0) {K : ℕ} (hK : K ≠ 0) {M : ℝ} (hM : d - K ≤ M)
    (σ : WeakParameterSymbol n R V V d M)
    (hσ : ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {a : Symbol n V V μ},
      a.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
      ∀ q : CoordinateSpace n × CoordinateSpace n,
        ∑ k ∈ range K, (a.sharpTerm (B.toSymbol hr) k).coefficient q =
          ContinuousLinearMap.id ℂ V + r • σ.coefficient q r)
    {ψ ψ₁ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₁c : HasCompactSupport ψ₁)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V M,
      (∀ s : ℝ, ∃ C, ∀ r, ∀ hc : ((Symbol.ofSpatial
        (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
          (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hc s‖ ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {a : Symbol n V V μ},
        a.coefficient = (fun q ↦ 1 - (r : ℂ) • p.coefficient q) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              B).toSymbol r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue a.coefficient w x =
            (ψ x : ℂ) • u x + (r : ℂ) • quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  obtain ⟨τ, hτ, hid⟩ :=
    exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq hψ₁ B hK hM σ hσ hψ hψ₁c hψψ₁
  exact ⟨τ, Symbol.exists_norm_quantizeSobolev_ofSpatial_comp_le hτ hψ hψc, hid⟩

/-- **The localized right parametrix of `1 - r A` with a uniformly bounded remainder.** Let `p` be
parameter-elliptic on `R`, and `N ≥ 1`. Let `ψ`, `ψ₁` be compactly supported smooth real functions
of the position, `ψ₁` equal to `1` near the support of `ψ`. There are symbols `τ(r)` of order
`d - N`, `r ∈ R`, such that the operators `Op(ψ τ(r)) : H^s → H^{s + N - d}` are bounded uniformly
in `r ∈ R`, for every `s`, and such that for every `r ∈ R`, every symbol `a` with coefficient
`1 - r p` and every Schwartz function `u`, with `w = ψ₁ · Op(Bₙ(r)) u`, where `Bₙ` is the
truncated right parametrix of `1 - r p`,

`ψ · Op(a) w = ψ · u + r Op(ψ τ(r)) u`. -/
theorem exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add
    (hp : p.IsParameterElliptic R) {N : ℕ} (hN : N ≠ 0) {ψ ψ₁ : CoordinateSpace n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hψ₁c : HasCompactSupport ψ₁) (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (d - N),
      (∀ s : ℝ, ∃ C, ∀ r, ∀ hc : ((Symbol.ofSpatial
        (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
          (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hc s‖ ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {a : Symbol n V V μ},
        a.coefficient = (fun q ↦ 1 - (r : ℂ) • p.coefficient q) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              (rightNormalizedResolventParametrix p hp N)).toSymbol r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue a.coefficient w x =
            (ψ x : ℂ) • u x + (r : ℂ) • quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  obtain ⟨σ, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_rightNormalizedResolventParametrix_eq_add (hp := hp) hN hN
  exact exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq _ hN le_rfl
    (inclusion (by simp) le_rfl σ) (fun hr _ ha q ↦ by simpa using hσ hr ha q) hψ hψc hψ₁ hψ₁c
    hψψ₁

end Sobolev

/-! ### The left parametrix as an operator -/

section Operator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {d : ℝ}
  {p : Symbol n V V d} {hp : p.IsParameterElliptic R}

/-- The symbol `1 - r p`, at the order `max 0 d`, and its quantization `u ↦ u - r Op(p) u`. -/
theorem _root_.TauCeti.Symbol.exists_coefficient_eq_one_sub_smul (p : Symbol n V V d) (r : ℂ) :
    ∃ a : Symbol n V V (max 0 d), a.coefficient = (fun q ↦ 1 - r • p.coefficient q) ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n),
        quantizeSchwartzValue a.coefficient u x =
          u x - r • quantizeSchwartzValue p.coefficient u x := by
  refine ⟨Symbol.inclusion (le_max_left 0 d) (Symbol.const 1) -
    r • Symbol.inclusion (le_max_right 0 d) p,
    funext fun q ↦ by simp [Symbol.coefficient_const], fun u x ↦ ?_⟩
  rw [Symbol.coefficient_sub, Symbol.quantizeSchwartzValue_coefficient_sub, Symbol.coefficient_smul,
    quantizeSchwartzValue_smul_left]
  simp [Symbol.coefficient_inclusion]

/-- The operator identity behind both parametrices. Let `c` be weakly parameter-dependent, and
suppose that at `r ∈ R` the first `N` composition terms of `c(r)` with `1 - r p` add up to the
identity plus a symbol `E`. Then `Op(c(r)) (u - r Op(p) u) = u + Op(E) u - r Op(R_N(c(r), p)) u`,
where `R_N(c(r), p)` is the remainder of the composition expansion of `c(r)` with `p`. -/
private theorem quantizeSchwartzValue_sub_smul_eq_add {μ ν : ℝ}
    (c : WeakParameterSymbol n R V V d μ) (hpc : p.HasCompactSpatialSupport) (N : ℕ) {r : ℂ}
    (hr : r ∈ R) (E : Symbol n V V ν)
    (hE : ∀ q, c.coefficient q r - r • ∑ k ∈ range N,
      (c.sharpTerm (ofSymbol p : WeakParameterSymbol n R V V d d) k).coefficient q r =
        ContinuousLinearMap.id ℂ V + E.coefficient q)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (c.toSymbol hr).coefficient
        (u - r • (hpc.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
          (p.contDiff_quantizeSchwartzValue u)) x =
      u x + quantizeSchwartzValue E.coefficient u x -
        r • quantizeSchwartzValue ((c.toSymbol hr).sharpRemainder p hpc N).coefficient u x := by
  set cr := c.toSymbol hr
  -- The symbol identity `c(r) - r (c(r) # p) = 1 + E - r R_N(c(r), p)`.
  have hsym (q : CoordinateSpace n × CoordinateSpace n) :
      cr.coefficient q + (-r) • (cr.sharp p hpc).coefficient q =
        ContinuousLinearMap.id ℂ V + E.coefficient q +
          (-r) • (cr.sharpRemainder p hpc N).coefficient q := by
    have h : (cr.sharp p hpc).coefficient q = ∑ k ∈ range N,
        (c.sharpTerm (ofSymbol p : WeakParameterSymbol n R V V d d) k).coefficient q r +
          (cr.sharpRemainder p hpc N).coefficient q := by
      rw [Symbol.coefficient_sharpRemainder, Pi.sub_apply, Finset.sum_apply]
      simp [cr, ← coefficient_toSymbol _ hr, toSymbol_sharpTerm, toSymbol_ofSymbol]
    rw [h, ← hE q, coefficient_toSymbol]
    simp only [neg_smul, smul_add]
    abel
  obtain ⟨C, -, hC⟩ := cr.exists_bound_coefficient_slice x
  -- `E - r R_N(c(r), p)`, at a common order.
  set F := Symbol.inclusion (le_max_left ν (μ + d - N)) E +
    Symbol.inclusion (le_max_right ν (μ + d - N)) ((-r) • cr.sharpRemainder p hpc N)
  calc _ = quantizeSchwartzValue (cr.coefficient + ((-r) • cr.sharp p hpc).coefficient) u x := by
        rw [Symbol.quantizeSchwartzValue_coefficient_add, Symbol.coefficient_smul,
          quantizeSchwartzValue_smul_left,
          Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hpc, sub_eq_add_neg,
          ← neg_smul, quantizeSchwartzValue_add_right
            (cr.continuous_coefficient_slice x).aestronglyMeasurable hC,
          quantizeSchwartzValue_smul_right]
    _ = quantizeSchwartzValue ((Symbol.const (ContinuousLinearMap.id ℂ V)).coefficient +
        F.coefficient) u x := by
        congr 1
        funext q
        simpa [F, Symbol.coefficient_const, add_assoc] using hsym q
    _ = _ := by
        rw [Symbol.quantizeSchwartzValue_coefficient_add, Symbol.coefficient_add,
          Symbol.quantizeSchwartzValue_coefficient_add]
        simp only [Symbol.quantizeSchwartzValue_const, Symbol.coefficient_inclusion,
          Symbol.coefficient_smul, quantizeSchwartzValue_smul_left, ContinuousLinearMap.id_apply]
        module

/-- **The truncated left parametrix of `1 - r Op(p)`.** Let `p` be a symbol of order `d`,
vanishing at the positions outside a compact set and parameter-elliptic on `R`, and let `N ≥ 1`.
There are symbols `T(r)` of order `d - N`, one for each `r ∈ R`, with every seminorm bounded
uniformly in `r`, such that the quantization of the truncated left parametrix `Bₙ` of `1 - r p`
satisfies, for every Schwartz function `u`,

`Op(Bₙ(r)) (u - r Op(p) u) = u + r Op(T(r)) u`. -/
theorem exists_quantizeSchwartzValue_leftNormalizedResolventParametrix_eq_add
    (hpc : p.HasCompactSpatialSupport) {N : ℕ} (hN : N ≠ 0) :
    ∃ T : R → Symbol n V V (d - N),
      (∀ (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
        BddAbove (Set.range fun r ↦ Symbol.seminorm K α β (T r))) ∧
      ∀ (r : R) (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n),
        quantizeSchwartzValue
            ((leftNormalizedResolventParametrix p hp N).toSymbol r.property).coefficient
            (u - (r : ℂ) • (hpc.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
              (p.contDiff_quantizeSchwartzValue u)) x =
          u x + (r : ℂ) • quantizeSchwartzValue (T r).coefficient u x := by
  obtain ⟨σ, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_leftNormalizedResolventParametrix_eq_add (hp := hp) hN hN
  set B := leftNormalizedResolventParametrix p hp N
  set σ' := inclusion (by simp : d - ((min N N : ℕ) : ℝ) ≤ d - N) le_rfl σ
  have hrem : (0 : ℝ) + d - N ≤ d - N := by simp
  refine ⟨fun r ↦ σ'.toSymbol r.property -
    Symbol.inclusion hrem ((B.toSymbol r.property).sharpRemainder p hpc N),
    fun K α β ↦ Symbol.bddAbove_seminorm_sub_inclusion hrem (σ'.bddAbove_seminorm_toSymbol K α β)
      (B.bddAbove_seminorm_sharpRemainder_toSymbol hpc N K α β), fun ⟨r, hr⟩ u x ↦ ?_⟩
  obtain ⟨a, ha, -⟩ := p.exists_coefficient_eq_one_sub_smul r
  rw [quantizeSchwartzValue_sub_smul_eq_add B hpc N hr (r • σ'.toSymbol hr) fun q ↦ by
      rw [← sum_coefficient_sharpTerm_of_coefficient_eq_one_sub_smul B hr ha hN q, hσ hr ha q]
      simp [σ']]
  simp only [Symbol.coefficient_smul, quantizeSchwartzValue_smul_left, Symbol.coefficient_sub,
    Symbol.quantizeSchwartzValue_coefficient_sub, Symbol.coefficient_inclusion, smul_sub]
  abel

/-- **A left parametrix of `1 - r Op(p)`.** Let `p` be a symbol of order `d`, vanishing at the
positions outside a compact set and parameter-elliptic on `R`, and let `b` be an asymptotic sum of
the terms `qⱼ` of the formal left parametrix of `1 - r p`. For every `K ≥ 1` there are a weakly
parameter-dependent symbol `ρ` of frequency order `-K` and symbols `T(r)` of order `d - K`, one for
each `r ∈ R`, with every seminorm bounded uniformly in `r`, such that for every Schwartz function
`u`

`Op(b(r)) (u - r Op(p) u) = u + Op(ρ(r)) u + r Op(T(r)) u`. -/
theorem exists_quantizeSchwartzValue_eq_add_of_isAsymptoticSum_leftNormalizedResolventTerms
    (hpc : p.HasCompactSpatialSupport) {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsAsymptoticSum (leftNormalizedResolventTerms p hp)) {K : ℕ} (hK : K ≠ 0) :
    ∃ (ρ : WeakParameterSymbol n R V V d (-(K : ℝ))) (T : R → Symbol n V V (d - K)),
      (∀ (L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
        BddAbove (Set.range fun r ↦ Symbol.seminorm L α β (T r))) ∧
      ∀ (r : R) (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n),
        quantizeSchwartzValue (b.toSymbol r.property).coefficient
            (u - (r : ℂ) • (hpc.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
              (p.contDiff_quantizeSchwartzValue u)) x =
          u x + quantizeSchwartzValue (ρ.toSymbol r.property).coefficient u x +
            (r : ℂ) • quantizeSchwartzValue (T r).coefficient u x := by
  obtain ⟨ρ, σ, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_leftNormalizedResolventTerms hb hK
  have hrem : -((0 : ℕ) : ℝ) + d - K ≤ d - K := by simp
  refine ⟨ρ, fun r ↦
    σ.toSymbol r.property -
      Symbol.inclusion hrem ((b.toSymbol r.property).sharpRemainder p hpc K),
    fun L α β ↦ Symbol.bddAbove_seminorm_sub_inclusion hrem (σ.bddAbove_seminorm_toSymbol L α β)
      (b.bddAbove_seminorm_sharpRemainder_toSymbol hpc K L α β), fun ⟨r, hr⟩ u x ↦ ?_⟩
  obtain ⟨a, ha, -⟩ := p.exists_coefficient_eq_one_sub_smul r
  -- `ρ(r) + r σ(r)`, at a common order.
  set E := Symbol.inclusion (le_max_left (-(K : ℝ)) (d - K)) (ρ.toSymbol hr) +
    Symbol.inclusion (le_max_right (-(K : ℝ)) (d - K)) (r • σ.toSymbol hr)
  rw [quantizeSchwartzValue_sub_smul_eq_add b hpc K hr E fun q ↦ by
      rw [← sum_coefficient_sharpTerm_of_coefficient_eq_one_sub_smul b hr ha hK q, hσ hr ha q]
      simp [E, add_assoc],
    Symbol.coefficient_add, Symbol.quantizeSchwartzValue_coefficient_add]
  simp only [Symbol.coefficient_inclusion, Symbol.coefficient_smul, quantizeSchwartzValue_smul_left,
    Symbol.coefficient_sub, Symbol.quantizeSchwartzValue_coefficient_sub, smul_sub]
  abel

end Operator

end WeakParameterSymbol

end TauCeti
