/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Balakrishnan
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Composition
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

If moreover `B` and `σ` decay in the parameter (`TauCeti.WeakParameterSymbol.HasParameterDecay`),
the factor `r` of the remainder is absorbed: there are symbols `τ(r)` of order `M - d`, with
seminorms bounded uniformly in `r ∈ R`, such that `ψ · Op(1 - r p) w = ψ · u + Op(ψ τ(r)) u`
(`exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq_unscaled` and
`exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq_unscaled`, in the namespace
`TauCeti.WeakParameterSymbol`).
This bound does not degrade as `r` grows, which matters when `R` is unbounded. Here
`τ(r) = r σ(r) - R_K(p, r ψ₁ B(r))`: the remainder of the composition expansion is linear in its
right factor, and `r ψ₁ B(r)` is a weakly parameter-dependent symbol of frequency order `-d`.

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
of order `d - N` with uniformly bounded seminorms. Its weakly parametric form is not stated here,
although its ingredients are available: `ψ₁ Bₙ` vanishes outside one compact set of positions for
all parameters (`TauCeti.WeakParameterSymbol.hasCompactSpatialSupport_ofSymbol_ofSpatial_comp`), so
`R_N(p, ψ₁ Bₙ(r))` is the value at `r` of the weakly parameter-dependent remainder
`TauCeti.WeakParameterSymbol.sharpRemainder` of frequency order `d - N`
(`TauCeti.WeakParameterSymbol.toSymbol_sharpRemainder`). For the left parametrix, whose right
factor is `p` itself, the corresponding statement is proved
(`TauCeti.WeakParameterSymbol.exists_leftNormalizedResolventParametrix_sub_smul_sharp_eq_add`).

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
* `exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq_unscaled`,
  `exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq_unscaled`, in the namespace
  `TauCeti.WeakParameterSymbol`: the same for a decaying right parametrix, with a remainder without
  the factor `r`, bounded uniformly in all of `R`.
* `WeakParameterSymbol.exists_smul_quantizeSchwartzValue_rightNormalizedResolventParametrix_eq_add`:
  the right parametrix operator identity, with uniformly bounded remainder symbols.
* `exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add`:
  for compactly supported `ψ`, the remainder operators are bounded `H^s → H^{s + N - d}` uniformly
  in `r ∈ R`.
* `TauCeti.WeakParameterSymbol.exists_leftNormalizedResolventParametrix_sub_smul_sharp_eq_add`: the
  symbol `Bₙ - r (Bₙ # p)` of the truncated left parametrix composed with `1 - r Op(p)` is
  `1 + r T(r)`, with `T` weakly parameter-dependent of frequency order `d - N`.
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
* `HasParameterDecay.exists_quantizeSchwartzValue_eq_smul`, in the namespace
  `TauCeti.WeakParameterSymbol`: a decaying symbol `a` has a decay witness `b` of frequency order
  lowered by `d` with `Op(b(r)) = r Op(a(r))`.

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
      (hψ.smul contDiff_const))).comp B).toSymbol hr).coefficient (x, ξ) = 0 :=
  (coefficient_toSymbol _ hr _).trans
    (coefficient_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport hψ B hx ξ r)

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

/-! ### Absorbing the parameter -/

section Decay

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {d m : ℝ}

/-- **A decaying symbol absorbs the parameter.** If `a` decays in the parameter, a decay witness
`b`, a weakly parametric symbol of frequency order `m - d`, is `b(r) = r a(r)` at every `r ∈ R`. So
`b(r)` vanishes at the positions outside any set `K` outside which `a(r)` vanishes, and
`Op(b(r)) = r Op(a(r))`. -/
theorem HasParameterDecay.exists_quantizeSchwartzValue_eq_smul
    {a : WeakParameterSymbol n R V W d m} (ha : a.HasParameterDecay) {K : Set (CoordinateSpace n)}
    (haK : ∀ (r : R) (x : CoordinateSpace n), x ∉ K → ∀ ξ,
      (a.toSymbol r.property).coefficient (x, ξ) = 0) :
    ∃ b : WeakParameterSymbol n R V W d (m - d),
      (∀ (r : R) (x : CoordinateSpace n), x ∉ K → ∀ ξ,
        (b.toSymbol r.property).coefficient (x, ξ) = 0) ∧
      ∀ (r : R) (u : 𝓢(CoordinateSpace n, V)),
        quantizeSchwartzValue (b.toSymbol r.property).coefficient u =
          (r : ℂ) • quantizeSchwartzValue (a.toSymbol r.property).coefficient u := by
  obtain ⟨b, hb⟩ := hasParameterDecay_iff.1 ha
  have hba (r : R) :
      (b.toSymbol r.property).coefficient = (r : ℂ) • (a.toSymbol r.property).coefficient :=
    funext fun z ↦ by simpa only [coefficient_toSymbol, Pi.smul_apply] using hb z r
  exact ⟨b, fun r x hx ξ ↦ by rw [hba, Pi.smul_apply, haK r x hx ξ, smul_zero],
    fun r u ↦ funext fun y ↦ by rw [hba, quantizeSchwartzValue_smul_left, Pi.smul_apply]⟩

end Decay

section Parametrix

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {d : ℝ}
  {p : Symbol n V V d}

/-- The composition `(1 - r p) # c(r)` of `1 - r p` with the value of a weakly
parameter-dependent symbol `c` with compact spatial support is `1 + r (S - R_N(p, c(r)))`, after
multiplication by a scalar `t`, as soon as its first `N ≥ 1` composition terms are `1 + r S`. -/
private theorem smul_coefficient_sharp_toSymbol_eq {μ μ' : ℝ}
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
from the composition terms of a symbol `a` with `ψ₁ B(r)`. -/
private theorem smul_coefficient_sharpTerm_cutoffParametrix (B : WeakParameterSymbol n R V V d 0)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) {r : ℂ} (hr : r ∈ R) {μ : ℝ}
    (a : Symbol n V V μ) (k : ℕ) (x ξ : CoordinateSpace n) :
    (ψ x : ℂ) • (a.sharpTerm ((cutoffParametrix hψ₁ B).toSymbol hr) k).coefficient (x, ξ) =
      (ψ x : ℂ) • (a.sharpTerm (B.toSymbol hr) k).coefficient (x, ξ) := by
  have hQB : ∀ᶠ y in 𝓝ˢ (tsupport fun y ↦ (ψ y : ℂ)), ∀ ξ,
      ((cutoffParametrix hψ₁ B).toSymbol hr).coefficient (y, ξ) =
        (B.toSymbol hr).coefficient (y, ξ) := by
    have hts : tsupport (fun y ↦ (ψ y : ℂ)) = tsupport ψ := by
      simp [tsupport, Function.support]
    rw [hts]
    filter_upwards [hψψ₁] with y hy ξ
    simp [cutoffParametrix, hy]
  -- `ψ a`, as the left factor of the composition terms.
  have hΨA (y ξ : CoordinateSpace n) :
      ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
        (hψ.smul contDiff_const)).comp a).coefficient (y, ξ) =
        (ψ y : ℂ) • a.coefficient (y, ξ) := by
    simp [ContinuousLinearMap.smul_comp, Complex.coe_smul]
  rw [← Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq hΨA
      (.of_forall fun _ _ ↦ rfl) k x ξ,
    Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq hΨA hQB k x ξ]

omit [CompleteSpace V] in
/-- If the first `K` composition terms of a symbol `a` with `B(r)` add up to `1 + r S` at
`(x, ξ)`, then so do those with the cut-off `ψ₁ B(r)`, after multiplication by `ψ`. -/
private theorem smul_sum_coefficient_sharpTerm_cutoffParametrix_eq
    (B : WeakParameterSymbol n R V V d 0) {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) {r : ℂ} (hr : r ∈ R) {μ : ℝ}
    {a : Symbol n V V μ} {K : ℕ} {x ξ : CoordinateSpace n} {S : V →L[ℂ] V}
    (h : ∑ k ∈ range K, (a.sharpTerm (B.toSymbol hr) k).coefficient (x, ξ) =
      ContinuousLinearMap.id ℂ V + r • S) :
    (ψ x : ℂ) • ∑ k ∈ range K,
        (a.sharpTerm ((cutoffParametrix hψ₁ B).toSymbol hr) k).coefficient (x, ξ) =
      (ψ x : ℂ) • (ContinuousLinearMap.id ℂ V + r • S) := by
  rw [Finset.smul_sum]
  simp_rw [smul_coefficient_sharpTerm_cutoffParametrix hψ₁ B hψ hψψ₁ hr a _ x ξ]
  rw [← Finset.smul_sum, h]

omit [CompleteSpace V] in
/-- A Schwartz function `w` equal to `Op(ψ₁ B(r)) u` is the Schwartz function built from the
compactly supported smooth function `Op(ψ₁ B(r)) u`. -/
private theorem eq_toSchwartzMap_quantizeSchwartzValue_cutoffParametrix
    (B : WeakParameterSymbol n R V V d 0) (hψ₁c : HasCompactSupport ψ₁) {r : ℂ} (hr : r ∈ R)
    {u w : 𝓢(CoordinateSpace n, V)}
    (hw : ⇑w = quantizeSchwartzValue ((cutoffParametrix hψ₁ B).toSymbol hr).coefficient u) :
    w = ((hasCompactSpatialSupport_cutoffParametrix hψ₁ B hψ₁c
      hr).hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
        (Symbol.contDiff_quantizeSchwartzValue _ u) :=
  SchwartzMap.ext fun y ↦ by rw [hw, HasCompactSupport.toSchwartzMap_toFun]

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
      hK (t := ψ x) (q := (x, ξ)) (S := σ.coefficient (x, ξ) r)
        (smul_sum_coefficient_sharpTerm_cutoffParametrix_eq hψ₁ B hψ hψψ₁ r.property
          (hσ r.property ha (x, ξ)))
    -- `w` is `Op(ψ₁ B(r)) u`, so the operator identity follows from the symbol identity.
    rw [eq_toSchwartzMap_quantizeSchwartzValue_cutoffParametrix hψ₁ B hψ₁c r.property hw,
      Symbol.smul_quantizeSchwartzValue_sharp_eq_add (hQ r) ((r : ℂ) •
        (σ.toSymbol r.property - Symbol.inclusion hord (p.sharpRemainder _ (hQ r) K))) hψ u x
        fun ξ ↦ (hsharp ξ).trans (by simp),
      Symbol.comp_smul, Symbol.coefficient_smul, quantizeSchwartzValue_smul_left]

/-- **The composition with a decaying symbol.** Let `Qd = r Q` be a decay witness of `Q`
(`TauCeti.WeakParameterSymbol.HasParameterDecay`). If the first `K ≥ 1` composition terms of a
symbol `a` with coefficient `1 - r p` with `Q(r)` are `1 + r S` after multiplication by a scalar
`t`, then `t (a # Q(r)) = t (1 + r S - R_K(p, Qd(r)))`: the factor `r` of the remainder of the
composition expansion is absorbed by `Qd`. -/
private theorem smul_coefficient_sharp_toSymbol_eq_add_sub {μ μ' : ℝ}
    {Q : WeakParameterSymbol n R V V d μ'} {Qd : WeakParameterSymbol n R V V d (μ' - d)}
    (hQd : ∀ q r, Qd.coefficient q r = r • Q.coefficient q r) {r : ℂ} (hr : r ∈ R)
    (hQ : (Q.toSymbol hr).HasCompactSpatialSupport)
    (hQdc : (Qd.toSymbol hr).HasCompactSpatialSupport) {a : Symbol n V V μ}
    (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q) {K : ℕ} (hK : K ≠ 0) {t : ℂ}
    {q : CoordinateSpace n × CoordinateSpace n} {S : V →L[ℂ] V}
    (h : t • ∑ k ∈ range K, (a.sharpTerm (Q.toSymbol hr) k).coefficient q =
      t • (ContinuousLinearMap.id ℂ V + r • S)) :
    t • (a.sharp (Q.toSymbol hr) hQ).coefficient q = t • (ContinuousLinearMap.id ℂ V +
      (r • S - (p.sharpRemainder (Qd.toSymbol hr) hQdc K).coefficient q)) := by
  have hR : r • (p.sharpRemainder (Q.toSymbol hr) hQ K).coefficient q =
      (p.sharpRemainder (Qd.toSymbol hr) hQdc K).coefficient q := by
    rw [← Pi.smul_apply, ← Symbol.coefficient_smul, ← Symbol.sharpRemainder_smul]
    refine congrFun (Symbol.coefficient_sharpRemainder_congr _ _ rfl (funext fun q ↦ ?_) K) q
    rw [Symbol.coefficient_smul, Pi.smul_apply, coefficient_toSymbol, coefficient_toSymbol, hQd]
  rw [smul_coefficient_sharp_toSymbol_eq hr hQ ha hK h, smul_sub, hR]

omit [CompleteSpace V] in
/-- A decaying symbol `B` cut off by `ψ₁` decays in the parameter: `r ψ₁ B(r) = Qd(r)` for a
weakly parameter-dependent symbol `Qd` of frequency order `-d`, which vanishes at the positions
outside the support of `ψ₁`. -/
private theorem exists_decay_cutoffParametrix {B : WeakParameterSymbol n R V V d 0}
    (hB : B.HasParameterDecay) :
    ∃ Qd : WeakParameterSymbol n R V V d (0 + 0 - d),
      (∀ q r, Qd.coefficient q r = r • (cutoffParametrix hψ₁ B).coefficient q r) ∧
      ∀ x ∉ tsupport ψ₁, ∀ ξ, ∀ r ∈ R, Qd.coefficient (x, ξ) r = 0 := by
  obtain ⟨Qd, hQd⟩ := hasParameterDecay_iff.1 (hB.comp_right (ofSymbol (Symbol.ofSpatial (n := n)
    (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))))
  refine ⟨Qd, hQd, fun x hx ξ r hr ↦ ?_⟩
  rw [hQd, ← coefficient_toSymbol _ hr,
    coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport hψ₁ B hr hx ξ,
    smul_zero]

/-- **A decaying right parametrix of `1 - r p` as an operator identity, uniformly in the
parameter.** Let `B` be a weakly parameter-dependent symbol of frequency order `0` which decays in
the parameter (`TauCeti.WeakParameterSymbol.HasParameterDecay`), and whose first `K ≥ 1`
composition terms with `1 - r p` add up to the identity plus `r σ(r)`, for a weakly
parameter-dependent symbol `σ` of frequency order `M ≥ d - K` which decays in the parameter, at
every parameter `r ∈ R`. Let `ψ`, `ψ₁` be smooth real functions of the position, `ψ₁` compactly
supported and equal to `1` near the support of `ψ`. There are symbols `τ(r)` of order `M - d`,
`r ∈ R`, each of whose seminorms is bounded uniformly in `r`, such that for every `r ∈ R`, every
symbol `a` with coefficient `1 - r p` and every Schwartz function `u`, with `w = ψ₁ · Op(B(r)) u`,

`ψ · Op(a) w = ψ · u + Op(ψ τ(r)) u`.

Unlike `exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`, the remainder carries no
factor `r`, so it stays bounded for large `r` when `R` is unbounded. It is
`τ(r) = ρ(r) - R_K(p, r ψ₁ B(r))`, where `ρ(r) = r σ(r)`: the remainder `R_K` of the composition
expansion is linear in its right factor, and `r ψ₁ B(r)` is weakly parameter-dependent of
frequency order `-d`. -/
theorem exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq_unscaled
    (B : WeakParameterSymbol n R V V d 0) (hB : B.HasParameterDecay) {K : ℕ} (hK : K ≠ 0) {M : ℝ}
    (hM : d - K ≤ M) (σ : WeakParameterSymbol n R V V d M) (hσd : σ.HasParameterDecay)
    (hσ : ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {a : Symbol n V V μ},
      a.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
      ∀ q : CoordinateSpace n × CoordinateSpace n,
        ∑ k ∈ range K, (a.sharpTerm (B.toSymbol hr) k).coefficient q =
          ContinuousLinearMap.id ℂ V + r • σ.coefficient q r)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₁c : HasCompactSupport ψ₁)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (M - d),
      (∀ (L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
        ∃ C, ∀ r, Symbol.seminorm L α β (τ r) ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {a : Symbol n V V μ},
        a.coefficient = (fun q ↦ 1 - (r : ℂ) • p.coefficient q) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              B).toSymbol r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue a.coefficient w x =
            (ψ x : ℂ) • u x + quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  -- The cut-off parametrix `ψ₁ B` and its decay witness `Qd = r ψ₁ B` of order `-d`.
  obtain ⟨Qd, hQd, hQd0⟩ := exists_decay_cutoffParametrix hψ₁ hB
  have hQ (r : R) := hasCompactSpatialSupport_cutoffParametrix hψ₁ B hψ₁c r.property
  have hQdc (r : R) : (Qd.toSymbol r.property).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport ψ₁, hψ₁c, fun x hx ξ ↦ by
      rw [coefficient_toSymbol]; exact hQd0 x hx ξ r r.property⟩
  -- The decay witness `ρ = r σ` of order `M - d`.
  obtain ⟨ρ, hρ⟩ := hasParameterDecay_iff.1 hσd
  have hord : d + (0 + 0 - d) - (K : ℝ) ≤ M - d := by linarith
  refine ⟨fun r ↦ ρ.toSymbol r.property -
    Symbol.inclusion hord (p.sharpRemainder (Qd.toSymbol r.property) (hQdc r) K),
    fun L α β ↦ ?_, ?_⟩
  · -- `ρ(r)` and `R_K(p, Qd(r))` have seminorms bounded uniformly in `r`.
    obtain ⟨C₁, hC₁⟩ := bddAbove_def.1 (ρ.bddAbove_seminorm_toSymbol L α β)
    obtain ⟨C₂, hC₂⟩ := bddAbove_def.1 (bddAbove_seminorm_sharpRemainder_toSymbol_right p Qd
      (L := ⟨tsupport ψ₁, hψ₁c⟩) hQd0 hQdc K L α β)
    exact ⟨C₁ + C₂, fun r ↦ (map_sub_le_add _ _ _).trans (add_le_add (hC₁ _ ⟨r, rfl⟩)
      ((Symbol.seminorm_inclusion_le _ L α β _).trans (hC₂ _ ⟨r, rfl⟩)))⟩
  · intro r μ a ha u w hw x
    -- The symbol identity `ψ (a # (ψ₁ B(r))) = ψ (1 + τ(r))` at `x`.
    have hsharp (ξ : CoordinateSpace n) := smul_coefficient_sharp_toSymbol_eq_add_sub hQd
      r.property (hQ r) (hQdc r) ha hK (t := ψ x) (q := (x, ξ))
      (S := σ.coefficient (x, ξ) r)
        (smul_sum_coefficient_sharpTerm_cutoffParametrix_eq hψ₁ B hψ hψψ₁ r.property
          (hσ r.property ha (x, ξ)))
    -- `w` is `Op(ψ₁ B(r)) u`, so the operator identity follows from the symbol identity.
    rw [eq_toSchwartzMap_quantizeSchwartzValue_cutoffParametrix hψ₁ B hψ₁c r.property hw,
      Symbol.smul_quantizeSchwartzValue_sharp_eq_add (hQ r) _ hψ u x fun ξ ↦
        (hsharp ξ).trans ?_]
    rw [← hρ]
    simp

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

/-- **A localized decaying right parametrix of `1 - r A` with a remainder bounded uniformly in the
parameter.** Let `B` be a weakly parameter-dependent symbol of frequency order `0` which decays in
the parameter, and whose first `K ≥ 1` composition terms with `1 - r p` add up to the identity plus
`r σ(r)`, for a weakly parameter-dependent symbol `σ` of frequency order `M ≥ d - K` which decays
in the parameter, at every parameter `r ∈ R`. Let `ψ`, `ψ₁` be compactly supported smooth real
functions of the position, `ψ₁` equal to `1` near the support of `ψ`. There are symbols `τ(r)` of
order `M - d`, `r ∈ R`, such that the operators `Op(ψ τ(r)) : H^s → H^{s + d - M}` are bounded
uniformly in `r ∈ R`, for every `s`, and such that for every `r ∈ R`, every symbol `a` with
coefficient `1 - r p` and every Schwartz function `u`, with `w = ψ₁ · Op(B(r)) u`,

`ψ · Op(a) w = ψ · u + Op(ψ τ(r)) u`. -/
theorem exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq_unscaled
    (B : WeakParameterSymbol n R V V d 0) (hB : B.HasParameterDecay) {K : ℕ} (hK : K ≠ 0) {M : ℝ}
    (hM : d - K ≤ M) (σ : WeakParameterSymbol n R V V d M) (hσd : σ.HasParameterDecay)
    (hσ : ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {a : Symbol n V V μ},
      a.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
      ∀ q : CoordinateSpace n × CoordinateSpace n,
        ∑ k ∈ range K, (a.sharpTerm (B.toSymbol hr) k).coefficient q =
          ContinuousLinearMap.id ℂ V + r • σ.coefficient q r)
    {ψ ψ₁ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₁c : HasCompactSupport ψ₁)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (M - d),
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
            (ψ x : ℂ) • u x + quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  obtain ⟨τ, hτ, hid⟩ := exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq_unscaled
    hψ₁ B hB hK hM σ hσd hσ hψ hψ₁c hψψ₁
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

/-- **The composition of the truncated left parametrix with `1 - r p`.** Let `p` be a symbol of
order `d`, vanishing at the positions outside a compact set and parameter-elliptic on `R`, and let
`Bₙ` be the sum of the first `N ≥ 1` terms of the formal left parametrix of `1 - r p`. There is a
weakly parameter-dependent symbol `T` of frequency order `d - N` such that for every `r ∈ R`

`Bₙ(r) - r (Bₙ # p)(r) = 1 + r T(r)`,

where the left side is the symbol of the operator `Op(Bₙ(r)) (1 - r Op(p))`. -/
theorem exists_leftNormalizedResolventParametrix_sub_smul_sharp_eq_add
    (hp : p.IsParameterElliptic R) (hpc : p.HasCompactSpatialSupport) {N : ℕ} (hN : N ≠ 0) :
    ∃ T : WeakParameterSymbol n R V V d (d - N),
      ∀ (q : CoordinateSpace n × CoordinateSpace n), ∀ r ∈ R,
        (leftNormalizedResolventParametrix p hp N).coefficient q r -
            r • ((leftNormalizedResolventParametrix p hp N).sharp (ofSymbol p)
              hpc.ofSymbol).coefficient q r =
          ContinuousLinearMap.id ℂ V + r • T.coefficient q r := by
  obtain ⟨σ, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_leftNormalizedResolventParametrix_eq_add (hp := hp) hN hN
  set B := leftNormalizedResolventParametrix p hp N
  refine ⟨inclusion (by simp) le_rfl σ -
    inclusion (by simp) le_rfl (B.sharpRemainder (ofSymbol p) hpc.ofSymbol N), fun q r hr ↦ ?_⟩
  obtain ⟨a, ha, -⟩ := p.exists_coefficient_eq_one_sub_smul r
  have h := hσ hr ha q
  rw [sum_coefficient_sharpTerm_of_coefficient_eq_one_sub_smul B hr ha hN q] at h
  rw [sub_eq_iff_eq_add] at h ⊢
  simp only [h, coefficient_sub, coefficient_inclusion, coefficient_sharpRemainder, Pi.sub_apply,
    Finset.sum_apply, smul_sub]
  abel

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
