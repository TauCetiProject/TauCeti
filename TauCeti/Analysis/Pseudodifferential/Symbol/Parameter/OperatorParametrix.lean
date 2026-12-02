/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.TruncatedParametrix
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Analysis.Pseudodifferential.Composition.Expansion

/-!
# The right parametrix of a differential operator with parameter

Let `a((x, ξ), z)` be a strongly parameter-dependent symbol of order `m` (`TauCeti.ParameterSymbol`)
which is elliptic with parameter and polynomial of degree less than `d` in the frequency, such as
the symbol of `A - z` for an elliptic differential operator `A` of order `2` whose principal symbol
takes no values in `Λ` (then `m = 2`, since `z` counts as two frequency orders); the symbol
`(s + ‖ξ‖²) - z` of `s - Δ - z` is an example (`TauCeti.ParameterSymbol.shiftedLaplacian`). Its
formal right parametrix `b₀, b₁, …` (`TauCeti.ParameterSymbol.rightInverseTerms`), with `bⱼ` of
order `-m - j`, solves the formal composition equations order by order. This file turns the first
`N` of these terms into a local right-parametrix identity for the operators, whose remainder decays
uniformly in the spectral parameter `z`. It is an input to the comparison of the quantized
parametrix with the resolvent `(A - z)⁻¹`, which this file does not make.

Let `Bₙ = ∑_{j < N} bⱼ` (`TauCeti.ParameterSymbol.rightParametrix`), and let `ψ` and `ψ₁` be
smooth cutoffs in the position, with `ψ₁` compactly supported and equal to `1` near the support of
`ψ`. Then for every spectral parameter `z` and every Schwartz function `u`,

`ψ · Op(a(z)) (ψ₁ · Op(Bₙ(z)) u) = ψ · u + Op(ψ rₙ(z)) u`

(`TauCeti.ParameterSymbol.smul_quantizeSchwartzValue_rightParametrix_eq_add`), with an explicit
remainder symbol `rₙ` of order `-N` (`TauCeti.ParameterSymbol.rightParametrixRemainder`). If
moreover `ψ` has compact support then, since `z` counts as two frequency orders, the remainder
operators have norms

`‖Op(ψ rₙ(z))‖_{H^s → H^s} ≤ C (1 + ‖z‖ ^ (1 / 2)) ^ (-N)`

uniformly in `z ∈ Λ` (`TauCeti.ParameterSymbol.exists_norm_quantizeSobolev_ofSpatial_comp_le`). So
for such `ψ` the localized parametrix inverts `A - z` near the support of `ψ` up to an error of
size `‖z‖ ^ (-N / 2)`.

Two facts make the identity exact. Since `a` is polynomial in the frequency, the composition
expansion of `a(z) # (ψ₁ Bₙ(z))` stops after `d` terms
(`TauCeti.Symbol.coefficient_sharp_eq_sum_of_mixedDeriv_eq_zero`), so no remainder of the ordinary
calculus, whose estimates would not be uniform in `z`, appears. Near the support of `ψ` the cutoff
`ψ₁` is `1`, so it disappears from the terms of the expansion. What is left,
`∑_{k < d} ∑_{j < N} sharpTerm a bⱼ k`, is the identity plus the terms with `j + k ≥ N`, by the
formal composition equations `∑_{j + k = L} sharpTerm a bⱼ k = δ_{L,0}`
(`TauCeti.ParameterSymbol.sum_coefficient_sharpTerm_rightInverseTerms`); those terms have order
`-(j + k) ≤ -N` and make up `rₙ`.

Only the symbol identity `∑_{k < d} sharpTerm a Bₙ k = 1 + rₙ` enters the passage to operators,
not the way `Bₙ` is built. So the operator identities are stated for every pair of
parameter-dependent symbols `B` and `r` with `∑_{k < d} sharpTerm a B k = 1 + r` at every spectral
parameter of `Λ` (`TauCeti.ParameterSymbol.smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`),
and the truncated right parametrix is one instance. Another is Seeley's resolvent parametrix of an
operator `P` of Laplace type, built from a corrected leading symbol: it satisfies the identity for
the symbol of `P - z` at every spectral parameter near the closed negative real axis, including
`z = 0`, where the symbol of `P - z` is not elliptic with parameter.

## A cutoff on the input

The identity above multiplies the output by `ψ`, so it cannot be summed over a family of cutoffs:
`∑ᵢ ψᵢ · Op(a(z)) wᵢ` is not `Op(a(z))` applied to anything. To patch local parametrices into a
right parametrix of `A - z`, the cutoff is put on the input instead. Let `φ` and `ψ` be compactly
supported smooth functions of the position, with `ψ = 1` near the support of `φ`. Then there are
symbols `T(z)` of order `-N`, vanishing at the positions outside the support of `ψ`, with every
seminorm bounded uniformly in `z ∈ Λ`, such that for every Schwartz function `u`

`Op(a(z)) (ψ · Op(Bₙ(z)) (φ · u)) = φ · u + Op(T(z)) u`

(`TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_rightParametrix_eq_add`). The operators
`Op(T(z)) : H^s → H^{s + N}` are then bounded uniformly in `z ∈ Λ`, for every `s`
(`TauCeti.ParameterSymbol.exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add`). Summing
this form over a finite family of cutoffs `φᵢ`, with cutoffs `ψᵢ`, patches the local parametrices
`u ↦ ψᵢ · Op(Bₙ(z)) (φᵢ · u)` over a finite chart atlas of a manifold
(`TauCeti.exists_complexifyLinearMap_sum_rightParametrix_sub_smul_eq_add`).

Since `a` is polynomial in the frequency, `Op(a(z)) (ψ · Op(Bₙ(z)) v) = Op(c(z)) v` for the
parameter-dependent symbol `c = ∑_{k < d} sharpTerm a (ψ Bₙ) k` of order `0`, which is `1 + rₙ` at
the positions where `ψ = 1` nearby. Expanding `c(z) # φ` to `N` terms, those of the constant `1`
reduce to `φ`, those of `rₙ(z)` have order at most `-N`, and the remainder `R_N(c(z), φ)` of order
`-N` has seminorms bounded by finitely many seminorms of `c(z)`
(`TauCeti.Symbol.bddAbove_seminorm_sharpRemainder`), hence uniformly in `z`. Unlike `rₙ`, this
remainder is only bounded, not decaying, in the spectral parameter: away from the support of `φ`,
`c(z)` is a bounded symbol of order `0`.

## Main declarations

* `TauCeti.ParameterSymbol.rightParametrixRemainder`: the remainder of order `-N` of the truncated
  right parametrix `TauCeti.ParameterSymbol.rightParametrix`.
* `TauCeti.ParameterSymbol.sum_coefficient_sharpTerm_rightParametrix`: the symbol identity
  `∑_{k < d} sharpTerm a Bₙ k = 1 + rₙ`.
* `TauCeti.ParameterSymbol.smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`: the operator
  identity above, for every `B` and `r` satisfying the symbol identity;
  `TauCeti.ParameterSymbol.smul_quantizeSchwartzValue_rightParametrix_eq_add` is its instance for
  the truncated right parametrix.
* `TauCeti.ParameterSymbol.exists_norm_quantizeSobolev_ofSpatial_comp_le`: the decay of the
  remainder operators in the spectral parameter.
* `TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`,
  `TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_rightParametrix_eq_add`: the right
  parametrix with a cutoff on the input, with a remainder of order `-N` bounded uniformly in `z`.
* `exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq`,
  `TauCeti.ParameterSymbol.exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add`: its
  remainder operators are bounded `H^s → H^{s + N}` uniformly in `z`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §9 and §11.
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

open Filter Finset TopologicalSpace
open scoped ContDiff Topology SchwartzMap

namespace TauCeti

namespace ParameterSymbol

variable {n : ℕ} {Λ : Opens ℂ} {m : ℝ}

section Parametrix

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [CompleteSpace V] {a : ParameterSymbol n Λ V W m}

/-! ### The remainder of the truncated right parametrix -/

variable (a) in
/-- The remainder of the truncated right parametrix of a symbol `a` elliptic with parameter and
polynomial of degree less than `d` in the frequency: the sum of the composition terms
`sharpTerm a bⱼ k` with `j < N` and `N ≤ j + k < N + d`, a parameter-dependent symbol of order
`-N`. The terms with `k ≥ d` vanish, so these are all the terms with `j + k ≥ N`
(`TauCeti.ParameterSymbol.sum_coefficient_sharpTerm_rightParametrix`). -/
noncomputable def rightParametrixRemainder (ha : a.IsElliptic) (d N : ℕ) :
    ParameterSymbol n Λ W W (-N) :=
  ∑ j ∈ range N, ∑ i ∈ range d, inclusion (sharpTerm_inverseTerms_order_le N j i)
    (a.sharpTerm (a.rightInverseTerms ha j) (N - j + i))

@[simp]
theorem coefficient_rightParametrixRemainder (ha : a.IsElliptic) (d N : ℕ) :
    (a.rightParametrixRemainder ha d N).coefficient = ∑ j ∈ range N, ∑ i ∈ range d,
      (a.sharpTerm (a.rightInverseTerms ha j) (N - j + i)).coefficient := by
  simp [rightParametrixRemainder, coefficient_sum]

/-- **The truncated right parametrix.** Let `a` be elliptic with parameter and polynomial of
degree less than `d` in the frequency, and `N ≥ 1`. Then the composition terms of `a` with the sum
`Bₙ = ∑_{j < N} bⱼ` of the first `N` terms of its formal right parametrix add up to the identity
plus the remainder `rₙ` of order `-N`: `∑_{k < d} sharpTerm a Bₙ k = 1 + rₙ`. -/
theorem sum_coefficient_sharpTerm_rightParametrix (ha : a.IsElliptic) {d N : ℕ} (hN : N ≠ 0)
    (hd : ∀ x, ∀ z ∈ Λ, ∀ w : List (Fin n), w.length = d →
      coordinateDeriv w (fun η => a.coefficient ((x, η), z)) = 0)
    (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    ∑ k ∈ range d, (a.sharpTerm (a.rightParametrix ha N) k).coefficient ((x, ξ), z) =
      ContinuousLinearMap.id ℂ W + (a.rightParametrixRemainder ha d N).coefficient ((x, ξ), z) := by
  set T : ℕ → ℕ → W →L[ℂ] W := fun j k =>
    (a.sharpTerm (a.rightInverseTerms ha j) k).coefficient ((x, ξ), z)
  have hT0 (j : ℕ) {k : ℕ} (hk : d ≤ k) : T j k = 0 :=
    coefficient_sharpTerm_eq_zero_of_coordinateDeriv_eq_zero hd _ hk x ξ hz
  -- For each `j`, split the terms `k < d` at `k = N - j`; the terms beyond `d` vanish.
  have hsplit (j : ℕ) : ∑ k ∈ range d, T j k =
      ∑ k ∈ range (N - j), T j k + ∑ i ∈ range d, T j (N - j + i) := by
    rw [← Finset.sum_range_add, add_comm, Finset.sum_range_add,
      Finset.sum_eq_zero (s := range (N - j)) fun i _ => hT0 j (Nat.le_add_right d i), add_zero]
  -- The terms with `j + k < N` add up to the identity by the formal composition equations.
  have hdiag : ∑ j ∈ range N, ∑ k ∈ range (N - j), T j k = ContinuousLinearMap.id ℂ W :=
    Nat.sum_range_sum_range_sub_eq
      (fun L => sum_coefficient_sharpTerm_rightInverseTerms ha L x ξ hz) hN
  simp_rw [coefficient_sharpTerm_rightParametrix ha N _ x ξ z]
  rw [Finset.sum_comm, coefficient_rightParametrixRemainder]
  simp only [Finset.sum_apply]
  rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, hdiag]

/-! ### The operator identity and the decay of the remainder -/

/-- **The operator identity of a right parametrix with parameter.** Let `a` be a symbol
polynomial of degree less than `d` in the frequency, such as the symbol of `A - z` for a
differential operator `A` of order `2`, and let `B` and `r` be parameter-dependent symbols such that
the composition terms of `a` with `B` add up to the identity plus `r`:
`∑_{k < d} sharpTerm a B k = 1 + r` at every spectral parameter of `Λ`. Let `ψ`, `ψ₁` be smooth
real functions of the position, `ψ₁` compactly supported and equal to `1` near the support of `ψ`.
Then for every spectral parameter `z ∈ Λ` and every Schwartz function `u`, with
`w = ψ₁ · Op(B(z)) u`,

`ψ · Op(a(z)) w = ψ · u + Op(ψ r(z)) u`.

The truncated right parametrix of a symbol elliptic with parameter is an example
(`TauCeti.ParameterSymbol.smul_quantizeSchwartzValue_rightParametrix_eq_add`), and so are the
truncations of Seeley's resolvent parametrix of an operator of Laplace type, at every spectral
parameter near the closed negative real axis, including `z = 0`
(`smul_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add` in the namespace
`TauCeti.ParameterSymbol`). -/
theorem smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq [CompleteSpace W] {d : ℕ}
    (hd : ∀ x, ∀ z ∈ Λ, ∀ w : List (Fin n), w.length = d →
      coordinateDeriv w (fun η => a.coefficient ((x, η), z)) = 0)
    {μ ν : ℝ} {B : ParameterSymbol n Λ W V μ} {r : ParameterSymbol n Λ W W ν}
    (hBr : ∀ (x ξ : CoordinateSpace n) {z : ℂ}, z ∈ Λ →
      ∑ k ∈ range d, (a.sharpTerm B k).coefficient ((x, ξ), z) =
        ContinuousLinearMap.id ℂ W + r.coefficient ((x, ξ), z))
    {ψ ψ₁ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hψ₁c : HasCompactSupport ψ₁) (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) {z : ℂ}
    (hz : z ∈ Λ) (u : 𝓢(CoordinateSpace n, W)) (w : 𝓢(CoordinateSpace n, V))
    (hw : ⇑w = quantizeSchwartzValue
      (((ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const)).comp
        B).toSymbol z).coefficient u)
    (x : CoordinateSpace n) :
    (ψ x : ℂ) • quantizeSchwartzValue (a.toSymbol z).coefficient w x =
      (ψ x : ℂ) • u x + quantizeSchwartzValue
        (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ W) (hψ.smul contDiff_const)).comp
          r).toSymbol z).coefficient u x := by
  set Q := ((ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V)
    (hψ₁.smul contDiff_const)).comp B).toSymbol z
  have hQ : Q.HasCompactSpatialSupport := hasCompactSpatialSupport_toSymbol _ z hψ₁c
    fun y hy ξ => by simp [hz, image_eq_zero_of_notMem_tsupport hy]
  have hQB : ∀ᶠ y in 𝓝ˢ (tsupport fun y => (ψ y : ℂ)), ∀ ξ, Q.coefficient (y, ξ) =
      (B.toSymbol z).coefficient (y, ξ) := by
    have hts : tsupport (fun y => (ψ y : ℂ)) = tsupport ψ := by
      simp [tsupport, Function.support]
    rw [hts]
    filter_upwards [hψψ₁] with y hy ξ
    simp [Q, hz, hy]
  -- `ψ a(z)`, as the left factor of the composition terms.
  have hΨA (y ξ : CoordinateSpace n) :
      ((Symbol.ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ W)
        (hψ.smul contDiff_const)).comp (a.toSymbol z)).coefficient (y, ξ) =
        (ψ y : ℂ) • (a.toSymbol z).coefficient (y, ξ) := by
    simp [ContinuousLinearMap.smul_comp, Complex.coe_smul]
  -- Near the support of `ψ`, `Q` is `B(z)`, which may replace it in the terms.
  have hterm (k : ℕ) (ξ : CoordinateSpace n) :
      (ψ x : ℂ) • ((a.toSymbol z).sharpTerm Q k).coefficient (x, ξ) =
        (ψ x : ℂ) • (a.sharpTerm B k).coefficient ((x, ξ), z) := by
    rw [← Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq hΨA
        (.of_forall fun _ _ => rfl) k x ξ,
      Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq hΨA hQB k x ξ,
      ← toSymbol_sharpTerm _ _ _ z, coefficient_toSymbol]
  -- Since `a(z)` is polynomial in the frequency, `a(z) # Q` is the sum of `d` composition terms.
  have hsharp (ξ : CoordinateSpace n) :
      (ψ x : ℂ) • ((a.toSymbol z).sharp Q hQ).coefficient (x, ξ) =
        (ψ x : ℂ) • (ContinuousLinearMap.id ℂ W + r.coefficient ((x, ξ), z)) := by
    rw [Symbol.coefficient_sharp_eq_sum_of_mixedDeriv_eq_zero hQ (N := d) fun β hβ y η => by
        simpa [mixedDeriv_def] using congrFun (hd y z hz β hβ) η,
      Finset.sum_apply, Finset.smul_sum, Finset.sum_congr rfl fun k _ => hterm k ξ,
      ← Finset.smul_sum, hBr x ξ hz]
  -- `w` is `Op(Q) u`, so the operator identity follows from the symbol identity `hsharp`.
  have hw' : w = (hQ.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
      (Q.contDiff_quantizeSchwartzValue u) :=
    SchwartzMap.ext fun y => by rw [hw, HasCompactSupport.toSchwartzMap_toFun]
  rw [hw', toSymbol_comp, toSymbol_ofSpatial _ _ hz]
  exact Symbol.smul_quantizeSchwartzValue_sharp_eq_add hQ _ hψ u x fun ξ => by
    rw [coefficient_toSymbol]
    exact hsharp ξ

/-- **The right parametrix of a differential operator with parameter.** Let `a` be a symbol of
order `m` elliptic with parameter and polynomial of degree less than `d` in the frequency, such as
the symbol of `A - z` for an elliptic differential operator `A` of order `2`, and `N ≥ 1`. Let `ψ`,
`ψ₁` be smooth real functions of the position, `ψ₁` compactly supported and equal to `1` near the
support of `ψ`. Then for every spectral parameter `z ∈ Λ` and every Schwartz function `u`, with
`w = ψ₁ · Op(Bₙ(z)) u`, where `Bₙ = ∑_{j < N} bⱼ` is the truncated right parametrix,

`ψ · Op(a(z)) w = ψ · u + Op(ψ rₙ(z)) u`,

with the remainder symbol `rₙ` of order `-N`. If moreover `ψ` has compact support, the remainder
operators have norms decaying like `‖z‖ ^ (-N / 2)`
(`TauCeti.ParameterSymbol.exists_norm_quantizeSobolev_ofSpatial_comp_le`). -/
theorem smul_quantizeSchwartzValue_rightParametrix_eq_add [CompleteSpace W] (ha : a.IsElliptic)
    {d N : ℕ} (hN : N ≠ 0) (hd : ∀ x, ∀ z ∈ Λ, ∀ w : List (Fin n), w.length = d →
      coordinateDeriv w (fun η => a.coefficient ((x, η), z)) = 0)
    {ψ ψ₁ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hψ₁c : HasCompactSupport ψ₁) (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) {z : ℂ}
    (hz : z ∈ Λ) (u : 𝓢(CoordinateSpace n, W)) (w : 𝓢(CoordinateSpace n, V))
    (hw : ⇑w = quantizeSchwartzValue
      (((ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const)).comp
        (a.rightParametrix ha N)).toSymbol z).coefficient u)
    (x : CoordinateSpace n) :
    (ψ x : ℂ) • quantizeSchwartzValue (a.toSymbol z).coefficient w x =
      (ψ x : ℂ) • u x + quantizeSchwartzValue
        (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ W) (hψ.smul contDiff_const)).comp
          (a.rightParametrixRemainder ha d N)).toSymbol z).coefficient u x :=
  smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq hd
    (sum_coefficient_sharpTerm_rightParametrix ha hN hd) hψ hψ₁ hψ₁c hψψ₁ hz u w hw x

end Parametrix

/-! ### A cutoff on the output -/

section OutputSupport

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- The quantization of a symbol `ψ(x) B(x, ξ, z)` vanishes outside the support of `ψ`. -/
theorem quantizeSchwartzValue_toSymbol_ofSpatial_comp_eq_zero {ψ : CoordinateSpace n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (B : ParameterSymbol n Λ V W m) (z : ℂ) (f : 𝓢(CoordinateSpace n, V))
    {x : CoordinateSpace n} (hx : x ∉ tsupport ψ) :
    quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ W)
      (hψ.smul contDiff_const)).comp B).toSymbol z).coefficient f x = 0 := by
  rw [quantizeSchwartzValue_congr_left (b := 0) (fun ξ => ?_), quantizeSchwartzValue_zero_left]
  by_cases hz : z ∈ Λ
  · simp [hz, image_eq_zero_of_notMem_tsupport hx]
  · rw [Pi.zero_apply, coefficient_toSymbol, coefficient_comp,
      B.coefficient_of_notMem ((x, ξ), z) hz, ContinuousLinearMap.comp_zero]

/-- The output `ψ · Op(B(z)) f` of a cut-off parameter symbol `ψ · B` is supported in the support
of `ψ`. -/
theorem tsupport_subset_of_eq_quantizeSchwartzValue_ofSpatial_comp {ψ : CoordinateSpace n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (B : ParameterSymbol n Λ V W m) (z : ℂ) {f : 𝓢(CoordinateSpace n, V)}
    {w : 𝓢(CoordinateSpace n, W)}
    (hw : ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ W)
      (hψ.smul contDiff_const)).comp B).toSymbol z).coefficient f) :
    tsupport w ⊆ tsupport ψ :=
  closure_minimal (fun x hx => by_contra fun h => hx (by
    rw [hw, quantizeSchwartzValue_toSymbol_ofSpatial_comp_eq_zero hψ B z f h]))
    (isClosed_tsupport ψ)

end OutputSupport

/-! ### A cutoff on the input -/

section InputCutoff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {a : ParameterSymbol n Λ V W m}

/-- Multiplication by the input cutoff `φ`, as a parameter-dependent symbol of order `0`. -/
private noncomputable def parameterInputCutoff {φ : CoordinateSpace n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ParameterSymbol n Λ W W 0 :=
  ofSpatial (fun x => φ x • ContinuousLinearMap.id ℂ W) (hφ.smul contDiff_const)

private theorem toSymbol_parameterInputCutoff {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {z : ℂ} (hz : z ∈ Λ) :
    (parameterInputCutoff (Λ := Λ) (W := W) hφ).toSymbol z = Symbol.cutoff W hφ :=
  (toSymbol_ofSpatial _ _ hz).trans <| Symbol.ext <| funext fun p => by
    rw [Symbol.coefficient_ofSpatial, Symbol.coefficient_cutoff]

/-- The composition `a # (ψ B)` of `a` with a symbol `B` of order `-m` cut off by `ψ`, as the
sum of its first `d` composition terms: a parameter-dependent symbol of order `0`. When `a` is
polynomial of degree less than `d` in the frequency, it is the full composition symbol. -/
private noncomputable def sharpCutoff (a : ParameterSymbol n Λ V W m) (d : ℕ)
    (B : ParameterSymbol n Λ W V (-m)) {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ParameterSymbol n Λ W W 0 :=
  ∑ k ∈ range d, inclusion (by simp)
    (a.sharpTerm ((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
      (hψ.smul contDiff_const)).comp B) k)

private theorem coefficient_sharpCutoff (d : ℕ) (B : ParameterSymbol n Λ W V (-m))
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (p) :
    (sharpCutoff a d B hψ).coefficient p = ∑ k ∈ range d,
      (a.sharpTerm ((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
        (hψ.smul contDiff_const)).comp B) k).coefficient p := by
  simp [sharpCutoff, coefficient_sum, Finset.sum_apply]

/-- Where `ψ = 1` near the position, the cut-off composition is the identity plus `r`. -/
private theorem coefficient_sharpCutoff_of_eventually_eq_one {d : ℕ}
    {B : ParameterSymbol n Λ W V (-m)} {ν : ℝ} {r : ParameterSymbol n Λ W W ν}
    (hBr : ∀ (x ξ : CoordinateSpace n) {z : ℂ}, z ∈ Λ →
      ∑ k ∈ range d, (a.sharpTerm B k).coefficient ((x, ξ), z) =
        ContinuousLinearMap.id ℂ W + r.coefficient ((x, ξ), z))
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) {y : CoordinateSpace n}
    (hy : ∀ᶠ y' in 𝓝 y, ψ y' = 1) (η : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    (sharpCutoff a d B hψ).coefficient ((y, η), z) =
      ContinuousLinearMap.id ℂ W + r.coefficient ((y, η), z) := by
  rw [coefficient_sharpCutoff, ← hBr y η hz]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← coefficient_toSymbol, toSymbol_sharpTerm, ← coefficient_toSymbol, toSymbol_sharpTerm]
  refine Symbol.coefficient_sharpTerm_congr_of_eventually ?_ _ k η
  filter_upwards [hy] with y' hy' η'
  simp [hz, hy']

/-- Outside the support of `ψ`, the cut-off composition vanishes. -/
private theorem coefficient_sharpCutoff_of_notMem (d : ℕ) (B : ParameterSymbol n Λ W V (-m))
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) {x : CoordinateSpace n}
    (hx : x ∉ tsupport ψ) (ξ : CoordinateSpace n) (z : ℂ) :
    (sharpCutoff a d B hψ).coefficient ((x, ξ), z) = 0 := by
  rw [coefficient_sharpCutoff]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← coefficient_toSymbol, toSymbol_sharpTerm]
  refine Symbol.coefficient_sharpTerm_eq_zero_of_eventuallyEq_zero_right ?_ _ k
  filter_upwards [((isClosed_tsupport ψ).isOpen_compl.eventually_mem hx).prod_inl_nhds ξ] with p hp
  by_cases hz : z ∈ Λ
  · simp [hz, image_eq_zero_of_notMem_tsupport hp]
  · simp [toSymbol_of_notMem _ hz]

variable [CompleteSpace W]

/-- The remainder of a right parametrix with a cutoff on the input: the terms
`sharpTerm r(z) φ k`, `k < N`, together with the remainder `R_N(a # (ψ B), φ)` of the
expansion of the composition with the input cutoff, a symbol of order `-N`. -/
private noncomputable def cutoffRemainder (a : ParameterSymbol n Λ V W m) (d N : ℕ)
    (B : ParameterSymbol n Λ W V (-m)) (r : ParameterSymbol n Λ W W (-N))
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (z : ℂ) :
    Symbol n W W (-N) :=
  ∑ k ∈ range N, Symbol.inclusion (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      ((r.sharpTerm (parameterInputCutoff hφ) k).toSymbol z) +
    Symbol.inclusion (by simp)
      (((sharpCutoff a d B hψ).toSymbol z).sharpRemainder (Symbol.cutoff W hφ)
        (Symbol.hasCompactSpatialSupport_cutoff hφ hφc) N)

/-- **The symbol identity behind the input cutoff.** At every spectral parameter `z ∈ Λ`, the
composition of `a # (ψ B)` with the input cutoff `φ` is `φ` plus the remainder. -/
private theorem coefficient_sharp_eq_add_cutoffRemainder {d N : ℕ} (hN : N ≠ 0)
    {B : ParameterSymbol n Λ W V (-m)} {r : ParameterSymbol n Λ W W (-N)}
    (hBr : ∀ (x ξ : CoordinateSpace n) {z : ℂ}, z ∈ Λ →
      ∑ k ∈ range d, (a.sharpTerm B k).coefficient ((x, ξ), z) =
        ContinuousLinearMap.id ℂ W + r.coefficient ((x, ξ), z))
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) {z : ℂ} (hz : z ∈ Λ)
    (x ξ : CoordinateSpace n) :
    (((sharpCutoff a d B hψ).toSymbol z).sharp (Symbol.cutoff W hφ)
        (Symbol.hasCompactSpatialSupport_cutoff hφ hφc)).coefficient (x, ξ) =
      φ x • ContinuousLinearMap.id ℂ W +
        (cutoffRemainder a d N B r hφ hφc hψ z).coefficient (x, ξ) := by
  set F : Symbol n W W 0 := Symbol.cutoff W hφ
  have hF : F.HasCompactSpatialSupport := Symbol.hasCompactSpatialSupport_cutoff hφ hφc
  -- Each term of the expansion is that of `1 + r(z)`: near the support of `φ`, `ψ = 1`, and
  -- away from it, `φ` vanishes.
  have hterm (k : ℕ) :
      (((sharpCutoff a d B hψ).toSymbol z).sharpTerm F k).coefficient (x, ξ) =
        ((Symbol.const (ContinuousLinearMap.id ℂ W)).sharpTerm F k).coefficient (x, ξ) +
        ((r.sharpTerm (parameterInputCutoff hφ) k).toSymbol z).coefficient (x, ξ) := by
    rw [toSymbol_sharpTerm, toSymbol_parameterInputCutoff hφ hz]
    by_cases hx : x ∈ tsupport φ
    · have hy : ∀ᶠ y in 𝓝 x, ψ y = 1 := hφψ.filter_mono (nhds_le_nhdsSet hx)
      set G : Symbol n W W 0 := Symbol.const (ContinuousLinearMap.id ℂ W) +
        Symbol.inclusion (by simp) (r.toSymbol z)
      rw [Symbol.coefficient_sharpTerm_congr_left (a := G) (fun η => ?_) F k ξ,
        Symbol.coefficient_sharpTerm_eq_add_left (a₁ := Symbol.const (ContinuousLinearMap.id ℂ W))
          (a₂ := r.toSymbol z) (funext fun p => by simp [G]) F k, Pi.add_apply]
      rw [coefficient_toSymbol, coefficient_sharpCutoff_of_eventually_eq_one hBr hψ hy η hz]
      simp [G, Symbol.coefficient_const]
    · have h0 : F.coefficient =ᶠ[𝓝 (x, ξ)] 0 := by
        filter_upwards [((isClosed_tsupport φ).isOpen_compl.eventually_mem hx).prod_inl_nhds ξ]
          with p hp
        simp [F, Symbol.coefficient_cutoff, image_eq_zero_of_notMem_tsupport hp]
      rw [Symbol.coefficient_sharpTerm_eq_zero_of_eventuallyEq_zero_right h0,
        Symbol.coefficient_sharpTerm_eq_zero_of_eventuallyEq_zero_right h0,
        Symbol.coefficient_sharpTerm_eq_zero_of_eventuallyEq_zero_right h0, add_zero]
  -- Only the leading term of the constant `1` survives, and it is `φ`.
  have hconst : ∑ k ∈ range N,
      ((Symbol.const (ContinuousLinearMap.id ℂ W)).sharpTerm F k).coefficient (x, ξ) =
        φ x • ContinuousLinearMap.id ℂ W := by
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    rw [Finset.sum_range_succ']
    simp [F, Symbol.coefficient_const, Symbol.coefficient_cutoff]
  rw [Symbol.sharp_eq_sum_sharpTerm_add_sharpRemainder hF N]
  simp only [Symbol.coefficient_add, Symbol.coefficient_sum, Symbol.coefficient_inclusion,
    Pi.add_apply, Finset.sum_apply, cutoffRemainder, hterm, Finset.sum_add_distrib, hconst]
  abel

/-- The remainder has seminorms bounded uniformly in the spectral parameter. -/
private theorem bddAbove_seminorm_cutoffRemainder (d N : ℕ) (B : ParameterSymbol n Λ W V (-m))
    (r : ParameterSymbol n Λ W W (-N)) {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ) (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) :
    BddAbove (Set.range fun z : Λ =>
      Symbol.seminorm K α β (cutoffRemainder a d N B r hφ hφc hψ z)) := by
  set Φ : ParameterSymbol n Λ W W 0 := parameterInputCutoff hφ
  -- The terms `sharpTerm r φ k` are parameter-dependent symbols of order `-N - k`.
  have hterm (k : ℕ) : BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β
      (Symbol.inclusion (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
        ((r.sharpTerm Φ k).toSymbol z) : Symbol n W W (-N))) :=
    (r.sharpTerm Φ k).bddAbove_seminorm_inclusion_toSymbol _ (by simp) K α β
  choose C hC using hterm
  -- The cut-off compositions are parameter-dependent symbols of order `0`, so their remainders
  -- are bounded too.
  obtain ⟨M, hM⟩ := Symbol.bddAbove_seminorm_sharpRemainder
    (fun K α β => (sharpCutoff a d B hψ).bddAbove_seminorm_toSymbol le_rfl K α β)
    (Symbol.hasCompactSpatialSupport_cutoff hφ hφc) N K α β
  refine ⟨∑ k ∈ range N, C k + M, ?_⟩
  rintro _ ⟨z, rfl⟩
  refine (map_add_le_add _ _ _).trans (add_le_add ?_ ((Symbol.seminorm_inclusion_le _ _ _ _ _).trans
    (hM ⟨z, rfl⟩)))
  exact (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans
    (Finset.sum_le_sum fun k _ => hC k ⟨z, rfl⟩)

/-- **The operator identity of a right parametrix with parameter, with a cutoff on the input.**
Let `a` be a symbol of order `m` polynomial of degree less than `d` in the frequency, such as the
symbol of `A - z` for a differential operator `A` of order `2`, and `N ≥ 1`. Let `B` be a
parameter-dependent symbol of order `-m` and `r` one of order `-N` such that the composition terms
of `a` with `B` add up to the identity plus `r`: `∑_{k < d} sharpTerm a B k = 1 + r` at every
spectral parameter of `Λ`. Let `φ` and `ψ` be compactly supported smooth real functions of the
position, with `ψ = 1` near the support of `φ`. Then there are symbols `T(z)` of order `-N`,
vanishing at the positions outside the support of `ψ`, with every seminorm bounded uniformly in
`z ∈ Λ`, such that for every spectral parameter `z ∈ Λ` and every Schwartz function `u`, with
`v = φ · u` and `w = ψ · Op(B(z)) v`,

`Op(a(z)) w = v + Op(T(z)) u`.

Unlike `TauCeti.ParameterSymbol.smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`, no cutoff
multiplies the output, so this form can be summed over a finite family of cutoffs `φᵢ`, as
needed to patch the local parametrices `u ↦ ψᵢ · Op(B(z)) (φᵢ · u)` over a finite chart atlas. -/
theorem exists_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq [CompleteSpace V] {d N : ℕ}
    (hN : N ≠ 0)
    (hd : ∀ x, ∀ z ∈ Λ, ∀ w : List (Fin n), w.length = d →
      coordinateDeriv w (fun η => a.coefficient ((x, η), z)) = 0)
    {B : ParameterSymbol n Λ W V (-m)} {r : ParameterSymbol n Λ W W (-N)}
    (hBr : ∀ (x ξ : CoordinateSpace n) {z : ℂ}, z ∈ Λ →
      ∑ k ∈ range d, (a.sharpTerm B k).coefficient ((x, ξ), z) =
        ContinuousLinearMap.id ℂ W + r.coefficient ((x, ξ), z))
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    ∃ T : ℂ → Symbol n W W (-N),
      (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
      (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
      ∀ z ∈ Λ, ∀ (u v : 𝓢(CoordinateSpace n, W)) (w : 𝓢(CoordinateSpace n, V)),
        (∀ x, v x = φ x • u x) →
        ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
          (hψ.smul contDiff_const)).comp B).toSymbol z).coefficient v →
        ∀ x, quantizeSchwartzValue (a.toSymbol z).coefficient w x =
          v x + quantizeSchwartzValue (T z).coefficient u x := by
  have hF := Symbol.hasCompactSpatialSupport_cutoff (V := W) hφ hφc
  have hFc : (Symbol.cutoff W hφ).coefficient = (Symbol.ofSpatial (fun x => φ x •
      ContinuousLinearMap.id ℂ W) (hφ.smul contDiff_const)).coefficient :=
    funext fun p => by rw [Symbol.coefficient_cutoff, Symbol.coefficient_ofSpatial]
  set Cp := sharpCutoff a d B hψ
  refine ⟨cutoffRemainder a d N B r hφ hφc hψ, fun z hz x hx ξ => ?_,
    bddAbove_seminorm_cutoffRemainder d N B r hφ hφc hψ, fun z hz u v w hv hw x => ?_⟩
  · -- Outside the support of `ψ`, both the composition with `φ` and `φ` vanish.
    have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hxφ =>
      hx (subset_tsupport _ (by simp [hφψ.self_of_nhdsSet x hxφ]))
    have h := coefficient_sharp_eq_add_cutoffRemainder hN hBr hφ hφc hψ hφψ hz x ξ
    rwa [Symbol.coefficient_sharp_of_coefficient_eq_smul (a := Cp.toSymbol z) hF (t := 0)
      (fun η => by simp [Cp, coefficient_sharpCutoff_of_notMem d B hψ hx]),
      zero_smul, hφx, zero_smul, zero_add, eq_comm] at h
  · set Q := ((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
      (hψ.smul contDiff_const)).comp B).toSymbol z
    have hQ : Q.HasCompactSpatialSupport := hasCompactSpatialSupport_toSymbol _ z hψc
      fun y hy ξ => by simp [hz, image_eq_zero_of_notMem_tsupport hy]
    have hw' : w = (hQ.hasCompactSupport_quantizeSchwartzValue v).toSchwartzMap
        (Q.contDiff_quantizeSchwartzValue v) :=
      SchwartzMap.ext fun y => by rw [hw, HasCompactSupport.toSchwartzMap_toFun]
    have hv' : v = (hF.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
        ((Symbol.cutoff W hφ).contDiff_quantizeSchwartzValue u) :=
      SchwartzMap.ext fun y => by
        rw [HasCompactSupport.toSchwartzMap_toFun, hFc,
          Symbol.quantizeSchwartzValue_ofSpatial, hv]
        simp
    -- Since `a(z)` is polynomial in the frequency, `a(z) # Q` is the cut-off composition.
    have hsharp (ξ : CoordinateSpace n) :
        ((a.toSymbol z).sharp Q hQ).coefficient (x, ξ) = (Cp.toSymbol z).coefficient (x, ξ) := by
      rw [Symbol.coefficient_sharp_eq_sum_of_mixedDeriv_eq_zero hQ (N := d) fun β hβ y η => by
          simpa [mixedDeriv_def] using congrFun (hd y z hz β hβ) η,
        Finset.sum_apply, coefficient_toSymbol, coefficient_sharpCutoff]
      exact Finset.sum_congr rfl fun k _ => by rw [← toSymbol_sharpTerm, coefficient_toSymbol]
    calc quantizeSchwartzValue (a.toSymbol z).coefficient w x
        = quantizeSchwartzValue (Cp.toSymbol z).coefficient v x := by
          rw [hw', ← Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hQ]
          exact quantizeSchwartzValue_congr_left hsharp v
      _ = quantizeSchwartzValue ((Symbol.cutoff W hφ).coefficient +
          (cutoffRemainder a d N B r hφ hφc hψ z).coefficient) u x := by
          conv_lhs => rw [hv']
          rw [← Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hF]
          exact quantizeSchwartzValue_congr_left (fun ξ => by
            rw [coefficient_sharp_eq_add_cutoffRemainder hN hBr hφ hφc hψ hφψ hz x ξ]
            simp [Symbol.coefficient_cutoff]) u
      _ = _ := by
          rw [Symbol.quantizeSchwartzValue_coefficient_add, hFc,
            Symbol.quantizeSchwartzValue_ofSpatial, hv]
          simp

/-- **The right parametrix of a differential operator with parameter, with a cutoff on the
input.** Let `a` be a symbol of order `m` elliptic with parameter and polynomial of degree less
than `d` in the frequency, such as the symbol of `A - z` for an elliptic differential operator `A`
of order `2`, and `N ≥ 1`. Let `φ` and `ψ` be compactly supported smooth real functions of the
position, with `ψ = 1` near the support of `φ`. Then there are symbols `T(z)` of order `-N`,
vanishing at the positions outside the support of `ψ`, with every seminorm bounded uniformly in
`z ∈ Λ`, such that for every spectral parameter `z ∈ Λ` and every Schwartz function `u`, with
`v = φ · u` and `w = ψ · Op(Bₙ(z)) v`, where `Bₙ` is the truncated right parametrix,

`Op(a(z)) w = v + Op(T(z)) u`.

This is `TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq` for the
symbol identity `TauCeti.ParameterSymbol.sum_coefficient_sharpTerm_rightParametrix`. -/
theorem exists_quantizeSchwartzValue_rightParametrix_eq_add [CompleteSpace V] (ha : a.IsElliptic)
    {d N : ℕ}
    (hN : N ≠ 0) (hd : ∀ x, ∀ z ∈ Λ, ∀ w : List (Fin n), w.length = d →
      coordinateDeriv w (fun η => a.coefficient ((x, η), z)) = 0)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    ∃ T : ℂ → Symbol n W W (-N),
      (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
      (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
      ∀ z ∈ Λ, ∀ (u v : 𝓢(CoordinateSpace n, W)) (w : 𝓢(CoordinateSpace n, V)),
        (∀ x, v x = φ x • u x) →
        ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
          (hψ.smul contDiff_const)).comp (a.rightParametrix ha N)).toSymbol z).coefficient v →
        ∀ x, quantizeSchwartzValue (a.toSymbol z).coefficient w x =
          v x + quantizeSchwartzValue (T z).coefficient u x :=
  exists_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq hN hd
    (sum_coefficient_sharpTerm_rightParametrix ha hN hd) hφ hφc hψ hψc hφψ

end InputCutoff

section Sobolev

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Decay of the remainder in the spectral parameter.** For a compactly supported smooth `ψ`
and a parameter-dependent symbol `r` of order `-N`, such as the remainder of a truncated right
parametrix (`TauCeti.ParameterSymbol.smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`), the
operators `Op(ψ r(z)) : H^s → H^s` have norms at most `C (1 + ‖z‖ ^ (1 / 2)) ^ (-N)`, uniformly in
`z ∈ Λ`. -/
theorem exists_norm_quantizeSobolev_ofSpatial_comp_le {N : ℕ} (r : ParameterSymbol n Λ W W (-N))
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Λ,
      ∀ hc : (Symbol.inclusion (by simp) (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ W)
        (hψ.smul contDiff_const)).comp r).toSymbol z) : Symbol n W W 0).HasCompactSpatialSupport,
      ‖Symbol.quantizeSobolev _ hc s‖ ≤ C * (1 + Real.sqrt ‖z‖) ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_quantizeSobolev_inclusion_toSymbol_le
    ((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ W) (hψ.smul contDiff_const)).comp r)
    (m' := 0) (by simp) le_rfl ⟨tsupport ψ, hψc⟩
    (fun x hx ξ z => by
      by_cases hz : z ∈ Λ
      · simp [hz, image_eq_zero_of_notMem_tsupport hx]
      · exact coefficient_of_notMem _ _ hz) s
  refine ⟨C, hC, fun z hz hc => ?_⟩
  simpa using hbound z hz

/-- **The operator identity of a right parametrix with a cutoff on the input, on Sobolev
spaces.** In the operator identity `Op(a(z)) (ψ · Op(B(z)) (φ · u)) = φ · u + Op(T(z)) u` of
`TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`, the remainder
symbols `T(z)`, which vanish outside the support of `ψ` and have seminorms bounded uniformly in
`z ∈ Λ`, also give operators `Op(T(z)) : H^s → H^{s + N}` bounded uniformly in `z ∈ Λ`, for
every `s`. -/
theorem exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq
    {a : ParameterSymbol n Λ V W m} {d N : ℕ} (hN : N ≠ 0)
    (hd : ∀ x, ∀ z ∈ Λ, ∀ w : List (Fin n), w.length = d →
      coordinateDeriv w (fun η => a.coefficient ((x, η), z)) = 0)
    {B : ParameterSymbol n Λ W V (-m)} {r : ParameterSymbol n Λ W W (-N)}
    (hBr : ∀ (x ξ : CoordinateSpace n) {z : ℂ}, z ∈ Λ →
      ∑ k ∈ range d, (a.sharpTerm B k).coefficient ((x, ξ), z) =
        ContinuousLinearMap.id ℂ W + r.coefficient ((x, ξ), z))
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    ∃ T : ℂ → Symbol n W W (-N),
      (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
      (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
      (∀ s : ℝ, ∃ C, ∀ z ∈ Λ, ∀ hT : (T z).HasCompactSpatialSupport,
        ‖(T z).quantizeSobolev hT s‖ ≤ C) ∧
      ∀ z ∈ Λ, ∀ (u v : 𝓢(CoordinateSpace n, W)) (w : 𝓢(CoordinateSpace n, V)),
        (∀ x, v x = φ x • u x) →
        ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
          (hψ.smul contDiff_const)).comp B).toSymbol z).coefficient v →
        ∀ x, quantizeSchwartzValue (a.toSymbol z).coefficient w x =
          v x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨T, hTK, hTb, hT⟩ :=
    exists_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq hN hd hBr hφ hφc hψ hψc hφψ
  refine ⟨T, hTK, hTb, fun s => ?_, hT⟩
  set K : Compacts (CoordinateSpace n) := ⟨tsupport ψ, hψc⟩
  obtain ⟨t, C, hC, hop⟩ :=
    Symbol.exists_norm_quantizeSobolev_le_sum_seminorm (V := W) (W := W) (m := -N) K s
  choose M hM using fun α => hTb K α []
  refine ⟨C * ∑ α ∈ t, M α, fun z hz hTz => (hop (T z) hTz (hTK z hz)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hM α ⟨⟨z, hz⟩, rfl⟩) hC

/-- **The right parametrix with a cutoff on the input, on Sobolev spaces.** In the operator
identity `Op(a(z)) (ψ · Op(Bₙ(z)) (φ · u)) = φ · u + Op(T(z)) u` of
`TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_rightParametrix_eq_add`, the remainder
symbols `T(z)`, which vanish outside the support of `ψ` and have seminorms bounded uniformly in
`z ∈ Λ`, also give operators `Op(T(z)) : H^s → H^{s + N}` bounded uniformly in `z ∈ Λ`, for
every `s`. -/
theorem exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add
    {a : ParameterSymbol n Λ V W m} (ha : a.IsElliptic) {d N : ℕ}
    (hN : N ≠ 0) (hd : ∀ x, ∀ z ∈ Λ, ∀ w : List (Fin n), w.length = d →
      coordinateDeriv w (fun η => a.coefficient ((x, η), z)) = 0)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    ∃ T : ℂ → Symbol n W W (-N),
      (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
      (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
      (∀ s : ℝ, ∃ C, ∀ z ∈ Λ, ∀ hT : (T z).HasCompactSpatialSupport,
        ‖(T z).quantizeSobolev hT s‖ ≤ C) ∧
      ∀ z ∈ Λ, ∀ (u v : 𝓢(CoordinateSpace n, W)) (w : 𝓢(CoordinateSpace n, V)),
        (∀ x, v x = φ x • u x) →
        ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
          (hψ.smul contDiff_const)).comp (a.rightParametrix ha N)).toSymbol z).coefficient v →
        ∀ x, quantizeSchwartzValue (a.toSymbol z).coefficient w x =
          v x + quantizeSchwartzValue (T z).coefficient u x :=
  exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq hN hd
    (sum_coefficient_sharpTerm_rightParametrix ha hN hd) hφ hφc hψ hψc hφψ

end Sobolev

end ParameterSymbol

end TauCeti
