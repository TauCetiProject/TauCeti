/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.BesselPotentialSpace
public import TauCeti.Analysis.Pseudodifferential.DifferentialSymbol
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Elliptic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Remainder
public import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates
import TauCeti.Algebra.Order.Antidiag.Pi
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Calculus.IteratedFDeriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds

/-!
# Differential operators as classical pseudodifferential operators

A differential operator `P u = ∑ i ∈ s, bᵢ(x) (∂^{vᵢ} u)(x)` on `ℝⁿ` with smooth coefficients
`bᵢ : ℝⁿ → (V →L[ℂ] W)` has the polynomial left Fourier symbol
`TauCeti.differentialSymbol s v b (x, ξ) = ∑ i ∈ s, (∏ j, i ⟪ξ, vᵢⱼ⟫) • bᵢ(x)`. This file shows
that this symbol is a classical symbol of order `m` as soon as every summand has order at most
`m`, so that differential operators belong to the classical calculus: ellipticity, the
composition expansion and the parametrix construction apply to them. The construction
`ofDifferentialSymbol` claims only the local symbol estimates and needs no bound on the
coefficients uniform in the position; coefficients bounded with all their derivatives give
estimates uniform in the position, and if in addition the top-order part has an inverse at unit
frequencies bounded uniformly in the position, the symbol is uniformly elliptic, as stated below.

The summands have homogeneous degrees, so each is a classical symbol with a single homogeneous
term (`TauCeti.ClassicalSymbol.ofContDiffHomogeneous`), and the operator is their sum after the
integer-step order inclusions.

The quantization of classical symbols is additive and homogeneous in the symbol
(`TauCeti.ClassicalSymbol.quantizeSchwartzValue_toSymbol_add` and
`TauCeti.ClassicalSymbol.quantizeSchwartzValue_toSymbol_smul`).

For the differential symbol of order `m`:

* `TauCeti.ClassicalSymbol.ofDifferentialSymbol`: the classical symbol of order `m`, with full
  symbol `differentialSymbol s v b`
  (`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol`);
* `TauCeti.ClassicalSymbol.quantizeSchwartzValue_ofDifferentialSymbol`: its quantization is the
  differential operator itself on Schwartz input, with no smoothing remainder;
* `TauCeti.ClassicalSymbol.mixedDeriv_nil_coefficient_toSymbol_ofDifferentialSymbol_eq_zero`:
  its full symbol is a polynomial of degree at most `m` in the frequency, whose frequency
  derivatives of every order above `m` vanish (`TauCeti.mixedDeriv_nil_differentialSymbol_eq_zero`),
  so that its composition expansion terminates;
* `TauCeti.ClassicalSymbol.coefficient_term_ofDifferentialSymbol`: its homogeneous term of degree
  `m - j` is the part of the symbol made of the summands of order `m - j`; in particular the
  principal symbol (`TauCeti.ClassicalSymbol.coefficient_principal_ofDifferentialSymbol`) is the
  sum of the top-order summands, in the angular-frequency convention `σ(∂_v) = i ⟪ξ, v⟫`;
* `TauCeti.ClassicalSymbol.isElliptic_ofDifferentialSymbol_iff`: the operator is elliptic exactly
  when the symbol of its top-order summands is invertible at every nonzero frequency; for scalar
  coefficients, `TauCeti.isInvertible_differentialSymbol_filter_smul_id` reduces this to the
  nonvanishing of the geometric top-order symbol `∑ bᵢ ∏ⱼ ⟪ξ, vᵢⱼ⟫`;
* `TauCeti.ClassicalSymbol.hasCompactSpatialSupport_toSymbol_ofDifferentialSymbol`: compactly
  supported coefficients give a symbol with compact spatial support;
* `TauCeti.ClassicalSymbol.isUniform_toSymbol_ofDifferentialSymbol`: coefficients whose derivatives
  of every order are bounded give a symbol whose estimates hold uniformly in the position, so the
  operator belongs to the uniform calculus on all of `ℝⁿ`; its action on `H^{r,p}` is identified in
  `TauCeti.Analysis.Pseudodifferential.Lp.Differential`;
* `TauCeti.ClassicalSymbol.exists_isUniformlyEllipticAbove_toSymbol_ofDifferentialSymbol`: if the
  top-order part is invertible at unit frequencies with an inverse bounded uniformly in the
  position, and the lower-order coefficients are bounded, the symbol is uniformly elliptic above
  some radius;
* `TauCeti.ClassicalSymbol.toDistr_quantizeSobolev_ofDifferentialSymbol`: for scalar coefficients
  of temperate growth whose symbol has compact spatial support, the extension of the quantization
  to the Bessel-potential space `H^r` is the differential operator acting on tempered
  distributions;
* `toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul` in the namespace
  `TauCeti.ClassicalSymbol`: its `H^{r,p}` counterpart for `1 < p < ∞` and coefficients
  `βᵢ(x) Aᵢ` with smooth compactly supported scalar `βᵢ` and constant matrices `Aᵢ`, and
  `toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul_id` for scalar
  coefficients;
* `TauCeti.ClassicalSymbol.ofDifferentialOperator`: the classical symbol of a differential
  operator `D` of order at most `m` on the smooth real functions on `ℝⁿ` in Grothendieck's sense
  (`TauCeti.differentialOperators`, defined by iterated commutators with multiplication operators,
  with no continuity assumed), through its coordinate expression `D = ∑_{|α| ≤ m} c_α ∂^α`
  (`Module.Basis.eq_coordinateOperator_coordinateCoeff`), as the symbol `ofDifferentialSymbol` of
  that coordinate expression, with indices `TauCeti.ClassicalSymbol.coordinateIndices`, derivative
  directions `TauCeti.ClassicalSymbol.coordinateWord` and coefficient maps
  `TauCeti.ClassicalSymbol.coordinateCoeffMap`
  (`TauCeti.ClassicalSymbol.ofDifferentialOperator_eq_ofDifferentialSymbol`), so its full symbol,
  its quantization on Schwartz input and its principal symbol are those of the coordinate
  expression
  (`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperator_eq_differentialSymbol`,
  `TauCeti.ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperator_eq_sum`,
  `TauCeti.ClassicalSymbol.coefficient_principal_ofDifferentialOperator_eq_differentialSymbol`).
  Its full symbol is
  `∑_{|α| ≤ m} c_α(x) (i ξ)^α`
  (`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperator`), and on Schwartz input
  its quantization is `D` itself, acting on `V`-valued functions componentwise
  (`TauCeti.ClassicalSymbol.map_quantizeSchwartzValue_ofDifferentialOperator`) and on
  complex-valued functions through their real and imaginary parts
  (`TauCeti.ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperator`). Its principal symbol is
  `i ^ m` times the geometric principal symbol `TauCeti.smoothPrincipalSymbol` of `D` at the
  covector `⟪ξ, ·⟫` (`TauCeti.ClassicalSymbol.coefficient_principal_ofDifferentialOperator`), so
  the two notions of ellipticity agree
  (`TauCeti.ClassicalSymbol.isElliptic_ofDifferentialOperator_iff`). The symbol vanishes at every
  position at which all outputs of `D` vanish
  (`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperator_eq_zero`), so it has
  compact spatial support when the outputs of `D` vanish outside a compact set
  (`TauCeti.ClassicalSymbol.hasCompactSpatialSupport_toSymbol_ofDifferentialOperator`);
* `TauCeti.ClassicalSymbol.ofDifferentialOperatorMatrix`: the classical symbol, with values in the
  `κ × ι` complex matrices, of a matrix `D` of such differential operators acting on `ℂ^ι`-valued
  functions, whose `(i, j)` entry is the symbol of `D i j`
  (`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperatorMatrix`). On Schwartz input
  its quantization is `u ↦ (∑ⱼ D i j uⱼ)ᵢ`
  (`TauCeti.ClassicalSymbol.map_quantizeSchwartzValue_ofDifferentialOperatorMatrix`), and the
  entries of its principal symbol are `i ^ m` times the geometric principal symbols of the entries
  of `D` (`TauCeti.ClassicalSymbol.coefficient_principal_ofDifferentialOperatorMatrix`). This is the
  form a differential operator between vector bundles takes in a chart and in frames. Its full
  symbol, its quantization and its principal symbol are those of the coordinate expression
  `∑_{|α| ≤ m} c_α ∂^α` with the matrices `TauCeti.ClassicalSymbol.coordinateCoeffMatrix` of
  coordinate coefficients of the entries
  (`coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_differentialSymbol`,
  `quantizeSchwartzValue_ofDifferentialOperatorMatrix_eq_sum` and
  `coefficient_principal_ofDifferentialOperatorMatrix_eq_differentialSymbol` in the namespace
  `TauCeti.ClassicalSymbol`);
* `TauCeti.ClassicalSymbol.negLaplacian`: the classical symbol of the negative Laplacian
  `-∑ⱼ ∂ⱼ²`, with full symbol `‖ξ‖²` (`TauCeti.ClassicalSymbol.coefficient_toSymbol_negLaplacian`)
  and principal symbol `HomogeneousSymbol.normRpow _ _ V 2`
  (`TauCeti.ClassicalSymbol.principal_negLaplacian`) and no further homogeneous terms
  (`TauCeti.ClassicalSymbol.term_negLaplacian_succ`); it is elliptic
  (`TauCeti.ClassicalSymbol.isElliptic_negLaplacian`), and its quantization is Mathlib's `-Δ` on
  Schwartz input (`TauCeti.ClassicalSymbol.quantizeSchwartzValue_negLaplacian`);
* `TauCeti.ClassicalSymbol.ofLinear`: the classical symbol of order `1` of a first-order operator
  `u ↦ -i ∑ⱼ L(eⱼ) ∂ⱼ u` with constant coefficients, given by a real-linear `L` of the frequency,
  with full and principal symbol `L ξ` (`TauCeti.ClassicalSymbol.principal_ofLinear`) and no
  further homogeneous terms (`TauCeti.ClassicalSymbol.term_ofLinear_succ`), so that its
  remainder after `N ≥ 1` terms is `(1 - χ(ξ)) L ξ`
  (`TauCeti.ClassicalSymbol.coefficient_remainder_ofLinear`); its
  quantization is this operator on Schwartz input
  (`TauCeti.ClassicalSymbol.quantizeSchwartzValue_ofLinear`), and it is elliptic exactly when `L ξ`
  is invertible at every nonzero frequency (`TauCeti.ClassicalSymbol.isElliptic_ofLinear_iff`).

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (1.1)–(1.4) and (1.17).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open scoped ContDiff RealInnerProductSpace LineDeriv SchwartzMap

namespace TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

open HomogeneousSymbol

/-! ### Differential operators -/

/-- The differential symbol of the summands of order exactly `m` of an operator with scalar
coefficients `bᵢ` is invertible wherever their geometric symbol `∑ bᵢ ∏ⱼ ⟪ξ, vᵢⱼ⟫` is nonzero: the
two differ by the factor `i ^ m`. With `TauCeti.ClassicalSymbol.isElliptic_ofDifferentialSymbol_iff`
this reduces the ellipticity of a scalar differential operator to the nonvanishing of its geometric
top-order symbol. -/
theorem isInvertible_differentialSymbol_filter_smul_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} {k : ι → ℕ} (s : Finset ι) (v : ∀ i, Fin (k i) → E)
    (b : ι → E → ℂ) (m : ℕ) {x ξ : E}
    (h : ∑ i ∈ s with k i = m, b i x * ∏ j, (⟪ξ, v i j⟫ : ℂ) ≠ 0) :
    (differentialSymbol {i ∈ s | k i = m} v (fun i x ↦ b i x • ContinuousLinearMap.id ℂ V)
      (x, ξ)).IsInvertible := by
  have hsum : ∑ i ∈ s with k i = m, Complex.I ^ k i * (∏ j, (⟪ξ, v i j⟫ : ℂ)) * b i x =
      Complex.I ^ m * ∑ i ∈ s with k i = m, b i x * ∏ j, (⟪ξ, v i j⟫ : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [show Complex.I ^ k i = Complex.I ^ m by rw [(Finset.mem_filter.1 hi).2]]
    ring
  rw [differentialSymbol_eq_sum_pow_mul]
  simp_rw [smul_smul]
  rw [← Finset.sum_smul, hsum, ContinuousLinearMap.isInvertible_smul_iff
    (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) h)]
  simp

/-- **Differential symbols are polynomial in the frequency.** The frequency derivatives of the
symbol of a differential operator along a word longer than the order of each of its summands
vanish. -/
theorem mixedDeriv_nil_differentialSymbol_eq_zero {ι : Type*} {k : ι → ℕ} {s : Finset ι}
    (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] W)
    {β : List (Fin n)} (hβ : ∀ i ∈ s, k i < β.length) (x ξ : CoordinateSpace n) :
    mixedDeriv [] β (differentialSymbol s v b) x ξ = 0 := by
  -- The summand `i` is `η ↦ (∏ⱼ ℓᵢⱼ η) • bᵢ(x)`, for the real-linear maps `ℓᵢⱼ η = i ⟪η, vᵢⱼ⟫`.
  let ℓ (i : ι) (j : Fin (k i)) : CoordinateSpace n →L[ℝ] ℂ :=
    Complex.I • Complex.ofRealCLM.comp (innerSL ℝ (v i j))
  let L (i : ι) : ℂ →L[ℝ] V →L[ℂ] W := (ContinuousLinearMap.id ℝ ℂ).smulRight (b i x)
  have hslice : (fun η ↦ differentialSymbol s v b (x, η)) =
      ∑ i ∈ s, L i ∘ fun η ↦ ∏ j, ℓ i j η := by
    funext η
    simp [differentialSymbol_def, L, ℓ, real_inner_comm]
  have hprod (i : ι) : ContDiff ℝ β.length fun η ↦ ∏ j, ℓ i j η :=
    contDiff_prod fun j _ ↦ (ℓ i j).contDiff
  rw [mixedDeriv_def, coordinateDeriv_nil, hslice,
    coordinateDeriv_sum β fun i _ ↦ (L i).contDiff.comp (hprod i), Finset.sum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [(L i).coordinateDeriv_comp_left β (hprod i),
    coordinateDeriv_eq_iteratedFDeriv β (hprod i).contDiffAt,
    iteratedFDeriv_prod_eq_zero (ℓ i) (hβ i hi)]
  simp

namespace ClassicalSymbol

/-- The quantization of a sum of classical symbols is the sum of their quantizations. -/
theorem quantizeSchwartzValue_toSymbol_add (a b : ClassicalSymbol n V W m)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a + b).toSymbol.coefficient u x =
      quantizeSchwartzValue a.toSymbol.coefficient u x +
        quantizeSchwartzValue b.toSymbol.coefficient u x := by
  rw [toSymbol_add, Symbol.coefficient_add, Symbol.quantizeSchwartzValue_coefficient_add]

/-- The quantization of a scalar multiple of a classical symbol is the scalar multiple of its
quantization. -/
theorem quantizeSchwartzValue_toSymbol_smul (c : ℂ) (a : ClassicalSymbol n V W m)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (c • a).toSymbol.coefficient u x =
      c • quantizeSchwartzValue a.toSymbol.coefficient u x := by
  rw [toSymbol_smul, Symbol.coefficient_smul, quantizeSchwartzValue_smul_left]

variable {ι : Type*} {k : ι → ℕ}

/-- The classical symbol of order `m` of the differential operator
`u ↦ ∑ i ∈ s, bᵢ(x) (∂^{vᵢ} u)(x)` with smooth coefficients `bᵢ`, where the summand `i` has order
`k i ≤ m`. Its full symbol is the polynomial `TauCeti.differentialSymbol s v b`
(`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol`), and its homogeneous term of
degree `m - j` collects the summands of order `m - j`
(`TauCeti.ClassicalSymbol.coefficient_term_ofDifferentialSymbol`). -/
def ofDifferentialSymbol (m : ℕ) (s : Finset ι) (v : ∀ i, Fin (k i) → CoordinateSpace n)
    (b : ι → CoordinateSpace n → V →L[ℂ] W) (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i))
    (hk : ∀ i ∈ s, k i ≤ m) : ClassicalSymbol n V W m :=
  ∑ i ∈ s.attach, inclusion (m - k i) (by rw [Nat.cast_sub (hk i i.property)]; ring)
    (ofContDiffHomogeneous (m := k i) (differentialSymbol {i.val} v b)
      (contDiff_differentialSymbol _ v fun j hj ↦ Finset.mem_singleton.1 hj ▸ hb i i.property)
      fun x ξ _ t _ ↦ by
        rw [Real.rpow_natCast]
        exact differentialSymbol_smul_snd _ v b (fun j hj ↦ by rw [Finset.mem_singleton.1 hj])
          x ξ t)

variable (m : ℕ) (s : Finset ι) (v : ∀ i, Fin (k i) → CoordinateSpace n)
  (b : ι → CoordinateSpace n → V →L[ℂ] W) (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i))
  (hk : ∀ i ∈ s, k i ≤ m)

/-- The full symbol of `ClassicalSymbol.ofDifferentialSymbol` is the polynomial differential
symbol. -/
@[simp]
theorem coefficient_toSymbol_ofDifferentialSymbol :
    (ofDifferentialSymbol m s v b hb hk).toSymbol.coefficient = differentialSymbol s v b := by
  funext p
  simp only [ofDifferentialSymbol, toSymbol_sum, Symbol.coefficient_sum, Finset.sum_apply,
    toSymbol_inclusion,
    Symbol.coefficient_inclusion, toSymbol_ofContDiffHomogeneous,
    Symbol.coefficient_ofContDiffHomogeneous]
  rw [Finset.sum_attach s fun i ↦ differentialSymbol {i} v b p, differentialSymbol_def]
  exact Finset.sum_congr rfl fun i _ ↦ differentialSymbol_singleton i v b p

/-- The full symbol of a differential operator of order `m` is a polynomial of degree at most `m`
in the frequency: its frequency derivatives of every order above `m` vanish. -/
theorem mixedDeriv_nil_coefficient_toSymbol_ofDifferentialSymbol_eq_zero {β : List (Fin n)}
    (hβ : m < β.length) (x ξ : CoordinateSpace n) :
    mixedDeriv [] β (ofDifferentialSymbol m s v b hb hk).toSymbol.coefficient x ξ = 0 := by
  rw [coefficient_toSymbol_ofDifferentialSymbol]
  exact mixedDeriv_nil_differentialSymbol_eq_zero v b (fun i hi ↦ (hk i hi).trans_lt hβ) x ξ

/-- **Differential operators are pseudodifferential operators.** On Schwartz input, the
quantization of the classical symbol of a differential operator is the differential operator,
with no smoothing remainder. -/
theorem quantizeSchwartzValue_ofDifferentialSymbol [CompleteSpace V] [CompleteSpace W]
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (ofDifferentialSymbol m s v b hb hk).toSymbol.coefficient u x =
      ∑ i ∈ s, b i x (∂^{v i} u x) := by
  rw [coefficient_toSymbol_ofDifferentialSymbol, quantizeSchwartzValue_differentialSymbol]

/-- The homogeneous term of degree `m - j` of the classical symbol of a differential operator is,
away from `ξ = 0`, the differential symbol of its summands of order `m - j`. -/
theorem coefficient_term_ofDifferentialSymbol (j : ℕ) {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((ofDifferentialSymbol m s v b hb hk).term j).coefficient (x, ξ) =
      differentialSymbol {i ∈ s | k i + j = m} v b (x, ξ) := by
  simp only [ofDifferentialSymbol, term_sum, coefficient_sum, Finset.sum_apply]
  rw [differentialSymbol_def, Finset.sum_filter, ← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hki := hk i i.property
  rw [term_inclusion]
  split_ifs with hj hkj hkj
  · -- The summand `i` has order `m - j`: its term of degree `m - j` is its principal symbol.
    rw [coefficient_castDegree, coefficient_congr_index (ofContDiffHomogeneous _ _ _).term
      (show j - (m - k i) = 0 by omega), ← coefficient_principal, principal_ofContDiffHomogeneous,
      coefficient_mk'_of_ne_zero _ _ _ hξ, differentialSymbol_singleton]
  · -- Otherwise the summand only contributes to the terms of other degrees.
    obtain ⟨l, hl⟩ : ∃ l, j - (m - k i) = l + 1 := ⟨j - (m - k i) - 1, by omega⟩
    rw [coefficient_castDegree, coefficient_congr_index (ofContDiffHomogeneous _ _ _).term hl,
      term_ofContDiffHomogeneous_succ, coefficient_zero, Pi.zero_apply]
  · omega
  · rw [coefficient_zero, Pi.zero_apply]

/-- The principal symbol of the classical symbol of a differential operator of order `m` is,
away from `ξ = 0`, the differential symbol of its summands of order exactly `m`. In particular
`σ(∂_v)(ξ) = i ⟪ξ, v⟫`. -/
theorem coefficient_principal_ofDifferentialSymbol {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (ofDifferentialSymbol m s v b hb hk).principal.coefficient (x, ξ) =
      differentialSymbol {i ∈ s | k i = m} v b (x, ξ) := by
  rw [coefficient_principal, coefficient_term_ofDifferentialSymbol m s v b hb hk 0 hξ]
  simp

/-- **Ellipticity of a differential operator.** The classical symbol of a differential operator
of order `m` is elliptic exactly when the differential symbol of its summands of order exactly
`m` is invertible at every position and every nonzero frequency. -/
theorem isElliptic_ofDifferentialSymbol_iff :
    (ofDifferentialSymbol m s v b hb hk).IsElliptic ↔
      ∀ x ξ, ξ ≠ 0 → (differentialSymbol {i ∈ s | k i = m} v b (x, ξ)).IsInvertible := by
  rw [isElliptic_iff]
  refine forall_congr' fun x ↦ forall_congr' fun ξ ↦ forall_congr' fun hξ ↦ ?_
  rw [coefficient_principal_ofDifferentialSymbol m s v b hb hk hξ]

variable {m s v b} in
/-- Two differential operators of order at most `m` whose symbols agree at the position `x` have
the same summands of order `m` there: away from `ξ = 0`, these are their principal symbols. -/
theorem _root_.TauCeti.differentialSymbol_filter_eq_of_forall_eq
    (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ m) {κ : Type*} {k' : κ → ℕ}
    {s' : Finset κ} {v' : ∀ i, Fin (k' i) → CoordinateSpace n}
    {b' : κ → CoordinateSpace n → V →L[ℂ] W} (hb' : ∀ i ∈ s', ContDiff ℝ ∞ (b' i))
    (hk' : ∀ i ∈ s', k' i ≤ m) {x : CoordinateSpace n}
    (h : ∀ η, differentialSymbol s v b (x, η) = differentialSymbol s' v' b' (x, η))
    {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    differentialSymbol {i ∈ s | k i = m} v b (x, ξ) =
      differentialSymbol {i ∈ s' | k' i = m} v' b' (x, ξ) := by
  rw [← coefficient_principal_ofDifferentialSymbol m s v b hb hk hξ,
    ← coefficient_principal_ofDifferentialSymbol m s' v' b' hb' hk' hξ]
  exact coefficient_principal_eq_of_forall_coefficient_eq_add (t := (0 : Symbol n V W (m - 1)))
    (by linarith) (fun η ↦ by simp [h η]) ξ

variable {m} in
/-- A differential operator of order `m` whose summands of order `m` act at each nonzero frequency
by a nonzero scalar `q (x, ξ)` is elliptic. -/
theorem isElliptic_ofDifferentialSymbol_of_eq_smul_id {s : Finset ι}
    {v : ∀ i, Fin (k i) → CoordinateSpace n} {b : ι → CoordinateSpace n → V →L[ℂ] V}
    (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ m)
    {q : CoordinateSpace n × CoordinateSpace n → ℂ}
    (hq : ∀ x ξ, differentialSymbol {i ∈ s | k i = m} v b (x, ξ) =
      q (x, ξ) • ContinuousLinearMap.id ℂ V) (hq0 : ∀ x ξ, ξ ≠ 0 → q (x, ξ) ≠ 0) :
    (ofDifferentialSymbol m s v b hb hk).IsElliptic :=
  (isElliptic_ofDifferentialSymbol_iff _ _ _ _ _ _).2 fun x ξ hξ ↦ by
    rw [hq x ξ, ContinuousLinearMap.isInvertible_smul_iff (hq0 x ξ hξ)]
    exact ContinuousLinearMap.isInvertible_id

/-- Compactly supported coefficients give a classical symbol with compact spatial support. -/
theorem hasCompactSpatialSupport_toSymbol_ofDifferentialSymbol
    (hbc : ∀ i ∈ s, HasCompactSupport (b i)) :
    (ofDifferentialSymbol m s v b hb hk).toSymbol.HasCompactSpatialSupport := by
  refine Symbol.hasCompactSpatialSupport_iff.2
    ⟨⋃ i ∈ s, tsupport (b i), s.isCompact_biUnion fun i hi ↦ hbc i hi, fun x hx ξ ↦ ?_⟩
  rw [coefficient_toSymbol_ofDifferentialSymbol, differentialSymbol_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (Set.mem_biUnion hi h), smul_zero]

/-- The frequency polynomial `∏ⱼ i ⟪ξ, vⱼ⟫`, acting by scalars on `V`, is the coefficient of a
symbol of order `k` with estimates uniform in the position: the product, under composition, of
`k` multiples of the frequency coordinates `TauCeti.Symbol.ofInner`. -/
private theorem exists_isUniform_coefficient_eq_prod_smul_id {k : ℕ}
    (w : Fin k → CoordinateSpace n) :
    ∃ Q : Symbol n V V k, Q.IsUniform ∧ ∀ p,
      Q.coefficient p = (∏ j, (Complex.I * (⟪p.2, w j⟫ : ℂ))) • ContinuousLinearMap.id ℂ V := by
  induction k with
  | zero =>
    exact ⟨Symbol.inclusion (by simp) (Symbol.const (ContinuousLinearMap.id ℂ V)),
      (Symbol.isUniform_const _).inclusion _, fun p ↦ by simp⟩
  | succ k ih =>
    obtain ⟨Q, hQ, hQc⟩ := ih fun j ↦ w j.succ
    refine ⟨Symbol.inclusion (by push_cast; linarith)
      ((Complex.I • Symbol.ofInner (w 0)).comp Q),
      (((Symbol.isUniform_ofInner (w 0)).smul Complex.I).comp hQ).inclusion _, fun p ↦ ?_⟩
    simp only [Symbol.coefficient_inclusion, Symbol.coefficient_comp, Symbol.coefficient_smul,
      Pi.smul_apply, Symbol.coefficient_ofInner, hQc, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp, Fin.prod_univ_succ]
    rw [smul_smul, smul_smul]
    congr 1
    ring

/-- **Coefficients with bounded derivatives give uniform symbols.** If every coordinate
derivative of each coefficient `bᵢ` is bounded on `ℝⁿ`, the classical symbol of
`u ↦ ∑ i ∈ s, bᵢ(x) (∂^{vᵢ} u)(x)` satisfies its estimates uniformly in the position, so its
quantization belongs to the uniform calculus on all of `ℝⁿ`. Compactly supported coefficients are
the special case `TauCeti.ClassicalSymbol.hasCompactSpatialSupport_toSymbol_ofDifferentialSymbol`
together with `TauCeti.Symbol.HasCompactSpatialSupport.isUniform`. -/
theorem isUniform_toSymbol_ofDifferentialSymbol
    (hbd : ∀ i ∈ s, ∀ α : List (Fin n), ∃ C, ∀ x, ‖coordinateDeriv α (b i) x‖ ≤ C) :
    (ofDifferentialSymbol m s v b hb hk).toSymbol.IsUniform := by
  -- The summand `i` is multiplication by `bᵢ`, of order `0`, composed with the frequency
  -- polynomial `∏ⱼ i ⟪ξ, vᵢⱼ⟫` of order `k i ≤ m`; both are uniform.
  have hsummand (i : ι) (hi : i ∈ s) : ∃ S : Symbol n V W m, S.IsUniform ∧ ∀ p,
      S.coefficient p = (∏ j, (Complex.I * (⟪p.2, v i j⟫ : ℂ))) • b i p.1 := by
    obtain ⟨Q, hQ, hQc⟩ := exists_isUniform_coefficient_eq_prod_smul_id (V := V) (v i)
    have hki : (k i : ℝ) ≤ m := mod_cast hk i hi
    refine ⟨Symbol.inclusion (by linarith) ((Symbol.ofSpatial (b i) (hb i hi)).comp Q),
      (((Symbol.isUniform_ofSpatial_iff (hb i hi)).2 (hbd i hi)).comp hQ).inclusion _,
      fun p ↦ ?_⟩
    simp [hQc]
  choose! S hS hSc using hsummand
  have hsum : (ofDifferentialSymbol m s v b hb hk).toSymbol = ∑ i ∈ s, S i :=
    Symbol.ext <| funext fun p ↦ by
      rw [coefficient_toSymbol_ofDifferentialSymbol, Symbol.coefficient_sum, Finset.sum_apply,
        differentialSymbol_def]
      exact Finset.sum_congr rfl fun i hi ↦ (hSc i hi p).symm
  rw [hsum]
  exact Symbol.IsUniform.sum hS

/-- **The inverse of a homogeneous top-order part.** If the top-order part
`σ(x, ξ) = ∑_{k i = m} (∏ⱼ i ⟪ξ, vᵢⱼ⟫) bᵢ(x)` of a differential operator of order `m` is
invertible at the unit frequencies with `‖σ(x, ξ)⁻¹‖ ≤ C₀`, then by homogeneity it is invertible at
every frequency of norm at least `1`, with `‖σ(x, ξ)⁻¹‖ ≤ 2^(m/2) C₀ ⟨ξ⟩^(-m)`. -/
private theorem isInvertible_and_norm_inverse_differentialSymbol_le (x : CoordinateSpace n)
    {C₀ : ℝ}
    (hC₀ : ∀ x ξ, ‖ξ‖ = 1 → (differentialSymbol {i ∈ s | k i = m} v b (x, ξ)).IsInvertible ∧
      ‖(differentialSymbol {i ∈ s | k i = m} v b (x, ξ)).inverse‖ ≤ C₀)
    {ξ : CoordinateSpace n} (hξ : 1 ≤ ‖ξ‖) :
    (differentialSymbol {i ∈ s | k i = m} v b (x, ξ)).IsInvertible ∧
      ‖(differentialSymbol {i ∈ s | k i = m} v b (x, ξ)).inverse‖ ≤
        2 ^ ((m : ℝ) / 2) * C₀ * (1 + ‖ξ‖ ^ 2) ^ (-(m : ℝ) / 2) := by
  set σ := differentialSymbol {i ∈ s | k i = m} v b
  have hξ0 : ‖ξ‖ ≠ 0 := by positivity
  have hη : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξ0]
  have hscale : σ (x, ξ) = ‖ξ‖ ^ m • σ (x, ‖ξ‖⁻¹ • ξ) := by
    rw [← differentialSymbol_smul_snd _ v b fun i hi ↦ (Finset.mem_filter.1 hi).2,
      smul_smul, mul_inv_cancel₀ hξ0, one_smul]
  obtain ⟨hinv, hle⟩ := hC₀ x _ hη
  refine ⟨hscale ▸ (ContinuousLinearMap.isInvertible_smul_iff_of_isScalarTower
    (pow_ne_zero m hξ0)).2 hinv, ?_⟩
  rw [hscale, ContinuousLinearMap.inverse_smul_of_isScalarTower, norm_smul, norm_inv,
    norm_pow, norm_norm]
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans hle
  calc (‖ξ‖ ^ m)⁻¹ * ‖(σ (x, ‖ξ‖⁻¹ • ξ)).inverse‖ ≤ (‖ξ‖ ^ m)⁻¹ * C₀ := by gcongr
    _ ≤ 2 ^ ((m : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(m : ℝ) / 2) * C₀ :=
        mul_le_mul_of_nonneg_right (by
          simpa [abs_norm, abs_neg, neg_div, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
            using Real.abs_rpow_le_two_rpow_mul_one_add_sq_rpow (t := ‖ξ‖) (by rwa [abs_norm])
              (-(m : ℝ))) hC₀0
    _ = 2 ^ ((m : ℝ) / 2) * C₀ * (1 + ‖ξ‖ ^ 2) ^ (-(m : ℝ) / 2) := by ring

/-- **Uniformly elliptic differential operators.** Suppose that the top-order part
`σ(x, ξ) = ∑_{k i = m} (∏ⱼ i ⟪ξ, vᵢⱼ⟫) bᵢ(x)` of a differential operator of order `m` is
invertible at every position and every unit frequency, with `‖σ(x, ξ)⁻¹‖ ≤ C₀` uniformly, and that
the coefficients of its summands of lower order are bounded. Then its classical symbol is uniformly
elliptic above some radius: the full symbol `a(x, ξ)` is invertible with
`‖a(x, ξ)⁻¹‖ ≤ C ⟨ξ⟩^(-m)` for all positions and all frequencies of norm at least that radius. -/
theorem exists_isUniformlyEllipticAbove_toSymbol_ofDifferentialSymbol [CompleteSpace V]
    (hbd : ∀ i ∈ s, k i < m → ∃ C, ∀ x, ‖b i x‖ ≤ C)
    (hσ : ∃ C₀, ∀ x ξ, ‖ξ‖ = 1 →
      (differentialSymbol {i ∈ s | k i = m} v b (x, ξ)).IsInvertible ∧
        ‖(differentialSymbol {i ∈ s | k i = m} v b (x, ξ)).inverse‖ ≤ C₀) :
    ∃ R, (ofDifferentialSymbol m s v b hb hk).toSymbol.IsUniformlyEllipticAbove R := by
  obtain ⟨C₀, hC₀⟩ := hσ
  choose! B hB using hbd
  set σ := differentialSymbol {i ∈ s | k i = m} v b
  have hprin (x ξ : CoordinateSpace n) (hξ : 1 ≤ ‖ξ‖) :=
    isInvertible_and_norm_inverse_differentialSymbol_le m s v b x hC₀ hξ
  -- The summands of lower order are bounded by `C₁ ⟨ξ⟩^(m - 1)`, uniformly in the position.
  set C₁ := ∑ i ∈ s with ¬k i = m, (∏ j, ‖v i j‖) * B i
  have hrem (x ξ : CoordinateSpace n) :
      ‖differentialSymbol s v b (x, ξ) - σ (x, ξ)‖ ≤ C₁ * (1 + ‖ξ‖ ^ 2) ^ (((m : ℝ) - 1) / 2) := by
    have hsplit : differentialSymbol s v b (x, ξ) =
        σ (x, ξ) + differentialSymbol {i ∈ s | ¬k i = m} v b (x, ξ) := by
      simp only [σ, differentialSymbol_def]
      exact (Finset.sum_filter_add_sum_filter_not s _ _).symm
    rw [hsplit, add_sub_cancel_left]
    refine (norm_differentialSymbol_le _ v b x ξ).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨his, hki⟩ := Finset.mem_filter.1 hi
    have hlt : k i < m := lt_of_le_of_ne (hk i his) hki
    calc ‖ξ‖ ^ k i * (∏ j, ‖v i j‖) * ‖b i x‖
        ≤ (1 + ‖ξ‖ ^ 2) ^ (((m : ℝ) - 1) / 2) * (∏ j, ‖v i j‖) * B i := by
          gcongr
          · have hkm : (k i : ℝ) ≤ m - 1 := by
              have : (k i : ℝ) + 1 ≤ m := mod_cast hlt
              linarith
            calc ‖ξ‖ ^ k i = |‖ξ‖| ^ (k i : ℝ) := by rw [abs_norm, Real.rpow_natCast]
              _ ≤ (1 + ‖ξ‖ ^ 2) ^ ((k i : ℝ) / 2) :=
                  Real.abs_rpow_le_one_add_sq_rpow _ (Nat.cast_nonneg _)
              _ ≤ (1 + ‖ξ‖ ^ 2) ^ (((m : ℝ) - 1) / 2) := rpow_weight_le_rpow_weight ξ hkm
          · exact hB i his hlt x
      _ = (∏ j, ‖v i j‖) * B i * (1 + ‖ξ‖ ^ 2) ^ (((m : ℝ) - 1) / 2) := by ring
  -- Far enough out, the lower-order summands are a small perturbation of the top-order part.
  refine ⟨max 1 (2 * (2 ^ ((m : ℝ) / 2) * C₀) * C₁), Symbol.isUniformlyEllipticAbove_iff.2
    ⟨2 * (2 ^ ((m : ℝ) / 2) * C₀), fun x ξ hξ ↦ ?_⟩⟩
  have h1 : 1 ≤ ‖ξ‖ := (le_max_left _ _).trans hξ
  rw [coefficient_toSymbol_ofDifferentialSymbol]
  exact (hprin x ξ h1).1.isInvertible_and_norm_inverse_le_of_norm_sub_le_rpow_weight
    (lt_max_of_lt_left one_pos) (le_max_right _ _) hξ (hprin x ξ h1).2 (hrem x ξ)

section Sobolev

open MeasureTheory
open scoped BesselPotentialSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Differential operators on Bessel-potential spaces.** For scalar coefficients `hᵢ` of
temperate growth whose symbol has compact spatial support (for example compactly supported smooth
`hᵢ`), the extension `H^r → H^{r - m}` of the quantization of the classical symbol of
`u ↦ ∑ i ∈ s, hᵢ ∂^{vᵢ} u` is this differential operator acting on tempered distributions: for
every `u ∈ H^r` it is `∑ i ∈ s, hᵢ ∂^{vᵢ} u`, with the distributional derivatives of `u`. -/
theorem toDistr_quantizeSobolev_ofDifferentialSymbol {h : ι → CoordinateSpace n → ℂ}
    (hh : ∀ i ∈ s, (h i).HasTemperateGrowth)
    (hc : (ofDifferentialSymbol m s v (fun i x ↦ h i x • ContinuousLinearMap.id ℂ F)
      (fun i hi ↦ (hh i hi).1.smul contDiff_const) hk).toSymbol.HasCompactSpatialSupport)
    (r : ℝ) (u : H^{r}(CoordinateSpace n, F)) :
    ((ofDifferentialSymbol m s v _ _ hk).toSymbol.quantizeSobolev hc r u).toDistr =
      ∑ i ∈ s, TemperedDistribution.smulLeftCLM F (h i) (∂^{v i} u.toDistr) := by
  -- Both sides are continuous in `u ∈ H^r`, and they agree on the dense Schwartz functions.
  refine congrFun ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) r
    ENNReal.ofNat_ne_top).equalizer
    (BesselPotentialSpace.continuous_toDistr.comp (ContinuousLinearMap.continuous _))
    (continuous_finsetSum _ fun i _ ↦ (ContinuousLinearMap.continuous _).comp
      ((LineDeriv.continuous_iteratedLineDerivOp _).comp BesselPotentialSpace.continuous_toDistr))
    (funext fun u ↦ ?_)) u
  ext φ
  simp only [Function.comp_apply, Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    quantizeSchwartzValue_ofDifferentialSymbol, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  rw [sum_apply]
  simp only [TemperedDistribution.iteratedLineDerivOp_toTemperedDistributionCLM_eq,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq,
    SchwartzMap.toTemperedDistributionCLM_apply_apply]
  have hint (i : ι) (_ : i ∈ s) :
      Integrable fun x ↦ φ x • SchwartzMap.smulLeftCLM F (h i) (∂^{v i} u) x :=
    (SchwartzMap.integrable _).smul_of_top_right (φ.memLp ⊤ ENNReal.top_ne_zero)
  rw [← integral_finsetSum s hint]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (hh i hi),
    _root_.smul_apply, ContinuousLinearMap.id_apply]

end Sobolev

section BesselPotentialSpace

open LineDeriv
open scoped BesselPotentialSpace ENNReal

variable [FiniteDimensional ℂ V] [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Differential systems on `H^{r,p}`.** Let `1 < p < ∞`. For a differential operator
`u ↦ ∑ i ∈ s, βᵢ Aᵢ ∂^{vᵢ} u` with smooth compactly supported scalar coefficients `βᵢ` and constant
matrices `Aᵢ : V →L[ℂ] W`, the operator `H^{r,p} → H^{r - m,p}` given by the quantization of its
classical symbol is the differential operator acting on tempered distributions, with `Aᵢ` applied
to their values. -/
theorem toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul
    [FiniteDimensional ℂ W] [CompleteSpace W] {β : ι → CoordinateSpace n → ℂ}
    (A : ι → V →L[ℂ] W) (hβ : ∀ i ∈ s, ContDiff ℝ ∞ (β i))
    (hβc : ∀ i ∈ s, HasCompactSupport (β i)) (r : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (u : H^{r, p}(CoordinateSpace n, V)) :
    ((ofDifferentialSymbol m s v (fun i x ↦ β i x • A i)
        (fun i hi ↦ (hβ i hi).smul contDiff_const) hk).toSymbol.quantizeUniformBesselPotentialSpace
      (hasCompactSpatialSupport_toSymbol_ofDifferentialSymbol m s v _ _ hk
        fun i hi ↦ (hβc i hi).smul_right).isUniform r p u).toDistr =
      ∑ i ∈ s, PointwiseConvergenceCLM.postcomp _ (A i)
        (TemperedDistribution.smulLeftCLM V (β i) (∂^{v i} u.toDistr)) := by
  set a := (ofDifferentialSymbol m s v (fun i x ↦ β i x • A i)
    (fun i hi ↦ (hβ i hi).smul contDiff_const) hk).toSymbol
  have ha : a.HasCompactSpatialSupport :=
    hasCompactSpatialSupport_toSymbol_ofDifferentialSymbol m s v _ _ hk
      fun i hi ↦ (hβc i hi).smul_right
  have hgr (i : ι) (hi : i ∈ s) : (β i).HasTemperateGrowth :=
    (hβc i hi).hasTemperateGrowth (hβ i hi)
  -- On Schwartz functions the quantization is the differential operator.
  have hq (w : 𝓢(CoordinateSpace n, V)) : Symbol.quantizeUniformCLM a ha.isUniform w =
      ∑ i ∈ s, (SchwartzMap.smulLeftCLM V (β i) (∂^{v i} w)).postcompCLM (A i) := by
    ext x
    rw [Symbol.quantizeUniformCLM_apply]
    simp only [a, quantizeSchwartzValue_ofDifferentialSymbol, sum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [SchwartzMap.postcompCLM_apply, SchwartzMap.smulLeftCLM_apply_apply (hgr i hi)]
    simp
  simpa using (ha.hasBesselPotentialSpaceExtension hp
    hp_top).toDistr_quantizeUniformBesselPotentialSpace_eq_of_forall hp_top
    ((∑ i ∈ s, PointwiseConvergenceCLM.postcomp _ (A i) ∘L
      TemperedDistribution.smulLeftCLM V (β i) ∘L
      iteratedLineDerivOpCLM ℂ 𝓢'(CoordinateSpace n, V) (v i)) ∘L
      BesselPotentialSpace.toDistrCLM _ V r p) (fun w ↦ by
      ext φ
      simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistrCLM_apply, hq,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM, sum_apply, map_sum,
        iteratedLineDerivOpCLM_apply, sum_apply,
        TemperedDistribution.iteratedLineDerivOp_toTemperedDistributionCLM_eq,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq,
        PointwiseConvergenceCLM.postcomp_apply_apply,
        SchwartzMap.toTemperedDistributionCLM_postcompCLM_apply]) u

/-- **Differential operators on `H^{r,p}`.** Let `1 < p < ∞`. For a differential operator
`u ↦ ∑ i ∈ s, βᵢ ∂^{vᵢ} u` with smooth compactly supported scalar coefficients `βᵢ`, the operator
`H^{r,p} → H^{r - m,p}` given by the quantization of its classical symbol is the differential
operator acting on tempered distributions. This is the `H^{r,p}` counterpart of
`TauCeti.ClassicalSymbol.toDistr_quantizeSobolev_ofDifferentialSymbol`. -/
theorem toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul_id
    {β : ι → CoordinateSpace n → ℂ} (hβ : ∀ i ∈ s, ContDiff ℝ ∞ (β i))
    (hβc : ∀ i ∈ s, HasCompactSupport (β i)) (r : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (u : H^{r, p}(CoordinateSpace n, V)) :
    ((ofDifferentialSymbol m s v (fun i x ↦ β i x • ContinuousLinearMap.id ℂ V)
        (fun i hi ↦ (hβ i hi).smul contDiff_const) hk).toSymbol.quantizeUniformBesselPotentialSpace
      (hasCompactSpatialSupport_toSymbol_ofDifferentialSymbol m s v _ _ hk
        fun i hi ↦ (hβc i hi).smul_right).isUniform r p u).toDistr =
      ∑ i ∈ s, TemperedDistribution.smulLeftCLM V (β i) (∂^{v i} u.toDistr) := by
  simpa using toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul m s v hk
    (fun _ ↦ ContinuousLinearMap.id ℂ V) hβ hβc r hp hp_top u

end BesselPotentialSpace

/-! ### The Laplacian -/

variable (n V) in
/-- The classical symbol of order `2` of the negative Laplacian `-Δ = -∑ⱼ ∂ⱼ²` on `V`-valued
functions on `ℝⁿ`. -/
def negLaplacian : ClassicalSymbol n V V 2 :=
  ofDifferentialSymbol (k := fun _ : Fin n ↦ 2) 2 Finset.univ
    (fun j _ ↦ EuclideanSpace.single j 1) (fun _ _ ↦ -ContinuousLinearMap.id ℂ V)
    (fun _ _ ↦ contDiff_const) fun _ _ ↦ le_rfl

/-- The differential symbol of `-∑ⱼ ∂ⱼ²` is `‖ξ‖²`. -/
theorem differentialSymbol_negLaplacian (p : CoordinateSpace n × CoordinateSpace n) :
    differentialSymbol (k := fun _ : Fin n ↦ 2) Finset.univ (fun j _ ↦ EuclideanSpace.single j 1)
      (fun _ _ ↦ -ContinuousLinearMap.id ℂ V) p = ‖p.2‖ ^ 2 • ContinuousLinearMap.id ℂ V := by
  rw [differentialSymbol_def, EuclideanSpace.real_norm_sq_eq, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.coe_smul, smul_neg, ← neg_smul]
  congr 1
  simp only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_pow, Complex.I_sq]
  push_cast
  ring

/-- The full symbol of the negative Laplacian is `‖ξ‖²`. -/
@[simp]
theorem coefficient_toSymbol_negLaplacian (p : CoordinateSpace n × CoordinateSpace n) :
    (negLaplacian n V).toSymbol.coefficient p = ‖p.2‖ ^ 2 • ContinuousLinearMap.id ℂ V := by
  rw [negLaplacian, coefficient_toSymbol_ofDifferentialSymbol, differentialSymbol_negLaplacian]

open Laplacian in
/-- The quantization of `negLaplacian` is the negative Laplacian `-Δ` on Schwartz input. -/
theorem quantizeSchwartzValue_negLaplacian [CompleteSpace V] (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (negLaplacian n V).toSymbol.coefficient u x = -Δ u x := by
  rw [negLaplacian, quantizeSchwartzValue_ofDifferentialSymbol,
    SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [LineDeriv.iteratedLineDerivOp_succ_left, EuclideanSpace.basisFun_apply, Fin.tail]

/-- The principal symbol of the negative Laplacian is `‖ξ‖²`. -/
@[simp]
theorem principal_negLaplacian :
    (negLaplacian n V).principal = normRpow (CoordinateSpace n) (CoordinateSpace n) V 2 :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    rw [negLaplacian, coefficient_principal_ofDifferentialSymbol _ _ _ _ _ _ hξ,
      Finset.filter_true_of_mem fun _ _ ↦ rfl, differentialSymbol_negLaplacian,
      coefficient_normRpow_of_ne_zero _ _ _ hξ, Real.rpow_two]

/-- The full symbol `‖ξ‖²` of the negative Laplacian is homogeneous, so all its homogeneous terms
after the principal one vanish. -/
@[simp]
theorem term_negLaplacian_succ (j : ℕ) : (negLaplacian n V).term (j + 1) = 0 :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    rw [negLaplacian, coefficient_term_ofDifferentialSymbol _ _ _ _ _ _ _ hξ,
      Finset.filter_false_of_mem fun _ _ ↦ by omega, differentialSymbol_empty, coefficient_zero]

/-- **The Laplacian is elliptic.** -/
theorem isElliptic_negLaplacian : (negLaplacian n V).IsElliptic := by
  rw [isElliptic_def, principal_negLaplacian]
  exact HomogeneousSymbol.isElliptic_normRpow _ _ _ _

/-! ### First-order operators with constant coefficients -/

/-- The classical symbol of order `1` with full symbol `L ξ`, for a continuous real-linear function
`L` of the frequency: the symbol of the first-order operator `u ↦ -i ∑ⱼ L(eⱼ) ∂ⱼ u` with constant
coefficients (`TauCeti.ClassicalSymbol.quantizeSchwartzValue_ofLinear`). Its principal symbol is
`HomogeneousSymbol.ofLinear L` (`TauCeti.ClassicalSymbol.principal_ofLinear`). -/
def ofLinear (L : CoordinateSpace n →L[ℝ] (V →L[ℂ] W)) : ClassicalSymbol n V W 1 :=
  ofContDiffHomogeneous (fun p ↦ L p.2) (L.contDiff.comp contDiff_snd)
    fun _ _ _ _ _ ↦ by rw [Real.rpow_one, map_smul]

/-- The full symbol of `ClassicalSymbol.ofLinear L` is `L ξ`. -/
@[simp]
theorem coefficient_toSymbol_ofLinear (L : CoordinateSpace n →L[ℝ] (V →L[ℂ] W))
    (p : CoordinateSpace n × CoordinateSpace n) :
    (ofLinear L).toSymbol.coefficient p = L p.2 := by
  rw [ofLinear, toSymbol_ofContDiffHomogeneous, Symbol.coefficient_ofContDiffHomogeneous]

/-- The principal symbol of `ClassicalSymbol.ofLinear L` is the homogeneous symbol `L ξ`. -/
@[simp]
theorem principal_ofLinear (L : CoordinateSpace n →L[ℝ] (V →L[ℂ] W)) :
    (ofLinear L).principal = HomogeneousSymbol.ofLinear _ L :=
  HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ by
    rw [ofLinear, principal_ofContDiffHomogeneous,
      HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ, HomogeneousSymbol.coefficient_ofLinear]

/-- The full symbol `L ξ` is homogeneous of degree `1`, so all homogeneous terms of
`ClassicalSymbol.ofLinear L` after the principal one vanish. -/
@[simp]
theorem term_ofLinear_succ (L : CoordinateSpace n →L[ℝ] (V →L[ℂ] W)) (j : ℕ) :
    (ofLinear L).term (j + 1) = 0 := by
  rw [ofLinear, term_ofContDiffHomogeneous_succ]

/-- After any positive number of terms, the remainder of `ClassicalSymbol.ofLinear L` is
`(1 - χ(ξ)) L ξ`. -/
theorem coefficient_remainder_ofLinear (L : CoordinateSpace n →L[ℝ] (V →L[ℂ] W))
    (χ : FrequencyCutoff (CoordinateSpace n)) {N : ℕ} (hN : 1 ≤ N)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ((ofLinear L).remainder χ N).coefficient p = (1 - χ p.2) • L p.2 := by
  rw [ofLinear, coefficient_remainder_ofContDiffHomogeneous _ _ _ χ hN]

/-- The full symbol `L ξ` is the differential symbol of `u ↦ -i ∑ⱼ L(eⱼ) ∂ⱼ u`. -/
private theorem differentialSymbol_ofLinear (L : CoordinateSpace n →L[ℝ] (V →L[ℂ] W))
    (p : CoordinateSpace n × CoordinateSpace n) :
    differentialSymbol (k := fun _ : Fin n ↦ 1) Finset.univ (fun j _ ↦ EuclideanSpace.single j 1)
      (fun j _ ↦ -Complex.I • L (EuclideanSpace.single j 1)) p = L p.2 := by
  rw [differentialSymbol_def]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr p.2]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, ← Complex.coe_smul]
  congr 1
  simp only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_one]
  linear_combination -(p.2.ofLp j : ℂ) * Complex.I_mul_I

/-- **First-order operators with constant coefficients are pseudodifferential operators.** On
Schwartz input, the quantization of `ClassicalSymbol.ofLinear L` is `u ↦ -i ∑ⱼ L(eⱼ) ∂ⱼ u`, with no
smoothing remainder. -/
theorem quantizeSchwartzValue_ofLinear [CompleteSpace V] [CompleteSpace W]
    (L : CoordinateSpace n →L[ℝ] (V →L[ℂ] W)) (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (ofLinear L).toSymbol.coefficient u x =
      -Complex.I • ∑ j, L (EuclideanSpace.single j 1)
        (∂_{(EuclideanSpace.single j 1 : CoordinateSpace n)} u x) := by
  have h : (ofLinear L).toSymbol.coefficient =
      differentialSymbol (k := fun _ : Fin n ↦ 1) Finset.univ
        (fun j _ ↦ EuclideanSpace.single j 1)
        (fun j _ ↦ -Complex.I • L (EuclideanSpace.single j 1)) :=
    funext fun p ↦ by rw [coefficient_toSymbol_ofLinear, differentialSymbol_ofLinear]
  rw [h, quantizeSchwartzValue_differentialSymbol, Finset.smul_sum]
  simp [LineDeriv.iteratedLineDerivOp_one]

/-- **Ellipticity of a first-order operator with constant coefficients.** The classical symbol
`ClassicalSymbol.ofLinear L` is elliptic exactly when `L ξ` is invertible at every nonzero
frequency. -/
theorem isElliptic_ofLinear_iff (L : CoordinateSpace n →L[ℝ] (V →L[ℂ] W)) :
    (ofLinear L).IsElliptic ↔ ∀ ξ, ξ ≠ 0 → (L ξ).IsInvertible := by
  rw [isElliptic_def, principal_ofLinear, HomogeneousSymbol.isElliptic_iff]
  simp only [HomogeneousSymbol.coefficient_ofLinear]
  exact ⟨fun h ξ hξ ↦ h 0 ξ hξ, fun h _ ξ hξ ↦ h ξ hξ⟩

end ClassicalSymbol

/-! ### Differential operators in Grothendieck's sense -/

namespace ClassicalSymbol

open Finset
open scoped _root_.Manifold

/-- The standard basis of `ℝⁿ`, along which differential operators are written in coordinates. -/
private abbrev coordinateBasis (n : ℕ) : Module.Basis (Fin n) ℝ (CoordinateSpace n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

private theorem coordinateBasis_apply (i : Fin n) :
    coordinateBasis n i = EuclideanSpace.single i 1 := by
  simp [EuclideanSpace.basisFun_apply]

variable (n) in
/-- The multi-indices `α : Fin n → ℕ` of total degree `∑ i, α i ≤ m`, which index the coordinate
expression `∑_{|α| ≤ m} c_α ∂^α` of a differential operator of order at most `m` on `ℝⁿ`. -/
def coordinateIndices (m : ℕ) : Finset (Fin n → ℕ) :=
  (range (m + 1)).biUnion (piAntidiag univ)

/-- The multi-indices of the coordinate expression of an operator of order at most `m` are those
of total degree at most `m`. -/
@[simp]
theorem mem_coordinateIndices {m : ℕ} {α : Fin n → ℕ} :
    α ∈ coordinateIndices n m ↔ ∑ i, α i ≤ m :=
  ⟨sum_le_of_mem_biUnion_piAntidiag, fun h ↦ mem_biUnion.2
    ⟨_, mem_range.2 (Nat.lt_succ_iff.2 h), mem_piAntidiag.2 ⟨rfl, by simp⟩⟩⟩

/-- The directions of the derivative `∂^α` in the coordinate expression of a differential
operator: the `i`-th vector of the standard basis of `ℝⁿ`, listed `α i` times
(`multiIndexWord`). -/
def coordinateWord (α : Fin n → ℕ) (j : Fin (∑ i, α i)) : CoordinateSpace n :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (multiIndexWord α j)

/-- `coordinateWord α j` is the standard basis vector of `ℝⁿ` in the direction
`multiIndexWord α j`. -/
@[simp]
theorem coordinateWord_apply (α : Fin n → ℕ) (j : Fin (∑ i, α i)) :
    coordinateWord α j = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (multiIndexWord α j) :=
  (rfl)

variable (V) in
/-- The coefficient maps `c_α(x) • id` on `V` of the coordinate expression `∑_{|α| ≤ m} c_α ∂^α`
of a differential operator `D` on the smooth real functions on `ℝⁿ`, where
`c_α = coordinateCoeff` are the coordinate coefficients of `D`. -/
def coordinateCoeffMap {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m)
    (α : Fin n → ℕ) (x : CoordinateSpace n) : V →L[ℂ] V :=
  (coordinateCoeff (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.smoothCoord D.val α x : ℂ) •
    ContinuousLinearMap.id ℂ V

/-- The coefficient map `coordinateCoeffMap V D α x` is `c_α(x) • id` for the coordinate coefficient
`c_α = coordinateCoeff` of `D`. -/
@[simp]
theorem coordinateCoeffMap_apply {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m)
    (α : Fin n → ℕ) (x : CoordinateSpace n) :
    coordinateCoeffMap V D α x =
      (coordinateCoeff (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.smoothCoord D.val α x : ℂ) •
        ContinuousLinearMap.id ℂ V :=
  (rfl)

variable (V) in
/-- The coefficient maps of the coordinate expression of a differential operator are smooth. -/
theorem contDiff_coordinateCoeffMap {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m)
    (α : Fin n → ℕ) : ContDiff ℝ ∞ (coordinateCoeffMap V D α) :=
  (Complex.ofRealCLM.contDiff.comp (coordinateCoeff _ D.val α).contMDiff.contDiff).smul
    contDiff_const

variable (V) in
/-- The classical symbol of order `m` of a differential operator `D` of order at most `m` on the
smooth real functions on `ℝⁿ`, in Grothendieck's sense of iterated commutators with multiplication
operators, acting on `V`-valued functions componentwise. Writing `D = ∑_{|α| ≤ m} c_α ∂^α` in the
coordinates of `ℝⁿ` (`Module.Basis.eq_coordinateOperator_coordinateCoeff`), it is the polynomial
symbol `∑_{|α| ≤ m} c_α(x) (i ξ)^α`
(`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperator`), whose quantization on
Schwartz input is `D`
(`TauCeti.ClassicalSymbol.map_quantizeSchwartzValue_ofDifferentialOperator`). Only the local
symbol estimates hold: the coefficients need not be bounded. -/
def ofDifferentialOperator {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m) :
    ClassicalSymbol n V V m :=
  ofDifferentialSymbol (k := fun α ↦ ∑ i, α i) m (coordinateIndices n m) coordinateWord
    (coordinateCoeffMap V D) (fun α _ ↦ contDiff_coordinateCoeffMap V D α)
    fun α hα ↦ (mem_coordinateIndices (α := α)).1 hα

variable {m : ℕ}
  (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m)

variable (V) in
/-- **The coordinate expression of a differential operator.** `ofDifferentialOperator V D` is the
classical symbol `TauCeti.ClassicalSymbol.ofDifferentialSymbol` of the differential operator
`∑_{|α| ≤ m} c_α ∂^α` (summed over `coordinateIndices`), with coefficient maps `c_α • id`
(`coordinateCoeffMap`) from the coordinate coefficients `c_α = coordinateCoeff` of `D`, where
`∂^α` differentiates `α i` times along the `i`-th vector of the standard basis of `ℝⁿ`
(`coordinateWord`). So the results on differential symbols, such as the parametrices of operators
of Laplace type, apply to the symbol of `D`. -/
theorem ofDifferentialOperator_eq_ofDifferentialSymbol :
    ofDifferentialOperator V D = ofDifferentialSymbol (k := fun α ↦ ∑ i, α i) m
      (coordinateIndices n m) coordinateWord (coordinateCoeffMap V D)
      (fun α _ ↦ contDiff_coordinateCoeffMap V D α)
      fun α hα ↦ (mem_coordinateIndices (α := α)).1 hα :=
  (rfl)

/-- The full symbol of `ofDifferentialOperator V D` is the differential symbol of the coordinate
expression `∑_{|α| ≤ m} c_α ∂^α` of `D`. -/
theorem coefficient_toSymbol_ofDifferentialOperator_eq_differentialSymbol :
    (ofDifferentialOperator V D).toSymbol.coefficient =
      differentialSymbol (coordinateIndices n m) coordinateWord (coordinateCoeffMap V D) := by
  rw [ofDifferentialOperator_eq_ofDifferentialSymbol, coefficient_toSymbol_ofDifferentialSymbol]

/-- On Schwartz input `u`, the quantization of `ofDifferentialOperator V D` is the coordinate
expression `∑_{|α| ≤ m} c_α ∂^α u` of `D`. -/
theorem quantizeSchwartzValue_ofDifferentialOperator_eq_sum [CompleteSpace V]
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (ofDifferentialOperator V D).toSymbol.coefficient u x =
      ∑ α ∈ coordinateIndices n m, coordinateCoeffMap V D α x (∂^{coordinateWord α} u x) := by
  rw [ofDifferentialOperator_eq_ofDifferentialSymbol, quantizeSchwartzValue_ofDifferentialSymbol]

/-- Away from `ξ = 0`, the principal symbol of `ofDifferentialOperator V D` is the differential
symbol of the summands of order exactly `m` of the coordinate expression of `D`. -/
theorem coefficient_principal_ofDifferentialOperator_eq_differentialSymbol
    {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (ofDifferentialOperator V D).principal.coefficient (x, ξ) =
      differentialSymbol {α ∈ coordinateIndices n m | ∑ i, α i = m} coordinateWord
        (coordinateCoeffMap V D) (x, ξ) := by
  rw [ofDifferentialOperator_eq_ofDifferentialSymbol,
    coefficient_principal_ofDifferentialSymbol _ _ _ _ _ _ hξ]

/-- The differential symbol of the coordinate expression `∑_{α ∈ t} c_α ∂^α` of `D` is
`∑_{α ∈ t} c_α(x) (i ξ)^α`. -/
private theorem differentialSymbol_coordinateCoeffMap (t : Finset (Fin n → ℕ))
    (x ξ : CoordinateSpace n) :
    differentialSymbol t coordinateWord (coordinateCoeffMap V D) (x, ξ) =
      ∑ α ∈ t, ((coordinateCoeff (coordinateBasis n).smoothCoord D.val α x : ℂ) *
        ∏ i, (Complex.I * ξ i) ^ α i) • ContinuousLinearMap.id ℂ V := by
  rw [differentialSymbol_def]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [coordinateCoeffMap_apply, smul_smul]
  simp only [coordinateWord_apply]
  rw [prod_multiIndexWord α fun i ↦ Complex.I * (⟪ξ, coordinateBasis n i⟫ : ℂ), mul_comm]
  simp [coordinateBasis_apply, EuclideanSpace.inner_single_right]

/-- **The symbol of a differential operator in coordinates.** The full symbol of
`ofDifferentialOperator V D` is the polynomial `∑_{|α| ≤ m} c_α(x) (i ξ)^α`, where
`c = coordinateCoeff` are the coefficients of `D` in the coordinates of `ℝⁿ`. -/
@[simp]
theorem coefficient_toSymbol_ofDifferentialOperator (x ξ : CoordinateSpace n) :
    (ofDifferentialOperator V D).toSymbol.coefficient (x, ξ) =
      ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
        ((coordinateCoeff (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.smoothCoord D.val α x : ℂ) *
          ∏ i, (Complex.I * ξ i) ^ α i) • ContinuousLinearMap.id ℂ V := by
  rw [coefficient_toSymbol_ofDifferentialOperator_eq_differentialSymbol,
    differentialSymbol_coordinateCoeffMap, coordinateIndices, sum_biUnion_piAntidiag]

/-- The full symbol of `ofDifferentialOperator V D` vanishes at every position `x` at which every
output of `D` vanishes. -/
theorem coefficient_toSymbol_ofDifferentialOperator_eq_zero {x : CoordinateSpace n}
    (hD : ∀ f, D.val f x = 0) (ξ : CoordinateSpace n) :
    (ofDifferentialOperator V D).toSymbol.coefficient (x, ξ) = 0 := by
  rw [coefficient_toSymbol_ofDifferentialOperator]
  refine sum_eq_zero fun k _ ↦ sum_eq_zero fun α _ ↦ ?_
  simp [coordinateCoeff_def, hD]

/-- If the outputs of `D` vanish outside a compact set `K`, then the symbol of `D` has compact
spatial support. -/
theorem hasCompactSpatialSupport_toSymbol_ofDifferentialOperator {K : Set (CoordinateSpace n)}
    (hK : IsCompact K) (hD : ∀ x ∉ K, ∀ f, D.val f x = 0) :
    (ofDifferentialOperator V D).toSymbol.HasCompactSpatialSupport :=
  Symbol.hasCompactSpatialSupport_iff.2
    ⟨K, hK, fun x hx ↦ coefficient_toSymbol_ofDifferentialOperator_eq_zero D (hD x hx)⟩

/-- **Differential operators are pseudodifferential operators.** On Schwartz input `u`, the
quantization of `ofDifferentialOperator V D` is the differential operator `D` acting on `V`-valued
functions componentwise: for every real-linear functional `ℓ` on `V`, its image under `ℓ` is `D`
applied to the smooth function `ℓ ∘ u`. -/
theorem map_quantizeSchwartzValue_ofDifferentialOperator [CompleteSpace V] (ℓ : V →L[ℝ] ℝ)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    ℓ (quantizeSchwartzValue (ofDifferentialOperator V D).toSymbol.coefficient u x) =
      D.val ⟨fun y ↦ ℓ (u y), (ℓ.contDiff.comp (u.smooth ⊤)).contMDiff⟩ x := by
  set g : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ :=
    ⟨fun y ↦ ℓ (u y), (ℓ.contDiff.comp (u.smooth ⊤)).contMDiff⟩
  rw [congr($((coordinateBasis n).eq_coordinateOperator_coordinateCoeff D.property) g x),
    quantizeSchwartzValue_ofDifferentialOperator_eq_sum, coordinateIndices,
    sum_biUnion_piAntidiag]
  simp only [coordinateOperator_apply, ContMDiffMap.coe_sum, Finset.sum_apply, map_sum]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun α _ ↦ ?_
  -- `ℓ` commutes with the derivative `∂^α`, taken along the word listing each coordinate `i`
  -- exactly `αᵢ` times.
  have hu := ℓ.iteratedFDeriv_comp_left (u.smooth ⊤).contDiffAt (x := x)
    (i := ∑ i, α i) (by exact_mod_cast le_top)
  have hu' : ℓ (iteratedFDeriv ℝ (∑ i, α i) u x (coordinateWord α)) =
      iteratedFDeriv ℝ (∑ i, α i) g x (coordinateWord α) := by
    rw [ContMDiffMap.coeFn_mk]
    exact congr($hu _).symm
  simp only [coordinateCoeffMap_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    Complex.coe_smul, map_smul, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, hu',
    smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply,
    multiIndexDeriv_apply_eq_iteratedFDeriv_multiIndexWord, Function.comp_def]
  exact mul_comm _ _

/-- **Scalar differential operators are pseudodifferential operators.** On complex-valued
Schwartz input `u`, the quantization of `ofDifferentialOperator ℂ D` is `D` applied separately to
the real and imaginary parts of `u`. -/
theorem quantizeSchwartzValue_ofDifferentialOperator (u : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (ofDifferentialOperator ℂ D).toSymbol.coefficient u x =
      D.val ⟨fun y ↦ (u y).re, (Complex.reCLM.contDiff.comp (u.smooth ⊤)).contMDiff⟩ x +
        D.val ⟨fun y ↦ (u y).im, (Complex.imCLM.contDiff.comp (u.smooth ⊤)).contMDiff⟩ x *
          Complex.I := by
  refine Complex.ext ?_ ?_
  · simpa using map_quantizeSchwartzValue_ofDifferentialOperator D Complex.reCLM u x
  · simpa using map_quantizeSchwartzValue_ofDifferentialOperator D Complex.imCLM u x

/-- **The principal symbol of a differential operator.** Away from `ξ = 0`, the principal symbol
of `ofDifferentialOperator V D` is `i ^ m` times the geometric principal symbol of `D`, defined by
iterated commutators (`TauCeti.smoothPrincipalSymbol`), at the covector `⟪ξ, ·⟫`. This is the
angular-frequency convention `σ(∂ⱼ) = i ξⱼ`. -/
theorem coefficient_principal_ofDifferentialOperator {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (ofDifferentialOperator V D).principal.coefficient (x, ξ) =
      (Complex.I ^ m * smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := x)
        BoundarylessManifold.isInteriorPoint D (innerSL ℝ ξ) : ℂ) • ContinuousLinearMap.id ℂ V := by
  -- The covector `⟪ξ, ·⟫` as a cotangent vector at `x`.
  obtain ⟨η, hη⟩ : ∃ η : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, η = innerSL ℝ ξ :=
    ⟨_, rfl⟩
  have hinner (i : Fin n) : η (coordinateBasis n i) = ξ i := by
    rw [hη, coordinateBasis_apply]
    exact (EuclideanSpace.inner_single_right i (1 : ℝ) ξ).trans (by simp)
  have hσ := (coordinateBasis n).smoothPrincipalSymbol_eq_sum_coordinateCoeff D x η
  simp only [hinner] at hσ
  rw [← hη, coefficient_principal_ofDifferentialOperator_eq_differentialSymbol D hξ,
    differentialSymbol_coordinateCoeffMap, hσ, Complex.ofReal_sum, mul_sum, sum_smul]
  refine sum_congr ?_ fun α hα ↦ ?_
  · ext α
    simp only [mem_filter, mem_coordinateIndices, mem_piAntidiag, mem_univ, ne_eq, implies_true,
      and_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
  · have hαm : ∑ i, α i = m := (mem_piAntidiag.1 hα).1
    congr 1
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, hαm, Complex.ofReal_mul,
      Complex.ofReal_prod, Complex.ofReal_pow]
    ring

/-- **Ellipticity of a differential operator.** On a nonzero space `V`, the classical symbol of
a differential operator `D` of order at most `m` is elliptic exactly when the geometric principal
symbol of `D` vanishes at no nonzero covector. -/
theorem isElliptic_ofDifferentialOperator_iff [Nontrivial V] :
    (ofDifferentialOperator V D).IsElliptic ↔
      ∀ x ξ : CoordinateSpace n, ξ ≠ 0 → smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := x)
        BoundarylessManifold.isInteriorPoint D (innerSL ℝ ξ) ≠ 0 := by
  rw [isElliptic_iff]
  refine forall_congr' fun x ↦ forall_congr' fun ξ ↦ forall_congr' fun hξ ↦ ?_
  rw [coefficient_principal_ofDifferentialOperator D hξ]
  constructor
  · rintro h h0
    rw [h0, Complex.ofReal_zero, mul_zero, zero_smul,
      ContinuousLinearMap.isInvertible_zero_iff] at h
    exact not_subsingleton V h.1
  · intro h
    rw [ContinuousLinearMap.isInvertible_smul_iff (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 h))]
    simp

/-! ### Matrices of differential operators -/

section Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}
  (D : κ → ι → differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m)

/-- The map `c ↦ eᵢ ∘ c ∘ eⱼ*` placing a scalar operator `c` in the entry `(i, j)` of a matrix. -/
private def matrixEntryMap (i : κ) (j : ι) : (ℂ →L[ℂ] ℂ) →L[ℝ] ((ι → ℂ) →L[ℂ] (κ → ℂ)) :=
  ((ContinuousLinearMap.compL ℂ (ι → ℂ) ℂ (κ → ℂ)
      (ContinuousLinearMap.single ℂ (fun _ : κ ↦ ℂ) i)).comp
    ((ContinuousLinearMap.compL ℂ (ι → ℂ) ℂ ℂ).flip
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j))).restrictScalars ℝ

private theorem matrixEntryMap_apply (i : κ) (j : ι) (c : ℂ →L[ℂ] ℂ) :
    matrixEntryMap i j c = ContinuousLinearMap.single ℂ (fun _ : κ ↦ ℂ) i ∘L c ∘L
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j :=
  (rfl)

/-- The classical symbol of order `m` of a `κ × ι` matrix `D` of differential operators of order at
most `m` on the smooth real functions on `ℝⁿ`, in Grothendieck's sense, acting on `ℂ^ι`-valued
functions: the matrix-valued symbol whose `(i, j)` entry is the polynomial symbol
`ofDifferentialOperator ℂ (D i j)` of `D i j`
(`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperatorMatrix`). Its
quantization on Schwartz input is the operator `u ↦ (∑ⱼ D i j uⱼ)ᵢ`, acting on the real and
imaginary parts of the components
(`TauCeti.ClassicalSymbol.map_quantizeSchwartzValue_ofDifferentialOperatorMatrix`). This is how
a differential operator between vector bundles is a pseudodifferential operator in a chart and in
frames. -/
def ofDifferentialOperatorMatrix : ClassicalSymbol n (ι → ℂ) (κ → ℂ) m :=
  ∑ i, ∑ j, (ofDifferentialOperator ℂ (D i j)).map (matrixEntryMap i j)

/-- The `(i, j)` entry of the full symbol of `ofDifferentialOperatorMatrix D` is the symbol of
`D i j`. -/
@[simp]
theorem coefficient_toSymbol_ofDifferentialOperatorMatrix
    (p : CoordinateSpace n × CoordinateSpace n) (u : ι → ℂ) (i : κ) :
    (ofDifferentialOperatorMatrix D).toSymbol.coefficient p u i =
      ∑ j, (ofDifferentialOperator ℂ (D i j)).toSymbol.coefficient p (u j) := by
  simp [ofDifferentialOperatorMatrix, Symbol.coefficient_sum, matrixEntryMap_apply,
    Pi.single_apply]

/-- **The principal symbol of a matrix of differential operators.** Away from `ξ = 0`, the
`(i, j)` entry of the principal symbol of `ofDifferentialOperatorMatrix D` is `i ^ m` times the
geometric principal symbol of `D i j` at the covector `⟪ξ, ·⟫`. -/
theorem coefficient_principal_ofDifferentialOperatorMatrix {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0)
    (u : ι → ℂ) (i : κ) :
    (ofDifferentialOperatorMatrix D).principal.coefficient (x, ξ) u i =
      ∑ j, (Complex.I ^ m * smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := x)
        BoundarylessManifold.isInteriorPoint (D i j) (innerSL ℝ ξ) : ℂ) * u j := by
  -- Move `principal` inside the sums and the maps, so that each entry is the principal symbol of
  -- `ofDifferentialOperator`; `coefficient_principal` is dropped so that `simp` keeps that form.
  simp only [ofDifferentialOperatorMatrix, principal_sum, principal_map]
  simp [-coefficient_principal, HomogeneousSymbol.coefficient_sum,
    HomogeneousSymbol.coefficient_map, coefficient_principal_ofDifferentialOperator _ hξ,
    matrixEntryMap_apply, Pi.single_apply]

/-- The full symbol of `ofDifferentialOperatorMatrix D` vanishes at every position `x` at which
every output of every entry of `D` vanishes. -/
theorem coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_zero {x : CoordinateSpace n}
    (hD : ∀ i j f, (D i j).val f x = 0) (ξ : CoordinateSpace n) :
    (ofDifferentialOperatorMatrix D).toSymbol.coefficient (x, ξ) = 0 := by
  ext u i
  simp [coefficient_toSymbol_ofDifferentialOperator_eq_zero _ (hD i _)]

/-- If the outputs of all entries of `D` vanish outside a compact set `K`, then the symbol of `D`
has compact spatial support. -/
theorem hasCompactSpatialSupport_toSymbol_ofDifferentialOperatorMatrix
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (hD : ∀ x ∉ K, ∀ i j f, (D i j).val f x = 0) :
    (ofDifferentialOperatorMatrix D).toSymbol.HasCompactSpatialSupport :=
  Symbol.hasCompactSpatialSupport_iff.2
    ⟨K, hK, fun x hx ↦ coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_zero D (hD x hx)⟩

/-- Quantizing the `(i, j)` entry of a matrix symbol gives the quantization of the scalar symbol on
the `j`-th component of the input, placed in the `i`-th component of the output. -/
private theorem quantizeSchwartzValue_map_matrixEntryMap {m' : ℝ} (a : Symbol n ℂ ℂ m') (i : κ)
    (j : ι) (u : 𝓢(CoordinateSpace n, ι → ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a.map (matrixEntryMap i j)).coefficient u x =
      Pi.single i (quantizeSchwartzValue a.coefficient
        (u.postcompCLM (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j)) x) := by
  rw [Symbol.coefficient_map_eq_comp_comp _ _ (matrixEntryMap_apply i j),
    Symbol.quantizeSchwartzValue_comp_comp]
  exact congrFun (ContinuousLinearMap.single_apply ℂ _ i) _

/-- **Matrices of differential operators are pseudodifferential operators.** On Schwartz input
`u` with values in `ℂ^ι`, the quantization of `ofDifferentialOperatorMatrix D` is the matrix `D`
acting componentwise: for every real-linear functional `ℓ` on `ℂ`, such as the real or the
imaginary part, the image under `ℓ` of its `i`-th component is `∑ⱼ D i j (ℓ ∘ uⱼ)`. -/
theorem map_quantizeSchwartzValue_ofDifferentialOperatorMatrix (ℓ : ℂ →L[ℝ] ℝ)
    (u : 𝓢(CoordinateSpace n, ι → ℂ)) (x : CoordinateSpace n) (i : κ) :
    ℓ (quantizeSchwartzValue (ofDifferentialOperatorMatrix D).toSymbol.coefficient u x i) =
      ∑ j, (D i j).val ⟨fun y ↦ ℓ (u y j), (ℓ.contDiff.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j).contDiff.comp
          (u.smooth ⊤))).contMDiff⟩ x := by
  simp only [ofDifferentialOperatorMatrix, toSymbol_sum, Symbol.quantizeSchwartzValue_sum_left,
    toSymbol_map, quantizeSchwartzValue_map_matrixEntryMap, Finset.sum_apply, Pi.single_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun b _ hb ↦ by simp [hb.symm]]
  simp only [ite_true, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_quantizeSchwartzValue_ofDifferentialOperator]
  simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearMap.proj_apply]

/-- The coefficient maps of the coordinate expression `∑_{|α| ≤ m} c_α ∂^α` of a `κ × ι` matrix
`D` of differential operators on `ℝⁿ`: `c_α(x)` is the matrix whose `(i, j)` entry is the
coordinate coefficient of `D i j` (`TauCeti.ClassicalSymbol.coordinateCoeffMap`). -/
def coordinateCoeffMatrix (α : Fin n → ℕ) (x : CoordinateSpace n) : (ι → ℂ) →L[ℂ] (κ → ℂ) :=
  ∑ i, ∑ j, matrixEntryMap i j (coordinateCoeffMap ℂ (D i j) α x)

/-- The `i`-th component of `c_α(x) u` is `∑ⱼ c_α^{ij}(x) uⱼ`. -/
@[simp]
theorem coordinateCoeffMatrix_apply (α : Fin n → ℕ) (x : CoordinateSpace n) (u : ι → ℂ) (i : κ) :
    coordinateCoeffMatrix D α x u i = ∑ j, coordinateCoeffMap ℂ (D i j) α x (u j) := by
  simp [coordinateCoeffMatrix, matrixEntryMap_apply, Pi.single_apply]

/-- The coefficient maps of the coordinate expression of a matrix of differential operators are
smooth. -/
theorem contDiff_coordinateCoeffMatrix (α : Fin n → ℕ) :
    ContDiff ℝ ∞ (coordinateCoeffMatrix D α) :=
  ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (matrixEntryMap i j).contDiff.comp (contDiff_coordinateCoeffMap ℂ (D i j) α)

/-- The differential symbol of the coordinate expression `∑_{α ∈ t} c_α ∂^α` of a matrix `D` acts
entrywise by the differential symbols of the coordinate expressions of the entries. -/
theorem differentialSymbol_coordinateCoeffMatrix_apply (t : Finset (Fin n → ℕ))
    (p : CoordinateSpace n × CoordinateSpace n) (u : ι → ℂ) (i : κ) :
    differentialSymbol t coordinateWord (coordinateCoeffMatrix D) p u i =
      ∑ j, differentialSymbol t coordinateWord (coordinateCoeffMap ℂ (D i j)) p (u j) := by
  simp only [differentialSymbol_def, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, coordinateCoeffMatrix_apply, Finset.smul_sum]
  exact Finset.sum_comm

/-- **The coordinate expression of a matrix of differential operators.** The full symbol of
`ofDifferentialOperatorMatrix D` is the differential symbol of `∑_{|α| ≤ m} c_α ∂^α`, with the
matrices `c_α = coordinateCoeffMatrix D α` of coordinate coefficients of the entries. So the
results on differential symbols, such as the parametrices of operators of Laplace type, apply to
it. -/
theorem coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_differentialSymbol :
    (ofDifferentialOperatorMatrix D).toSymbol.coefficient =
      differentialSymbol (coordinateIndices n m) coordinateWord (coordinateCoeffMatrix D) := by
  funext p
  refine ContinuousLinearMap.ext fun u ↦ funext fun i ↦ ?_
  rw [coefficient_toSymbol_ofDifferentialOperatorMatrix,
    differentialSymbol_coordinateCoeffMatrix_apply]
  simp_rw [coefficient_toSymbol_ofDifferentialOperator_eq_differentialSymbol]

/-- On Schwartz input `u`, the quantization of `ofDifferentialOperatorMatrix D` is the coordinate
expression `∑_{|α| ≤ m} c_α ∂^α u` of `D`. -/
theorem quantizeSchwartzValue_ofDifferentialOperatorMatrix_eq_sum
    (u : 𝓢(CoordinateSpace n, ι → ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (ofDifferentialOperatorMatrix D).toSymbol.coefficient u x =
      ∑ α ∈ coordinateIndices n m, coordinateCoeffMatrix D α x (∂^{coordinateWord α} u x) := by
  rw [coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_differentialSymbol,
    quantizeSchwartzValue_differentialSymbol]

/-- Away from `ξ = 0`, the principal symbol of `ofDifferentialOperatorMatrix D` is the differential
symbol of the summands of order exactly `m` of the coordinate expression of `D`. -/
theorem coefficient_principal_ofDifferentialOperatorMatrix_eq_differentialSymbol
    {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (ofDifferentialOperatorMatrix D).principal.coefficient (x, ξ) =
      differentialSymbol {α ∈ coordinateIndices n m | ∑ i, α i = m} coordinateWord
        (coordinateCoeffMatrix D) (x, ξ) := by
  refine ContinuousLinearMap.ext fun u ↦ funext fun i ↦ ?_
  rw [coefficient_principal_ofDifferentialOperatorMatrix D hξ,
    differentialSymbol_coordinateCoeffMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← coefficient_principal_ofDifferentialOperator_eq_differentialSymbol _ hξ,
    coefficient_principal_ofDifferentialOperator _ hξ]
  simp

end Matrix

end ClassicalSymbol

end TauCeti
