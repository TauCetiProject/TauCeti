/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.OperatorParametrix
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Classical
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The weakly parametric resolvent parametrix of a positive elliptic operator in a chart

Let `P` be a classical pseudodifferential operator of order `d` on a manifold `M` modelled on
`ℝⁿ` (`TauCeti.classicalPseudodifferentialOperators`) whose principal symbol `σ_d(P)` is positive
at every nonzero covector, as for a strictly positive self-adjoint elliptic operator
(`TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_pos`). Seeley's construction of the complex
powers of `P` approximates the normalized resolvent `(1 - r P)⁻¹ = -λ (P - λ)⁻¹`, `r = 1 / λ`, by
parametrices built in the weakly parametric calculus of Grubb and Seeley, whose remainders are
controlled uniformly in the spectral parameter. This file reads that construction in one chart.

Let `e` be a chart of the maximal atlas and `φ`, `ψ`, `ψ₁`, `θ` cutoffs in its target, with `ψ = 1`
on the support of `φ`, `ψ₁ = 1` near that of `ψ` and `θ = 1` on that of `ψ₁`. Let `a` be the
symbol of the chart compression `u ↦ θ · (P ((θ u) ∘ e)) ∘ e⁻¹`. Its principal symbol is
`σ_d(P)` read in the chart (`TauCeti.coefficient_principal_eq_classicalPrincipalSymbol`), hence
positive near the support of `ψ`. For a sector `R` of reciprocal parameters, `Re r ≤ c ‖r‖` with
`c < 1`, there are then `r₀ > 0` and a symbol `p` of order `d`, equal to `a` near the support of
`ψ`, which is parameter-elliptic on the parameters `r ∈ R` with `‖r‖ < r₀`
(`TauCeti.ClassicalSymbol.exists_isParameterElliptic_inter_ball_eq_of_pos`). With `Bₙ(r)` the
truncated right parametrix of `1 - r p`
(`TauCeti.WeakParameterSymbol.rightNormalizedResolventParametrix`) and `g` the pullback through
`θ` of `ψ₁ · Op(Bₙ(r)) (φ · (u ∘ e⁻¹))`, for every smooth `u` on `M`

`ψ · ((g - r P g) ∘ e⁻¹) = φ · (u ∘ e⁻¹) + r Op(ψ τ(r)) (φ · (u ∘ e⁻¹))`

on the chart target, where the symbols `τ(r)` of order `d - N` give operators
`H^s → H^{s + N - d}` bounded uniformly in `r`
(`TauCeti.exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add`). Since
`r = 1 / λ`, the local parametrix thus inverts `1 - r P` near the support of `φ`, up to an error
of size `O(‖λ‖⁻¹)` from `H^s` to `H^{s + N - d}`, for all large spectral parameters in the sector.

Unlike a differential operator, `P` is not local, so the identity is stated after multiplication
by `ψ`: the part of `g - r P g` away from the support of `ψ` is not controlled here, and has to be
estimated separately when the local parametrices of a covering atlas are added up.

## Main results

* `TauCeti.exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add`: the
  weakly parametric right parametrix of `1 - r P` in one chart, for large spectral parameters in a
  sector.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, second edition, Springer
  (2001), Chapter II, §11.
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology Distributions SchwartzMap ComplexOrder

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {d : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}

/-- The symbol of a chart compression of an operator with positive principal symbol has a positive
principal symbol where both cutoffs are `1`. -/
private theorem coefficient_principal_pos_of_classicalPrincipalSymbol_pos
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {y : CoordinateSpace n} (hy : y ∈ e.target) (hθ : θ y = 1)
    (hpos : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → 0 < classicalPrincipalSymbol d P (e.symm y) ξ)
    {η : CoordinateSpace n} (hη : η ≠ 0) :
    0 < a.principal.coefficient (y, η) 1 := by
  have hx : e.symm y ∈ e.source := e.map_target hy
  have h := coefficient_principal_eq_classicalPrincipalSymbol hP he θ θ ha hx η
  rw [e.right_inv hy, hθ] at h
  rw [h]
  simpa using hpos _ fun h0 ↦ hη <|
    (innerSL_comp_mvfderiv_eq_zero_iff (IsManifold.maximalAtlas_subset_of_le (by simp) he) hx).1 h0

/-- **A parameter-elliptic symbol agreeing with the chart symbol.** If the principal symbol of `P`
is positive over the support of `ψ₁`, with `ψ₁ = 1` near the support of `ψ` and `θ = 1` on the
support of `ψ₁`, then the symbol `a` of the chart compression of `P` by `θ` agrees near the support
of `ψ` with a symbol which is parameter-elliptic for large spectral parameters in a sector. -/
private theorem exists_isParameterElliptic_eq_chartSymbol
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1)
    (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    (hpos : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → 0 < classicalPrincipalSymbol d P (e.symm y) ξ)
    {a : ClassicalSymbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {c : ℝ} (hc : c < 1) {R : Set ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ p : Symbol n ℂ ℂ d, p.IsParameterElliptic (R ∩ Metric.ball 0 r₀) ∧
      ∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, p.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ) := by
  -- The open set `U` where `ψ₁ = 1` contains the support of `ψ`.
  set U := interior {y | ψ₁ y = 1}
  have hKU : tsupport ψ ⊆ U := fun y hy ↦
    mem_interior_iff_mem_nhds.2 (hψψ₁.filter_mono (nhds_le_nhdsSet hy))
  have hUψ₁ : ∀ y ∈ U, y ∈ tsupport ψ₁ := fun y hy ↦
    subset_tsupport _ (by rw [Function.mem_support, interior_subset hy]; exact one_ne_zero)
  exact a.exists_isParameterElliptic_inter_ball_eq_of_pos ψ.hasCompactSupport.isCompact
    isOpen_interior hKU (fun y hy η hη ↦ coefficient_principal_pos_of_classicalPrincipalSymbol_pos
      hP he ha (ψ₁.tsupport_subset (hUψ₁ y hy)) (hψ₁θ y (hUψ₁ y hy)) (hpos y (hUψ₁ y hy)) hη) hc hR

/-- The symbol `1 - r p`, of order `max 0 d`, and its quantization `w ↦ w - r Op(p) w`. -/
private theorem exists_coefficient_eq_one_sub_smul (p : Symbol n ℂ ℂ d) (r : ℂ) :
    ∃ b : Symbol n ℂ ℂ (max 0 d), b.coefficient = (fun q ↦ 1 - r • p.coefficient q) ∧
      ∀ (w : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
        quantizeSchwartzValue b.coefficient w y =
          w y - r • quantizeSchwartzValue p.coefficient w y := by
  refine ⟨Symbol.inclusion (le_max_left 0 d) (Symbol.const (1 : ℂ →L[ℂ] ℂ)) -
    r • Symbol.inclusion (le_max_right 0 d) p,
    funext fun q ↦ by simp [Symbol.coefficient_inclusion, Symbol.coefficient_const], fun w y ↦ ?_⟩
  rw [Symbol.coefficient_sub, Symbol.quantizeSchwartzValue_coefficient_sub, Symbol.coefficient_smul,
    quantizeSchwartzValue_smul_left]
  simp [Symbol.coefficient_inclusion]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **A local parametrix identity, read on `M`.** Let `p` agree with the chart symbol `a` of `P`
over the support of `ψ`, where `θ = 1`, and let `B` be a symbol vanishing at the positions where
`ψ₁ = 0`. If the quantization of the symbol `1 - r p` satisfies, at the point `y`,
`ψ · Op(1 - r p) w = ψ · (φ · (u ∘ e⁻¹)) + r T` for `w = Op(B) (φ · (u ∘ e⁻¹))`, then the
pullback `g` of `w` through `θ` satisfies `ψ(y) (g - r P g)(e⁻¹ y) = φ(y) u(e⁻¹ y) + r T`. -/
private theorem smul_sub_smul_complexCutoffPullback_apply_eq
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ y ∈ tsupport φ, ψ y = 1)
    (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) {a : ClassicalSymbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {p : Symbol n ℂ ℂ d}
    (hpa : ∀ y ∈ tsupport ψ, ∀ ξ, p.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ))
    {m : ℝ} {B : Symbol n ℂ ℂ m} (hB : ∀ x, ψ₁ x = 0 → ∀ ξ, B.coefficient (x, ξ) = 0)
    (r : ℂ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n) {T : ℂ}
    (hT : ψ y = 0 → T = 0)
    (hid : ∀ {μ : ℝ} (b : Symbol n ℂ ℂ μ), b.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
      ∀ w : 𝓢(CoordinateSpace n, ℂ),
        ⇑w = quantizeSchwartzValue B.coefficient (e.cutoffPushforwardSchwartz he φ u) →
        (ψ y : ℂ) • quantizeSchwartzValue b.coefficient w y =
          (ψ y : ℂ) • e.cutoffPushforwardSchwartz he φ u y + r • T) :
    (ψ y : ℂ) • (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue B.coefficient (e.cutoffPushforwardSchwartz he φ u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) -
      r • P (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue B.coefficient (e.cutoffPushforwardSchwartz he φ u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)))) (e.symm y) =
      e.cutoffPushforwardSchwartz he φ u y + r • T := by
  set uφ := e.cutoffPushforwardSchwartz he φ u
  -- `Op(B) uφ` is supported in the support of `ψ₁`, hence a Schwartz function `w`.
  have hwc : HasCompactSupport (quantizeSchwartzValue B.coefficient uφ) :=
    ψ₁.hasCompactSupport.mono fun x hx h ↦ hx <| by
      rw [quantizeSchwartzValue_congr_left (b := (0 : ℂ) • B.coefficient)
        (fun ξ ↦ by simp [hB x h ξ]), quantizeSchwartzValue_smul_left, zero_smul]
  set w : 𝓢(CoordinateSpace n, ℂ) := hwc.toSchwartzMap (Symbol.contDiff_quantizeSchwartzValue B uφ)
  have hw : ⇑w = quantizeSchwartzValue B.coefficient uφ :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  obtain ⟨b, hb, hOpb⟩ := exists_coefficient_eq_one_sub_smul p r
  have hψuφ : (ψ y : ℂ) • uφ y = uφ y := by
    rw [OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply]
    by_cases hφy : φ y = 0
    · simp [hφy]
    · simp [hφψ y (subset_tsupport _ hφy)]
  simp only [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.complex_smul_apply, smul_eq_mul]
  by_cases hψy : ψ y = 0
  · -- Outside the support of `ψ` both sides vanish, since `ψ = 1` on the support of `φ`.
    have hφy : φ y = 0 := by
      by_contra h
      exact one_ne_zero ((hφψ y (subset_tsupport _ h)).symm.trans hψy)
    simp [hψy, hT hψy, uφ, hφy]
  have hy : y ∈ tsupport ψ := subset_tsupport _ hψy
  have hyt : y ∈ e.target := ψ.tsupport_subset hy
  -- On the chart, `g = w ∘ e` and `P g = Op(a) w = Op(p) w`, since `p = a` at `y`.
  have hg : ContMDiffMap.ofContDiff (quantizeSchwartzValue B.coefficient uφ)
      (Symbol.contDiff_quantizeSchwartzValue _ _) = ContMDiffMap.ofContDiff w (w.smooth ⊤) := by
    ext x
    simp [hw]
  have hgy : e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff w (w.smooth ⊤)) (e.symm y) =
      w y := by
    rw [e.complexCutoffPullback_apply_of_mem he θ _ (e.map_target hyt), e.right_inv hyt, hθψ y hy]
    simp
  have hPg : P (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff w (w.smooth ⊤)))
      (e.symm y) = quantizeSchwartzValue p.coefficient w y := by
    rw [quantizeSchwartzValue_congr_left (hpa y hy) w, ha w y, e.complexChartCompression_apply he,
      hθψ y hy, one_smul]
  rw [hg, hgy, hPg]
  have := hid b hb w hw
  rw [hOpb, hψuφ] at this
  simpa [smul_eq_mul, mul_sub] using this

/-- **The weakly parametric right parametrix of `1 - r P` in a chart.** Let `P` be a classical
pseudodifferential operator of order `d` on `M`, `e` a chart of the maximal atlas and `φ`,
`ψ`, `ψ₁`, `θ` cutoffs in its target with `ψ = 1` on the support of `φ`, `ψ₁ = 1` near the
support of `ψ` and `θ = 1` on the support of `ψ₁`, and suppose that the principal symbol of `P`
is positive at the nonzero covectors over the support of `ψ₁`. Let `R` be an open set of
reciprocal parameters in a sector `Re r ≤ c ‖r‖` with `c < 1`, and `N ≥ 1`.

Then the chart compression of `P` by `θ` is the quantization of a classical symbol `a`, and there
are `r₀ > 0`, a symbol `p` of order `d` equal to `a` near the support of `ψ` and parameter-elliptic
on the parameters `r ∈ R` with `‖r‖ < r₀`, and symbols `τ(r)` of order `d - N` with
`Op(ψ τ(r)) : H^s → H^{s + N - d}` bounded uniformly in `r`, such that for every smooth `u` on
`M`, with `g` the pullback through `θ` of `ψ₁ · Op(Bₙ(r)) (φ · (u ∘ e⁻¹))`, `Bₙ(r)` the truncated
right parametrix of `1 - r p`,

`ψ(y) (g - r P g)(e⁻¹ y) = φ(y) u(e⁻¹ y) + r Op(ψ τ(r)) (φ · (u ∘ e⁻¹)) (y)`

for every `y`. -/
theorem exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ y ∈ tsupport φ, ψ y = 1)
    (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1) (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    (hpos : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → 0 < classicalPrincipalSymbol d P (e.symm y) ξ)
    {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) {N : ℕ} (hN : N ≠ 0) :
    ∃ a : ClassicalSymbol n ℂ ℂ d,
      (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
        quantizeSchwartzValue a.toSymbol.coefficient u y =
          e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
      ∃ (r₀ : ℝ) (_ : 0 < r₀) (p : Symbol n ℂ ℂ d)
        (hp : p.IsParameterElliptic (R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ : Opens ℂ))
        (τ : (R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ : Opens ℂ) → Symbol n ℂ ℂ (d - N)),
        (∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, p.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
        (∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
          (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
            (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C) ∧
        ∀ (r : (R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ : Opens ℂ))
          (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n),
          (ψ y : ℂ) • (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
              (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
                (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ ℂ) (ψ₁.contDiff.smul contDiff_const))).comp
                  (WeakParameterSymbol.rightNormalizedResolventParametrix p hp N)).toSymbol
                    r.property).coefficient (e.cutoffPushforwardSchwartz he φ u))
              (Symbol.contDiff_quantizeSchwartzValue _ _)) -
            (r : ℂ) • P (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
              (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
                (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ ℂ) (ψ₁.contDiff.smul contDiff_const))).comp
                  (WeakParameterSymbol.rightNormalizedResolventParametrix p hp N)).toSymbol
                    r.property).coefficient (e.cutoffPushforwardSchwartz he φ u))
              (Symbol.contDiff_quantizeSchwartzValue _ _)))) (e.symm y) =
            e.cutoffPushforwardSchwartz he φ u y + (r : ℂ) • quantizeSchwartzValue
              ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
                (ψ.contDiff.smul contDiff_const)).comp (τ r)).coefficient
              (e.cutoffPushforwardSchwartz he φ u) y := by
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hP).2 e he θ θ
  have hθψ : ∀ y ∈ tsupport ψ, θ y = 1 := fun y hy ↦ hψ₁θ y <| subset_tsupport _ <| by
    rw [Function.mem_support, hψψ₁.self_of_nhdsSet y hy]
    exact one_ne_zero
  obtain ⟨r₀, hr₀, p, hp, hpa⟩ :=
    exists_isParameterElliptic_eq_chartSymbol hP he hψψ₁ hψ₁θ hpos ha hc hR
  set R' : Opens ℂ := R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩
  have hp' : p.IsParameterElliptic R' := hp
  -- The local parametrix identity of the weakly parametric calculus, read on `M`.
  obtain ⟨τ, hτs, hτ⟩ :=
    WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add
      hp' hN ψ.contDiff ψ.hasCompactSupport ψ₁.contDiff ψ₁.hasCompactSupport hψψ₁
  refine ⟨a, ha, r₀, hr₀, p, hp', τ, hpa, hτs, fun r u y ↦
    smul_sub_smul_complexCutoffPullback_apply_eq (ψ₁ := ψ₁) he hφψ hθψ ha
      (fun y hy ↦ hpa.self_of_nhdsSet y hy) (fun x hx ξ ↦ by
        simp [WeakParameterSymbol.toSymbol_comp, WeakParameterSymbol.toSymbol_ofSymbol, hx]) r u y
      (fun h ↦ by simp [h, Symbol.quantizeSchwartzValue_ofSpatial_comp])
      fun b hb w hw ↦ hτ r hb _ w hw y⟩

end TauCeti
