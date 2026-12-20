/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.ClassicalOperator
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.Positivity
import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol.ChartQuantization
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.HomogeneousAbove
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart.Frequency

/-!
# The principal symbols of the powers of a positive elliptic operator

Let `P` be an elliptic classical pseudodifferential operator of order `d > 0` on a compact
manifold `M` modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive density, and
`A` the realization of `P` in `L²(M, μ)` with domain `H^d(M)`, assumed self-adjoint, strictly
positive and with compact resolvent. Suppose that the chart symbols `aᵢ` of `P` have expansions

`aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K`

for every `K ≥ 1` as in
`TauCeti.exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub`. Every real power `A^z`
is a classical pseudodifferential operator of order `d z` on smooth functions
(`TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow` and
`TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow`). This file
computes its principal symbol: at every
covector `ξ ∈ T*ₓM` where the principal symbol `σ_d(P)(x, ξ)` is a positive real number `r`,

`σ_{-d σ}(A^{-σ})(x, ξ) = r ^ (-σ)` and `σ_{d σ}(A^σ)(x, ξ) = r ^ σ` for every real `σ ≥ 0`.

The two ingredients are these.

* **The leading parts read the principal symbol.** Over the support of `ψᵢ`, the leading part
  `pᵢ` of the expansions agrees, at frequencies of norm at least the homogeneity radius, with the
  principal symbol of `P` read in the chart `eᵢ`. Indeed, the expansion with `K = 1` writes the
  chart symbol as `pᵢ` plus a symbol of order `d - 1`, so the classical symbol `pᵢ`
  (`TauCeti.ClassicalSymbol.ofIsHomogeneousAbove`) and the classical chart symbol of `P` have the
  same principal symbol there.
* **The chart symbols of the powers.** For `0 < σ < 1`, `A^{-σ}` is, up to a remainder gaining
  every order, the chart quantization `∑ᵢ θᵢ Op(cᵢ) φᵢ` of classical symbols `cᵢ` whose principal
  symbol at large frequencies is `ψ₁ᵢ` times the Balakrishnan integral of the normalized resolvent
  `(1 - r pᵢ)⁻¹`. At a point where `pᵢ` is the positive number `σ_d(P)(x, ξ)`, that integral is
  its power `σ_d(P)(x, ξ) ^ (-σ)`
  (`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`), and the
  principal symbol of the sum is read off chart by chart
  (`TauCeti.classicalPrincipalSymbol_sum_chartQuantization_of_forall_eq`).

The fractional negative powers then determine the principal symbols of all real powers
(`TauCeti.classicalPrincipalSymbol_eq_rpow_neg_of_negPow_of_forall_lt_one`,
`TauCeti.classicalPrincipalSymbol_eq_rpow_of_posPow_of_forall_lt_one`).

The chart expansions exist for every such `P`. Since `A` is self-adjoint and nonnegative,
`σ_d(P)` is positive at every nonzero covector
(`TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_pos_of_chartSobolevRealization`), and an
operator with positive principal symbol has Seeley's chart data
(`TauCeti.exists_expansion_of_classicalPrincipalSymbol_pos`). So with no
hypothesis on the chart symbols, the principal symbol of `A^z` is the power `σ_d(P)(x, ξ) ^ z` at
every nonzero covector, for every real `z`.

## Main results

* `TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_eq_rpow_neg_of_negPow_of_expansion`: the
  principal symbol of `A^{-σ}` is `σ_d(P) ^ (-σ)`.
* `TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_eq_rpow_of_posPow_of_expansion`: the
  principal symbol of `A^σ` is `σ_d(P) ^ σ`.
* `TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_eq_cpow_neg_of_negPow`,
  `TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_eq_cpow_of_posPow`: the same for every
  positive elliptic operator, with no hypothesis on its chart symbols.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307 (the principal symbol of `A^z` is the `z`-th power of that of `A`).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, second edition, Springer
  (2001), Chapter II, §§10–11.
-/

public section

noncomputable section

open Set Filter TopologicalSpace MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Topology Distributions SchwartzMap NNReal ComplexOrder

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {d : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/- The chart data of `TauCeti.exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub`:
cutoffs `ψᵢ`, `ψ₁ᵢ`, `θᵢ` around the partition `φᵢ`, the chart symbols `aᵢ` of `P`, and their
expansions `aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K` over the support of `ψᵢ` for every `K ≥ 1`. -/
variable (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
  (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
  (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1) {a : ι → Symbol n ℂ ℂ d}
  (ha : ∀ i (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
    quantizeSchwartzValue (a i).coefficient u y = (e i).complexChartCompression (he i)
      (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
  {R : ι → Opens ℂ} (hRneg : ∀ i, ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R i) {p : ι → Symbol n ℂ ℂ d}
  (hp : ∀ i, (p i).IsParameterElliptic (R i)) {ρ : ι → ℝ}
  (hpd : ∀ i, (p i).IsHomogeneousAbove d (ρ i))
  {b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))}
  (hbd : ∀ i l, (b i l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) (ρ i))
  (hpa : ∀ K : ℕ, K ≠ 0 → ∃ q : ι → Symbol n ℂ ℂ (d - K), ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ,
    (p i).coefficient (y, ξ) + ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) +
      (q i).coefficient (y, ξ) = (a i).coefficient (y, ξ))

/-! ### The leading parts of the expansions -/

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
include ha hpd hpa in
/-- **The leading part of an expansion reads the principal symbol.** Let `x` be a point of the
source of the chart `eᵢ` with `eᵢ x` in the support of `ψᵢ`, where `θᵢ = 1`. At the frequency of a
covector `ξ ∈ T*ₓM` of norm at least `ρᵢ` and nonzero, the leading part `pᵢ` of the expansions of
the chart symbol of `P` is the principal symbol `σ_d(P)(x, ξ)`. -/
private theorem coefficient_apply_eq_classicalPrincipalSymbol
    (hP : P ∈ classicalPseudodifferentialOperators d) (i : ι) {x : M} (hx : x ∈ (e i).source)
    (hxψ : e i x ∈ tsupport (ψ i)) (hθx : θ i (e i x) = 1)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
    (hρ : ρ i ≤ ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)‖)
    (hη : (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse) ≠ 0) :
    (p i).coefficient (e i x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)) 1 =
      classicalPrincipalSymbol d P x ξ := by
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)
  -- The classical chart symbol `a'` of `P`, whose full symbol is `aᵢ`.
  obtain ⟨a', ha'⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hP).2 (e i) (he i) (θ i)
    (θ i)
  have hcoef : a'.toSymbol.coefficient = (a i).coefficient :=
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦
      funext fun y ↦ (ha' u y).trans (ha i u y).symm
  -- Over the support of `ψᵢ`, `aᵢ = pᵢ + qᵢ` with `qᵢ` of order `d - 1`, so `a'` and the classical
  -- symbol `pᵢ` have the same principal symbol there.
  obtain ⟨q, hq⟩ := hpa 1 one_ne_zero
  set p' := ClassicalSymbol.ofIsHomogeneousAbove (p i) ⟨ρ i, hpd i⟩
  have hprin := ClassicalSymbol.coefficient_principal_eq_of_forall_coefficient_eq_add (a := a')
    (b := p') (t := q i) (by simp) (x := e i x)
    (fun η' ↦ by simp [p', hcoef, ← hq i _ hxψ η']) η
  rw [p'.coefficient_principal_of_isHomogeneousAbove (by simpa [p'] using hpd i) hρ hη,
    ClassicalSymbol.toSymbol_ofIsHomogeneousAbove] at hprin
  have h := coefficient_principal_apply_eq_classicalPrincipalSymbol hP (he i) (θ i) (θ i) ha' hx ξ
  rw [hθx, mul_one, Complex.ofReal_one, one_mul] at h
  rw [← h, ← hprin]

/-! ### The fractional negative powers -/

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
open WeakParameterSymbol in
include hφψ hψψ₁ hψ₁θ ha hpd hpa in
/-- **The chart symbols of a fractional power at the principal level.** Let `cᵢ` be a classical
symbol whose principal symbol at nonzero frequencies of norm at least `ρᵢ` is `ψ₁ᵢ` times the
Balakrishnan integral of the normalized resolvent `(1 - r pᵢ)⁻¹`, as for the chart symbols of
`A^{-σ}` in `TauCeti.exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub`. At a point `x`
of the chart source where `φᵢ(eᵢ x) ≠ 0`, and at the frequency of a covector `ξ ∈ T*ₓM` at which
`σ_d(P)(x, ξ)` is a positive real number `s`, the principal symbol of `cᵢ`, weighted by `θᵢ(eᵢ x)`,
is `s ^ (-σ)`. -/
private theorem coefficient_principal_apply_eq_rpow_neg
    (hP : P ∈ classicalPseudodifferentialOperators d) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1)
    {k : ℝ} {c : ι → ClassicalSymbol n ℂ ℂ k}
    (hcp : ∀ i x ξ, ρ i ≤ ‖ξ‖ → ξ ≠ 0 → (c i).principal.coefficient (x, ξ) = ψ₁ i x •
      (balakrishnanIntegral (hRneg i) (NNReal.coe_pos.2 hσ) (NNReal.coe_lt_one.2 hσ1)
        (hasParameterDecay_normalizedResolvent (hp i))).coefficient (x, ξ))
    (i : ι) {x : M} (hx : x ∈ (e i).source) (hφx : φ i (e i x) ≠ 0)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
    (hρ : ρ i ≤ ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)‖)
    (hη : (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse) ≠ 0)
    {s : ℝ≥0} (hs : 0 < s) (hPs : classicalPrincipalSymbol d P x ξ = (s : ℝ)) :
    (θ i (e i x) : ℂ) * (c i).principal.coefficient (e i x,
        (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)) 1 =
      (((s : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) := by
  -- The cutoffs are `1` at `eᵢ x`, which lies in the supports of `φᵢ`, `ψᵢ` and `ψ₁ᵢ`.
  have hψx : ψ i (e i x) = 1 := (hφψ i).self_of_nhdsSet _ (subset_tsupport _ hφx)
  have hxψ : e i x ∈ tsupport (ψ i) := subset_tsupport _ (by simp [hψx])
  have hψ₁x : ψ₁ i (e i x) = 1 := (hψψ₁ i).self_of_nhdsSet _ hxψ
  have hθx : θ i (e i x) = 1 := hψ₁θ i _ (subset_tsupport _ (by simp [hψ₁x]))
  -- There `pᵢ` is `σ_d(P)(x, ξ) = s`, a positive multiple of the identity, and the Balakrishnan
  -- integral of its normalized resolvent is its power `s ^ (-σ)`.
  have hpξ : (p i).coefficient (e i x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)) =
        algebraMap ℝ≥0 (ℂ →L[ℂ] ℂ) s := by
    refine ContinuousLinearMap.ext_ring ?_
    rw [coefficient_apply_eq_classicalPrincipalSymbol he ha hpd hpa hP i hx hxψ hθx ξ hρ hη, hPs]
    simp [Algebra.algebraMap_eq_smul_one, NNReal.smul_def]
  rw [hθx, hcp i _ _ hρ hη, hψ₁x, coefficient_balakrishnanIntegral_normalizedResolvent (hRneg i)
    _ _ (hp i) (hpξ ▸ isStrictlyPositive_algebraMap hs), hpξ, CFC.rpow_algebraMap_eq_smul_one]
  simp

include hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa in
/-- The fractional negative powers `A^{-σ}`, `0 < σ < 1`, are classical pseudodifferential operators
of order `-d σ` on smooth functions, with principal symbol `r ^ (-σ)` at every covector `ξ` where
`σ_d(P)(x, ξ)` is the positive real number `r`. -/
private theorem IsClassicalElliptic.exists_classicalPrincipalSymbol_eq_rpow_neg_of_lt_one
    [NeZero n] (hPe : IsClassicalElliptic d P) (hm : 0 < d)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hm.le))
    (h : (chartSobolevRealization hμ he φ hφ P hm.le).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hm.le).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hm.le u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hm.le).ker = ⊥)
    {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {r : ℝ} (hr : 0 < r)
    (hPr : classicalPrincipalSymbol d P x ξ = r) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(d * σ)) ∧
      (∀ u, (chartSobolevRealization hμ he φ hφ P hm.le).negPow hA h σ (ContMDiffMap.toL2 μ u) =
        ContMDiffMap.toL2 μ (T u)) ∧
      classicalPrincipalSymbol (-(d * σ)) T x ξ = (r ^ (-(σ : ℝ)) : ℝ) := by
  have hP : P ∈ classicalPseudodifferentialOperators d :=
    hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  have hξ : ξ ≠ 0 := by
    rintro rfl
    rw [classicalPrincipalSymbol_zero_covector] at hPr
    exact hr.ne' (Complex.ofReal_eq_zero.1 hPr.symm)
  -- Seeley's chart quantization `Q = ∑ᵢ θᵢ Op(cᵢ) φᵢ` of `A^{-σ}`, and the operator `T` describing
  -- `A^{-σ}` on smooth functions, which differs from `Q` by an operator of order `-∞`.
  obtain ⟨c, hc, hcp, -, H⟩ := exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub hμ he
    hφ hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa hm.le hPe hA h hpos hker hσ hσ1
  obtain ⟨T, hTmem, hTQ, hT⟩ :=
    hPe.exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_chartSobolevQuantization_sub
      hm hA h hpos hker (zero_sub _) hc H
  refine ⟨T, hTmem, hT, ?_⟩
  set Q := ∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (c i)
  rw [← add_sub_cancel Q T, classicalPrincipalSymbol_add_of_mem_sub_one
    (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _ hTQ)]
  -- Scale `ξ` so that its frequencies in all charts at `x` exceed `∑ᵢ |ρᵢ|`, hence every
  -- homogeneity radius; both principal symbols are homogeneous in `ξ`.
  obtain ⟨t, ht, htR⟩ := exists_pos_forall_lt_norm_toDual_symm_comp_inverse_mvfderiv_smul
    (fun i ↦ IsManifold.maximalAtlas_subset_of_le (by simp) (he i)) hξ (∑ i, |ρ i|)
  -- `σ_d(P)(x, t ξ) = t ^ d r`, as a nonnegative real number `s`.
  set s : ℝ≥0 := (t ^ d * r).toNNReal
  have hs : (s : ℝ) = t ^ d * r := Real.coe_toNNReal _ (by positivity)
  have hs0 : 0 < s := by
    rw [← NNReal.coe_pos, hs]
    positivity
  -- In every chart at `x` where `φᵢ` does not vanish, `θᵢ σ(cᵢ)` reads `s ^ (-σ)`.
  have hQ := classicalPrincipalSymbol_sum_chartQuantization_of_forall_eq he hφ c
    (x := x) (ξ := t • ξ) (z := (((s : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ)) fun i hx hφx ↦ by
      have hρR : |ρ i| < _ := (Finset.single_le_sum (fun j _ ↦ abs_nonneg (ρ j))
        (Finset.mem_univ i)).trans_lt (htR i hx)
      exact coefficient_principal_apply_eq_rpow_neg he hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hpa hP hσ hσ1
        hcp i hx hφx (t • ξ) ((le_abs_self _).trans hρR.le)
        (norm_pos_iff.1 ((abs_nonneg _).trans_lt hρR)) hs0
        (by rw [classicalPrincipalSymbol_smul_covector x ξ ht, hPr, hs, Complex.ofReal_mul])
  rw [classicalPrincipalSymbol_smul_covector x ξ ht] at hQ
  -- `t ^ (-d σ) σ(Q)(x, ξ) = (t ^ d r) ^ (-σ) = t ^ (-d σ) r ^ (-σ)`.
  have hscale : ((s : ℝ) ^ (-(σ : ℝ)) : ℝ) = t ^ (-(d * σ)) * r ^ (-(σ : ℝ)) := by
    rw [hs, Real.mul_rpow (by positivity) hr.le, ← Real.rpow_mul ht.le, mul_neg]
  rw [hscale, Complex.ofReal_mul] at hQ
  have hQ' : classicalPrincipalSymbol (0 - d * σ) Q x ξ =
      classicalPrincipalSymbol (-(d * σ)) Q x ξ :=
    congrFun (congrFun (congrArg (fun k ↦ classicalPrincipalSymbol k Q) (zero_sub _)) x) ξ
  rw [hQ', zero_sub] at hQ
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos ht _).ne') hQ

/-! ### Every real power -/

include hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa in
/-- **The principal symbols of the negative powers of a positive elliptic operator with chart
expansions.** Let `P` be an elliptic classical pseudodifferential operator of order `d > 0` on a
compact manifold of positive dimension, whose realization `A` in `L²(M, μ)` with domain `H^d(M)` is
self-adjoint, strictly positive and has compact resolvent, and whose chart symbols `aᵢ` have
expansions `aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K` for every `K ≥ 1` as in
`TauCeti.exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub`. Let `ξ ∈ T*ₓM` be a
covector at which `σ_d(P)(x, ξ)` is a positive real number `r`. Then for every real `σ ≥ 0`, an
operator `T` on smooth functions which is `A^{-σ}` there has principal symbol `r ^ (-σ)` of order
`-d σ` at `ξ`. -/
theorem IsClassicalElliptic.classicalPrincipalSymbol_eq_rpow_neg_of_negPow_of_expansion
    [NeZero n] (hPe : IsClassicalElliptic d P) (hm : 0 < d)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hm.le))
    (h : (chartSobolevRealization hμ he φ hφ P hm.le).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hm.le).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hm.le u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hm.le).ker = ⊥)
    {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {r : ℝ} (hr : 0 < r)
    (hPr : classicalPrincipalSymbol d P x ξ = r) {σ : ℝ≥0}
    {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, (chartSobolevRealization hμ he φ hφ P hm.le).negPow hA h σ
      (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u)) :
    classicalPrincipalSymbol (-(d * σ)) T x ξ = (r ^ (-(σ : ℝ)) : ℝ) := by
  have hξ : ξ ≠ 0 := by
    rintro rfl
    rw [classicalPrincipalSymbol_zero_covector] at hPr
    exact hr.ne' (Complex.ofReal_eq_zero.1 hPr.symm)
  exact classicalPrincipalSymbol_eq_rpow_neg_of_negPow_of_forall_lt_one hA h hpos hξ hr.le
    (fun _ hτ hτ1 ↦ hPe.exists_classicalPrincipalSymbol_eq_rpow_neg_of_lt_one hμ he hφ hφψ hψψ₁
      hψ₁θ ha hRneg hp hpd hbd hpa hm hA h hpos hker hr hPr hτ hτ1) hT

include hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa in
/-- **The principal symbols of the positive powers of a positive elliptic operator with chart
expansions.** Let `P` and `A` be as in
`TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_eq_rpow_neg_of_negPow_of_expansion`, and
`ξ ∈ T*ₓM` a covector at which `σ_d(P)(x, ξ)` is a positive real number `r`. Then for every real
`σ ≥ 0`, an operator `T` on smooth functions which is `A^σ` there, as in
`TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow`,
has principal symbol `r ^ σ` of order `d σ` at `ξ`. -/
theorem IsClassicalElliptic.classicalPrincipalSymbol_eq_rpow_of_posPow_of_expansion
    [NeZero n] (hPe : IsClassicalElliptic d P) (hm : 0 < d)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hm.le))
    (h : (chartSobolevRealization hμ he φ hφ P hm.le).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hm.le).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hm.le u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hm.le).ker = ⊥)
    {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {r : ℝ} (hr : 0 < r)
    (hPr : classicalPrincipalSymbol d P x ξ = r) {σ : ℝ≥0}
    {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
        ((chartSobolevRealization hμ he φ hφ P hm.le).posPow hA h σ).domain,
      (chartSobolevRealization hμ he φ hφ P hm.le).posPow hA h σ ⟨_, hu⟩ =
        ContMDiffMap.toL2 μ (T u)) :
    classicalPrincipalSymbol (d * σ) T x ξ = (r ^ (σ : ℝ) : ℝ) :=
  classicalPrincipalSymbol_eq_rpow_of_posPow_of_forall_lt_one hA h hr hPr
    (fun _ hτ hτ1 ↦ by
      obtain ⟨S, -, hS, hSξ⟩ := hPe.exists_classicalPrincipalSymbol_eq_rpow_neg_of_lt_one hμ he hφ
        hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa hm hA h hpos hker hr hPr hτ hτ1
      exact ⟨S, hS, hSξ⟩) hT

/-! ### Positive elliptic operators -/

/-- **The principal symbols of the negative powers of a positive elliptic operator.** Let `P` be an
elliptic classical pseudodifferential operator of order `d > 0` on a compact manifold of positive
dimension, whose realization `A` in `L²(M, μ)` with domain `H^d(M)` is self-adjoint, strictly
positive and has compact resolvent. Then for every real `σ ≥ 0`, an operator `T` on smooth functions
which is `A^{-σ}` there, as in
`TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow`, has principal
symbol `σ_d(P)(x, ξ) ^ (-σ)` of order `-d σ` at every nonzero covector `ξ ∈ T*ₓM`. There
`σ_d(P)(x, ξ)` is a positive real number, so this is its real power. -/
theorem IsClassicalElliptic.classicalPrincipalSymbol_eq_cpow_neg_of_negPow
    [NeZero n] (hPe : IsClassicalElliptic d P) (hm : 0 < d)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hm.le))
    (h : (chartSobolevRealization hμ he φ hφ P hm.le).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hm.le).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hm.le u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hm.le).ker = ⊥)
    {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {σ : ℝ≥0}
    {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, (chartSobolevRealization hμ he φ hφ P hm.le).negPow hA h σ
      (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u)) :
    classicalPrincipalSymbol (-(d * σ)) T x ξ =
      classicalPrincipalSymbol d P x ξ ^ ((-(σ : ℝ) : ℝ) : ℂ) := by
  -- The principal symbol of `P` is positive at every nonzero covector, since `A` is.
  have hPpos (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :=
    hPe.classicalPrincipalSymbol_pos_of_chartSobolevRealization hμ he hφ hm.le hA.isFormalAdjoint
      hpos x hξ
  obtain ⟨r, hr, hPr⟩ : ∃ r : ℝ, 0 < r ∧ classicalPrincipalSymbol d P x ξ = r :=
    ⟨_, (Complex.pos_iff.1 (hPpos x hξ)).1,
      Complex.eq_re_of_ofReal_le (r := 0) (by simpa using (hPpos x hξ).le)⟩
  -- So Seeley's chart data exist, and the principal symbol is that of the theorem with chart
  -- expansions.
  obtain ⟨ψ, ψ₁, θ, hφψ, hψψ₁, hψ₁θ⟩ := TestFunction.exists_nested_cutoffs (n := ⊤) φ
  obtain ⟨a, R, p, b, ha, hRneg, hp, hpd, hbd, hpa⟩ :=
    exists_expansion_of_classicalPrincipalSymbol_pos he
      (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P))
      (fun x _ hξ ↦ hPpos x hξ) hψψ₁ hψ₁θ
  rw [hPr, ← Complex.ofReal_cpow hr.le]
  exact hPe.classicalPrincipalSymbol_eq_rpow_neg_of_negPow_of_expansion hμ he hφ hφψ hψψ₁ hψ₁θ ha
    (R := fun _ ↦ R) (fun _ ↦ hRneg) hp (ρ := fun _ ↦ 2) hpd hbd hpa hm hA h hpos hker hr hPr hT

/-- **The principal symbols of the positive powers of a positive elliptic operator.** Let `P` and
`A` be as in `TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_eq_cpow_neg_of_negPow`. Then for
every real `σ ≥ 0`, an operator `T` on smooth functions which is `A^σ` there, as in
`TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow`, has principal
symbol `σ_d(P)(x, ξ) ^ σ` of order `d σ` at every nonzero covector `ξ ∈ T*ₓM`. There
`σ_d(P)(x, ξ)` is a positive real number, so this is its real power. -/
theorem IsClassicalElliptic.classicalPrincipalSymbol_eq_cpow_of_posPow
    [NeZero n] (hPe : IsClassicalElliptic d P) (hm : 0 < d)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hm.le))
    (h : (chartSobolevRealization hμ he φ hφ P hm.le).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hm.le).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hm.le u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hm.le).ker = ⊥)
    {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {σ : ℝ≥0}
    {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
        ((chartSobolevRealization hμ he φ hφ P hm.le).posPow hA h σ).domain,
      (chartSobolevRealization hμ he φ hφ P hm.le).posPow hA h σ ⟨_, hu⟩ =
        ContMDiffMap.toL2 μ (T u)) :
    classicalPrincipalSymbol (d * σ) T x ξ =
      classicalPrincipalSymbol d P x ξ ^ (((σ : ℝ) : ℝ) : ℂ) := by
  have hPξ := hPe.classicalPrincipalSymbol_pos_of_chartSobolevRealization hμ he hφ hm.le
    hA.isFormalAdjoint hpos x hξ
  obtain ⟨r, hr, hPr⟩ : ∃ r : ℝ, 0 < r ∧ classicalPrincipalSymbol d P x ξ = r :=
    ⟨_, (Complex.pos_iff.1 hPξ).1, Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hPξ.le)⟩
  rw [hPr, ← Complex.ofReal_cpow hr.le]
  -- The positive powers are determined by the fractional negative ones, which are classical with
  -- the principal symbols of the previous theorem.
  refine classicalPrincipalSymbol_eq_rpow_of_posPow_of_forall_lt_one hA h hr hPr (fun τ _ _ ↦ ?_) hT
  obtain ⟨S, -, hS⟩ := hPe.exists_mem_classicalPseudodifferentialOperators_negPow hμ he hφ hm hA h
    hpos hker τ
  refine ⟨S, hS, ?_⟩
  rw [hPe.classicalPrincipalSymbol_eq_cpow_neg_of_negPow hμ he hφ hm hA h hpos hker hξ hS, hPr,
    Complex.ofReal_cpow hr.le]

end TauCeti
