/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rpow
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Balakrishnan
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Basic
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.HomogeneousAbove
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart.Frequency

/-!
# The principal symbol of Seeley's chart quantization of a fractional power on a bundle

Let `E` be a smooth complex vector bundle over a manifold `M` modelled on `ℝⁿ`, whose fibres carry
Hermitian inner products, and `P : Γ(E) → Γ(E)` a classical pseudodifferential operator of order
`d`. Seeley's construction of the fractional negative powers `A^{-σ}`, `0 < σ < 1`, of a strictly
positive realization `A` of `P` reads `P` in charts `eᵢ` and frames `tᵢ` of `E`, through cutoffs
`φᵢ` adding up to `1` on `M`. In the chart `eᵢ` the symbol `aᵢ` of the compression of `P` is
written as `aᵢ = pᵢ + qᵢ` with `qᵢ` of order `d - 1`, where the leading part `pᵢ`, with values in
the operators on the model fibre `V`, is parameter-elliptic on a set `Rᵢ` of reciprocal parameters
containing the open negative real axis and homogeneous of degree `d` above a radius `ϱᵢ`. The
Balakrishnan integrals of the chart parametrices are then chart quantizations of classical symbols
`cᵢ` of order `-d σ` whose principal symbols are, at large frequencies, `ψ₁ᵢ(x)` times the
Balakrishnan integral of the normalized resolvent `(1 - r pᵢ)⁻¹`; this existence statement is
`TauCeti.exists_classicalSymbol_forall_integral_comp_sectionChartSobolevQuantization_comp_eq_sub`.
In Seeley's construction (Seeley 1967; Shubin, Chapter II, §10), `A^{-σ}` is the sum
`∑ᵢ θᵢ Op(cᵢ) φᵢ` of their chart quantizations up to remainders gaining every order; that
identification is not used, or proved, here.

This file computes the principal symbol of `∑ᵢ θᵢ Op(cᵢ) φᵢ`: at every covector `ξ ∈ T*ₓM` at which
`σ_d(P)(x, ξ)` is a positive and injective endomorphism of the Hermitian space `E_x`, it is the real
power `σ_d(P)(x, ξ) ^ (-σ)` of the continuous functional calculus of `E_x`
(`TauCeti.sectionSymbolRpow`). The two ingredients are these.

* **The leading parts read the principal symbol.** At a point `eᵢ x` of the support of `φᵢ`, where
  `aᵢ - pᵢ` has order `d - 1`, the classical symbol `pᵢ`
  (`TauCeti.ClassicalSymbol.ofIsHomogeneousAbove`) and the classical chart symbol of `P` have the
  same principal symbol, which is `σ_d(P)(x, ξ)` read in the frame `tᵢ`
  (`TauCeti.coefficient_principal_apply_eq_sectionClassicalPrincipalSymbol`). So at the frequency
  of `ξ`, if it is large, `pᵢ(eᵢ x, η) = T σ_d(P)(x, ξ) T⁻¹` for the frame isomorphism
  `T : E_x ≃ V`.
* **Balakrishnan integrals of conjugated positive operators.** The frame `tᵢ` need not be
  orthonormal, so `pᵢ(eᵢ x, η)` need not be self-adjoint on `V`. Still, the Balakrishnan integral of
  the normalized resolvent of `T A T⁻¹`, for `A` strictly positive on the Hilbert space `E_x`, is
  `T A ^ (-σ) T⁻¹`
  (`coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow` in the
  namespace `TauCeti.WeakParameterSymbol`).

The principal symbol of the sum is then read off chart by chart
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_of_forall_eq`), after
scaling `ξ` so that its frequencies in all charts exceed the homogeneity radii; both sides are
homogeneous of degree `-d σ` in `ξ`.

## Main results

* `TauCeti.sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_eq_sectionSymbolRpow_neg`:
  the principal symbol of `∑ᵢ θᵢ Op(cᵢ) φᵢ` at `ξ` is `σ_d(P)(x, ξ) ^ (-σ)`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307 (the principal symbol of `A^z` is the `z`-th power of that of `A`).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, second edition, Springer
  (2001), Chapter II, §§10–11.
-/

public section

noncomputable section

open Bundle Set TopologicalSpace OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap

namespace TauCeti

open WeakParameterSymbol

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] {d : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet)
  {φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
  (hφψ₁ : ∀ i, ∀ y ∈ tsupport (φ i), ψ₁ i y = 1) (hφθ : ∀ i, ∀ y ∈ tsupport (φ i), θ i y = 1)
  {a : ι → Symbol n V V d}
  (ha : ∀ i (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
    quantizeSchwartzValue (a i).coefficient u y = θ i y • (t i).continuousLinearMapAt ℂ
      ((e i).symm y) (P ((t i).chartCutoffSection (he i) (hE i) (θ i) u) ((e i).symm y)))
  {R : ι → Opens ℂ} (hRneg : ∀ i, ∀ τ : ℝ, τ < 0 → (τ : ℂ) ∈ R i) {p : ι → Symbol n V V d}
  (hp : ∀ i, (p i).IsParameterElliptic (R i)) {ϱ : ι → ℝ}
  (hpd : ∀ i, (p i).IsHomogeneousAbove d (ϱ i))
  (hpa : ∀ i, ∃ q : Symbol n V V (d - 1), ∀ y ∈ tsupport (φ i), ∀ ξ,
    (p i).coefficient (y, ξ) + q.coefficient (y, ξ) = (a i).coefficient (y, ξ))

/-! ### The leading parts of the chart symbols -/

omit [Fintype ι] in
include hφθ ha hpd hpa in
/-- **The leading part of a chart symbol reads the principal symbol.** Let `x` be a point of the
source of the chart `eᵢ` with `eᵢ x` in the support of `φᵢ`. At the frequency `η` of a covector
`ξ ∈ T*ₓM` with `ϱᵢ ≤ ‖η‖` and `η ≠ 0`, the leading part `pᵢ` of the chart symbol of `P` is the
principal symbol `σ_d(P)(x, ξ)` read in the frame `tᵢ`. -/
private theorem coefficient_apply_eq_sectionClassicalPrincipalSymbol
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) (i : ι) {x : M}
    (hx : x ∈ (e i).source) (hxφ : e i x ∈ tsupport (φ i))
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
    (hϱ : ϱ i ≤ ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)‖)
    (hη : (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse) ≠ 0) (v : V) :
    (p i).coefficient (e i x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)) v =
      (t i).continuousLinearMapAt ℂ x
        (sectionClassicalPrincipalSymbol d P x ξ ((t i).symm x v)) := by
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)
  -- The classical chart symbol `a'` of `P`, whose full symbol is `aᵢ`.
  obtain ⟨a', ha'⟩ := exists_quantizeSchwartzValue_eq_apply_chartCutoffSection (he i) (t i)
    (hE i) hP (t i) (hE i) (θ i) (θ i)
  have hcoef : a'.toSymbol.coefficient = (a i).coefficient :=
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦
      funext fun y ↦ (ha' u y).trans (ha i u y).symm
  -- At `eᵢ x`, `aᵢ = pᵢ + qᵢ` with `qᵢ` of order `d - 1`, so `a'` and the classical symbol `pᵢ`
  -- have the same principal symbol there.
  obtain ⟨q, hq⟩ := hpa i
  set p' := ClassicalSymbol.ofIsHomogeneousAbove (p i) ⟨ϱ i, hpd i⟩
  have hprin := ClassicalSymbol.coefficient_principal_eq_of_forall_coefficient_eq_add (a := a')
    (b := p') (t := q) (by linarith) (x := e i x)
    (fun η' ↦ by simp [p', hcoef, ← hq _ hxφ η']) η
  rw [p'.coefficient_principal_of_isHomogeneousAbove (by simpa [p'] using hpd i) hϱ hη,
    ClassicalSymbol.toSymbol_ofIsHomogeneousAbove] at hprin
  -- The principal symbol of `a'` is `σ_d(P)` read in the frame, since `θᵢ = 1` at `eᵢ x`.
  have h := coefficient_principal_apply_eq_sectionClassicalPrincipalSymbol hP (hE i) ha' hx η v
  rw [hφθ i _ hxφ, mul_one, Complex.ofReal_one, one_smul,
    innerSL_toDual_symm_comp_inverse_mvfderiv
      (IsManifold.maximalAtlas_subset_of_le (by simp) (he i)) hx] at h
  rw [← hprin, h]

/-! ### The fractional negative powers -/

omit [Fintype ι] in
include hφψ₁ hφθ ha hpd hpa in
/-- **The chart symbols of a fractional power at the principal level.** Let `cᵢ` be a classical
symbol whose principal symbol at nonzero frequencies of norm at least `ϱᵢ` is `ψ₁ᵢ` times the
Balakrishnan integral of the normalized resolvent `(1 - r pᵢ)⁻¹`. At a point `x` of the source of
`eᵢ` where `φᵢ(eᵢ x) ≠ 0`, and at the nonzero frequency `η` of a covector `ξ ∈ T*ₓM` with
`ϱᵢ ≤ ‖η‖`, at which `A = σ_d(P)(x, ξ)` is strictly positive, the principal symbol of `cᵢ` at
`(eᵢ x, η)`, read in the frame `tᵢ` and weighted by `θᵢ(eᵢ x)`, is `A ^ (-σ)`. -/
private theorem smul_symm_coefficient_principal_apply_eq_rpow_neg
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) {k : ℝ} {c : ι → ClassicalSymbol n V V k}
    (hcp : ∀ i x ξ, ϱ i ≤ ‖ξ‖ → ξ ≠ 0 → (c i).principal.coefficient (x, ξ) = ψ₁ i x •
      (balakrishnanIntegral (hRneg i) hσ0 hσ1
        (hasParameterDecay_normalizedResolvent (hp i))).coefficient (x, ξ))
    (i : ι) {x : M} (hx : x ∈ (e i).source) (hφx : φ i (e i x) ≠ 0)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
    (hϱ : ϱ i ≤ ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)‖)
    (hη : (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse) ≠ 0)
    [FiniteDimensional ℂ (E x)]
    (hA : IsStrictlyPositive
      (LinearMap.toContinuousLinearMap (sectionClassicalPrincipalSymbol d P x ξ)))
    (u : E x) :
    (θ i (e i x) : ℂ) • (t i).symm x ((c i).principal.coefficient (e i x,
        (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse))
          ((t i).continuousLinearMapAt ℂ x u)) =
      (LinearMap.toContinuousLinearMap (sectionClassicalPrincipalSymbol d P x ξ) ^ (-σ) :
        E x →L[ℂ] E x) u := by
  have := FiniteDimensional.completeSpace ℂ (E x)
  have := FiniteDimensional.completeSpace ℂ V
  have hxφ : e i x ∈ tsupport (φ i) := subset_tsupport _ hφx
  have hxt : x ∈ (t i).baseSet := hE i hx
  -- The frame `tᵢ` at `x`, as an isomorphism `T : E_x ≃ V`.
  set T := (t i).continuousLinearEquivAt ℂ x hxt
  set A := LinearMap.toContinuousLinearMap (sectionClassicalPrincipalSymbol d P x ξ)
  -- At the frequency of `ξ`, the leading part `pᵢ` is `T A T⁻¹`.
  have hpA : (p i).coefficient (e i x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)) =
        T.conjContinuousAlgEquiv A := by
    ext v
    rw [coefficient_apply_eq_sectionClassicalPrincipalSymbol he hE hφθ ha hpd hpa hP i hx hxφ ξ hϱ
      hη v, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
      Trivialization.continuousLinearEquivAt_symm_apply,
      ← Trivialization.coe_continuousLinearEquivAt_eq (t i) hxt]
    simp only [T, A, LinearMap.coe_toContinuousLinearMap']
  -- The Balakrishnan integral of its normalized resolvent is `T A ^ (-σ) T⁻¹`.
  rw [hcp i _ _ hϱ hη, hφψ₁ i _ hxφ, hφθ i _ hxφ,
    coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow (hRneg i)
      hσ0 hσ1 T (hp i) hA hpA]
  simp only [Complex.ofReal_one, one_smul,
    ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
  rw [← Trivialization.coe_continuousLinearEquivAt_eq (t i) hxt,
    ContinuousLinearEquiv.symm_apply_apply, Trivialization.continuousLinearEquivAt_apply]
  exact (t i).symm_apply_apply_mk hxt _

include hφ hφψ₁ hφθ ha hpd hpa in
/-- **The principal symbol of Seeley's chart quantization of a fractional power on a bundle.** Let
`P : Γ(E) → Γ(E)` be a classical pseudodifferential operator of order `d` on a bundle with Hermitian
fibres, read in charts `eᵢ` and frames `tᵢ` through cutoffs `φᵢ` adding up to `1` on `M`. Suppose
that the symbol `aᵢ` of the compression `u ↦ θᵢ · tᵢ (P (tᵢ⁻¹ ((θᵢ u) ∘ eᵢ))) ∘ eᵢ⁻¹`, with
`θᵢ = 1` on the support of `φᵢ`, is `pᵢ + qᵢ` over the support of `φᵢ` with `qᵢ` of order
`d - 1`, where `pᵢ` is parameter-elliptic on a set `Rᵢ` of reciprocal parameters containing the
open negative real axis and homogeneous of degree `d` above a radius `ϱᵢ`. Let `0 < σ < 1`, and let
`cᵢ` be classical symbols of order `-d σ` whose principal symbol at nonzero frequencies of norm at
least `ϱᵢ` is `ψ₁ᵢ(x)` times the Balakrishnan integral of the normalized resolvent `(1 - r pᵢ)⁻¹`,
with `ψ₁ᵢ = 1` on the support of `φᵢ`. Such classical symbols exist
(`TauCeti.exists_classicalSymbol_forall_integral_comp_sectionChartSobolevQuantization_comp_eq_sub`);
in Seeley's construction (Seeley 1967; Shubin, Chapter II, §10) they are the chart symbols of
`A^{-σ}`, an identification this theorem does not use.

Then at every covector `ξ ∈ T*ₓM` at which `σ_d(P)(x, ξ)` is a positive and injective endomorphism
of `E_x`, the sum `∑ᵢ θᵢ Op(cᵢ) φᵢ` of the chart quantizations of the `cᵢ` has principal symbol
`σ_d(P)(x, ξ) ^ (-σ)`, the real power of the continuous functional calculus of `E_x`. -/
theorem sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_eq_sectionSymbolRpow_neg
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) {k : ℝ} (hk : k = -(d * σ)) {c : ι → ClassicalSymbol n V V k}
    (hcp : ∀ i x ξ, ϱ i ≤ ‖ξ‖ → ξ ≠ 0 → (c i).principal.coefficient (x, ξ) = ψ₁ i x •
      (balakrishnanIntegral (hRneg i) hσ0 hσ1
        (hasParameterDecay_normalizedResolvent (hp i))).coefficient (x, ξ))
    {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hPξ : (sectionClassicalPrincipalSymbol d P x ξ).IsPositive)
    (hPinj : Function.Injective (sectionClassicalPrincipalSymbol d P x ξ)) :
    sectionClassicalPrincipalSymbol k (∑ i, (e i).sectionChartQuantization (he i) (t i) (t i)
        (θ i) (φ i) (((e i).symm_image_tsupport_subset_source (θ i)).trans (hE i))
        (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) (c i)) x ξ =
      sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) (-σ) x ξ := by
  subst hk
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [sectionClassicalPrincipalSymbol_zero_covector]
  have := VectorBundle.finiteDimensional ℂ V E x
  -- Scale `ξ` so that its frequencies in all charts at `x` exceed `∑ᵢ |ϱᵢ|`, hence every
  -- homogeneity radius; both sides are homogeneous of degree `-d σ` in `ξ`.
  obtain ⟨τ, hτ, hτR⟩ := exists_pos_forall_lt_norm_toDual_symm_comp_inverse_mvfderiv_smul
    (fun i ↦ IsManifold.maximalAtlas_subset_of_le (by simp) (he i)) hξ (∑ i, |ϱ i|)
  -- `σ_d(P)(x, τ ξ) = τ ^ d σ_d(P)(x, ξ)` is again positive and injective.
  have hPτ := sectionClassicalPrincipalSymbol_smul_covector (m := d) (P := P) x ξ hτ
  have hτd : (((τ ^ d : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hτ d).ne'
  have hA : IsStrictlyPositive
      (LinearMap.toContinuousLinearMap (sectionClassicalPrincipalSymbol d P x (τ • ξ))) := by
    rw [LinearMap.isStrictlyPositive_toContinuousLinearMap_iff, hPτ]
    refine ⟨hPξ.smul_of_nonneg (Complex.zero_le_real.2 (Real.rpow_pos_of_pos hτ d).le),
      fun u v huv ↦ hPinj (smul_right_injective _ hτd ?_)⟩
    simpa only [LinearMap.smul_apply] using huv
  -- In every chart at `x` where `φᵢ` does not vanish, the principal symbol of `cᵢ` reads
  -- `σ_d(P)(x, τ ξ) ^ (-σ)`.
  have h := sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_of_forall_eq he t t
    (fun i ↦ ((e i).symm_image_tsupport_subset_source (θ i)).trans (hE i))
    (fun i ↦ ((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) hφ c (x := x)
    (ξ := τ • ξ) (S := sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) (-σ) x (τ • ξ))
    fun i hx hφx u ↦ by
      have hϱR : |ϱ i| < _ := (Finset.single_le_sum (fun j _ ↦ abs_nonneg (ϱ j))
        (Finset.mem_univ i)).trans_lt (hτR i hx)
      rw [sectionSymbolRpow_of_ne_zero _ (smul_ne_zero hτ.ne' hξ),
        smul_symm_coefficient_principal_apply_eq_rpow_neg he hE hφψ₁ hφθ ha hRneg hp hpd hpa hP
          hσ0 hσ1 hcp i hx hφx (τ • ξ) ((le_abs_self _).trans hϱR.le)
          (norm_pos_iff.1 ((abs_nonneg _).trans_lt hϱR)) hA u]
      simp only [ContinuousLinearMap.coe_coe]
  rw [sectionClassicalPrincipalSymbol_smul_covector x ξ hτ,
    sectionSymbolRpow_smul_covector
      sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols _ x ξ hτ, mul_neg] at h
  exact smul_right_injective _ (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hτ _).ne') h

end TauCeti
