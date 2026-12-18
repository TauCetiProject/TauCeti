/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling

/-!
# Negative powers of an elliptic operator on a vector bundle from approximate resolvents

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre whose
fibres carry Hermitian inner products with continuous norms, and `P : Γ(E) → Γ(E)` an elliptic
classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(E, μ)`, with
domain `H^m(M; E)` (`TauCeti.sectionChartSobolevRealization`), is self-adjoint, strictly positive
and has compact resolvent, for instance `1 + ∇*∇` for a metric connection `∇`. Seeley's
construction of the powers of `A` integrates approximate resolvents of `A`, built from local
parametrices in charts, against the spectral parameter. This file shows that such approximate
resolvents determine the negative powers `A^{-σ}`, `0 < σ < 1`, modulo operators that gain as many
orders as the remainders do.

**Approximate resolvents with Sobolev remainders.** If bounded operators `B t` on `L²(E, μ)`,
`t > 0`, take values in the domain of `A` and satisfy `(A + t) B t = 1 + R t` with remainders
`R t : L²(E, μ) → H^{s m}(M; E)` that are a.e. strongly measurable and essentially bounded in
`t`, then

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) B t dt - S`

for a bounded `S : L²(E, μ) → H^{s m}(M; E)`
(`TauCeti.IsSectionClassicalElliptic.exists_negPow_sectionChartSobolevRealization_eq_integral_sub`).
This is `LinearPMap.exists_negPow_eq_integral_sub_comp_of_negPow_eq`, Balakrishnan's formula for
approximate resolvents with remainders in a space carried by `A^{-s}`, applied to the isomorphism
`A^{-s} : L²(E, μ) ≃ H^{s m}(M; E)`
(`exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow` in the namespace
`TauCeti.IsSectionClassicalElliptic`).

**Right parametrices on the Sobolev scale.** Parametrices built from symbols, such as Seeley's
resolvent parametrix, act on the whole Sobolev scale. Consider operators
`G z : H⁰(M; E) → H^{s'}(M; E)`, `s' ≥ m`, with
`P G z - z G z = 1 + T z` for remainders `T z : H⁰(M; E) → H^{r'}(M; E)`, where `P` stands for its
extension `H^{s'}(M; E) → H⁰(M; E)`. Read in `L²(E, μ)`, they are right parametrices of `A - z`
(`TauCeti.exists_mem_domain_sectionChartSobolevRealization_sub_smul_eq_add`). If the remainders are
bounded uniformly in `z` and the parametrices, followed by an inclusion into some `H^ρ(M; E)` with
`ρ ≤ m`, depend continuously on `z`, then the remainders depend continuously on `z` as operators
into `H^{σ'}(M; E)` for every `σ'` with `ρ - m ≤ σ' < r'`
(`TauCeti.continuousOn_sectionChartSobolevInclusion_comp_of_sub_smul_eq_add`): the identity
expresses them, in the weaker space `H^{ρ - m}(M; E)`, through the `G z`, and the compact
inclusion `H^{r'}(M; E) ⊆ H^{σ'}(M; E)` upgrades this by Ehrling's inequality
(`IsCompactOperator.continuousOn_comp_of_continuousOn_comp`). So for `0 < σ < 1` and `s m < r'`,

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) G(-t) dt - S`

with `G(-t)` read in `L²(E, μ)` and `S : L²(E, μ) → H^{s m}(M; E)` bounded
(`TauCeti.IsSectionClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`). When the
parametrices are only available for the spectral parameters `-t` with `t > T`, as for the weakly
parametric parametrices of an operator of any order, the integral runs over `t > T` and the missing
part is replaced by a combination of integer powers `A^{-(k + 1)}`
(`TauCeti.IsSectionClassicalElliptic.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add`).

This is the bundle form of the section on negative powers from approximate resolvents in
`TauCeti.Analysis.Pseudodifferential.Manifold.Power.Basic`, for operators on functions, and
follows it.

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_negPow_sectionChartSobolevRealization_eq_integral_sub`:
  `A^{-σ}` is Balakrishnan's integral of approximate resolvents with remainders gaining `s m`
  orders, modulo an operator `L²(E, μ) → H^{s m}(M; E)`.
* `TauCeti.exists_mem_domain_sectionChartSobolevRealization_sub_smul_eq_add`: a right parametrix of
  `P - z` on the Sobolev scale is a right parametrix of `A - z` in `L²(E, μ)`.
* `TauCeti.continuousOn_sectionChartSobolevInclusion_comp_of_sub_smul_eq_add`: continuity of the
  remainders of continuous families of right parametrices with uniformly bounded remainders.
* `TauCeti.IsSectionClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`: `A^{-σ}`
  is Balakrishnan's integral of right parametrices on the Sobolev scale, modulo an operator
  `L²(E, μ) → H^{s m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add`:
  the same for right parametrices available only for large spectral parameters.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§9–10 (the resolvent parametrix and the powers of an elliptic operator).
* A. V. Balakrishnan, *Fractional powers of closed operators and the semigroups generated by them*,
  Pacific J. Math. **10** (1960), 419–437.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}

variable {hm : 0 ≤ m}
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent)
  (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)

include hpos in
/-- **Negative powers from approximate resolvents with Sobolev remainders.** Let
`P : Γ(E) → Γ(E)` be elliptic of order `m ≥ 0`, with a strictly positive self-adjoint realization
`A` in `L²(E, μ)` that has compact resolvent, and let `0 < σ < 1` and `s ≥ 0` real. Suppose that
for every `t > 0` the bounded operator `B t` on `L²(E, μ)` inverts `A + t` up to a remainder
gaining `s m` orders: `B t` takes its values in `H^m(M; E)` and

`(A + t) B t f = f + R t f`

with `R t : L²(E, μ) → H^{s m}(M; E)` bounded, a.e. strongly measurable and essentially bounded in
`t > 0`. Then `A^{-σ}` is Balakrishnan's integral of the approximate resolvents up to an operator
with values in `H^{s m}(M; E)`: there is a bounded `S : L²(E, μ) → H^{s m}(M; E)` with

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) B t dt - S`. -/
theorem IsSectionClassicalElliptic.exists_negPow_sectionChartSobolevRealization_eq_integral_sub
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (s : ℝ≥0) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1)
    {B : ℝ → LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ V E 2 μ}
    {R : ℝ → LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b (s * m)}
    (hBR : ∀ τ > 0, ∀ f, ∃ hf : B τ f ∈
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).domain,
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
          ⟨B τ f, hf⟩ + (τ : ℂ) • B τ f =
        f + sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg s.coe_nonneg hm)
          (R τ f))
    (hRm : AEStronglyMeasurable R (volume.restrict (Ioi 0))) {C : ℝ}
    (hRC : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), ‖R τ‖ ≤ C) :
    ∃ S : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b (s * m),
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA
          h σ =
        (Real.sin (Real.pi * σ) / Real.pi) • (∫ τ in Ioi (0 : ℝ), τ ^ (-(σ : ℝ)) • B τ) -
          (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (mul_nonneg s.coe_nonneg hm)).comp S := by
  -- `A^{-s} = ι L` for the inclusion `ι : H^{s m}(M; E) → L²(E, μ)` and an isomorphism `L`.
  obtain ⟨L, hL⟩ :=
    hPe.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow hA h hpos hP hker s
  exact LinearPMap.exists_negPow_eq_integral_sub_comp_of_negPow_eq hpos hker s hσ hσ1 _ L hL hBR
    hRm hRC

variable (hμ hψ hρψ hm) in
/-- **Right parametrices on the Sobolev scale are right parametrices in `L²`.** Let `G` be a right
parametrix of `P - z` on the Sobolev scale, `G : H⁰(M; E) → H^{s'}(M; E)` with `s' ≥ m`, whose
remainder `T : H⁰(M; E) → H^{r'}(M; E)` satisfies `P G - z G = 1 + T`, where `P` is the extension
`H^{s'}(M; E) → H⁰(M; E)`. Then `G`, read in `L²(E, μ)`, takes values in the domain of the
realization `A` of `P`, and `A G f - z G f = f + T f` for every `f ∈ L²(E, μ)`. -/
theorem exists_mem_domain_sectionChartSobolevRealization_sub_smul_eq_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {s' r' : ℝ} (hms' : m ≤ s')
    (hr' : 0 ≤ r') {z : ℂ}
    {G : sectionChartSobolevSpace he ψ t ρ hρ b 0 →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s'}
    {T : sectionChartSobolevSpace he ψ t ρ hρ b 0 →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b r'}
    (hGV : sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P s' 0 ∘L G -
        z • (sectionChartSobolevInclusion he ψ t ρ hρ b (hm.trans hms') ∘L G) =
      1 + sectionChartSobolevInclusion he ψ t ρ hρ b hr' ∘L T) (f : LpSection ℂ V E 2 μ) :
    ∃ hf : sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (hm.trans hms')
        (G ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm f)) ∈
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
            hm).domain,
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm ⟨_, hf⟩ -
          z • sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (hm.trans hms')
            (G ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm f)) =
        f + sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hr'
          (T ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm f)) := by
  set x := (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm f
  have hy : sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm
      (sectionChartSobolevInclusion he ψ t ρ hρ b hms' (G x)) =
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (hm.trans hms') (G x) :=
    sectionChartSobolevToLpSection_sectionChartSobolevInclusion he ψ t ρ hρ b hμ hψ hρψ hm hms' _
  refine ⟨hy ▸ sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ
    hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm _, ?_⟩
  rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm hy]
  have hext := congrArg (fun L ↦ L (G x))
    (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem (he' := he) (φ := ψ)
      (t' := t) (hχ := hρ) (b' := b) (s := m) (q := 0) (s' := s') (q' := 0) hP hψ hρψ hms' le_rfl
      (by simp) (by linarith))
  have hx := congrArg (fun L ↦ L x) hGV
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    one_apply_eq_self, sectionChartSobolevInclusion_self] at hx hext
  rw [hext, eq_add_of_sub_eq hx]
  simp only [sectionChartSobolevToLpSection_apply, map_add, map_smul, x,
    ContinuousLinearEquiv.apply_symm_apply]
  abel

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsFiniteMeasure μ] [ContinuousFiberNorm V E] in
variable (hψ hρψ hm) in
include hψ hρψ in
/-- **Continuity of the remainders.** Let `G z` be right parametrices of `P - z` on the Sobolev
scale of `E`, with remainders `T z` gaining `r'` orders, bounded uniformly in `z ∈ Λ`. If the
`G z`, followed by an inclusion into `H^ρ(M; E)` with `ρ ≤ m`, depend continuously on `z ∈ Λ`, then
the remainders depend continuously on `z ∈ Λ` as operators into `H^{σ'}(M; E)` for every `σ' < r'`
with `ρ - m ≤ σ'`. -/
theorem continuousOn_sectionChartSobolevInclusion_comp_of_sub_smul_eq_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {s' r' ρ' σ' : ℝ} (hms' : m ≤ s')
    (hr' : 0 ≤ r') (hρs' : ρ' ≤ s') (hρm : ρ' ≤ m) (hσ' : ρ' - m ≤ σ') (hσr' : σ' < r')
    {Λ : Set ℂ}
    {G : ℂ → sectionChartSobolevSpace he ψ t ρ hρ b 0 →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b s'}
    {T : ℂ → sectionChartSobolevSpace he ψ t ρ hρ b 0 →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b r'}
    (hGV : ∀ z ∈ Λ, sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P s' 0 ∘L G z -
        z • (sectionChartSobolevInclusion he ψ t ρ hρ b (hm.trans hms') ∘L G z) =
      1 + sectionChartSobolevInclusion he ψ t ρ hρ b hr' ∘L T z) {C : ℝ}
    (hT : ∀ z ∈ Λ, ‖T z‖ ≤ C)
    (hG : ContinuousOn (fun z ↦ sectionChartSobolevInclusion he ψ t ρ hρ b hρs' ∘L G z) Λ) :
    ContinuousOn (fun z ↦ sectionChartSobolevInclusion he ψ t ρ hρ b hσr'.le ∘L T z) Λ := by
  -- Followed further by the inclusion into `H^{ρ' - m}(M; E)`, the remainders are expressed
  -- through the parametrices by the identity; Ehrling's inequality does the rest.
  refine (isCompactOperator_sectionChartSobolevInclusion he ψ t ρ hρ b
    hσr').continuousOn_comp_of_continuousOn_comp
    (sectionChartSobolevInclusion_injective he ψ t ρ hρ b hσ') hT ?_
  have hm0 : ρ' - m ≤ 0 := by linarith
  refine ContinuousOn.congr ((((continuousOn_const
    (c := sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P ρ' (ρ' - m))).clm_comp
      hG).sub (continuousOn_id.smul ((continuousOn_const
        (c := sectionChartSobolevInclusion he ψ t ρ hρ b
          (by linarith : ρ' - m ≤ ρ'))).clm_comp hG))).sub
        (continuousOn_const (c := sectionChartSobolevInclusion he ψ t ρ hρ b hm0))) fun z hz ↦ ?_
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx := congrArg (fun L ↦ sectionChartSobolevInclusion he ψ t ρ hρ b hm0 (L x)) (hGV z hz)
  have hext := congrArg (fun L ↦ L (G z x))
    (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem (he' := he) (φ := ψ)
      (t' := t) (hχ := hρ) (b' := b) (s := ρ') (q := ρ' - m) (s' := s') (q' := 0) hP hψ hρψ hρs'
      hm0 le_rfl (by linarith))
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    one_apply_eq_self, map_sub, map_smul, map_add,
    sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply, Pi.sub_apply,
    Pi.smul_apply', id] at hx hext ⊢
  rw [hext, sub_eq_iff_eq_add.1 hx]
  abel

include hpos in
/-- **Negative powers from right parametrices on the Sobolev scale for large spectral
parameters.** Let `G z : H⁰(M; E) → H^{s'}(M; E)` be right parametrices of `P - z` with remainders
`T z : H⁰(M; E) → H^{r'}(M; E)`, for `z` in a set `Λ` containing the half-line `{-τ | τ > T₀}`,
`T₀ ≥ 0`, the remainders bounded uniformly and the parametrices continuous in `z` as operators into
some `H^ρ(M; E)`, `ρ ≤ m`. Then for `0 < σ < 1`, `s m < r'` and natural `K ≥ s`, the negative
power `A^{-σ}` of the realization `A` of `P` is Balakrishnan's integral of the parametrices
`G(-τ)` over `τ > T₀`, read in `L²(E, μ)`, plus the combination `∑_{k < K} c_k A^{-(k + 1)}` of
integer powers with `c_k = (-1) ^ k T₀ ^ (k + 1 - σ) / (k + 1 - σ)`, up to an operator
`L²(E, μ) → H^{s m}(M; E)`.

Such parametrices come from symbols that are elliptic with parameter only for large spectral
parameters, as the weakly parametric resolvent parametrices of a positive elliptic operator of
any order are. For `T₀ = 0` the integer powers drop out
(`TauCeti.IsSectionClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`). This is
the bundle form of
`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add`. -/
theorem IsSectionClassicalElliptic.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (s : ℝ≥0) {K : ℕ} (hsK : s ≤ K) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {s' r' ρ' : ℝ} (hms' : m ≤ s') (hr' : 0 ≤ r') (hρs' : ρ' ≤ s')
    (hρm : ρ' ≤ m) (hsr' : s * m < r') {Λ : Set ℂ} (hΛ : ∀ τ : ℝ, T₀ < τ → -(τ : ℂ) ∈ Λ)
    {G : ℂ → sectionChartSobolevSpace he ψ t ρ hρ b 0 →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b s'}
    {T : ℂ → sectionChartSobolevSpace he ψ t ρ hρ b 0 →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b r'}
    (hGV : ∀ z ∈ Λ, sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P s' 0 ∘L G z -
        z • (sectionChartSobolevInclusion he ψ t ρ hρ b (hm.trans hms') ∘L G z) =
      1 + sectionChartSobolevInclusion he ψ t ρ hρ b hr' ∘L T z) {C : ℝ}
    (hT : ∀ z ∈ Λ, ‖T z‖ ≤ C)
    (hG : ContinuousOn (fun z ↦ sectionChartSobolevInclusion he ψ t ρ hρ b hρs' ∘L G z) Λ) :
    ∃ S : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b (s * m),
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA
          h σ =
        (Real.sin (Real.pi * σ) / Real.pi) • ((∫ τ in Ioi T₀, τ ^ (-(σ : ℝ)) •
          (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (hm.trans hms') ∘L G (-τ) ∘L
            ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm :
              LpSection ℂ V E 2 μ →L[ℂ] _))) +
          ∑ k ∈ Finset.range K, ((-1) ^ k * T₀ ^ ((k : ℝ) + 1 - σ) / ((k : ℝ) + 1 - σ)) •
            (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
              hm).negPow hA h (k + 1)) -
          sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg s.coe_nonneg hm) ∘L
            S := by
  set e₀ := sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
  have hsr : (s : ℝ) * m ≤ r' := hsr'.le
  -- The remainders `R τ`, read in `L²(E, μ)` and in `H^{s m}(M; E)`.
  set R : ℝ → LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b (s * m) :=
    fun τ ↦ sectionChartSobolevInclusion he ψ t ρ hρ b hsr ∘L T (-τ) ∘L
      (e₀.symm : LpSection ℂ V E 2 μ →L[ℂ] _)
  obtain ⟨L, hL⟩ :=
    hPe.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow hA h hpos hP hker s
  refine LinearPMap.exists_negPow_eq_integral_Ioi_add_sum_sub_comp_of_continuousOn hpos hker s hsK
    hσ hσ1 hT₀ _ L hL (R := R) (fun τ hτ f ↦ ?_) ?_
    (C := ‖sectionChartSobolevInclusion he ψ t ρ hρ b hsr‖ *
      (C * ‖(e₀.symm : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b 0)‖))
    fun τ hτ ↦ ?_
  · obtain ⟨hf, hBf⟩ := exists_mem_domain_sectionChartSobolevRealization_sub_smul_eq_add hμ hψ hρψ
      hm hP hms' hr' (hGV (-τ) (hΛ τ hτ)) f
    refine ⟨hf, ?_⟩
    rw [neg_smul, sub_neg_eq_add, ← sectionChartSobolevToLpSection_sectionChartSobolevInclusion he ψ
      t ρ hρ b hμ hψ hρψ (mul_nonneg s.coe_nonneg hm) hsr] at hBf
    exact hBf
  · have hV' := continuousOn_sectionChartSobolevInclusion_comp_of_sub_smul_eq_add hψ hρψ hm hP hms'
      hr' hρs' hρm (by nlinarith [s.coe_nonneg]) hsr' hGV hT hG
    exact ((hV'.comp (by fun_prop : Continuous fun τ : ℝ ↦ -(τ : ℂ)).continuousOn
      fun τ hτ ↦ hΛ τ hτ).clm_comp continuousOn_const).congr fun τ _ ↦
        (ContinuousLinearMap.comp_assoc _ _ _).symm
  · calc _ ≤ ‖sectionChartSobolevInclusion he ψ t ρ hρ b hsr‖ *
          (‖T (-τ)‖ * ‖(e₀.symm : LpSection ℂ V E 2 μ →L[ℂ]
            sectionChartSobolevSpace he ψ t ρ hρ b 0)‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ _ := by gcongr; exact hT _ (hΛ τ hτ)

include hpos in
/-- **Negative powers from right parametrices on the Sobolev scale.** Let
`G z : H⁰(M; E) → H^{s'}(M; E)` be right parametrices of `P - z` with remainders
`T z : H⁰(M; E) → H^{r'}(M; E)`, for `z` in a set `Λ` containing the negative real axis, the
remainders bounded uniformly and the parametrices continuous in `z` as operators into some
`H^ρ(M; E)`, `ρ ≤ m`. Then for `0 < σ < 1` and `s m < r'`, the negative power `A^{-σ}` of the
realization `A` of `P` is Balakrishnan's integral of the parametrices `G(-t)`, read in `L²(E, μ)`,
up to an operator `L²(E, μ) → H^{s m}(M; E)`. -/
theorem IsSectionClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (s : ℝ≥0) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) {s' r' ρ' : ℝ}
    (hms' : m ≤ s') (hr' : 0 ≤ r') (hρs' : ρ' ≤ s') (hρm : ρ' ≤ m) (hsr' : s * m < r')
    {Λ : Set ℂ} (hΛ : ∀ τ : ℝ, 0 < τ → -(τ : ℂ) ∈ Λ)
    {G : ℂ → sectionChartSobolevSpace he ψ t ρ hρ b 0 →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b s'}
    {T : ℂ → sectionChartSobolevSpace he ψ t ρ hρ b 0 →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b r'}
    (hGV : ∀ z ∈ Λ, sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P s' 0 ∘L G z -
        z • (sectionChartSobolevInclusion he ψ t ρ hρ b (hm.trans hms') ∘L G z) =
      1 + sectionChartSobolevInclusion he ψ t ρ hρ b hr' ∘L T z) {C : ℝ}
    (hT : ∀ z ∈ Λ, ‖T z‖ ≤ C)
    (hG : ContinuousOn (fun z ↦ sectionChartSobolevInclusion he ψ t ρ hρ b hρs' ∘L G z) Λ) :
    ∃ S : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b (s * m),
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA
          h σ =
        (Real.sin (Real.pi * σ) / Real.pi) • (∫ τ in Ioi (0 : ℝ), τ ^ (-(σ : ℝ)) •
          (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (hm.trans hms') ∘L G (-τ) ∘L
            ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm :
              LpSection ℂ V E 2 μ →L[ℂ] _))) -
          sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg s.coe_nonneg hm) ∘L
            S := by
  obtain ⟨S, hS⟩ := hPe.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add hA h hpos hP
    hker s (Nat.le_ceil s) hσ hσ1 le_rfl hms' hr' hρs' hρm hsr' hΛ hGV hT hG
  refine ⟨S, hS.trans ?_⟩
  -- For `T₀ = 0` the integer powers drop out.
  congr 2
  exact add_eq_left.2 (LinearPMap.sum_range_zero_rpow_smul_negPow_eq_zero ⌈s⌉₊
    (NNReal.coe_lt_one.2 hσ1))

end TauCeti
