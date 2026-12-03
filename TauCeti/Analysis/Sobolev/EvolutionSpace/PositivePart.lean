/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.UnifTight
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The weak derivative of truncations in a Gelfand triple over `L²`

Let `ι : V →L[ℝ] L²(ν)` be a continuous linear map from a real Banach space into a real `L²`
space, so that `V ↪ L²(ν) ↪ V*` through `ι.gelfandDual`. Let `k ≥ 0`, and suppose that `V` carries
a truncation `P : V → V` compatible with the truncation `f ↦ (f - k)⁺` of `L²(ν)`
(`MeasureTheory.Lp.posPartAbove`), `ι (P w) = (ι w - k)⁺`, which is continuous and does not
increase the norm. The model is `V = H¹₀(Ω)` with its value map `TauCeti.W1p0.valueL` into `L²(Ω)`
and `P = TauCeti.W1p0.posPartAbove`; at the level `k = 0` it is the positive part
`P = TauCeti.W1p0.posPart`.

Let `u ∈ L²(Ω'; V)` be indexed by an open set `Ω'` of a finite-dimensional space, and suppose that
its image in `V*` has a weak derivative `u' ∈ L²(Ω'; V*)` in a direction `v`. This file proves the
chain rule

`∂_v ‖(ι u - k)⁺‖²_{L²(ν)} = 2 u'(P u)` weakly on `Ω'`

(`TauCeti.HasWeakLineDerivOn.norm_posPartAbove_sq_of_gelfandDual`), and its case `k = 0` for the
positive part (`TauCeti.HasWeakLineDerivOn.norm_posPart_sq_of_gelfandDual`). For `Ω' ⊆ ℝ`, `v = 1`
and `V = H¹₀(Ω)` it is the identity `d/dt ‖(u(t) - k)⁺‖² = 2 ⟨u'(t), (u(t) - k)⁺⟩` for
`u ∈ L²(0, T; H¹₀(Ω))` with `u' ∈ L²(0, T; H⁻¹(Ω))`, the truncated counterpart of the energy
identity (`TauCeti.HasWeakLineDerivOn.norm_sq_of_gelfandDual`). Testing a parabolic equation
against `(u - k)⁺` with this identity is how weak maximum principles for parabolic equations are
proved.

## Derivatives tested on a subspace

The chain rule holds more generally when the derivative of `u` is only known against a smaller
space of test functions, as for a parabolic equation with nonzero values on the lateral boundary.
There `u(t)` lies in `V = H¹(Ω)`, the equation is tested against `V₀ = H¹₀(Ω)`, so that
`u' ∈ L²(0, T; H⁻¹(Ω))` pairs only with `H¹₀(Ω)`, and the boundary condition `u ≤ k` on `∂Ω` says
that the truncation `(u(t) - k)⁺` lies in `H¹₀(Ω)`. Abstractly, let `j : V₀ →L[ℝ] V` and
`π : V →L[ℝ] V₀`, such as the inclusion of a closed subspace of a Hilbert space and the orthogonal
projection onto it, and suppose that `j (π (P w)) = P w`, so that `P w` lies in the image of `j`,
whenever `ι (P w) ≤ ι (j w₀)` for some `w₀ ∈ V₀`. For `H¹₀(Ω) ⊆ H¹(Ω)` this is the
fact that a function between `0` and an element of `H¹₀(Ω)` lies in `H¹₀(Ω)`
(`TauCeti.W1p.mem_w1p0Submodule_of_nonneg_of_le`). If the image of `u` in `V₀*` has a weak
derivative `u' ∈ L²(Ω'; V₀*)` and `P (u x)` lies in the image of `j` for almost every `x`, then

`∂_v ‖(ι u - k)⁺‖²_{L²(ν)} = 2 u'(π (P u))` weakly on `Ω'`

(`TauCeti.HasWeakLineDerivOn.norm_posPartAbove_sq_of_gelfandDual_comp`). The case `V₀ = V` is the
chain rule above.

## The argument

Mollify `u` in the variable of `Ω'`: the mollifications `g = ρ ⋆ u` are smooth `V`-valued, and
`ρ ⋆ u'` is the derivative of `ι g` paired through the triple
(`TauCeti.HasWeakLineDerivOn.convolution_eq_apply_fderiv_convolution`). The map
`f ↦ ‖(f - k)⁺‖²` is differentiable on `L²(ν)` with derivative `2 ⟪(f - k)⁺, ·⟫`
(`MeasureTheory.Lp.hasFDerivAt_norm_posPartAbove_sq`), and `(ι g - k)⁺ = ι (P g)`, so the
classical chain rule gives `∂_v ‖(ι g - k)⁺‖² = 2 (ρ ⋆ u')(π (P g))` as soon as `P g` lies in the
image of `j`. It does: `g(x)` is an average of the values of `u` against the probability density
`ρ(x - ·)`, so by Jensen's inequality (`MeasureTheory.Lp.posPartAbove_integral_le`)
`(ι g(x) - k)⁺` lies below the average of the `(ι u - k)⁺ = ι (P u)`, which is the image of an
element of `V₀`. As the kernels shrink, `g → u` in `L²(Ω'; V)`. Since `P` is continuous and does
not increase the norm, Vitali's convergence theorem gives `P g → P u` in `L²(Ω'; V)` as well
(`MeasureTheory.tendsto_eLpNorm_comp_sub_comp_of_tendsto`). Both sides of the mollified chain rule
are bilinear expressions in `P g` and `ρ ⋆ u'`, so they converge in `L¹` on relatively compact
subdomains, and the weak derivative passes to the limit.

## References

* G. Stampacchia, *Le problème de Dirichlet pour les équations elliptiques du second ordre à
  coefficients discontinus*, Ann. Inst. Fourier **15** (1965), for truncation in Sobolev spaces.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.9.2, Theorem 3, whose mollification
  proof of the energy identity is adapted here.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Convolution ContDiff ENNReal NNReal Topology InnerProductSpace

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {v : E}
  {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  {ι : V →L[ℝ] Lp ℝ 2 ν} {j : V₀ →L[ℝ] V} {π : V →L[ℝ] V₀} {P : V → V} {k : ℝ}

omit [CompleteSpace V] in
/-- The squared `L²` norm of `(ι w - k)⁺` is the Gelfand-triple quadratic form at `P w`. -/
private theorem norm_posPartAbove_sq_eq_gelfandDual (hk : 0 ≤ k)
    (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w)) (w : V) :
    ‖Lp.posPartAbove hk (ι w)‖ ^ 2 = (ι.gelfandDual.comp ι) (P w) (P w) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply, hιP,
    real_inner_self_eq_norm_sq]

/-- **The chain rule for a mollified family.** Let `U` be locally integrable with values in `V`,
let its image in `V₀*` have weak derivative `U'` on `Ω'`, and let `ρ` be a smooth compactly
supported kernel with `x - tsupport ρ ⊆ Ω'`. If `g = ρ ⋆ U` has `P (g x)` in the image of `j`, then
`∂_v ‖(ι g - k)⁺‖² = 2 (ρ ⋆ U')(π (P g))` at `x`. -/
private theorem hasLineDerivAt_norm_posPartAbove_sq_convolution (hk : 0 ≤ k)
    (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w)) {U : E → V} {U' : E → StrongDual ℝ V₀}
    (hind : HasWeakLineDerivOn μ Ω (fun y ↦ (ι.comp j).gelfandDual (ι (U y))) U' v)
    (hU : LocallyIntegrable U μ) {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    {x : E} (hx : ∀ y ∈ tsupport ρ, x - y ∈ Ω)
    (hjπ : j (π (P ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x))) =
      P ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x)) :
    HasLineDerivAt ℝ
      (fun y ↦ ‖Lp.posPartAbove hk (ι ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y))‖ ^ 2)
      (2 * (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U') x
        (π (P ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x)))) x v := by
  have hkx := HasWeakLineDerivOn.convolution_eq_apply_fderiv_convolution
    (L := (ι.comp j).gelfandDual.comp ι) hind hU hρ hρc hx
  have hgd : HasFDerivAt (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U)
      (fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x) x :=
    ((hρc.contDiff_convolution_left _ (hρ.of_le (by simp)) hU :
      ContDiff ℝ 1 (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U)).differentiable one_ne_zero
        x).hasFDerivAt
  have hF := (Lp.hasFDerivAt_norm_posPartAbove_sq hk
    (ι ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x))).comp x (ι.hasFDerivAt.comp x hgd)
  rw [hkx]
  convert hF.hasLineDerivAt v using 1
  · rfl
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply, hjπ, hιP,
      smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm]

/-- **The mollified chain rule holds weakly on a subdomain.** Let `U` and `U'` be locally
integrable, let the image of `U` in `V₀*` have weak derivative `U'` on `Ω'`, and let `ρ` be a
normalized bump kernel with `x - tsupport ρ ⊆ Ω'` for every `x ∈ W`. If `P (g x)` lies in the image
of `j` for every `x ∈ W`, where `g = ρ ⋆ U`, then `y ↦ ‖(ι (g y) - k)⁺‖²` has weak derivative
`2 (ρ ⋆ U')(π (P (g y)))` on `W`. -/
private theorem hasWeakLineDerivOn_norm_posPartAbove_sq_convolution (hk : 0 ≤ k)
    (hP : Continuous P)
    (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w)) {U : E → V} {U' : E → StrongDual ℝ V₀}
    (hind : HasWeakLineDerivOn μ Ω (fun y ↦ (ι.comp j).gelfandDual (ι (U y))) U' v)
    (hUloc : LocallyIntegrable U μ) (hU'loc : LocallyIntegrable U' μ) {W : Opens E}
    {ρ : ContDiffBump (0 : E)}
    (hsupp : ∀ x ∈ (W : Set E), ∀ y ∈ tsupport (ρ.normed μ), x - y ∈ Ω)
    (hjπ : ∀ x ∈ (W : Set E),
      j (π (P ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x))) =
        P ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x)) :
    HasWeakLineDerivOn μ W
      (fun y ↦
        ‖Lp.posPartAbove hk (ι ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y))‖ ^ 2)
      (fun y ↦ 2 * (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U') y
        (π (P ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y)))) v := by
  have hgc : Continuous (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) :=
    ρ.hasCompactSupport_normed.continuous_convolution_left _ ρ.continuous_normed hUloc
  have hkc : Continuous (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U') :=
    ρ.hasCompactSupport_normed.continuous_convolution_left _ ρ.continuous_normed hU'loc
  refine hasWeakLineDerivOn_of_hasLineDerivAt ?_ ?_ fun x hx ↦
    hasLineDerivAt_norm_posPartAbove_sq_convolution hk hιP hind hUloc ρ.contDiff_normed
      ρ.hasCompactSupport_normed (hsupp x hx) (hjπ x hx)
  · exact (((Lp.continuous_posPartAbove hk).comp (ι.continuous.comp hgc)).norm.pow 2
      ).locallyIntegrable.locallyIntegrableOn _
  · exact (continuous_const.mul ((ContinuousLinearMap.id ℝ (StrongDual ℝ V₀)).continuous₂.comp
      (hkc.prodMk (π.continuous.comp (hP.comp hgc))))).locallyIntegrable.locallyIntegrableOn _

/-- **Truncations of mollifications stay in the subspace.** If `P (U y)` lies in the image of `j`
for almost every `y`, then so does `P (g x)` for the mollification `g = ρ ⋆ U` and every `x`: by
Jensen's inequality, `ι (P (g x))` lies below `ι (j w₀)`, where `w₀` is the average of the
`π (P (U (x - ·)))` against the probability density `ρ`. -/
private theorem retraction_posPartAbove_convolution_eq (hk : 0 ≤ k) (hP : Continuous P)
    (hPb : ∀ w, ‖P w‖ ≤ ‖w‖) (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w))
    (hPj : ∀ w w₀, ι (P w) ≤ ι (j w₀) → j (π (P w)) = P w) {U : E → V}
    (hU : LocallyIntegrable U μ) (hUj : ∀ᵐ y ∂μ, j (π (P (U y))) = P (U y))
    (ρ : ContDiffBump (0 : E)) (x : E) :
    j (π (P ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x))) =
      P ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x) := by
  -- Integrals against the probability measure `m = ρ μ` are mollifications at `x`.
  set f : E → ℝ≥0 := fun t ↦ (ρ.normed μ t).toNNReal
  have hf (t : E) : (f t : ℝ) = ρ.normed μ t := Real.coe_toNNReal _ (ρ.nonneg_normed t)
  have hfm : Measurable f := ρ.continuous_normed.measurable.real_toNNReal
  set m := μ.withDensity fun t ↦ (f t : ℝ≥0∞)
  have hfi : Integrable (fun t ↦ (f t : ℝ)) μ := by simpa only [hf] using ρ.integrable_normed
  have : IsProbabilityMeasure m := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_coe_eq_integral _ hfi]
    simp only [hf, ρ.integral_normed, ENNReal.ofReal_one]⟩
  have hint {G : E → V} (hG : LocallyIntegrable G μ) : Integrable (fun t ↦ G (x - t)) m := by
    refine (integrable_withDensity_iff_integrable_smul hfm).2 ?_
    simpa only [NNReal.smul_def, hf, ContinuousLinearMap.lsmul_apply] using
      (ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        ρ.continuous_normed hG x).integrable
  have hconv : (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x = ∫ t, U (x - t) ∂m := by
    rw [convolution_lsmul, integral_withDensity_eq_integral_smul hfm]
    simp only [NNReal.smul_def, hf]
  have hPU : LocallyIntegrable (fun y ↦ P (U y)) μ :=
    hU.mono (hP.comp_aestronglyMeasurable hU.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ hPb (U y))
  -- Almost every value `P (U (x - t))` lies in the image of `j`, for `m` as for `μ`.
  have hUj' : ∀ᵐ t ∂m, j (π (P (U (x - t)))) = P (U (x - t)) :=
    (withDensity_absolutelyContinuous μ _).ae_le
      ((quasiMeasurePreserving_sub_left_of_right_invariant μ x).ae hUj)
  refine hPj _ (π (∫ t, P (U (x - t)) ∂m)) ?_
  rw [hιP, hconv, ← ι.integral_comp_comm (hint hU)]
  refine (Lp.posPartAbove_integral_le hk (ι.integrable_comp (hint hU))).trans_eq ?_
  rw [← ContinuousLinearMap.comp_apply j π, ← (j.comp π).integral_comp_comm (hint hPU),
    ← ι.integral_comp_comm
    ((j.comp π).integrable_comp (hint hPU))]
  refine integral_congr_ae ?_
  filter_upwards [hUj'] with t ht
  rw [ContinuousLinearMap.comp_apply, ht, hιP]

/-- **The mollified chain rule passes to the limit on a relatively compact subdomain.** Let `U` and
`U'` be the extensions by zero of `u` and `u'` from `Ω'`, with `P (U y)` in the image of `j` for
almost every `y`. On every open `W` with compact closure in `Ω'`, the mollified chain rules converge
to the chain rule for `u`. -/
private theorem hasWeakLineDerivOn_norm_posPartAbove_sq_of_isCompact_closure (hk : 0 ≤ k)
    (hP : Continuous P) (hPb : ∀ w, ‖P w‖ ≤ ‖w‖) (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w))
    (hPj : ∀ w w₀, ι (P w) ≤ ι (j w₀) → j (π (P w)) = P w) {u : E → V}
    {u' : E → StrongDual ℝ V₀}
    (hU : MemLp ((Ω : Set E).indicator u) 2 μ) (hU' : MemLp ((Ω : Set E).indicator u') 2 μ)
    (hind : HasWeakLineDerivOn μ Ω
      (fun x ↦ (ι.comp j).gelfandDual (ι ((Ω : Set E).indicator u x))) ((Ω : Set E).indicator u') v)
    (hUj : ∀ᵐ y ∂μ, j (π (P ((Ω : Set E).indicator u y))) = P ((Ω : Set E).indicator u y))
    (hPU : MemLp ((Ω : Set E).indicator fun x ↦ P (u x)) 2 μ)
    (hPU_eq : (fun x ↦ P ((Ω : Set E).indicator u x)) = (Ω : Set E).indicator fun x ↦ P (u x))
    (hlim : IntegrableOn (fun x ↦ ‖Lp.posPartAbove hk (ι (u x))‖ ^ 2) Ω μ)
    (hlim' : IntegrableOn (fun x ↦ 2 * u' x (π (P (u x)))) Ω μ) {W : Opens E}
    (hWc : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    HasWeakLineDerivOn μ W (fun x ↦ ‖Lp.posPartAbove hk (ι (u x))‖ ^ 2)
      (fun x ↦ 2 * u' x (π (P (u x)))) v := by
  set U : E → V := (Ω : Set E).indicator u
  set U' : E → StrongDual ℝ V₀ := (Ω : Set E).indicator u'
  have hUloc : LocallyIntegrable U μ := hU.locallyIntegrable one_le_two
  have hU'loc : LocallyIntegrable U' μ := hU'.locallyIntegrable one_le_two
  -- `B ℓ w = ℓ (π w)` pairs `V₀*` with `V`.
  set B : StrongDual ℝ V₀ →L[ℝ] StrongDual ℝ V := (ContinuousLinearMap.compL ℝ V V₀ ℝ).flip π
  have hB (ℓ : StrongDual ℝ V₀) (w : V) : B ℓ w = ℓ (π w) := rfl
  have hWΩ' : (W : Set E) ⊆ Ω := subset_closure.trans hWΩ
  have hWμ : μ (W : Set E) < ⊤ := lt_of_le_of_lt (measure_mono subset_closure)
    hWc.measure_lt_top
  obtain ⟨φ, hφ, hsupp⟩ := ContDiffBump.exists_seq_sub_tsupport_subset (μ := μ) hWc hWΩ
  set g : ℕ → E → V := fun n ↦ (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U
  set g' : ℕ → E → StrongDual ℝ V₀ := fun n ↦
    (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U'
  -- Each mollified family satisfies the chain rule classically on `W`.
  have hweak (n : ℕ) : HasWeakLineDerivOn μ W (fun y ↦ ‖Lp.posPartAbove hk (ι (g n y))‖ ^ 2)
      (fun y ↦ 2 * g' n y (π (P (g n y)))) v :=
    hasWeakLineDerivOn_norm_posPartAbove_sq_convolution hk hP hιP hind hUloc hU'loc (hsupp n)
      fun x _ ↦ retraction_posPartAbove_convolution_eq hk hP hPb hιP hPj hUloc hUj (φ n) x
  -- The mollifications converge in `L²`, and by Vitali so do their truncations.
  have hgLp (n : ℕ) : normedBumpLp ENNReal.ofNat_ne_top (φ n) μ (hU.toLp U) =ᵐ[μ] g n :=
    normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (φ n) hU
  have hg'Lp (n : ℕ) : normedBumpLp ENNReal.ofNat_ne_top (φ n) μ (hU'.toLp U') =ᵐ[μ] g' n :=
    normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (φ n) hU'
  have hg't := tendsto_normedBumpLp (mu := μ) ENNReal.ofNat_ne_top hφ (hU'.toLp U')
  have hgmem (n : ℕ) : MemLp (g n) 2 μ := (Lp.memLp _).ae_eq (hgLp n)
  have hgconv : Tendsto (fun n ↦ eLpNorm (g n - U) 2 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top hφ hU
  have hPgmem (n : ℕ) : MemLp (fun x ↦ P (g n x)) 2 μ :=
    (hgmem n).mono (hP.comp_aestronglyMeasurable (hgmem n).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ hPb (g n x))
  have hPgt : Tendsto (fun n ↦ (hPgmem n).toLp fun x ↦ P (g n x)) atTop
      (𝓝 (hPU.toLp ((Ω : Set E).indicator fun x ↦ P (u x)))) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hPgmem _ hPU).2 ?_
    rw [← hPU_eq]
    exact tendsto_eLpNorm_comp_sub_comp_of_tendsto one_le_two ENNReal.ofNat_ne_top hP hPb hgmem hU
      hgconv
  have hPext := hPU.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  have hext' := hU'.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  -- Both sides of the mollified chain rule are bilinear in `P g` and `g'`, so they converge.
  refine hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
    (hlim.mono_set hWΩ').locallyIntegrableOn (hlim'.mono_set hWΩ').locallyIntegrableOn hweak ?_ ?_
  · simpa only [norm_posPartAbove_sq_eq_gelfandDual hk hιP] using
      tendsto_setLIntegral_enorm_bilin_sub (r := 1) (ι.gelfandDual.comp ι) hWμ hPgt hPgt
        (fun n ↦ (hPgmem n).coeFn_toLp) hPext (fun n ↦ (hPgmem n).coeFn_toLp) hPext
  · refine (tendsto_setLIntegral_enorm_bilin_sub (r := 1) ((2 : ℝ) • B) hWμ hg't hPgt hg'Lp hext'
      (fun n ↦ (hPgmem n).coeFn_toLp) hPext).congr fun n ↦ ?_
    simp [hB]

/-- **The weak chain rule for truncation, with derivatives tested on a subspace.** Let
`ι : V →L[ℝ] L²(ν)`, let `k ≥ 0`, and let `P : V → V` be continuous with `‖P w‖ ≤ ‖w‖` and
`ι (P w) = (ι w - k)⁺`. Let `j : V₀ →L[ℝ] V` and `π : V →L[ℝ] V₀` be such that `P w` lies in the
image of `j`, in the form `j (π (P w)) = P w`, whenever `ι (P w) ≤ ι (j w₀)` for some `w₀`.
Let `u ∈ L²(Ω'; V)`, and suppose that its image in `V₀*` under `V → L²(ν) → V₀*` has weak
derivative `u' ∈ L²(Ω'; V₀*)` in the direction `v` on `Ω'`, and that `P (u x)` lies in the image of
`j` for almost every `x ∈ Ω'`. Then `x ↦ ‖(ι (u x) - k)⁺‖²` has weak derivative
`x ↦ 2 u'(x)(π (P (u x)))` in the direction `v` on `Ω'`. -/
theorem HasWeakLineDerivOn.norm_posPartAbove_sq_of_gelfandDual_comp (hk : 0 ≤ k)
    (hP : Continuous P) (hPb : ∀ w, ‖P w‖ ≤ ‖w‖) (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w))
    (hPj : ∀ w w₀, ι (P w) ≤ ι (j w₀) → j (π (P w)) = P w) {u : E → V}
    {u' : E → StrongDual ℝ V₀}
    (h : HasWeakLineDerivOn μ Ω (fun x ↦ (ι.comp j).gelfandDual (ι (u x))) u' v)
    (hu : MemLp u 2 (μ.restrict Ω)) (hu' : MemLp u' 2 (μ.restrict Ω))
    (huj : ∀ᵐ x ∂μ.restrict Ω, j (π (P (u x))) = P (u x)) :
    HasWeakLineDerivOn μ Ω (fun x ↦ ‖Lp.posPartAbove hk (ι (u x))‖ ^ 2)
      (fun x ↦ 2 * u' x (π (P (u x)))) v := by
  have hΩm : NullMeasurableSet (Ω : Set E) μ := Ω.isOpen.measurableSet.nullMeasurableSet
  have hP0 : P 0 = 0 := norm_le_zero_iff.1 ((hPb 0).trans_eq norm_zero)
  -- Extend `u` and `u'` by zero; the extensions are `L²` on the whole space.
  set U : E → V := (Ω : Set E).indicator u
  set U' : E → StrongDual ℝ V₀ := (Ω : Set E).indicator u'
  have hU : MemLp U 2 μ := (memLp_indicator_iff_restrict (f := u) hΩm).2 hu
  have hU' : MemLp U' 2 μ := (memLp_indicator_iff_restrict (f := u') hΩm).2 hu'
  have hind : HasWeakLineDerivOn μ Ω (fun x ↦ (ι.comp j).gelfandDual (ι (U x))) U' v := by
    have hLU : (fun x ↦ (ι.comp j).gelfandDual (ι (U x))) =
        (Ω : Set E).indicator fun x ↦ (ι.comp j).gelfandDual (ι (u x)) := by
      ext1 x
      by_cases hx : x ∈ (Ω : Set E) <;> simp [U, hx]
    rw [hLU]
    exact h.indicator
  -- Off `Ω` the extension vanishes, so `P ∘ U` lies in the image of `j` almost everywhere.
  have hUj : ∀ᵐ y ∂μ, j (π (P (U y))) = P (U y) := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 huj] with y hy
    by_cases hyΩ : y ∈ (Ω : Set E)
    · simpa [U, hyΩ] using hy hyΩ
    · simp [U, hyΩ, hP0]
  -- `P ∘ u` is square integrable on `Ω`, and `P ∘ U` is its extension by zero.
  have hPu : MemLp (fun x ↦ P (u x)) 2 (μ.restrict Ω) :=
    hu.mono (hP.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ hPb (u x))
  have hPU_eq : (fun x ↦ P (U x)) = (Ω : Set E).indicator fun x ↦ P (u x) := by
    ext1 x
    by_cases hx : x ∈ (Ω : Set E) <;> simp [U, hx, hP0]
  have hPU : MemLp ((Ω : Set E).indicator fun x ↦ P (u x)) 2 μ :=
    (memLp_indicator_iff_restrict hΩm).2 hPu
  -- The limits are integrable on `Ω`; `B ℓ w = ℓ (π w)` pairs `V₀*` with `V`.
  set B : StrongDual ℝ V₀ →L[ℝ] StrongDual ℝ V := (ContinuousLinearMap.compL ℝ V V₀ ℝ).flip π
  have hlim : IntegrableOn (fun x ↦ ‖Lp.posPartAbove hk (ι (u x))‖ ^ 2) Ω μ := by
    have := memLp_one_iff_integrable.1 ((ι.gelfandDual.comp ι).memLp_of_bilin 1 hPu hPu)
    simp only [← norm_posPartAbove_sq_eq_gelfandDual hk hιP] at this
    exact this
  have hlim' : IntegrableOn (fun x ↦ 2 * u' x (π (P (u x)))) Ω μ :=
    (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hu' hPu)).const_mul 2
  rw [hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro W hWc hWΩ
  exact hasWeakLineDerivOn_norm_posPartAbove_sq_of_isCompact_closure hk hP hPb hιP hPj hU hU' hind
    hUj hPU hPU_eq hlim hlim' hWc hWΩ

/-- **The weak chain rule for truncation in a Gelfand triple over `L²`.** Let
`ι : V →L[ℝ] L²(ν)`, let `k ≥ 0`, and let `P : V → V` be continuous with `‖P w‖ ≤ ‖w‖` and
`ι (P w) = (ι w - k)⁺`. Let `u ∈ L²(Ω'; V)`, and suppose that its image in `V*` under
`V → L²(ν) → V*` has weak derivative `u' ∈ L²(Ω'; V*)` in the direction `v` on `Ω'`. Then
`x ↦ ‖(ι (u x) - k)⁺‖²` has weak derivative `x ↦ 2 u'(x)(P (u x))` in the direction `v` on
`Ω'`. -/
theorem HasWeakLineDerivOn.norm_posPartAbove_sq_of_gelfandDual (hk : 0 ≤ k) (hP : Continuous P)
    (hPb : ∀ w, ‖P w‖ ≤ ‖w‖) (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w)) {u : E → V}
    {u' : E → StrongDual ℝ V} (h : HasWeakLineDerivOn μ Ω (fun x ↦ ι.gelfandDual (ι (u x))) u' v)
    (hu : MemLp u 2 (μ.restrict Ω)) (hu' : MemLp u' 2 (μ.restrict Ω)) :
    HasWeakLineDerivOn μ Ω (fun x ↦ ‖Lp.posPartAbove hk (ι (u x))‖ ^ 2)
      (fun x ↦ 2 * u' x (P (u x))) v := by
  simpa using (show HasWeakLineDerivOn μ Ω
      (fun x ↦ (ι.comp (ContinuousLinearMap.id ℝ V)).gelfandDual (ι (u x))) u' v by
    simpa only [ContinuousLinearMap.comp_id] using h).norm_posPartAbove_sq_of_gelfandDual_comp
    (π := ContinuousLinearMap.id ℝ V) hk hP hPb hιP (fun _ _ _ ↦ rfl) hu hu'
    (Eventually.of_forall fun _ ↦ rfl)

/-- **The weak chain rule for the positive part in a Gelfand triple over `L²`.** Let
`ι : V →L[ℝ] L²(ν)`, and let `P : V → V` be continuous with `‖P w‖ ≤ ‖w‖` and `ι (P w) = (ι w)⁺`.
Let `u ∈ L²(Ω'; V)`, and suppose that its image in `V*` under `V → L²(ν) → V*` has weak derivative
`u' ∈ L²(Ω'; V*)` in the direction `v` on `Ω'`. Then `x ↦ ‖(ι (u x))⁺‖²` has weak derivative
`x ↦ 2 u'(x)(P (u x))` in the direction `v` on `Ω'`. -/
theorem HasWeakLineDerivOn.norm_posPart_sq_of_gelfandDual (hP : Continuous P)
    (hPb : ∀ w, ‖P w‖ ≤ ‖w‖) (hιP : ∀ w, ι (P w) = Lp.posPart (ι w)) {u : E → V}
    {u' : E → StrongDual ℝ V} (h : HasWeakLineDerivOn μ Ω (fun x ↦ ι.gelfandDual (ι (u x))) u' v)
    (hu : MemLp u 2 (μ.restrict Ω)) (hu' : MemLp u' 2 (μ.restrict Ω)) :
    HasWeakLineDerivOn μ Ω (fun x ↦ ‖Lp.posPart (ι (u x))‖ ^ 2) (fun x ↦ 2 * u' x (P (u x))) v := by
  simpa only [Lp.posPartAbove_zero] using h.norm_posPartAbove_sq_of_gelfandDual le_rfl hP hPb
    (by simpa only [Lp.posPartAbove_zero]) hu hu'

end TauCeti
