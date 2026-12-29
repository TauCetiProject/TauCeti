/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge.OneForm
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.Transform
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.CoulombSlice
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.SectionTopology

/-!
# Smooth gauge transformations of the connections of class `H^s`

Let `P → M` be a principal `G`-bundle over a compact manifold and `Θ` a smooth connection form on
`P`. The connections of class `H^s` on `P` are the `Θ + a` for `a ∈ H^s(T*M ⊗ ad P)`. The group `𝒢`
of smooth gauge transformations of `P` acts on smooth connection forms by `u • A = Φ_{u⁻¹}^* A`,
where `Φ_u(y) = y · u(y)`. This file extends the action to the connections of class `H^s`, for
every real `s`.

On a smooth tensorial one-form `η` the transform `u • (Θ + η) - Θ`
(`TauCeti.AssociatedBundle.gaugeTransform`) is `Ad(u) η + (u • Θ - Θ)`
(`TauCeti.AssociatedBundle.gaugeTransform_eq_gaugePullback_inv_add`). In terms of sections of
`T*M ⊗ ad P` the linear part is composition with the gauge action on `ad P`, a smooth bundle map
(`TauCeti.AssociatedBundle.gaugeActionOneForm`), so it acts on `H^s(T*M ⊗ ad P)`, and the second
term is smooth. This
gives an affine homeomorphism of `H^s(T*M ⊗ ad P)` for each `u`
(`TauCeti.AssociatedBundle.sobolevGaugeTransform`), and by density of the smooth one-forms a
homomorphism from `𝒢` to the group of homeomorphisms
(`TauCeti.AssociatedBundle.sobolevGaugeHomeomorph`).

For `dim M < 2 s` the exponential action `CovariantDerivative.sobolevGaugeExp` of a smooth section
`ξ` of `ad P` is the action of `(exp ξ)⁻¹`
(`TauCeti.AssociatedBundle.sobolevGaugeExp_ofContMDiffSection_eq_sobolevGaugeTransform`).

## Main definitions

* `TauCeti.AssociatedBundle.sobolevGaugeTransform`: the tensorial one-form `u • (Θ + η) - Θ` for `η`
  of class `H^s`.
* `TauCeti.AssociatedBundle.sobolevGaugeHomeomorph`: the action of the gauge group on `H^s` by
  homeomorphisms.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (gauge transformations acting on Sobolev spaces of connections).
-/

public section

noncomputable section

open Bundle Filter FiberBundle Module MulOpposite TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

section OneForm

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold IB ∞ M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]

/-- The gauge action of `u` on `ad P`-valued one-forms corresponds to the pullback of tensorial
one-forms along `Φ_{u⁻¹}`. -/
theorem clmApply_gaugeActionOneForm_adTensorialOneFormsEquivSection (u : gaugeGroup G P IB IG)
    (η : adTensorialForms G P IB IG 1) :
    (gaugeActionOneForm (AdjointModule IG G) u).clmApply (adTensorialOneFormsEquivSection η) =
      adTensorialOneFormsEquivSection (gaugePullback u⁻¹ η) := by
  refine ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun X ↦ ?_
  exact (clmApply_gaugeActionOneForm_apply_apply u _ x X).trans
    (adTensorialOneFormsEquivSection_gaugePullback_inv u η x X).symm

end OneForm

section Sobolev

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, E)]
  {Θ : SmoothForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
  (B : SquareChartPartition κ 𝓘(ℝ, E) ((E →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x)) (s : ℝ)

/-- **The gauge transform of a connection of class `H^s`**: for `a ∈ H^s(T*M ⊗ ad P)` and a smooth
gauge transformation `u`, the element `u • (Θ + a) - Θ = ρ(u) ∘ a + (u • Θ - Θ)` of
`H^s(T*M ⊗ ad P)`. On smooth `a` it is `TauCeti.AssociatedBundle.gaugeTransform`
(`TauCeti.AssociatedBundle.sobolevGaugeTransform_ofContMDiffSection`). -/
def sobolevGaugeTransform (u : gaugeGroup G P 𝓘(ℝ, E) IG) (a : B.sobolevSpace s) :
    B.sobolevSpace s :=
  B.sobolevMapCLM B (gaugeActionOneForm (AdjointModule IG G) u).contMDiff s a +
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection (gaugeTransform hΘ u 0))

/-- On smooth one-forms `sobolevGaugeTransform` is the gauge action on connection forms. -/
@[simp]
theorem sobolevGaugeTransform_ofContMDiffSection (u : gaugeGroup G P 𝓘(ℝ, E) IG)
    (η : adTensorialForms G P 𝓘(ℝ, E) IG 1) :
    sobolevGaugeTransform hΘ B s u
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection (gaugeTransform hΘ u η)) := by
  rw [sobolevGaugeTransform, SquareChartPartition.sobolevMapCLM_ofContMDiffSection,
    gaugeTransform_eq_gaugePullback_inv_add hΘ u η, LinearEquiv.map_add, LinearMap.map_add]
  refine congrArg (fun σ ↦ B.ofContMDiffSection s σ + _) ?_
  exact clmApply_gaugeActionOneForm_adTensorialOneFormsEquivSection u η

/-- For `u` in the stabilizer of `Θ` the gauge transform `a ↦ u • (Θ + a) - Θ` is linear: it is the
gauge action `ρ(u) ∘ a` on one-forms. -/
theorem sobolevGaugeTransform_eq_sobolevMapCLM {u : gaugeGroup G P 𝓘(ℝ, E) IG}
    (hu : u ∈ gaugeStabilizer Θ) (a : B.sobolevSpace s) :
    sobolevGaugeTransform hΘ B s u a =
      B.sobolevMapCLM B (gaugeActionOneForm (AdjointModule IG G) u).contMDiff s a := by
  rw [sobolevGaugeTransform, (gaugeTransform_zero_eq_zero_iff hΘ).2 hu, LinearEquiv.map_zero,
    LinearMap.map_zero, add_zero]

/-- A smooth gauge transformation acts continuously on the connections of class `H^s`. -/
theorem continuous_sobolevGaugeTransform (u : gaugeGroup G P 𝓘(ℝ, E) IG) :
    Continuous (sobolevGaugeTransform hΘ B s u) :=
  (ContinuousLinearMap.continuous _).add continuous_const

/-- The unit of the gauge group acts trivially. -/
@[simp]
theorem sobolevGaugeTransform_one (a : B.sobolevSpace s) :
    sobolevGaugeTransform hΘ B s 1 a = a :=
  congrFun ((denseRange_ofContMDiffSection_adTensorialOneFormsEquivSection B s).equalizer
    (continuous_sobolevGaugeTransform hΘ B s 1) continuous_id (funext fun η ↦ by simp)) a

/-- `sobolevGaugeTransform` is a left action of the gauge group. -/
theorem sobolevGaugeTransform_mul (u v : gaugeGroup G P 𝓘(ℝ, E) IG) (a : B.sobolevSpace s) :
    sobolevGaugeTransform hΘ B s (u * v) a =
      sobolevGaugeTransform hΘ B s u (sobolevGaugeTransform hΘ B s v a) :=
  congrFun ((denseRange_ofContMDiffSection_adTensorialOneFormsEquivSection B s).equalizer
    (continuous_sobolevGaugeTransform hΘ B s (u * v))
    ((continuous_sobolevGaugeTransform hΘ B s u).comp (continuous_sobolevGaugeTransform hΘ B s v))
    (funext fun η ↦ by simp [gaugeTransform_mul])) a

/-- **The gauge group acts on the connections of class `H^s` by homeomorphisms**: the homomorphism
which sends a smooth gauge transformation `u` to `a ↦ u • (Θ + a) - Θ`. -/
def sobolevGaugeHomeomorph :
    gaugeGroup G P 𝓘(ℝ, E) IG →* (B.sobolevSpace s ≃ₜ B.sobolevSpace s) where
  toFun u :=
    { toFun := sobolevGaugeTransform hΘ B s u
      invFun := sobolevGaugeTransform hΘ B s u⁻¹
      left_inv a := by rw [← sobolevGaugeTransform_mul, inv_mul_cancel, sobolevGaugeTransform_one]
      right_inv a := by rw [← sobolevGaugeTransform_mul, mul_inv_cancel, sobolevGaugeTransform_one]
      continuous_toFun := continuous_sobolevGaugeTransform hΘ B s u
      continuous_invFun := continuous_sobolevGaugeTransform hΘ B s u⁻¹ }
  map_one' := Homeomorph.ext (sobolevGaugeTransform_one hΘ B s)
  map_mul' u v := Homeomorph.ext (sobolevGaugeTransform_mul hΘ B s u v)

/-- The homeomorphism of `u` is `sobolevGaugeTransform`. -/
@[simp]
theorem sobolevGaugeHomeomorph_apply (u : gaugeGroup G P 𝓘(ℝ, E) IG) (a : B.sobolevSpace s) :
    sobolevGaugeHomeomorph hΘ B s u a = sobolevGaugeTransform hΘ B s u a :=
  (rfl)

/-- **The exponential of a smooth section is a smooth gauge transformation.** For a smooth section
`ξ` of the adjoint bundle, given by its equivariant form on the total space of `P`, the exponential
`exp(ξ) · a` on one-forms `a` of class `H^s`, `dim M < 2 s`, is the action of the inverse of the
gauge function `exp ξ`. -/
theorem sobolevGaugeExp_ofContMDiffSection_eq_sobolevGaugeTransform [IG.Boundaryless]
    (A : SquareChartPartition ι 𝓘(ℝ, E) (AdjointModule IG G →L[ℝ] ℝ)
      (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    {s : ℝ} (hs : finrank ℝ E < 2 * s) (ξ : adTensorialForms G P 𝓘(ℝ, E) IG 0)
    (a : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
        (oneFormAction 𝓘(ℝ, E) IG P (AdjointModule IG G)) hs
        (A.ofContMDiffSection (s + 1) (adTensorialZeroFormsEquivSection ξ)) a =
      sobolevGaugeTransform hΘ B s
        (⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 ξ.property)⟩ :
          gaugeGroup G P 𝓘(ℝ, E) IG)⁻¹ a := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  refine congrFun ((denseRange_ofContMDiffSection_adTensorialOneFormsEquivSection B s).equalizer
    (((covariantDerivative (F := AdjointModule IG G) Θ).contDiff_sobolevGaugeExp A B
      (oneFormAction 𝓘(ℝ, E) IG P (AdjointModule IG G)) hs (n := 0)).continuous.comp
        (Continuous.prodMk_right _)) (continuous_sobolevGaugeTransform hΘ B s _)
    (funext fun η ↦ ?_)) a
  refine (sobolevGaugeExp_ofContMDiffSection_eq_expGaugeTransform A B hΘ hs ξ η).trans
    (congrArg (fun ζ ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ)) ?_ |>.trans
      (sobolevGaugeTransform_ofContMDiffSection hΘ B s _ η).symm)
  refine Subtype.ext (add_right_injective Θ ?_)
  exact (add_coe_expGaugeTransform_eq_inv_smul hΘ ξ η).trans (add_coe_gaugeTransform hΘ _ η).symm

end Sobolev

end TauCeti.AssociatedBundle
