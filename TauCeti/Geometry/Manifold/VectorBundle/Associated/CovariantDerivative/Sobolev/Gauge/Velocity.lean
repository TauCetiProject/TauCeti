/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.CoulombSlice

/-!
# The velocity of the gauge action on Sobolev connections

Let `P → M` be a principal `G`-bundle over a compact manifold, `Θ` a smooth connection form on `P`,
and `dim M < 2 s`. For a smooth section `ξ` of `ad P` and a smooth `ad P`-valued one-form `η`, the
curve `t ↦ Φ_{exp (t ξ)}^* (Θ + η)` of gauge transforms of `Θ + η` starts with the velocity
`d_{Θ + η} ξ = d_Θ ξ + [η, ξ]`
(`TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection_adCovariantDeriv_add`). This file proves
it for the topology of the Sobolev space `H^s(T^*M ⊗ ad P)`, in which the space of connections of
class `H^s` is modelled.

The bracket `a ↦ -[a, ξ]` with a smooth section `ξ` is a continuous linear map of
`H^s(T^*M ⊗ ad P)`. If `ξ` is parallel for `Θ`, then `-d_{Θ + η} ξ = -[η, ξ]`, and this map is the
infinitesimal action of `ξ` on the connections `Θ + a`. In general the infinitesimal action is the
affine map `a ↦ -d_Θ ξ - [a, ξ]`, of which `a ↦ -[a, ξ]` is the linear part.

## Main definitions

* `TauCeti.AssociatedBundle.sobolevInfinitesimalAction`: the map `a ↦ -[a, ξ]` on `H^s`, which is
  the infinitesimal action of `ξ` on connections if `ξ` is parallel.

## Main results

* `TauCeti.AssociatedBundle.hasDerivAt_ofContMDiffSection_expGaugeTransform_smul`: the velocity of
  the gauge action in `H^s`.
* `TauCeti.AssociatedBundle.sobolevInfinitesimalAction_ofContMDiffSection_of_parallel`: for parallel
  `ξ`, the map `a ↦ -[a, ξ]` extends the infinitesimal action `η ↦ -d_{Θ + η} ξ`.
* `TauCeti.AssociatedBundle.sobolevInfinitesimalAction_inclusion`: the map `a ↦ -[a, ξ]` does not
  depend on the order of the Sobolev space.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (the action of gauge transformations on Sobolev spaces of connections).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

-- Instance search does not find the operator norm on bilinear maps inside the space of trilinear
-- maps in which `oneFormAction` takes values.
attribute [local instance] CovariantDerivative.instNormedAddCommGroupBilinearCLM
  CovariantDerivative.instNormedSpaceBilinearCLM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, E)]
  {ι : Type*} [Fintype ι]
  (B : SquareChartPartition ι 𝓘(ℝ, E) ((E →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x)) {s : ℝ}

/-- **The velocity of the gauge action on connections of class `H^s`.** Let `dim M < 2 s`. The curve
`t ↦ Φ_{exp (t ξ)}^* (Θ + η) - Θ` in `H^s(T^*M ⊗ ad P)` has the derivative `d_{Θ + η} ξ` at `t = 0`,
for smooth `ξ` and `η`. -/
theorem hasDerivAt_ofContMDiffSection_expGaugeTransform_smul (hs : finrank ℝ E < 2 * s)
    (ξ : adTensorialForms G P 𝓘(ℝ, E) IG 0) (η : adTensorialForms G P 𝓘(ℝ, E) IG 1) :
    HasDerivAt (fun t : ℝ ↦ B.ofContMDiffSection s
        (adTensorialOneFormsEquivSection (expGaugeTransform hΘ (t • ξ) η)))
      (B.ofContMDiffSection s (adTensorialOneFormsEquivSection (adCovariantDeriv hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ξ))) 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  -- An auxiliary partition for the sections of `ad(P)`.
  obtain ⟨n, ⟨A⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, E)) (F := AdjointModule IG G →L[ℝ] ℝ)
    (V := fun x : M ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  have h := (covariantDerivative (F := AdjointModule IG G) Θ).hasDerivAt_sobolevGaugeExp_smul A B
    (oneFormAction 𝓘(ℝ, E) IG P (AdjointModule IG G)) hs
    (A.ofContMDiffSection (s + 1) (adTensorialZeroFormsEquivSection ξ))
    (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) 0
  rw [zero_smul, CovariantDerivative.sobolevGaugeExp_zero,
    CovariantDerivative.sobolevCovariantDerivativeAddCLM_ofContMDiffSection,
    smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ,
    ← adTensorialOneFormsEquivSection_adCovariantDeriv_add hβ hΘ] at h
  refine h.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  beta_reduce
  rw [← sobolevGaugeExp_ofContMDiffSection_eq_expGaugeTransform A B hΘ hs,
    LinearEquiv.map_smul, LinearMap.map_smul]

/-- **The bracket `a ↦ -[a, ξ]` on one-forms of class `H^s`**, for a smooth section `ξ` of `ad(P)`
and `dim M < 2 s`, as a continuous linear map of `H^s(T^*M ⊗ ad P)`. If `ξ` is parallel for `Θ`,
then it extends the map `η ↦ -d_{Θ + η} ξ`
(`TauCeti.AssociatedBundle.sobolevInfinitesimalAction_ofContMDiffSection_of_parallel`), the
infinitesimal action of `ξ` on the connections `Θ + η`. For other `ξ` it is only the linear part of
that action, which is the affine map `η ↦ -d_Θ ξ - [η, ξ]`. -/
def sobolevInfinitesimalAction (hs : finrank ℝ E < 2 * s) (ξ : adTensorialForms G P 𝓘(ℝ, E) IG 0) :
    B.sobolevSpace s →L[ℝ] B.sobolevSpace s :=
  -- An auxiliary partition for the sections of `ad(P)`.
  let A := (exists_squareChartPartition (I := 𝓘(ℝ, E)) (F := AdjointModule IG G →L[ℝ] ℝ)
    (V := fun x : M ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)).choose_spec.some
  let bracket :=
    (B.sobolevBilinOfFinrankLtTwoMulL A B (oneFormAction 𝓘(ℝ, E) IG P (AdjointModule IG G)) hs).flip
      (A.ofContMDiffSection s (adTensorialZeroFormsEquivSection ξ));
  -bracket

omit [IG.Boundaryless] in
/-- On smooth one-forms, `sobolevInfinitesimalAction B hs ξ` is `η ↦ -[η, ξ]`. -/
@[simp]
theorem sobolevInfinitesimalAction_ofContMDiffSection (hs : finrank ℝ E < 2 * s)
    (ξ : adTensorialForms G P 𝓘(ℝ, E) IG 0) (η : adTensorialForms G P 𝓘(ℝ, E) IG 1) :
    sobolevInfinitesimalAction B hs ξ
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
      -B.ofContMDiffSection s (((oneFormAction 𝓘(ℝ, E) IG P (AdjointModule IG G)).clmApply
        (adTensorialOneFormsEquivSection η)).clmApply (adTensorialZeroFormsEquivSection ξ)) := by
  rw [sobolevInfinitesimalAction, neg_apply, ContinuousLinearMap.flip_apply,
    SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection]

omit [IG.Boundaryless] in
/-- The map `a ↦ -[a, ξ]` commutes with lowering the order of the Sobolev space. -/
@[simp]
theorem sobolevInfinitesimalAction_inclusion {r : ℝ} (hr : finrank ℝ E < 2 * r) (hrs : r ≤ s)
    (ξ : adTensorialForms G P 𝓘(ℝ, E) IG 0) (a : B.sobolevSpace s) :
    sobolevInfinitesimalAction B hr ξ (B.inclusion hrs a) =
      B.inclusion hrs (sobolevInfinitesimalAction B (hr.trans_le (by linarith)) ξ a) := by
  simp only [sobolevInfinitesimalAction, neg_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.map_neg,
    SquareChartPartition.inclusion_sobolevBilinOfFinrankLtTwoMulL _ _ _ _ hr,
    SquareChartPartition.inclusion_ofContMDiffSection]

omit [IG.Boundaryless] in
/-- The map `a ↦ -[a, ξ]` on `H^s` is additive in the section `ξ`. -/
@[simp]
theorem sobolevInfinitesimalAction_add (hs : finrank ℝ E < 2 * s)
    (ξ ξ' : adTensorialForms G P 𝓘(ℝ, E) IG 0) :
    sobolevInfinitesimalAction B hs (ξ + ξ') =
      sobolevInfinitesimalAction B hs ξ + sobolevInfinitesimalAction B hs ξ' := by
  simp only [sobolevInfinitesimalAction, LinearEquiv.map_add, LinearMap.map_add,
    ContinuousLinearMap.map_add, neg_add]

omit [IG.Boundaryless] in
/-- The map `a ↦ -[a, ξ]` on `H^s` is homogeneous in the section `ξ`. -/
@[simp]
theorem sobolevInfinitesimalAction_smul (hs : finrank ℝ E < 2 * s) (c : ℝ)
    (ξ : adTensorialForms G P 𝓘(ℝ, E) IG 0) :
    sobolevInfinitesimalAction B hs (c • ξ) = c • sobolevInfinitesimalAction B hs ξ := by
  simp only [sobolevInfinitesimalAction, LinearEquiv.map_smul, LinearMap.map_smul,
    ContinuousLinearMap.map_smul, smul_neg]

omit [IG.Boundaryless] in
/-- The map `a ↦ -[a, ξ]` on `H^s` vanishes for the zero section `ξ = 0`. -/
@[simp]
theorem sobolevInfinitesimalAction_zero (hs : finrank ℝ E < 2 * s) :
    sobolevInfinitesimalAction B hs (0 : adTensorialForms G P 𝓘(ℝ, E) IG 0) = 0 := by
  simp only [sobolevInfinitesimalAction, LinearEquiv.map_zero, LinearMap.map_zero,
    ContinuousLinearMap.map_zero, neg_zero]

omit [IG.Boundaryless] in
/-- The map `a ↦ -[a, ξ]` on `H^s` changes sign with the section `ξ`. -/
@[simp]
theorem sobolevInfinitesimalAction_neg (hs : finrank ℝ E < 2 * s)
    (ξ : adTensorialForms G P 𝓘(ℝ, E) IG 0) :
    sobolevInfinitesimalAction B hs (-ξ) = -sobolevInfinitesimalAction B hs ξ := by
  rw [← neg_one_smul ℝ ξ, sobolevInfinitesimalAction_smul,
    neg_one_smul ℝ (sobolevInfinitesimalAction B hs ξ)]

/-- For a parallel section `ξ` of `ad(P)`, the map `a ↦ -[a, ξ]` on `H^s` extends the infinitesimal
action `η ↦ -d_{Θ + η} ξ` of `ξ` on the smooth connections `Θ + η`. -/
theorem sobolevInfinitesimalAction_ofContMDiffSection_of_parallel (hs : finrank ℝ E < 2 * s)
    {ξ : adTensorialForms G P 𝓘(ℝ, E) IG 0} (hξ : adCovariantDeriv hβ hΘ ξ = 0)
    (η : adTensorialForms G P 𝓘(ℝ, E) IG 1) :
    sobolevInfinitesimalAction B hs ξ
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection (-adCovariantDeriv hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ξ)) := by
  have hneg (ζ : adTensorialForms G P 𝓘(ℝ, E) IG 1) :
      adTensorialOneFormsEquivSection (-ζ) = -adTensorialOneFormsEquivSection ζ :=
    adTensorialOneFormsEquivSection.toLinearMap.map_neg ζ
  rw [sobolevInfinitesimalAction_ofContMDiffSection, hneg, LinearMap.map_neg,
    adTensorialOneFormsEquivSection_adCovariantDeriv_add hβ hΘ, hξ, LinearEquiv.map_zero, zero_add]

end TauCeti.AssociatedBundle
