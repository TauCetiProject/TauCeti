/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.CoulombSlice
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Topology.DenseRange

/-!
# Smooth gauge transformations of the connections of class `H^s`

Let `P → M` be a principal `G`-bundle over a compact manifold and `Θ` a smooth connection form on
`P`. The connections of class `H^s` on `P` are the `Θ + a` for `a ∈ H^s(T*M ⊗ ad P)`. The group `𝒢`
of smooth gauge transformations of `P` acts on smooth connection forms by `u • A = Φ_{u⁻¹}^* A`,
where `Φ_u(y) = y · u(y)`. This file extends the action to the connections of class `H^s`, for
every real `s`.

On a smooth tensorial one-form `η` the transform `u • (Θ + η) - Θ` is
`Ad(u) η + (u • Θ - Θ)` (`TauCeti.AssociatedBundle.gaugeTransform_eq_gaugePullback_inv_add`). In
terms of sections of `T*M ⊗ ad P` the linear part is composition with the gauge action
on `ad P`, a smooth bundle map, so it acts on `H^s(T*M ⊗ ad P)`, and the second term is smooth. This
gives an affine homeomorphism of `H^s(T*M ⊗ ad P)` for each `u`
(`TauCeti.AssociatedBundle.sobolevGaugeTransform`), and by density of the smooth one-forms a
homomorphism from `𝒢` to the group of homeomorphisms
(`TauCeti.AssociatedBundle.sobolevGaugeHomeomorph`).

For `dim M < 2 s` the exponential action `CovariantDerivative.sobolevGaugeExp` of a smooth section
`ξ` of `ad P` is the action of `(exp ξ)⁻¹`
(`TauCeti.AssociatedBundle.sobolevGaugeExp_ofContMDiffSection_eq_sobolevGaugeTransform`).

## Main definitions

* `TauCeti.AssociatedBundle.gaugeActionOneForm`: the action `a ↦ ρ(u) ∘ a` of a gauge transformation
  on one-forms with values in an associated bundle, as a smooth bundle map.
* `TauCeti.AssociatedBundle.gaugeTransform`: the tensorial one-form `u • (Θ + η) - Θ`.
* `TauCeti.AssociatedBundle.sobolevGaugeTransform`: the same for `η` of class `H^s`.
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

section Smooth

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F] [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) IB]

variable (F) in
/-- **The gauge action on one-forms with values in an associated bundle**, `a ↦ ρ(u) ∘ a`, as a
smooth section of the bundle of endomorphisms of `Hom(TB, P ×_G F)`. -/
def gaugeActionOneForm (u : gaugeGroup G P IB IG) :
    Cₛ^∞⟮IB; (EB →L[ℝ] F) →L[ℝ] EB →L[ℝ] F,
      fun x : B ↦ (TangentSpace IB x →L[ℝ] AssociatedBundle G P F x) →L[ℝ]
        TangentSpace IB x →L[ℝ] AssociatedBundle G P F x⟯ where
  toFun x := (gaugeAction ℝ F x u : AssociatedBundle G P F x →L[ℝ]
    AssociatedBundle G P F x).postcomp (TangentSpace IB x)
  contMDiff_toFun := by
    intro x
    let eT := trivializationAt EB (TangentSpace IB) x
    let eF := trivializationAt F (AssociatedBundle G P F) x
    let eH := eT.continuousLinearMap (RingHom.id ℝ) eF
    have ho : IsOpen (eT.baseSet ∩ eF.baseSet) := eT.open_baseSet.inter eF.open_baseSet
    have hx : x ∈ eT.baseSet ∩ eF.baseSet :=
      ⟨mem_baseSet_trivializationAt _ _ x, mem_baseSet_trivializationAt _ _ x⟩
    refine ContMDiffOn.contMDiffAt ?_ (ho.mem_nhds hx)
    -- Test the operator on a local frame of `Hom(TB, P ×_G F)`, and its values on one of `TB`.
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (e := eH) (e' := eH)
      (Module.finBasis ℝ (EB →L[ℝ] F)) contMDiffOn_id (fun y hy ↦ ⟨hy, hy⟩) fun i ↦ ?_
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (e := eT) (e' := eF)
      (Module.finBasis ℝ EB) contMDiffOn_id (fun y hy ↦ hy) fun j y hy ↦ ?_
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.associatedBundleGaugeAction u ?_)
    have h₁ := (eH.contMDiffOn_localFrame_baseSet (I := IB) (n := ∞)
      (Module.finBasis ℝ (EB →L[ℝ] F)) i).contMDiffAt (eH.open_baseSet.mem_nhds hy)
    have h₂ := (eT.contMDiffOn_localFrame_baseSet (I := IB) (n := ∞)
      (Module.finBasis ℝ EB) j).contMDiffAt (eT.open_baseSet.mem_nhds hy.1)
    exact h₁.clm_bundle_apply h₂

/-- The gauge action on one-forms is composition with the gauge action on values. -/
@[simp]
theorem gaugeActionOneForm_apply_apply (u : gaugeGroup G P IB IG) (x : B)
    (a : TangentSpace IB x →L[ℝ] AssociatedBundle G P F x) (X : TangentSpace IB x) :
    gaugeActionOneForm F u x a X = gaugeAction ℝ F x u (a X) :=
  (rfl)

end Smooth

section Forms

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The gauge transform of a smooth connection, relative to `Θ`.** For the left action
`u • φ = Φ_{u⁻¹}^* φ` of the gauge group on forms, this is the tensorial one-form
`u • (Θ + η) - Θ`. -/
def gaugeTransform (hΘ : IsConnectionForm Θ) (u : gaugeGroup G P IB IG)
    (η : adTensorialForms G P IB IG 1) : adTensorialForms G P IB IG 1 :=
  ⟨u • (Θ + η.val) - Θ, mem_adTensorialForms.2
    ((mem_connectionForms_iff.1 ((connectionForms G P IB IG).smul_mem u (mem_connectionForms_iff.2
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property))))).isAdTensorialForm_sub hΘ)⟩

/-- The one-form underlying `gaugeTransform hΘ u η` is `u • (Θ + η) - Θ`. -/
@[simp]
theorem coe_gaugeTransform (hΘ : IsConnectionForm Θ) (u : gaugeGroup G P IB IG)
    (η : adTensorialForms G P IB IG 1) :
    (gaugeTransform hΘ u η).val = u • (Θ + η.val) - Θ :=
  (rfl)

/-- The connection form `Θ + gaugeTransform hΘ u η` is the gauge transform `u • (Θ + η)`. -/
theorem add_coe_gaugeTransform (hΘ : IsConnectionForm Θ) (u : gaugeGroup G P IB IG)
    (η : adTensorialForms G P IB IG 1) :
    Θ + (gaugeTransform hΘ u η).val = u • (Θ + η.val) := by
  rw [coe_gaugeTransform, add_sub_cancel]

/-- The gauge transform is affine: `u • (Θ + η) - Θ` is the sum of the linear part `Φ_{u⁻¹}^* η` and
of `u • Θ - Θ`. -/
theorem gaugeTransform_eq_gaugePullback_inv_add (hΘ : IsConnectionForm Θ) (u : gaugeGroup G P IB IG)
    (η : adTensorialForms G P IB IG 1) :
    gaugeTransform hΘ u η = gaugePullback u⁻¹ η + gaugeTransform hΘ u 0 := by
  refine Subtype.ext ?_
  rw [Submodule.coe_add, coe_gaugeTransform, coe_gaugeTransform, coe_gaugePullback,
    ← gaugeGroup_smul_def, smul_add, ZeroMemClass.coe_zero, add_zero]
  abel

/-- The unit of the gauge group acts trivially. -/
@[simp]
theorem gaugeTransform_one (hΘ : IsConnectionForm Θ) (η : adTensorialForms G P IB IG 1) :
    gaugeTransform hΘ 1 η = η :=
  Subtype.ext (by rw [coe_gaugeTransform, one_smul, add_sub_cancel_left])

/-- The gauge transform is a left action of the gauge group. -/
theorem gaugeTransform_mul (hΘ : IsConnectionForm Θ) (u v : gaugeGroup G P IB IG)
    (η : adTensorialForms G P IB IG 1) :
    gaugeTransform hΘ (u * v) η = gaugeTransform hΘ u (gaugeTransform hΘ v η) :=
  Subtype.ext (by
    rw [coe_gaugeTransform, coe_gaugeTransform hΘ u, add_coe_gaugeTransform, mul_smul])

/-- **Pullback of tensorial one-forms and the gauge action.** The section of `Hom(TB, ad P)`
corresponding to `Φ_{u⁻¹}^* η` is that of `η` composed with the gauge action of `u` on `ad P`. -/
theorem adTensorialOneFormsEquivSection_gaugePullback_inv [FiniteDimensional ℝ EG]
    (u : gaugeGroup G P IB IG) (η : adTensorialForms G P IB IG 1) (x : B) (X : TangentSpace IB x) :
    adTensorialOneFormsEquivSection (gaugePullback u⁻¹ η) x X =
      gaugeAction ℝ (AdjointModule IG G) x u (adTensorialOneFormsEquivSection η x X) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  obtain ⟨p⟩ := this x
  set y := ManifoldTotalSpace.homeomorph G P ⟨x, p⟩ with hy
  have hx : ManifoldTotalSpace.proj G P y = x := by rw [hy, ManifoldTotalSpace.proj_homeomorph]
  have hsurj (x' : B) (h : ManifoldTotalSpace.proj G P y = x') (X' : TangentSpace IB x') :
      ∃ w, mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) y w = X' := by
    subst h
    exact (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv (by simp) y X'
  obtain ⟨w, rfl⟩ := hsurj x hx X
  have hΦ := contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup (u⁻¹).property)
  -- The gauge transformation `y ↦ y · u(y)⁻¹` covers the identity of the base.
  have hπ := mfderiv_comp_apply y (ManifoldTotalSpace.mdifferentiableAt_proj (IB := IB) (IF := IG)
    (gaugeMap ((u⁻¹ : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) y))
      ((hΦ y).mdifferentiableAt (by simp)) w
  rw [show ManifoldTotalSpace.proj G P ∘ gaugeMap ((u⁻¹ : gaugeGroup G P IB IG) :
    ManifoldTotalSpace G P → G) = ManifoldTotalSpace.proj G P from funext (proj_gaugeMap _)] at hπ
  rw [adTensorialOneFormsEquivSection_apply_mfderiv_of_eq _ p hy,
    adTensorialOneFormsEquivSection_apply_mfderiv_of_eq _ p hy, gaugeAction_mk, ← hy,
    coe_gaugePullback, SmoothForm.mpullback_apply_one]
  refine Eq.trans ?_ (congrArg (mk G p) (AdjointModule.smul_of (I := IG)
    ((u : ManifoldTotalSpace G P → G) y) (η.val.val y ![w])).symm)
  refine congrArg (fun X ↦ mk G p (AdjointModule.of (I := IG) (G := G) X)) ?_
  refine ((mem_adTensorialForms.1 η.property).apply_eq_adjointContinuousLinearMap_apply
    ((u : ManifoldTotalSpace G P → G) y)⁻¹ ?_ ![w] _ ?_).trans (by rw [inv_inv])
  · rw [gaugeMap_apply]; rfl
  · intro i
    rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one]
    exact hπ.symm

end Forms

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
  refine ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun X ↦ ?_
  refine (DFunLike.congr_fun (ContMDiffSection.clmApply_apply
    (gaugeActionOneForm (AdjointModule IG G) u) (adTensorialOneFormsEquivSection η) x) X).trans ?_
  exact (adTensorialOneFormsEquivSection_gaugePullback_inv u η x X).symm

/-- A smooth gauge transformation acts continuously on the connections of class `H^s`. -/
theorem continuous_sobolevGaugeTransform (u : gaugeGroup G P 𝓘(ℝ, E) IG) :
    Continuous (sobolevGaugeTransform hΘ B s u) :=
  (ContinuousLinearMap.continuous _).add continuous_const

/-- The smooth tensorial one-forms are dense in `H^s(T*M ⊗ ad P)`. -/
private theorem denseRange_ofContMDiffSection_adTensorialOneFormsEquivSection :
    DenseRange fun η : adTensorialForms G P 𝓘(ℝ, E) IG 1 ↦
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) :=
  (adTensorialOneFormsEquivSection.surjective.denseRange_comp_iff _).2
    (B.denseRange_ofContMDiffSection s)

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
