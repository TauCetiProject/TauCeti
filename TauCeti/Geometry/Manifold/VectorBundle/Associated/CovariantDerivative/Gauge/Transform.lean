/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge.OneForm

/-!
# The gauge action on connections relative to a reference connection

Let `P → B` be a smooth principal `G`-bundle with a connection form `Θ`. Every connection form on
`P` is `Θ + η` for a tensorial one-form `η` with values in `ad P`. The group `𝒢` of gauge
transformations of `P` acts on connection forms by `u • A = Φ_{u⁻¹}^* A`, where `Φ_u(y) = y · u(y)`.
This file records this action in terms of `η`: the tensorial one-form `u • (Θ + η) - Θ`
(`TauCeti.AssociatedBundle.gaugeTransform`). It is affine, `Ad(u) η + (u • Θ - Θ)`
(`TauCeti.AssociatedBundle.gaugeTransform_eq_gaugePullback_inv_add`), and on the sections of
`Hom(TB, ad P)` corresponding to tensorial one-forms the linear part is composition with the gauge
action on `ad P` (`TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection_gaugePullback_inv`),
that is, the gauge action on one-forms
(`TauCeti.AssociatedBundle.clmApply_gaugeActionOneForm_adTensorialOneFormsEquivSection`).

## Main definitions

* `TauCeti.AssociatedBundle.gaugeTransform`: the tensorial one-form `u • (Θ + η) - Θ`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.1 (gauge transformations acting on connections).
-/

public section

noncomputable section

open Bundle FiberBundle
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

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

/-- The gauge transform fixes the origin, which stands for the connection form `Θ`, exactly for the
gauge transformations in the stabilizer of `Θ`. -/
theorem gaugeTransform_zero_eq_zero_iff (hΘ : IsConnectionForm Θ) {u : gaugeGroup G P IB IG} :
    gaugeTransform hΘ u 0 = 0 ↔ u ∈ gaugeStabilizer Θ := by
  rw [← stabilizer_eq_gaugeStabilizer, MulAction.mem_stabilizer_iff, Subtype.ext_iff,
    coe_gaugeTransform, ZeroMemClass.coe_zero, add_zero, sub_eq_zero]

/-- A gauge transformation in the stabilizer of `Θ` acts on the tensorial one-forms by its linear
part `Φ_{u⁻¹}^*`. -/
theorem gaugeTransform_eq_gaugePullback_inv_of_mem_gaugeStabilizer (hΘ : IsConnectionForm Θ)
    {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer Θ) (η : adTensorialForms G P IB IG 1) :
    gaugeTransform hΘ u η = gaugePullback u⁻¹ η := by
  rw [gaugeTransform_eq_gaugePullback_inv_add, (gaugeTransform_zero_eq_zero_iff hΘ).2 hu, add_zero]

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
  · rw [gaugeMap_apply, Subgroup.coe_inv, Pi.inv_apply]
  · intro i
    rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one]
    exact hπ.symm

/-- The gauge action of `u` on `ad P`-valued one-forms corresponds to the pullback of tensorial
one-forms along `Φ_{u⁻¹}`. -/
theorem clmApply_gaugeActionOneForm_adTensorialOneFormsEquivSection [FiniteDimensional ℝ EB]
    [FiniteDimensional ℝ EG]
    [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
    (u : gaugeGroup G P IB IG) (η : adTensorialForms G P IB IG 1) :
    (gaugeActionOneForm (AdjointModule IG G) u).clmApply (adTensorialOneFormsEquivSection η) =
      adTensorialOneFormsEquivSection (gaugePullback u⁻¹ η) := by
  refine ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun X ↦ ?_
  exact (clmApply_gaugeActionOneForm_apply_apply u _ x X).trans
    (adTensorialOneFormsEquivSection_gaugePullback_inv u η x X).symm

end TauCeti.AssociatedBundle
