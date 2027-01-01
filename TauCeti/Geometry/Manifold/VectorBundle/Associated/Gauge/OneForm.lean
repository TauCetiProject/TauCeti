/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# The gauge action on one-forms with values in an associated bundle

Let `P → B` be a smooth principal `G`-bundle and `P ×_G F` the vector bundle associated with a
smooth linear action of `G` on `F`. A gauge transformation `u` acts on `P ×_G F` by the smooth
bundle automorphism `ρ(u)` (`TauCeti.AssociatedBundle.gaugeAction`). This file defines the induced
action `a ↦ ρ(u) ∘ a` on one-forms with values in `P ×_G F`, as a smooth section of the bundle of
endomorphisms of `Hom(TB, P ×_G F)` (`TauCeti.AssociatedBundle.gaugeActionOneForm`). It is the
linear part of the gauge action on connections, written in terms of sections of `T*B ⊗ ad P`.

## Main definitions

* `TauCeti.AssociatedBundle.gaugeActionOneForm`: the action `a ↦ ρ(u) ∘ a` of a gauge transformation
  on one-forms with values in an associated bundle, as a smooth bundle map.
-/

public section

noncomputable section

open Bundle FiberBundle
open scoped Manifold ContDiff

namespace TauCeti.AssociatedBundle

open PrincipalBundle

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

/-- The gauge action on a smooth one-form `α`, evaluated at a tangent vector, is `ρ(u) (α X)`. -/
theorem clmApply_gaugeActionOneForm_apply_apply (u : gaugeGroup G P IB IG)
    (α : Cₛ^∞⟮IB; EB →L[ℝ] F, fun x : B ↦ TangentSpace IB x →L[ℝ] AssociatedBundle G P F x⟯)
    (x : B) (X : TangentSpace IB x) :
    (gaugeActionOneForm F u).clmApply α x X = gaugeAction ℝ F x u (α x X) :=
  (DFunLike.congr_fun (ContMDiffSection.clmApply_apply (gaugeActionOneForm F u) α x) X).trans
    (gaugeActionOneForm_apply_apply u x _ X)

end TauCeti.AssociatedBundle
