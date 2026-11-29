/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.RestrictScalars
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth complex Hom bundles over a real base

Let both complex bundles have smooth real coordinate changes. A transition on complex-linear
maps is the restriction of the corresponding transition on real-linear maps. A fixed continuous
real-linear left inverse to scalar restriction on the model Hom spaces lets us recover the
complex transition smoothly, retaining the original complex Hom topology and atlas.
-/

public noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace ContMDiffVectorBundle

open Bundle.Pretrivialization

variable {B E H : Type*} [TopologicalSpace B] [TopologicalSpace H] [ChartedSpace H B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {IB : ModelWithCorners ℝ E H}
  {n : ℕ∞ω}
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₁] [NormedSpace ℂ F₁] [IsScalarTower ℝ ℂ F₁]
  [NormedSpace ℝ F₂] [NormedSpace ℂ F₂] [IsScalarTower ℝ ℂ F₂]
  [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂]
  {V₁ V₂ : B → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, Module ℂ (V₁ x)] [∀ x, IsScalarTower ℝ ℂ (V₁ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, Module ℂ (V₂ x)] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [∀ x, ContinuousSMul ℂ (V₂ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [TopologicalSpace (TotalSpace F₂ V₂)]
  [FiberBundle F₁ V₁] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₁ V₁] [VectorBundle ℂ F₁ V₁]
  [VectorBundle ℝ F₂ V₂] [VectorBundle ℂ F₂ V₂]
  [ContMDiffVectorBundle n F₁ V₁ IB] [ContMDiffVectorBundle n F₂ V₂ IB]

local notation "P" => (F₁ →L[ℂ] F₂)
local notation "Q" => (F₁ →L[ℝ] F₂)

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂]
  [∀ x, IsScalarTower ℝ ℂ (V₁ x)] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)] [∀ x, ContinuousSMul ℂ (V₂ x)]
  [FiberBundle F₁ V₁] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₁ V₁] [VectorBundle ℂ F₁ V₁]
  [VectorBundle ℝ F₂ V₂] [VectorBundle ℂ F₂ V₂] in
private theorem restrictScalars_continuousLinearMapCoordChange_apply
    {e₁ e₁' : Trivialization F₁ (π F₁ V₁)}
    {e₂ e₂' : Trivialization F₂ (π F₂ V₂)}
    [e₁.IsLinear ℝ] [e₁.IsLinear ℂ] [e₁'.IsLinear ℝ] [e₁'.IsLinear ℂ]
    [e₂.IsLinear ℝ] [e₂.IsLinear ℂ] [e₂'.IsLinear ℝ] [e₂'.IsLinear ℂ]
    (b : B) (L : P) :
    (continuousLinearMapCoordChange (RingHom.id ℂ) e₁ e₁' e₂ e₂' b L).restrictScalars ℝ =
      continuousLinearMapCoordChange (RingHom.id ℝ) e₁ e₁' e₂ e₂' b (L.restrictScalars ℝ) := by
  have h₁ := Trivialization.restrictScalars_coordChangeL ℝ ℂ e₁' e₁ (b := b)
  have h₂ := Trivialization.restrictScalars_coordChangeL ℝ ℂ e₂ e₂' (b := b)
  have H₁ (t : F₁) : (e₁'.coordChangeL ℂ e₁ b) t = (e₁'.coordChangeL ℝ e₁ b) t :=
    DFunLike.congr_fun h₁ t
  have H₂ (t : F₂) : (e₂.coordChangeL ℂ e₂' b) t = (e₂.coordChangeL ℝ e₂' b) t :=
    DFunLike.congr_fun h₂ t
  ext v
  change (e₂.coordChangeL ℂ e₂' b) (L ((e₁'.coordChangeL ℂ e₁ b) v)) =
    (e₂.coordChangeL ℝ e₂' b) (L ((e₁'.coordChangeL ℝ e₁ b) v))
  rw [H₁, H₂]

omit [∀ x, IsScalarTower ℝ ℂ (V₁ x)] in
/-- For two finite-rank smooth complex bundles over a real manifold, the complex Hom bundle
has smooth transitions in its usual atlas. The real vector bundle structure is the scalar
restriction of the complex structure. -/
theorem complexHom :
    let : VectorBundle ℝ P (fun x ↦ V₁ x →L[ℂ] V₂ x) :=
      VectorBundle.restrictScalars ℝ ℂ P _
    ContMDiffVectorBundle n P (fun x ↦ V₁ x →L[ℂ] V₂ x) IB := by
  let i : P →L[ℝ] Q := ContinuousLinearMap.restrictScalarsL ℂ F₁ F₂ ℝ ℝ
  have hi : Function.Injective i := fun a b h ↦ by
    ext v
    exact DFunLike.congr_fun h v
  obtain ⟨p₀, hp₀⟩ := i.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  -- Smooth coordinate changes on real Hom maps restrict via the fixed left inverse.
  let p : Q →L[ℝ] P := p₀.toContinuousLinearMap
  have hp (z : P) : p (i z) = z := DFunLike.congr_fun hp₀ z
  let : VectorBundle ℝ P (fun x ↦ V₁ x →L[ℂ] V₂ x) :=
    VectorBundle.restrictScalars ℝ ℂ P _
  refine ContMDiffVectorBundle.mk ?_
  -- Each native complex Hom frame comes from a pair of frames of the two input bundles.
  rintro _ _ ⟨_, ⟨e₁, e₂, he₁, he₂, rfl⟩, rfl⟩ ⟨_, ⟨e₁', e₂', he₁', he₂', rfl⟩, rfl⟩
  have hR := contMDiffOn_continuousLinearMapCoordChange (IB := IB) (n := n)
    (e₁ := e₁) (e₁' := e₁') (e₂ := e₂) (e₂' := e₂')
  refine ((contMDiffOn_const (c := p)).clm_comp
    (hR.clm_comp (contMDiffOn_const (c := i)))).congr ?_
  intro b hb
  change b ∈ e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet) at hb
  ext L v
  let t := e₁.continuousLinearMap (RingHom.id ℂ) e₂
  let t' := e₁'.continuousLinearMap (RingHom.id ℂ) e₂'
  let C := continuousLinearMapCoordChange (RingHom.id ℂ) e₁ e₁' e₂ e₂' b
  let R := continuousLinearMapCoordChange (RingHom.id ℝ) e₁ e₁' e₂ e₂' b
  change (t.coordChangeL ℝ t' b L) v = p (R (i L)) v
  have hEq : i (C L) = R (i L) :=
    restrictScalars_continuousLinearMapCoordChange_apply
      (e₁ := e₁) (e₁' := e₁') (e₂ := e₂) (e₂' := e₂') b L
  have hc := continuousLinearMapCoordChange_apply (RingHom.id ℂ) e₁ e₁' e₂ e₂' b hb L
  have hd : t.coordChangeL ℂ t' b L = C L :=
    (Trivialization.coordChangeL_apply t t' hb L).trans hc.symm
  have hrs : (t.coordChangeL ℂ t' b : P →L[ℂ] P).restrictScalars ℝ =
      t.coordChangeL ℝ t' b :=
    Trivialization.restrictScalars_coordChangeL ℝ ℂ t t'
  calc
    _ = (t.coordChangeL ℂ t' b L) v := DFunLike.congr_fun (DFunLike.congr_fun hrs L).symm v
    _ = (C L) v := DFunLike.congr_fun hd v
    _ = p (i (C L)) v := (DFunLike.congr_fun (hp (C L)) v).symm
    _ = p (R (i L)) v := congrArg (fun a : Q ↦ p a v) hEq

end ContMDiffVectorBundle
