/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Topology.VectorBundle.Hom

/-!
# Smooth complex Hom bundles over a real base

Let both complex bundles have smooth real coordinate changes. A transition on complex-linear
maps is the restriction of the corresponding transition on real-linear maps. The complex-linear
part recovers the complex transition smoothly in the original complex Hom topology and atlas.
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
  {V₁ V₂ : B → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, Module ℂ (V₁ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, Module ℂ (V₂ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℂ (V₂ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [TopologicalSpace (TotalSpace F₂ V₂)]
  [FiberBundle F₁ V₁] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₁ V₁] [VectorBundle ℂ F₁ V₁]
  [VectorBundle ℝ F₂ V₂] [VectorBundle ℂ F₂ V₂]
  [ContMDiffVectorBundle n F₁ V₁ IB] [ContMDiffVectorBundle n F₂ V₂ IB]

local notation "P" => (F₁ →L[ℂ] F₂)
local notation "Q" => (F₁ →L[ℝ] F₂)

/-- For two smooth complex bundles over a real manifold, the complex Hom bundle
has smooth transitions in its usual atlas. The real vector bundle structure is the scalar
restriction of the complex structure. -/
theorem continuousLinearMap_restrictScalars :
    let : VectorBundle ℝ P (fun x ↦ V₁ x →L[ℂ] V₂ x) :=
      VectorBundle.restrictScalars ℝ ℂ P _
    ContMDiffVectorBundle n P (fun x ↦ V₁ x →L[ℂ] V₂ x) IB := by
  let i : P →L[ℝ] Q := ContinuousLinearMap.restrictScalarsL ℂ F₁ F₂ ℝ ℝ
  let p : Q →L[ℝ] P := ContinuousLinearMap.complexLinearPartL
  let : VectorBundle ℝ P (fun x ↦ V₁ x →L[ℂ] V₂ x) :=
    VectorBundle.restrictScalars ℝ ℂ P _
  refine ContMDiffVectorBundle.mk ?_
  -- The native Hom atlas consists of the charts induced by pairs of input trivializations.
  rintro _ _ ⟨_, ⟨e₁, e₂, he₁, he₂, rfl⟩, rfl⟩ ⟨_, ⟨e₁', e₂', he₁', he₂', rfl⟩, rfl⟩
  have hR := contMDiffOn_continuousLinearMapCoordChange (IB := IB) (n := n)
    (e₁ := e₁) (e₁' := e₁') (e₂ := e₂) (e₂' := e₂')
  refine ((contMDiffOn_const (c := p)).clm_comp
    (hR.clm_comp (contMDiffOn_const (c := i)))).congr ?_
  intro b hb
  let t := e₁.continuousLinearMap (RingHom.id ℂ) e₂
  let t' := e₁'.continuousLinearMap (RingHom.id ℂ) e₂'
  -- The atlas witnesses above enumerate pretrivializations. Use their named Hom
  -- trivializations here, so the coordinate-change lemmas match the two charts.
  change (t.coordChangeL ℝ t' b : P →L[ℝ] P) =
    p.comp ((continuousLinearMapCoordChange (RingHom.id ℝ) e₁ e₁' e₂ e₂' b).comp i)
  rw [← Trivialization.restrictScalars_coordChangeL ℝ ℂ t t']
  apply ContinuousLinearMap.ext
  intro L
  let C := continuousLinearMapCoordChange (RingHom.id ℂ) e₁ e₁' e₂ e₂' b
  have hC : t.coordChangeL ℂ t' b L = C L :=
    (Trivialization.coordChangeL_apply (R := ℂ) t t' hb L).trans
      (continuousLinearMapCoordChange_apply (RingHom.id ℂ) e₁ e₁' e₂ e₂' b hb L).symm
  calc
    _ = C L := hC
    _ = p (i (C L)) := (DFunLike.congr_fun
      (ContinuousLinearMap.complexLinearPartL_comp_restrictScalarsL F₁ F₂) _).symm
    _ = _ := congrArg p (restrictScalars_continuousLinearMapCoordChange_apply
      (e₁ := e₁) (e₁' := e₁') (e₂ := e₂) (e₂' := e₂') b L)

end ContMDiffVectorBundle
