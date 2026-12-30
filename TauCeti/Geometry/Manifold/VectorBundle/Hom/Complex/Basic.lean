/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.VectorBundle.Hom

/-!
# Smooth complex Hom bundles over a real base

Let `V₁` and `V₂` be complex vector bundles over a real manifold whose real structures (with
compatible scalar towers) are `C^n` vector bundles. Then the bundle `x ↦ V₁ x →L[ℂ] V₂ x` of
complex-linear maps, with its real structure obtained by restricting scalars, is a `C^n` vector
bundle in its usual Hom atlas (`ContMDiffVectorBundle.continuousLinearMap_restrictScalars`).

Mathlib's smooth Hom bundle requires the fibre maps to be linear over the base field, so it only
covers real-linear maps here. This file handles complex-linear maps over a real base, with no
finite-dimensionality assumption on the model fibres; for example it makes the complex dual of a
smooth complex bundle a smooth vector bundle over the real base.

## Main results

* `ContMDiffVectorBundle.continuousLinearMap_restrictScalars`: the complex Hom bundle over a real
  base has `C^n` real coordinate changes.
* `ContMDiff.clm_bundle_complexLinearPart`: the complex linear parts of a `C^n` family of real
  linear bundle maps form a `C^n` family.
* `ContMDiff.clm_bundle_coe_restrictScalars` and `ContMDiff.clm_bundle_coe_symm_restrictScalars`:
  if a `C^n` bundle isomorphism is complex linear in every fibre, then it and its inverse, as
  families of complex linear maps with scalars restricted to `ℝ`, are `C^n`.
* `ContMDiffWithinAt.contMDiffWithinAt_clm_bundle_apply` and
  `ContMDiffWithinAt.contMDiffWithinAt_clm_bundle_symm_apply`: such an isomorphism and its inverse
  carry `C^n` families of vectors to `C^n` families, within a set at a point and over any base map;
  the versions at a point, on a set and everywhere follow.
* `MDifferentiableAt.mdifferentiableAt_clm_bundle_apply` and
  `ContMDiffAt.mdifferentiableAt_clm_bundle_symm_apply`: an isomorphism which is differentiable at a
  point, and the inverse of one which is `C^n` there for some `n ≠ 0`, carry families of vectors
  differentiable at that point to such families, over any base map.

The proof of the first result writes each complex Hom transition as the complex-linear part
(`ContinuousLinearMap.complexLinearPartL`) of the real Hom transition applied to the scalar
restriction of its argument.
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
  -- The atlas membership unpacks each chart as the raw
  -- `VectorPrebundle.trivializationOfMemPretrivializationAtlas`, which is the body of Mathlib's
  -- `Trivialization.continuousLinearMap`. Mathlib states no unfolding lemma for that definition,
  -- and every coordinate-change lemma used below is stated for the named form, so we refold it.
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

section FibrewiseComplex

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : B → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  {n : ℕ∞ω}

/-- If the real linear isomorphisms underlying a family `Φ` of complex linear isomorphisms form a
`C^n` family, then so do the complex linear maps `Φ x` with scalars restricted to `ℝ`. -/
theorem ContMDiff.clm_bundle_coe_restrictScalars {Φ : ∀ x, V x ≃L[ℂ] W x}
    (hΦ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n fun x ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
        ((Φ x).restrictScalars' ℝ : V x →L[ℝ] W x)) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n fun x ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
        ((Φ x : V x →L[ℂ] W x).restrictScalars ℝ) := by
  simpa only [ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars'] using hΦ

section BaseMap

/-! Families of complex linear isomorphisms `Φ p : V (b p) ≃L[ℂ] W (b p)` over a base map `b`. -/

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {K : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] {b : P → B}
  {Φ : ∀ p, V (b p) ≃L[ℂ] W (b p)} {s : Set P} {p₀ : P}

/-- If the real linear isomorphisms underlying a family `Φ` of complex linear isomorphisms, over a
base map `b`, form a family which is `C^n` within a set at a point, then so do the inverses
`(Φ p).symm`, as complex linear maps with scalars restricted to `ℝ`. -/
theorem ContMDiffWithinAt.clm_bundle_coe_symm_restrictScalars [CompleteSpace F]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    (hΦ : ContMDiffWithinAt K (I.prod 𝓘(ℝ, F →L[ℝ] G)) n (fun p ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b p)
        ((Φ p).restrictScalars' ℝ : V (b p) →L[ℝ] W (b p))) s p₀) :
    ContMDiffWithinAt K (I.prod 𝓘(ℝ, G →L[ℝ] F)) n (fun p ↦
      TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] V x) (b p)
        (((Φ p).symm : W (b p) →L[ℂ] V (b p)).restrictScalars ℝ)) s p₀ := by
  have h := hΦ.clm_bundle_inverse ContinuousLinearMap.isInvertible_equiv
  simp only [ContinuousLinearMap.inverse_equiv] at h
  simpa only [ContinuousLinearEquiv.restrictScalars'_symm,
    ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars'] using h

/-- If the real linear isomorphisms underlying a family `Φ` of complex linear isomorphisms, over a
base map `b`, form a family which is `C^n` at a point, then so do the inverses `(Φ p).symm`, as
complex linear maps with scalars restricted to `ℝ`. -/
theorem ContMDiffAt.clm_bundle_coe_symm_restrictScalars [CompleteSpace F]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    (hΦ : ContMDiffAt K (I.prod 𝓘(ℝ, F →L[ℝ] G)) n (fun p ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b p)
        ((Φ p).restrictScalars' ℝ : V (b p) →L[ℝ] W (b p))) p₀) :
    ContMDiffAt K (I.prod 𝓘(ℝ, G →L[ℝ] F)) n (fun p ↦
      TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] V x) (b p)
        (((Φ p).symm : W (b p) →L[ℂ] V (b p)).restrictScalars ℝ)) p₀ :=
  ContMDiffWithinAt.clm_bundle_coe_symm_restrictScalars hΦ

/-- If a family of complex linear isomorphisms over a base map `b` is `C^n` within a set at a point,
then it carries families of vectors that are `C^n` there to such families. -/
theorem ContMDiffWithinAt.contMDiffWithinAt_clm_bundle_apply
    (hΦ : ContMDiffWithinAt K (I.prod 𝓘(ℝ, F →L[ℝ] G)) n (fun p ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b p)
        ((Φ p).restrictScalars' ℝ : V (b p) →L[ℝ] W (b p))) s p₀)
    {v : ∀ p, V (b p)}
    (hv : ContMDiffWithinAt K (I.prod 𝓘(ℝ, F)) n (fun p ↦ TotalSpace.mk' F (b p) (v p)) s p₀) :
    ContMDiffWithinAt K (I.prod 𝓘(ℝ, G)) n (fun p ↦
      TotalSpace.mk' G (b p) (Φ p (v p))) s p₀ := by
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_restrictScalars'] using
    hΦ.clm_bundle_apply hv

/-- If a family of complex linear isomorphisms over a base map `b` is `C^n` at a point,
then it carries families of vectors that are `C^n` there to such families. -/
theorem ContMDiffAt.contMDiffAt_clm_bundle_apply
    (hΦ : ContMDiffAt K (I.prod 𝓘(ℝ, F →L[ℝ] G)) n (fun p ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b p)
        ((Φ p).restrictScalars' ℝ : V (b p) →L[ℝ] W (b p))) p₀)
    {v : ∀ p, V (b p)}
    (hv : ContMDiffAt K (I.prod 𝓘(ℝ, F)) n (fun p ↦ TotalSpace.mk' F (b p) (v p)) p₀) :
    ContMDiffAt K (I.prod 𝓘(ℝ, G)) n (fun p ↦
      TotalSpace.mk' G (b p) (Φ p (v p))) p₀ :=
  ContMDiffWithinAt.contMDiffWithinAt_clm_bundle_apply hΦ hv

/-- If a family of complex linear isomorphisms over a base map `b` is `C^n` on a set,
then it carries families of vectors that are `C^n` there to such families. -/
theorem ContMDiffOn.contMDiffOn_clm_bundle_apply
    (hΦ : ContMDiffOn K (I.prod 𝓘(ℝ, F →L[ℝ] G)) n (fun p ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b p)
        ((Φ p).restrictScalars' ℝ : V (b p) →L[ℝ] W (b p))) s)
    {v : ∀ p, V (b p)}
    (hv : ContMDiffOn K (I.prod 𝓘(ℝ, F)) n (fun p ↦ TotalSpace.mk' F (b p) (v p)) s) :
    ContMDiffOn K (I.prod 𝓘(ℝ, G)) n (fun p ↦
      TotalSpace.mk' G (b p) (Φ p (v p))) s :=
  fun p hp ↦ (hΦ p hp).contMDiffWithinAt_clm_bundle_apply (hv p hp)

/-- If a family of complex linear isomorphisms over a base map `b` is `C^n`,
then it carries families of vectors that are `C^n` to such families. -/
theorem ContMDiff.contMDiff_clm_bundle_apply
    (hΦ : ContMDiff K (I.prod 𝓘(ℝ, F →L[ℝ] G)) n (fun p ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b p)
        ((Φ p).restrictScalars' ℝ : V (b p) →L[ℝ] W (b p))))
    {v : ∀ p, V (b p)}
    (hv : ContMDiff K (I.prod 𝓘(ℝ, F)) n (fun p ↦ TotalSpace.mk' F (b p) (v p))) :
    ContMDiff K (I.prod 𝓘(ℝ, G)) n (fun p ↦
      TotalSpace.mk' G (b p) (Φ p (v p))) :=
  fun p ↦ (hΦ p).contMDiffAt_clm_bundle_apply (hv p)

/-- If a family of complex linear isomorphisms over a base map `b` is `C^n` within a set at a point,
then the inverses carry families of vectors that are `C^n` there to such families. -/
theorem ContMDiffWithinAt.contMDiffWithinAt_clm_bundle_symm_apply [CompleteSpace F]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    (hΦ : ContMDiffWithinAt K (I.prod 𝓘(ℝ, F →L[ℝ] G)) n (fun p ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b p)
        ((Φ p).restrictScalars' ℝ : V (b p) →L[ℝ] W (b p))) s p₀)
    {v : ∀ p, W (b p)}
    (hv : ContMDiffWithinAt K (I.prod 𝓘(ℝ, G)) n (fun p ↦ TotalSpace.mk' G (b p) (v p)) s p₀) :
    ContMDiffWithinAt K (I.prod 𝓘(ℝ, F)) n (fun p ↦
      TotalSpace.mk' F (b p) ((Φ p).symm (v p))) s p₀ := by
  simpa only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe] using
    hΦ.clm_bundle_coe_symm_restrictScalars.clm_bundle_apply hv

/-- If a family of complex linear isomorphisms over a base map `b` is `C^n` at a point,
then the inverses carry families of vectors that are `C^n` there to such families. -/
theorem ContMDiffAt.contMDiffAt_clm_bundle_symm_apply [CompleteSpace F]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    (hΦ : ContMDiffAt K (I.prod 𝓘(ℝ, F →L[ℝ] G)) n (fun p ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b p)
        ((Φ p).restrictScalars' ℝ : V (b p) →L[ℝ] W (b p))) p₀)
    {v : ∀ p, W (b p)}
    (hv : ContMDiffAt K (I.prod 𝓘(ℝ, G)) n (fun p ↦ TotalSpace.mk' G (b p) (v p)) p₀) :
    ContMDiffAt K (I.prod 𝓘(ℝ, F)) n (fun p ↦
      TotalSpace.mk' F (b p) ((Φ p).symm (v p))) p₀ :=
  ContMDiffWithinAt.contMDiffWithinAt_clm_bundle_symm_apply hΦ hv

/-- If a family of complex linear isomorphisms over a base map `b` is `C^n` on a set,
then the inverses carry families of vectors that are `C^n` there to such families. -/
theorem ContMDiffOn.contMDiffOn_clm_bundle_symm_apply [CompleteSpace F]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    (hΦ : ContMDiffOn K (I.prod 𝓘(ℝ, F →L[ℝ] G)) n (fun p ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b p)
        ((Φ p).restrictScalars' ℝ : V (b p) →L[ℝ] W (b p))) s)
    {v : ∀ p, W (b p)}
    (hv : ContMDiffOn K (I.prod 𝓘(ℝ, G)) n (fun p ↦ TotalSpace.mk' G (b p) (v p)) s) :
    ContMDiffOn K (I.prod 𝓘(ℝ, F)) n (fun p ↦
      TotalSpace.mk' F (b p) ((Φ p).symm (v p))) s :=
  fun p hp ↦ (hΦ p hp).contMDiffWithinAt_clm_bundle_symm_apply (hv p hp)

/-- If a family of complex linear isomorphisms over a base map `b` is `C^n`,
then the inverses carry families of vectors that are `C^n` to such families. -/
theorem ContMDiff.contMDiff_clm_bundle_symm_apply [CompleteSpace F]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    (hΦ : ContMDiff K (I.prod 𝓘(ℝ, F →L[ℝ] G)) n (fun p ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b p)
        ((Φ p).restrictScalars' ℝ : V (b p) →L[ℝ] W (b p))))
    {v : ∀ p, W (b p)}
    (hv : ContMDiff K (I.prod 𝓘(ℝ, G)) n (fun p ↦ TotalSpace.mk' G (b p) (v p))) :
    ContMDiff K (I.prod 𝓘(ℝ, F)) n (fun p ↦
      TotalSpace.mk' F (b p) ((Φ p).symm (v p))) :=
  fun p ↦ (hΦ p).contMDiffAt_clm_bundle_symm_apply (hv p)

/-- If a family of complex linear isomorphisms over a base map `b` is differentiable at a point,
then it carries families of vectors that are differentiable there to such families. -/
theorem MDifferentiableAt.mdifferentiableAt_clm_bundle_apply
    (hΦ : MDifferentiableAt K (I.prod 𝓘(ℝ, F →L[ℝ] G)) (fun p ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b p)
        ((Φ p).restrictScalars' ℝ : V (b p) →L[ℝ] W (b p))) p₀)
    {v : ∀ p, V (b p)}
    (hv : MDifferentiableAt K (I.prod 𝓘(ℝ, F)) (fun p ↦ TotalSpace.mk' F (b p) (v p)) p₀) :
    MDifferentiableAt K (I.prod 𝓘(ℝ, G)) (fun p ↦
      TotalSpace.mk' G (b p) (Φ p (v p))) p₀ := by
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_restrictScalars'] using
    hΦ.clm_bundle_apply hv

/-- If a family of complex linear isomorphisms over a base map `b` is `C^n` at a point, `n ≠ 0`,
then the inverses carry families of vectors that are differentiable there to such families. -/
theorem ContMDiffAt.mdifferentiableAt_clm_bundle_symm_apply [CompleteSpace F]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    (hΦ : ContMDiffAt K (I.prod 𝓘(ℝ, F →L[ℝ] G)) n (fun p ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b p)
        ((Φ p).restrictScalars' ℝ : V (b p) →L[ℝ] W (b p))) p₀)
    (hn : n ≠ 0) {v : ∀ p, W (b p)}
    (hv : MDifferentiableAt K (I.prod 𝓘(ℝ, G)) (fun p ↦ TotalSpace.mk' G (b p) (v p)) p₀) :
    MDifferentiableAt K (I.prod 𝓘(ℝ, F)) (fun p ↦
      TotalSpace.mk' F (b p) ((Φ p).symm (v p))) p₀ := by
  simpa only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe] using
    (hΦ.clm_bundle_coe_symm_restrictScalars.mdifferentiableAt hn).clm_bundle_apply hv

end BaseMap

/-- If the real linear isomorphisms underlying a family `Φ` of complex linear isomorphisms form a
`C^n` family, then so do the inverses `(Φ x).symm`, as complex linear maps with scalars restricted
to `ℝ`. -/
theorem ContMDiff.clm_bundle_coe_symm_restrictScalars [CompleteSpace F]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] {Φ : ∀ x, V x ≃L[ℂ] W x}
    (hΦ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n fun x ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
        ((Φ x).restrictScalars' ℝ : V x →L[ℝ] W x)) :
    ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) n fun x ↦
      TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] V x) x
        (((Φ x).symm : W x →L[ℂ] V x).restrictScalars ℝ) :=
  fun x ↦ (hΦ x).clm_bundle_coe_symm_restrictScalars

/-- The complex linear parts of a smooth family of real linear maps between complex vector
bundles form a smooth family. -/
theorem ContMDiff.clm_bundle_complexLinearPart [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [VectorBundle ℂ F V] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [VectorBundle ℂ G W]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [∀ x, ContinuousConstSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℂ (W x)] {r : ∀ x, V x →L[ℝ] W x}
    (hr : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (r x))) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
        ((r x).complexLinearPart.restrictScalars ℝ)) := by
  -- Multiplication by `i` on `V` and on `W` are smooth families of endomorphisms.
  have hV := contMDiffOn_univ.1 (TauCeti.Manifold.contMDiffOn_hom_const_smul (I := I) (n := n)
    Complex.I (TauCeti.contMDiff_id_endomorphism (𝕜 := ℝ) (F₁ := F) (V := V) (I := I)).contMDiffOn)
  have hW := contMDiffOn_univ.1 (TauCeti.Manifold.contMDiffOn_hom_const_smul (I := I) (n := n)
    Complex.I (hr.clm_bundle_comp hV).contMDiffOn)
  refine ((hr.sub_section hW).const_smul_section (a := (2⁻¹ : ℝ))).congr fun x ↦ ?_
  refine congrArg (TotalSpace.mk x) (ContinuousLinearMap.ext fun v ↦ ?_)
  simp

end FibrewiseComplex
