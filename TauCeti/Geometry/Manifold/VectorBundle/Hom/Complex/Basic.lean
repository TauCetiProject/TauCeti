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
* `ContMDiffWithinAt.clm_bundle_restrictScalars` and
  `MDifferentiableAt.clm_bundle_restrictScalars`: a regular section of the complex Hom bundle is a
  regular section of the real Hom bundle.

The proof of the first result writes each complex Hom transition as the complex-linear part
(`ContinuousLinearMap.complexLinearPartL`) of the real Hom transition applied to the scalar
restriction of its argument.
-/

public noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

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
        (((Φ x).symm : W x →L[ℂ] V x).restrictScalars ℝ) := by
  simpa only [ContinuousLinearEquiv.restrictScalars'_symm,
    ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars'] using hΦ.clm_bundle_equiv_symm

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

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- Near `x`, the coordinates of the real linear map underlying a complex linear map are those of
the complex linear map, with scalars restricted. -/
private theorem eventually_inCoordinates_restrictScalars [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [VectorBundle ℂ F V] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [VectorBundle ℂ G W]
    (x : B) :
    ∀ᶠ y in 𝓝 x, ∀ φ : V y →L[ℂ] W y,
      ContinuousLinearMap.inCoordinates F V G W x y x y (φ.restrictScalars ℝ) =
        ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ
          (ContinuousLinearMap.inCoordinates F V G W x y x y φ) := by
  filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x),
    (trivializationAt G W x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy₁ hy₂ φ
  ext v
  simp [ContinuousLinearMap.inCoordinates_eq hy₁ hy₂]

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] {b : M → B}
  {φ : ∀ m, V (b m) →L[ℂ] W (b m)} {s : Set M} {x : M}

/-- A `C^n` family along `b` of complex linear maps between complex vector bundles over a real base
is a `C^n` family of real linear maps. -/
theorem ContMDiffWithinAt.clm_bundle_restrictScalars [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [VectorBundle ℂ F V] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [VectorBundle ℂ G W]
    [∀ x, ContinuousSMul ℂ (W x)]
    (hφ : ContMDiffWithinAt IM (I.prod 𝓘(ℝ, F →L[ℂ] G)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℂ] G) (E := fun x ↦ V x →L[ℂ] W x) (b m) (φ m)) s x) :
    ContMDiffWithinAt IM (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b m)
        ((φ m).restrictScalars ℝ)) s x := by
  rw [contMDiffWithinAt_totalSpace_iff] at hφ ⊢
  have h := eventually_inCoordinates_restrictScalars (F := F) (G := G) (V := V) (W := W) (b x)
  let R := ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ
  exact ⟨hφ.1, (R.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hφ.2).congr_of_eventuallyEq
    ((hφ.1.continuousWithinAt.eventually h).mono fun m hm ↦ hm (φ m)) (h.self_of_nhds (φ x))⟩

/-- A family along `b` of complex linear maps between complex vector bundles over a real base which
is differentiable at a point is differentiable there as a family of real linear maps. -/
theorem MDifferentiableAt.clm_bundle_restrictScalars [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [VectorBundle ℂ F V] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [VectorBundle ℂ G W]
    [∀ x, ContinuousSMul ℂ (W x)]
    (hφ : MDifferentiableAt IM (I.prod 𝓘(ℝ, F →L[ℂ] G))
      (fun m ↦ TotalSpace.mk' (F →L[ℂ] G) (E := fun x ↦ V x →L[ℂ] W x) (b m) (φ m)) x) :
    MDifferentiableAt IM (I.prod 𝓘(ℝ, F →L[ℝ] G))
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (b m)
        ((φ m).restrictScalars ℝ)) x := by
  rw [mdifferentiableAt_totalSpace_iff] at hφ ⊢
  have h := eventually_inCoordinates_restrictScalars (F := F) (G := G) (V := V) (W := W) (b x)
  exact ⟨hφ.1, ((ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ).mdifferentiableAt.comp x
    hφ.2).congr_of_eventuallyEq
      ((hφ.1.continuousAt.eventually h).mono fun m hm ↦ hm (φ m))⟩

end FibrewiseComplex
