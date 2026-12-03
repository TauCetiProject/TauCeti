/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Basic

/-!
# Point-indexed coordinate cores of `C^n` vector bundles

A vector bundle `E` with model fibre `F` determines the core `TauCeti.pointIndexedCore 𝕜 F E`,
whose chart at a base point `b` is the preferred trivialization of `E` at `b`, and whose
reconstructed total space is homeomorphic to that of `E` by
`TauCeti.pointIndexedCoreHomeomorph`. This file shows that the passage to coordinate data also
preserves smoothness:

* the transitions of the core are the coordinate changes of `E` between preferred
  trivializations, so the core of a `C^n` vector bundle is a `C^n` core
  (`TauCeti.isContMDiff_pointIndexedCore`), and so is its finite-rank presentation
  `TauCeti.FiniteRankBundleCore.ofBundle` (`TauCeti.FiniteRankBundleCore.isContMDiff_ofBundle`);
* in the preferred charts at every point the reconstruction homeomorphism reads as the identity
  of `F`, so it is a `C^n` diffeomorphism of total spaces over the identity of the base
  (`TauCeti.pointIndexedCoreDiffeomorph`), for every regularity and with no smoothness
  assumption on `E`.

Over `ℂ` with `n = ∞`, the coordinate core of a holomorphic vector bundle is a holomorphic core,
and it reconstructs the bundle up to a biholomorphism of total spaces.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {n : ℕ∞ω} {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- **The coordinate core of a `C^n` vector bundle is `C^n`.** Its transitions are the coordinate
changes of `E` between preferred trivializations. Over `ℂ` with `n = ∞`, the coordinate core of a
holomorphic vector bundle is a holomorphic core. -/
instance isContMDiff_pointIndexedCore [ContMDiffVectorBundle n F E IB] :
    (pointIndexedCore 𝕜 F E).IsContMDiff IB n where
  contMDiffOn_coordChange b c := by
    rw [VectorBundleCore.baseSet_at, VectorBundleCore.baseSet_at,
      pointIndexedCore_localTriv_baseSet, pointIndexedCore_localTriv_baseSet]
    exact (contMDiffOn_coordChangeL (IB := IB) (trivializationAt F E b)
      (trivializationAt F E c)).congr fun x _ ↦ pointIndexedCore_coordChange 𝕜 F E b c x

/-- **The finite-rank coordinate core of a `C^n` vector bundle is `C^n`.** For a bundle with model
fibre `Fin r → 𝕜`, this is `TauCeti.isContMDiff_pointIndexedCore` for its presentation
`FiniteRankBundleCore.ofBundle 𝕜 r E`; it makes the operations on finite-rank cores, such as
`FiniteRankBundleCore.det`, available as `C^n` cores. -/
instance FiniteRankBundleCore.isContMDiff_ofBundle {r : ℕ} {E : B → Type*}
    [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace (Fin r → 𝕜) E)] [FiberBundle (Fin r → 𝕜) E]
    [VectorBundle 𝕜 (Fin r → 𝕜) E] [ContMDiffVectorBundle n (Fin r → 𝕜) E IB] :
    (FiniteRankBundleCore.ofBundle 𝕜 r E).core.IsContMDiff IB n :=
  inferInstanceAs ((pointIndexedCore 𝕜 (Fin r → 𝕜) E).IsContMDiff IB n)

/-- The reconstruction of a point-indexed core is `C^n` on total spaces: in the preferred charts at
every point it reads as the identity of the model fibre. -/
theorem contMDiff_pointIndexedCoreHomeomorph :
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n (pointIndexedCoreHomeomorph 𝕜 F E) := by
  rw [show ⇑(pointIndexedCoreHomeomorph 𝕜 F E) = _ from
    funext (pointIndexedCoreHomeomorph_apply 𝕜 F E)]
  refine contMDiff_bundleMap_of_constant_coordinates (fun x ↦ pointIndexedCoreFiberEquiv 𝕜 F E x)
    (ContinuousLinearMap.id 𝕜 F) fun a x hx v ↦ ?_
  have h := trivializationAt_pointIndexedCoreHomeomorph 𝕜 F E a ⟨x, v⟩ hx.2
  rw [pointIndexedCoreHomeomorph_apply] at h
  rw [pointIndexedCore_trivializationAt, ContinuousLinearMap.id_apply, ← h]

/-- The inverse of the reconstruction of a point-indexed core is `C^n` on total spaces: in the
preferred charts at every point it reads as the identity of the model fibre. -/
theorem contMDiff_pointIndexedCoreHomeomorph_symm :
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n (pointIndexedCoreHomeomorph 𝕜 F E).symm := by
  rw [show ⇑(pointIndexedCoreHomeomorph 𝕜 F E).symm = _ from
    funext (pointIndexedCoreHomeomorph_symm_apply 𝕜 F E)]
  refine contMDiff_bundleMap_of_constant_coordinates
    (fun x ↦ (pointIndexedCoreFiberEquiv 𝕜 F E x).symm) (ContinuousLinearMap.id 𝕜 F)
    fun a x hx v ↦ ?_
  have h := trivializationAt_pointIndexedCoreHomeomorph 𝕜 F E a
    ⟨x, (pointIndexedCoreFiberEquiv 𝕜 F E x).symm v⟩ hx.1
  rw [pointIndexedCoreHomeomorph_apply, ContinuousLinearEquiv.apply_symm_apply] at h
  rw [pointIndexedCore_trivializationAt, ContinuousLinearMap.id_apply, h]

variable (IB n F E) in
/-- **The coordinate core reconstructs the bundle up to a `C^n` diffeomorphism.** The
reconstruction homeomorphism `TauCeti.pointIndexedCoreHomeomorph` of a point-indexed core is a
`C^n` diffeomorphism of total spaces over the identity of the base, given on each fibre by
`TauCeti.pointIndexedCoreFiberEquiv`. Over `ℂ` with `n = ∞` it is a biholomorphism. -/
noncomputable def pointIndexedCoreDiffeomorph :
    (pointIndexedCore 𝕜 F E).TotalSpace ≃ₘ^n⟮IB.prod 𝓘(𝕜, F), IB.prod 𝓘(𝕜, F)⟯ TotalSpace F E where
  toEquiv := (pointIndexedCoreHomeomorph 𝕜 F E).toEquiv
  contMDiff_toFun := contMDiff_pointIndexedCoreHomeomorph
  contMDiff_invFun := contMDiff_pointIndexedCoreHomeomorph_symm

/-- The underlying homeomorphism of `TauCeti.pointIndexedCoreDiffeomorph` is
`TauCeti.pointIndexedCoreHomeomorph`. -/
@[simp]
theorem toHomeomorph_pointIndexedCoreDiffeomorph :
    (pointIndexedCoreDiffeomorph IB n F E).toHomeomorph = pointIndexedCoreHomeomorph 𝕜 F E :=
  (rfl)

@[simp]
theorem pointIndexedCoreDiffeomorph_apply (p : (pointIndexedCore 𝕜 F E).TotalSpace) :
    pointIndexedCoreDiffeomorph IB n F E p =
      ⟨p.proj, pointIndexedCoreFiberEquiv 𝕜 F E p.proj p.snd⟩ :=
  pointIndexedCoreHomeomorph_apply 𝕜 F E p

@[simp]
theorem pointIndexedCoreDiffeomorph_symm_apply (p : TotalSpace F E) :
    (pointIndexedCoreDiffeomorph IB n F E).symm p =
      ⟨p.proj, (pointIndexedCoreFiberEquiv 𝕜 F E p.proj).symm p.snd⟩ :=
  pointIndexedCoreHomeomorph_symm_apply 𝕜 F E p

end TauCeti
