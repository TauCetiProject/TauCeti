/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Injective local diffeomorphisms out of an open subset

Let `U` be a nonempty open subset of `M` and `f : U → N` an injective `C^n` local
diffeomorphism. Precomposing `f` with the inverse of the inclusion of `U`
(`PartialDiffeomorph.subtypeVal`) makes it a `C^n` partial diffeomorphism from `M` to `N` with
source `U`, target the image of `f`, and equal to `f` on `U`. This is how an open piece of a glued
manifold, included by a canonical map of the gluing, becomes a partial diffeomorphism into the
glued manifold.

## Main declarations

* `IsLocalDiffeomorph.ambientPartialDiffeomorph`: an injective local diffeomorphism out of a
  nonempty open subset of `M`, as a partial diffeomorphism out of `M` with that source.
* `IsLocalDiffeomorph.ambientPartialDiffeomorph_apply`,
  `IsLocalDiffeomorph.ambientPartialDiffeomorph_apply_coe`,
  `IsLocalDiffeomorph.ambientPartialDiffeomorph_comp_subtypeVal`: on the open subset it is the
  original map.
* `IsLocalDiffeomorph.ambientPartialDiffeomorph_symm_apply`: its inverse sends `f x` to `x`.
-/

public section

open Set

namespace IsLocalDiffeomorph

open Function TopologicalSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {U : Opens M} {f : U → N} (hf : IsLocalDiffeomorph I J n f) (hU : Nonempty U)
  (hinj : Injective f)

/-- **An injective local diffeomorphism out of an open subset, in the ambient manifold.** For a
nonempty open subset `U` of `M`, an injective `C^n` local diffeomorphism `f : U → N` is a `C^n`
partial diffeomorphism from `M` to `N` with source `U`
(`IsLocalDiffeomorph.ambientPartialDiffeomorph_source`) and image of `f` as target
(`IsLocalDiffeomorph.ambientPartialDiffeomorph_target`), equal to `f` on `U`
(`IsLocalDiffeomorph.ambientPartialDiffeomorph_apply`). -/
noncomputable def ambientPartialDiffeomorph : PartialDiffeomorph I J M N n :=
  (PartialDiffeomorph.subtypeVal I n U hU).symm.trans
    ((hf.isLocalDiffeomorphOn univ).partialDiffeomorphOfInjOn isOpen_univ hinj.injOn)

/-- The source of the ambient partial diffeomorphism of `f` is `U`. -/
@[simp]
theorem ambientPartialDiffeomorph_source : (hf.ambientPartialDiffeomorph hU hinj).source = U := by
  ext y
  simp only [ambientPartialDiffeomorph, PartialDiffeomorph.trans_source,
    PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
    PartialDiffeomorph.subtypeVal_target, mem_inter_iff, mem_preimage,
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source, mem_univ, and_true, SetLike.mem_coe]

/-- The target of the ambient partial diffeomorphism of `f` is the image of `f`. -/
@[simp]
theorem ambientPartialDiffeomorph_target :
    (hf.ambientPartialDiffeomorph hU hinj).target = range f := by
  simp [ambientPartialDiffeomorph, image_univ]

/-- On `U`, the ambient partial diffeomorphism of `f` is `f`. -/
theorem ambientPartialDiffeomorph_apply {x : M} (hx : x ∈ U) :
    hf.ambientPartialDiffeomorph hU hinj x = f ⟨x, hx⟩ := by
  simp only [ambientPartialDiffeomorph, PartialDiffeomorph.coe_trans, comp_apply,
    PartialDiffeomorph.symm_toPartialEquiv, PartialDiffeomorph.subtypeVal_symm_apply _ _ hx]
  exact congrFun (IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _) _

/-- At a point of the subtype `U`, the ambient partial diffeomorphism of `f` is `f`. -/
@[simp]
theorem ambientPartialDiffeomorph_apply_coe (x : U) :
    hf.ambientPartialDiffeomorph hU hinj x = f x :=
  hf.ambientPartialDiffeomorph_apply hU hinj x.property

/-- The inverse of the ambient partial diffeomorphism of `f` sends `f x` to `x`. -/
@[simp]
theorem ambientPartialDiffeomorph_symm_apply (x : U) :
    (hf.ambientPartialDiffeomorph hU hinj).toPartialEquiv.symm (f x) = x := by
  rw [← hf.ambientPartialDiffeomorph_apply_coe hU hinj x]
  exact (hf.ambientPartialDiffeomorph hU hinj).left_inv (by simp)

/-- The ambient partial diffeomorphism of `f` restricts to `f` on `U`. -/
theorem ambientPartialDiffeomorph_comp_subtypeVal :
    hf.ambientPartialDiffeomorph hU hinj ∘ Subtype.val = f :=
  funext (hf.ambientPartialDiffeomorph_apply_coe hU hinj)

end IsLocalDiffeomorph
