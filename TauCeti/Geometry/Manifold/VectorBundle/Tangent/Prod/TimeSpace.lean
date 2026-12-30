/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.MFDeriv.ModelProd
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic

/-!
# Time and space components of a tangent vector

A tangent vector of `𝕜 × N` at `(t, x)` has a *time component* in `𝕜` and a *space component* in
`T_x N`. This file records the splitting as a continuous linear equivalence, on the whole product,
on its open subsets, and on open subsets of `𝕜 × E` for a normed space `E`, where the space
component is read in `E`. It differs from `TauCeti.Manifold.tangentSpaceProdEquiv` in that the
first component is a scalar and not a tangent vector of `𝕜`.

## Main definitions

* `TauCeti.Manifold.tangentSpaceTimeProdEquiv`: the splitting `T_(t, x) (𝕜 × N) ≃ 𝕜 × T_x N`.
* `TauCeti.Manifold.openTangentSpaceTimeProdEquiv`: the splitting on an open subset of `𝕜 × N`.
* `TauCeti.Manifold.openTangentSpaceModelSpaceEquiv`: the splitting `T_(t, x) U ≃ 𝕜 × E` on an open
  subset `U` of `𝕜 × E`.

## Main results

* `TauCeti.Manifold.tangentSpaceTimeProdEquiv_symmL_trivializationAt`: the inverse tangent
  trivialization of `𝕜 × N` keeps the time component.
* `TauCeti.Manifold.tangentSpaceTimeProdEquiv_mfderiv_prodMap_id`: the differential of `id × φ`
  keeps the time component.
* `TauCeti.Manifold.mfderiv_comp_subtypeVal_prod_apply`,
  `TauCeti.Manifold.mvfderiv_comp_subtypeVal_prod_apply`,
  `TauCeti.Manifold.mvfderiv_comp_subtypeVal_prod_apply_eq_fderivWithin` and
  `TauCeti.Manifold.isInvertible_mfderiv_comp_subtypeVal_prod`: the differential of the restriction
  to an open subset of a map defined on `𝕜 × E`.
* `TauCeti.Manifold.contMDiff_comp_subtypeVal_prod_iff`: the restriction of a map to an open subset
  `U` of `𝕜 × E` is `C^n` on the manifold `U` exactly when the map is `C^n` on `U`.
-/

public noncomputable section

open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace N] [ChartedSpace G N]

/-! ### Splitting a tangent vector of `𝕜 × N` into time and space components -/

/-- The splitting of a tangent vector of `𝕜 × N` at `(t, x)` into its time component, a scalar, and
its space component in `T_x N`. -/
def tangentSpaceTimeProdEquiv (p : 𝕜 × N) :
    TangentSpace (𝓘(𝕜).prod J) p ≃L[𝕜] 𝕜 × TangentSpace J p.2 :=
  (tangentSpaceProdEquiv p).trans
    ((NormedSpace.fromTangentSpace p.1).prodCongr (ContinuousLinearEquiv.refl 𝕜 _))

/-- The splitting is the canonical splitting of the tangent space of a product, with the first
component read as a scalar. -/
theorem tangentSpaceTimeProdEquiv_apply (p : 𝕜 × N) (w : TangentSpace (𝓘(𝕜).prod J) p) :
    tangentSpaceTimeProdEquiv p w =
      (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1,
        (tangentSpaceProdEquiv p w).2) :=
  (rfl)

/-- The tangent vector with time component `a` and space component `X`. -/
theorem tangentSpaceTimeProdEquiv_symm_apply (p : 𝕜 × N) (w : 𝕜 × TangentSpace J p.2) :
    (tangentSpaceTimeProdEquiv (J := J) p).symm w =
      (tangentSpaceProdEquiv p).symm ((NormedSpace.fromTangentSpace p.1).symm w.1, w.2) :=
  (rfl)

/-- Over the domain of the chart at `p`, the inverse of the tangent-bundle trivialization of `𝕜 × N`
at `p` keeps the time component and applies the inverse trivialization of `N` to the space
component. -/
theorem tangentSpaceTimeProdEquiv_symmL_trivializationAt [IsManifold J 1 N] {p q : 𝕜 × N}
    (hq : q ∈ (chartAt (ModelProd 𝕜 G) p).source) (w : 𝕜 × F) :
    tangentSpaceTimeProdEquiv q
        ((trivializationAt (𝕜 × F) (TangentSpace (𝓘(𝕜).prod J)) p).symmL 𝕜 q w) =
      (w.1, (trivializationAt F (TangentSpace J) p.2).symmL 𝕜 q.2 w.2) := by
  rw [tangentSpaceTimeProdEquiv_apply, tangentSpaceProdEquiv_symmL_trivializationAt hq,
    TangentBundle.symmL_model_space]
  -- The time component is `fromTangentSpace q.1 (1 w.1)`, where `1` is the identity of
  -- `𝕜 →L[𝕜] T_(q.1) 𝕜`. Both maps are identities between `𝕜` and its tangent space, which are
  -- equal only by definition, so rewriting with `ContinuousLinearMap.one_def` and
  -- `ContinuousLinearMap.id_apply` does not typecheck.
  rfl

/-- The splitting of a tangent vector of an open subset `U` of `𝕜 × N` at `(t, x)` into its time
component, a scalar, and its space component in `T_x N`. -/
def openTangentSpaceTimeProdEquiv {U : Opens (𝕜 × N)} (p : U) :
    TangentSpace (𝓘(𝕜).prod J) p ≃L[𝕜] 𝕜 × TangentSpace J p.val.2 :=
  (tangentSpaceOpenEquiv p).trans (tangentSpaceTimeProdEquiv p.val)

/-- The splitting on an open subset is that of `𝕜 × N`. -/
theorem openTangentSpaceTimeProdEquiv_apply {U : Opens (𝕜 × N)} (p : U)
    (w : TangentSpace (𝓘(𝕜).prod J) p) :
    openTangentSpaceTimeProdEquiv p w =
      tangentSpaceTimeProdEquiv p.val (tangentSpaceOpenEquiv p w) :=
  (rfl)

/-- The tangent vector of an open subset with time component `a` and space component `X`. -/
theorem openTangentSpaceTimeProdEquiv_symm_apply {U : Opens (𝕜 × N)} (p : U)
    (w : 𝕜 × TangentSpace J p.val.2) :
    (openTangentSpaceTimeProdEquiv p).symm w =
      (tangentSpaceOpenEquiv p).symm ((tangentSpaceTimeProdEquiv p.val).symm w) :=
  (rfl)

/-- The splitting of a tangent vector of an open subset of `𝕜 × E` into its time component in `𝕜`
and its space component, read as a vector of `E`. -/
def openTangentSpaceModelSpaceEquiv {U : Opens (𝕜 × E)} (p : U) :
    TangentSpace (𝓘(𝕜).prod 𝓘(𝕜, E)) p ≃L[𝕜] 𝕜 × E :=
  (openTangentSpaceTimeProdEquiv p).trans
    ((ContinuousLinearEquiv.refl 𝕜 𝕜).prodCongr (NormedSpace.fromTangentSpace p.val.2))

/-- The splitting into components in `𝕜 × E` is the splitting `openTangentSpaceTimeProdEquiv`, with
the space component read in `E`. -/
theorem openTangentSpaceModelSpaceEquiv_apply {U : Opens (𝕜 × E)} (p : U)
    (w : TangentSpace (𝓘(𝕜).prod 𝓘(𝕜, E)) p) :
    openTangentSpaceModelSpaceEquiv p w =
      ((openTangentSpaceTimeProdEquiv p w).1,
        NormedSpace.fromTangentSpace p.val.2 (openTangentSpaceTimeProdEquiv p w).2) :=
  (rfl)

/-- The tangent vector of an open subset of `𝕜 × E` with time component `a` and space component
`X` in `E`. -/
theorem openTangentSpaceModelSpaceEquiv_symm_apply {U : Opens (𝕜 × E)} (p : U) (w : 𝕜 × E) :
    (openTangentSpaceModelSpaceEquiv p).symm w =
      (openTangentSpaceTimeProdEquiv p).symm
        (w.1, (NormedSpace.fromTangentSpace p.val.2).symm w.2) :=
  (rfl)

/-- The manifold derivative of `f : 𝕜 × E → F`, for the product of the models of `𝕜` and `E`, is the
derivative of `f`, applied to the components of the tangent vector. -/
private theorem mfderiv_prod_model_apply (f : 𝕜 × E → F) (q : 𝕜 × E)
    (w : TangentSpace (𝓘(𝕜).prod 𝓘(𝕜, E)) q) :
    mfderiv (𝓘(𝕜).prod 𝓘(𝕜, E)) 𝓘(𝕜, F) f q w =
      fderiv 𝕜 f q ((tangentSpaceTimeProdEquiv q w).1,
        NormedSpace.fromTangentSpace q.2 (tangentSpaceTimeProdEquiv q w).2) := by
  simp only [tangentSpaceTimeProdEquiv_apply, tangentSpaceProdEquiv_apply,
    NormedSpace.fromTangentSpace_apply]
  -- The tangent spaces of the model spaces `𝕜 × E` and `F` are `𝕜 × E` and `F` by definition, so
  -- `mfderiv_modelProd_eq_fderiv` applies to `w`, which is the pair of its components by `Prod`
  -- eta.
  exact congr($(mfderiv_modelProd_eq_fderiv f q) w)

/-- The manifold derivative of the restriction of `f : 𝕜 × E → F` to an open subset is the
derivative of `f`, applied to the components of the tangent vector. -/
theorem mfderiv_comp_subtypeVal_prod_apply {U : Opens (𝕜 × E)} {p : U} {f : 𝕜 × E → F}
    (w : TangentSpace (𝓘(𝕜).prod 𝓘(𝕜, E)) p) :
    mfderiv (𝓘(𝕜).prod 𝓘(𝕜, E)) 𝓘(𝕜, F) (fun p : U ↦ f p) p w =
      fderiv 𝕜 f p (openTangentSpaceModelSpaceEquiv p w) := by
  simp only [openTangentSpaceModelSpaceEquiv_apply, openTangentSpaceTimeProdEquiv_apply]
  rw [← mfderiv_prod_model_apply, tangentSpaceOpenEquiv_apply]
  exact mfderiv_comp_subtype_val_apply (f := f) w

/-- The differential of the restriction of a vector-valued function `f : 𝕜 × E → F` to an open
subset is the derivative of `f`, applied to the components of the tangent vector. -/
theorem mvfderiv_comp_subtypeVal_prod_apply {U : Opens (𝕜 × E)} {p : U} {f : 𝕜 × E → F}
    (w : TangentSpace (𝓘(𝕜).prod 𝓘(𝕜, E)) p) :
    mvfderiv (𝓘(𝕜).prod 𝓘(𝕜, E)) (fun p : U ↦ f p) p w =
      fderiv 𝕜 f p (openTangentSpaceModelSpaceEquiv p w) := by
  rw [mvfderiv, ContinuousLinearMap.comp_apply, mfderiv_comp_subtypeVal_prod_apply]
  exact NormedSpace.fromTangentSpace_apply _ _

/-- The differential of the restriction of a vector-valued function `f : 𝕜 × E → F` to an open
subset `U` is the derivative of `f` within `U`, applied to the components of the tangent vector. -/
theorem mvfderiv_comp_subtypeVal_prod_apply_eq_fderivWithin {U : Opens (𝕜 × E)} {p : U}
    {f : 𝕜 × E → F} (w : TangentSpace (𝓘(𝕜).prod 𝓘(𝕜, E)) p) :
    mvfderiv (𝓘(𝕜).prod 𝓘(𝕜, E)) (fun p : U ↦ f p) p w =
      fderivWithin 𝕜 f U p (openTangentSpaceModelSpaceEquiv p w) := by
  rw [fderivWithin_of_isOpen U.isOpen p.property, mvfderiv_comp_subtypeVal_prod_apply]

/-- The restriction of `f : 𝕜 × E → F` to an open subset `U` is `C^n` on the manifold `U`, for the
product of the models of `𝕜` and `E`, exactly when `f` is `C^n` on `U`. -/
theorem contMDiff_comp_subtypeVal_prod_iff {n : ℕ∞ω} {U : Opens (𝕜 × E)} {f : 𝕜 × E → F} :
    ContMDiff (𝓘(𝕜).prod 𝓘(𝕜, E)) 𝓘(𝕜, F) n (fun p : U ↦ f p) ↔ ContDiffOn 𝕜 n f U := by
  rw [← contMDiffOn_iff_contDiffOn, ← contMDiffOn_prod_modelWithCornersSelf_iff]
  exact ⟨fun h p hp ↦ (contMDiffAt_subtype_iff.mp (h ⟨p, hp⟩)).contMDiffWithinAt,
    fun h p ↦ contMDiffAt_subtype_iff.mpr (h.contMDiffAt (U.isOpen.mem_nhds p.property))⟩

/-- Where the derivative of `f : 𝕜 × E → F` is invertible, so is the manifold derivative of its
restriction to an open subset. -/
theorem isInvertible_mfderiv_comp_subtypeVal_prod {U : Opens (𝕜 × E)} {p : U} {f : 𝕜 × E → F}
    (hf : (fderiv 𝕜 f p).IsInvertible) :
    (mfderiv (𝓘(𝕜).prod 𝓘(𝕜, E)) 𝓘(𝕜, F) (fun p : U ↦ f p) p).IsInvertible := by
  have h : mfderiv (𝓘(𝕜).prod 𝓘(𝕜, E)) 𝓘(𝕜, F) (fun p : U ↦ f p) p =
      fderiv 𝕜 f p ∘L (openTangentSpaceModelSpaceEquiv p).toContinuousLinearMap :=
    ContinuousLinearMap.ext mfderiv_comp_subtypeVal_prod_apply
  rw [h]
  exact hf.comp ContinuousLinearMap.isInvertible_equiv

variable {G' : Type*} [TopologicalSpace G'] {F' : Type*} [NormedAddCommGroup F']
  [NormedSpace 𝕜 F'] {J' : ModelWithCorners 𝕜 F' G'} {N' : Type*} [TopologicalSpace N']
  [ChartedSpace G' N']

/-- The differential of `id × φ` keeps the time component of a tangent vector and applies the
differential of `φ` to its space component. -/
theorem tangentSpaceTimeProdEquiv_mfderiv_prodMap_id {φ : N' → N} {p : 𝕜 × N'}
    (hφ : MDifferentiableAt J' J φ p.2) (w : TangentSpace (𝓘(𝕜).prod J') p) :
    tangentSpaceTimeProdEquiv (J := J) (p.1, φ p.2)
        (mfderiv (𝓘(𝕜).prod J') (𝓘(𝕜).prod J) (Prod.map id φ) p w) =
      ((tangentSpaceTimeProdEquiv p w).1,
        mfderiv J' J φ p.2 (tangentSpaceTimeProdEquiv p w).2) := by
  have h := mfderiv_prodMap_apply (I := 𝓘(𝕜)) (I' := 𝓘(𝕜)) (f := id) (p := p)
    mdifferentiableAt_id hφ (tangentSpaceProdEquiv p w)
  rw [ContinuousLinearEquiv.symm_apply_apply, mfderiv_id] at h
  -- `Prod.map id φ p` and `(p.1, φ p.2)` agree definitionally.
  have h' : tangentSpaceProdEquiv (I := 𝓘(𝕜)) (J := J) (p.1, φ p.2)
      (mfderiv (𝓘(𝕜).prod J') (𝓘(𝕜).prod J) (Prod.map id φ) p w) =
      ((tangentSpaceProdEquiv p w).1, mfderiv J' J φ p.2 (tangentSpaceProdEquiv p w).2) :=
    (congrArg (tangentSpaceProdEquiv (I := 𝓘(𝕜)) (J := J) (p.1, φ p.2)) h).trans
      (ContinuousLinearEquiv.apply_symm_apply _ _)
  rw [tangentSpaceTimeProdEquiv_apply, tangentSpaceTimeProdEquiv_apply, h']

end TauCeti.Manifold
