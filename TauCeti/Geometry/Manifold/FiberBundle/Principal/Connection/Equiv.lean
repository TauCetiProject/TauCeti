/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Conjugate
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Equivariant
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action
public import TauCeti.Topology.FiberBundle.Principal.Equiv

/-!
# Transport of connection forms along a smooth equivalence of principal bundles

Let `φ : P ≃ Q` be an equivalence of smooth principal `G`-bundles over `B`
(`TauCeti.PrincipalBundle.Equiv`) whose map of total spaces is smooth. The inverse of `φ` is then
smooth as well, and pullback along it is a bijection `φ_*` from the connection forms on `P` to those
on `Q` (`TauCeti.PrincipalBundle.Equiv.connectionFormsEquiv`). It is characterized by
`φ^* (φ_* A) = A`, and commutes with translation by one-forms on the base. For circle bundles, `A`
and `φ_* A` have the same curvature two-form on the base.

## Main definitions

* `TauCeti.PrincipalBundle.Equiv.connectionFormsEquiv`: the bijection `A ↦ φ_* A`.

## Main results

* `TauCeti.PrincipalBundle.Equiv.contMDiff_fiberwiseMap_symm`: the inverse of a smooth equivalence
  is smooth.
* `TauCeti.PrincipalBundle.Equiv.mpullback_connectionFormsEquiv`: `φ^* (φ_* A) = A`.
* `TauCeti.PrincipalBundle.Equiv.coe_connectionFormsEquiv_eq_add`:
  `φ_* (A + π^* a) = φ_* A + π^* a`.
* `TauCeti.PrincipalBundle.Equiv.circleCurvature_connectionFormsEquiv`: `F_{φ_* A} = F_A` for circle
  bundles.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (fiberwiseMap)

namespace TauCeti.PrincipalBundle.Equiv

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P Q : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  (φ : Equiv G P Q)
  (hφ : ContMDiff (IB.prod IG) (IB.prod IG) ∞
    (fiberwiseMap (F := G) (F' := G) fun b ↦ φ.toEquiv b))

include hφ in
/-- **The inverse of a smooth equivalence of principal bundles is smooth.** -/
theorem contMDiff_fiberwiseMap_symm :
    ContMDiff (IB.prod IG) (IB.prod IG) ∞
      (fiberwiseMap (F := G) (F' := G) fun b ↦ φ.symm.toEquiv b) :=
  contMDiff_symm_of_equivariant (fun b ↦ φ.toEquiv b) (fun b g p ↦ φ.map_smul b p g) hφ

include hφ in
/-- The map of total spaces of a smooth equivalence of principal bundles is equivariant. -/
private theorem fiberwiseMap_op_smul (g : G) (x : ManifoldTotalSpace G P) :
    fiberwiseMap (F := G) (F' := G) (fun b ↦ φ.toEquiv b) (op g • x) =
      op g • fiberwiseMap (F := G) (F' := G) (fun b ↦ φ.toEquiv b) x := by
  simpa only [coe_diffeomorphOfEquivariant] using
    diffeomorphOfEquivariant_op_smul (fun b ↦ φ.toEquiv b) (fun b g p ↦ φ.map_smul b p g) hφ g x

section Connection

variable [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffFiberBundle ∞ G Q IB IG]

/-- Pulling back along a smooth equivalence and then along its inverse is the identity on forms. -/
theorem mpullback_mpullback_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (α : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    SmoothForm.mpullback _ hφ
      (SmoothForm.mpullback _ (φ.contMDiff_fiberwiseMap_symm hφ) α) = α := by
  rw [SmoothForm.mpullback_mpullback]
  refine (SmoothForm.mpullback_congr _ contMDiff_id ?_ α).trans
    (LinearMap.congr_fun SmoothForm.mpullback_id α)
  rw [← ManifoldTotalSpace.fiberwiseMap_comp]
  simp

/-- **Transport of connection forms along a smooth equivalence** `φ : P ≃ Q` of principal bundles:
the bijection `A ↦ φ_* A = (φ⁻¹)^* A` from the connection forms on `P` to those on `Q`, with inverse
`A' ↦ φ^* A'`. -/
def connectionFormsEquiv : connectionForms G P IB IG ≃ connectionForms G Q IB IG where
  toFun A := ⟨SmoothForm.mpullback _ (φ.contMDiff_fiberwiseMap_symm hφ) A.val,
    mem_connectionForms_iff.2 <|
      (mem_connectionForms_iff.1 A.property).mpullback _
        (φ.symm.fiberwiseMap_op_smul (φ.contMDiff_fiberwiseMap_symm hφ))⟩
  invFun A' := ⟨SmoothForm.mpullback _ hφ A'.val,
    mem_connectionForms_iff.2 <|
      (mem_connectionForms_iff.1 A'.property).mpullback _ (φ.fiberwiseMap_op_smul hφ)⟩
  left_inv A := Subtype.ext (φ.mpullback_mpullback_symm hφ A.val)
  right_inv A' := Subtype.ext
    (φ.symm.mpullback_mpullback_symm (φ.contMDiff_fiberwiseMap_symm hφ) A'.val)

/-- The transport of a connection form is its pullback along the inverse equivalence. -/
theorem coe_connectionFormsEquiv (A : connectionForms G P IB IG) :
    (φ.connectionFormsEquiv hφ A).val =
      SmoothForm.mpullback _ (φ.contMDiff_fiberwiseMap_symm hφ) A.val :=
  (rfl)

/-- The inverse transport of a connection form is its pullback along the equivalence. -/
theorem coe_connectionFormsEquiv_symm (A' : connectionForms G Q IB IG) :
    ((φ.connectionFormsEquiv hφ).symm A').val = SmoothForm.mpullback _ hφ A'.val :=
  (rfl)

/-- **The transported connection form pulls back to the original one**: `φ^* (φ_* A) = A`. -/
@[simp]
theorem mpullback_connectionFormsEquiv (A : connectionForms G P IB IG) :
    SmoothForm.mpullback _ hφ (φ.connectionFormsEquiv hφ A).val = A.val :=
  φ.mpullback_mpullback_symm hφ A.val

/-- **Uniqueness of the transported connection form**: `φ_* A` is the only connection form on `Q`
pulling back to `A`. -/
theorem eq_connectionFormsEquiv_iff {A : connectionForms G P IB IG}
    {A' : connectionForms G Q IB IG} :
    A' = φ.connectionFormsEquiv hφ A ↔ SmoothForm.mpullback _ hφ A'.val = A.val := by
  rw [← _root_.Equiv.symm_apply_eq, Subtype.ext_iff, coe_connectionFormsEquiv_symm]

/-- **Transport commutes with translations**: if `A' = A + π^* a` for a `𝔤`-valued one-form `a` on
the base, then `φ_* A' = φ_* A + π^* a`. -/
theorem coe_connectionFormsEquiv_eq_add {A A' : connectionForms G P IB IG}
    {a : SmoothForm IB B EG 1}
    (h : A'.val = A.val +
      SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a) :
    (φ.connectionFormsEquiv hφ A').val = (φ.connectionFormsEquiv hφ A).val +
      SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ G Q IB IG) a := by
  rw [coe_connectionFormsEquiv, coe_connectionFormsEquiv, h, map_add,
    mpullback_fiberwiseMap_mpullback_proj]

end Connection

section Circle

variable [IsManifold IB ∞ B]
  {P Q : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)]
  (φ : Equiv Circle P Q)
  (hφ : ContMDiff (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) ∞
    (fiberwiseMap (F := Circle) (F' := Circle) fun b ↦ φ.toEquiv b))

/-- **Transport preserves the curvature**: `F_{φ_* A} = F_A` for the real curvature two-forms on the
base. -/
@[simp]
theorem circleCurvature_connectionFormsEquiv [IB.Boundaryless]
    (A : connectionForms Circle P IB (𝓡 1)) :
    (mem_connectionForms_iff.1 (φ.connectionFormsEquiv hφ A).property).circleCurvature =
      (mem_connectionForms_iff.1 A.property).circleCurvature := by
  have hA := mem_connectionForms_iff.1 A.property
  have hsub := ManifoldTotalSpace.isSubmersion_proj ∞ Circle Q IB (𝓡 1)
  refine SmoothForm.mpullback_injective_of_surjective hsub.contMDiff
    (ManifoldTotalSpace.proj_surjective Circle Q) (hsub.surjective_mfderiv (by simp)) ?_
  -- Both sides are `d` of the real weight of `φ_* A = (φ⁻¹)^* A`.
  rw [hA.mpullback_proj_circleCurvature_eq_mextDerivₗ (φ.contMDiff_fiberwiseMap_symm hφ),
    IsConnectionForm.mpullback_proj_circleCurvature_eq_mextDerivₗ
      (P := Q) (f := fun _ ↦ id) (by simpa using contMDiff_id), coe_connectionFormsEquiv]
  congr 2
  exact (SmoothForm.mpullback_congr _ contMDiff_id ManifoldTotalSpace.fiberwiseMap_id _).trans
    (LinearMap.congr_fun SmoothForm.mpullback_id _)

end Circle

end TauCeti.PrincipalBundle.Equiv
