/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Continuous
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Naturality
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.EquivariantMap

/-!
# Transport of connection forms along a smooth equivalence of principal bundles

Let `φ : P ≃ Q` be an equivalence of smooth principal `G`-bundles over `B`
(`TauCeti.PrincipalBundle.Equiv`) whose map of total spaces is smooth. The inverse of `φ` is then
smooth as well (`TauCeti.PrincipalBundle.Equiv.contMDiff_fiberwiseMap_symm`), and pullback along it
is a bijection `φ_*` from the connection forms on `P` to those on `Q`
(`TauCeti.PrincipalBundle.Equiv.connectionFormsEquiv`). It is characterized by `φ^* (φ_* A) = A`, is
functorial in `φ`, and commutes with translation by one-forms on the base. The connection forms `A`
and `φ_* A` have the same central curvature forms on the base; for circle bundles, they have the
same curvature two-form.

## Main definitions

* `TauCeti.PrincipalBundle.Equiv.connectionFormsEquiv`: the bijection `A ↦ φ_* A`.

## Main results

* `TauCeti.PrincipalBundle.Equiv.mpullback_connectionFormsEquiv`: `φ^* (φ_* A) = A`.
* `TauCeti.PrincipalBundle.Equiv.coe_connectionFormsEquiv_eq_add`:
  `φ_* (A + π^* a) = φ_* A + π^* a`.
* `TauCeti.PrincipalBundle.Equiv.connectionFormsEquiv_refl`,
  `TauCeti.PrincipalBundle.Equiv.connectionFormsEquiv_symm`,
  `TauCeti.PrincipalBundle.Equiv.connectionFormsEquiv_trans`: functoriality.
* `TauCeti.PrincipalBundle.Equiv.curvaturePairing_connectionFormsEquiv`: `c_L(φ_* A) = c_L(A)`.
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
        (fun g ↦ ManifoldTotalSpace.fiberwiseMap_smul (f := id)
          (fun b p a ↦ φ.symm.map_smul b p a.unop) (op g))⟩
  invFun A' := ⟨SmoothForm.mpullback _ hφ A'.val,
    mem_connectionForms_iff.2 <|
      (mem_connectionForms_iff.1 A'.property).mpullback _
        (fun g ↦ ManifoldTotalSpace.fiberwiseMap_smul (f := id)
          (fun b p a ↦ φ.map_smul b p a.unop) (op g))⟩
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

/-- Transport along the identity equivalence is the identity. -/
@[simp]
theorem connectionFormsEquiv_refl :
    (Equiv.refl G P).connectionFormsEquiv contMDiff_fiberwiseMap_refl =
      _root_.Equiv.refl (connectionForms G P IB IG) := by
  ext1 A
  refine Subtype.ext ?_
  rw [coe_connectionFormsEquiv]
  exact (SmoothForm.mpullback_congr _ contMDiff_id ManifoldTotalSpace.fiberwiseMap_id _).trans
    (LinearMap.congr_fun SmoothForm.mpullback_id _)

/-- Transport along the inverse equivalence is the inverse transport. -/
theorem connectionFormsEquiv_symm :
    φ.symm.connectionFormsEquiv (φ.contMDiff_fiberwiseMap_symm hφ) =
      (φ.connectionFormsEquiv hφ).symm := by
  ext1 A
  exact Subtype.ext (by rw [coe_connectionFormsEquiv, coe_connectionFormsEquiv_symm]; rfl)

/-- Transport along a composite equivalence is the composite of the transports:
`(ψ ∘ φ)_* = ψ_* ∘ φ_*`. -/
theorem connectionFormsEquiv_trans
    {R : B → Type*} [TopologicalSpace (TotalSpace G R)] [∀ b, TopologicalSpace (R b)]
    [FiberBundle G R] [∀ b, MulAction Gᵐᵒᵖ (R b)] [PrincipalBundle G R]
    [ContMDiffFiberBundle ∞ G R IB IG] (ψ : Equiv G Q R)
    (hψ : ContMDiff (IB.prod IG) (IB.prod IG) ∞
      (fiberwiseMap (F := G) (F' := G) fun b ↦ ψ.toEquiv b)) :
    (φ.trans ψ).connectionFormsEquiv (φ.contMDiff_fiberwiseMap_trans ψ hφ hψ) =
      (φ.connectionFormsEquiv hφ).trans (ψ.connectionFormsEquiv hψ) := by
  ext1 A
  refine Subtype.ext ?_
  rw [_root_.Equiv.trans_apply, coe_connectionFormsEquiv, coe_connectionFormsEquiv,
    coe_connectionFormsEquiv, SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (ManifoldTotalSpace.fiberwiseMap_comp
    (fun b ↦ φ.symm.toEquiv b) (fun b ↦ ψ.symm.toEquiv b)) _

section Curvature

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {β : EG →L[ℝ] EG →L[ℝ] EG}
  {L : EG →L[ℝ] F}

/-- **Transport preserves the central curvature forms**: `c_L(φ_* A) = c_L(A)` for every continuous
linear map `L` on the Lie algebra which is invariant under the adjoint action. -/
@[simp]
theorem curvaturePairing_connectionFormsEquiv
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X)
    (A : connectionForms G P IB IG) :
    (mem_connectionForms_iff.1 (φ.connectionFormsEquiv hφ A).property).curvaturePairing hβ hL =
      (mem_connectionForms_iff.1 A.property).curvaturePairing hβ hL := by
  have h := (mem_connectionForms_iff.1 A.property).mpullback_curvaturePairing (hβ := hβ) (hL := hL)
    (φ.contMDiff_fiberwiseMap_symm hφ) contMDiff_id
    (ManifoldTotalSpace.proj_fiberwiseMap _)
    (mem_connectionForms_iff.1 (φ.connectionFormsEquiv hφ A).property)
  exact h.symm.trans (LinearMap.congr_fun SmoothForm.mpullback_id _)

end Curvature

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
  rw [IsConnectionForm.circleCurvature_def, IsConnectionForm.circleCurvature_def,
    curvaturePairing_connectionFormsEquiv]

end Circle

end TauCeti.PrincipalBundle.Equiv
