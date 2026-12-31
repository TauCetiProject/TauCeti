/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Associated.EquivariantMap
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Equiv
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Equivariant
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Basic
public import TauCeti.Topology.VectorBundle.Associated.Equiv

/-!
# Smooth equivalences of principal bundles and their associated vector bundles

An equivalence `φ : P ≃ Q` of principal `G`-bundles induces the isomorphism
`Φ : P ×_G F ≃ Q ×_G F`, `[p, v] ↦ [φ p, v]`, of associated vector bundles
(`TauCeti.PrincipalBundle.Equiv.associatedContinuousLinearEquiv`). If `φ` is `C^n` on total spaces,
then so is `Φ`, and `Φ` acts on `C^n` sections by an isomorphism of modules over the `C^n` functions
(`TauCeti.PrincipalBundle.Equiv.associatedSectionEquiv`), functorially in `φ`. For smooth real
bundles, a connection form `A` on `P` and a connection form `A'` on `Q` with `φ^* A' = A` induce
covariant derivatives intertwined by `Φ`: `∇^{A'}_v (Φ σ) = Φ (∇^A_v σ)`.

## Main definitions

* `TauCeti.PrincipalBundle.Equiv.associatedSectionEquiv`: the action of a `C^n` equivalence of
  principal bundles on the `C^n` sections of an associated vector bundle.

## Main results

* `TauCeti.PrincipalBundle.Equiv.contMDiff_associatedContinuousLinearEquiv`: the induced isomorphism
  of associated bundles is `C^n`.
* `TauCeti.PrincipalBundle.Equiv.associatedSectionEquiv_refl`,
  `TauCeti.PrincipalBundle.Equiv.associatedSectionEquiv_symm`,
  `TauCeti.PrincipalBundle.Equiv.associatedSectionEquiv_trans`: functoriality of the action on
  sections.
* `TauCeti.PrincipalBundle.Equiv.covariantDerivative_associatedContinuousLinearEquiv`: it
  intertwines the covariant derivatives of connection forms related by pullback.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections) and Chapter III, §1 (covariant differentiation on
  associated bundles).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (fiberwiseMap)

namespace TauCeti.PrincipalBundle.Equiv

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω} {B G F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P Q : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [DistribMulAction G F] [SMulCommClass G 𝕜 F]
  [ContinuousSMul G F] [ContMDiffSMul IG 𝓘(𝕜, F) n G F]
  (φ : Equiv G P Q)
  (hφ : ContMDiff (IB.prod IG) (IB.prod IG) n
    (fiberwiseMap (F := G) (F' := G) fun b ↦ φ.toEquiv b))

include hφ in
/-- **The isomorphism of associated bundles induced by a `C^n` equivalence of principal bundles is
`C^n`** on total spaces. -/
theorem contMDiff_associatedContinuousLinearEquiv :
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      fun v : TotalSpace F (AssociatedBundle G P F) ↦
        TotalSpace.mk' F v.proj (φ.associatedContinuousLinearEquiv 𝕜 F v.proj v.snd) :=
  ContMDiff.associatedBundle_of_apply_mk_eq_mk (f := id) hφ contDiff_id
    (fun _ p v ↦ φ.associatedContinuousLinearEquiv_mk p v) contMDiff_id

variable (F) [LieGroup IG n G] [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

/-- **The action of a `C^n` equivalence of principal bundles on `C^n` sections** of an associated
vector bundle, `σ ↦ Φ σ` for `Φ [p, v] = [φ p, v]`, as an isomorphism of modules over the `C^n`
functions on the base. -/
def associatedSectionEquiv :
    Cₛ^n⟮IB; F, AssociatedBundle G P F⟯ ≃ₗ[C^n⟮IB, B; 𝕜⟯] Cₛ^n⟮IB; F, AssociatedBundle G Q F⟯ :=
  (ContMDiffSection.mapEquiv
    (fun b ↦ (φ.associatedContinuousLinearEquiv 𝕜 F b).toLinearEquiv)
    (φ.contMDiff_associatedContinuousLinearEquiv hφ)
    (by
      simpa using φ.symm.contMDiff_associatedContinuousLinearEquiv (F := F)
        (φ.contMDiff_fiberwiseMap_symm hφ))).toAddEquiv.toLinearEquiv
    fun f σ ↦ ContMDiffSection.ext fun b ↦ by simp

variable {F}

/-- The action on sections is taken pointwise. -/
@[simp]
theorem associatedSectionEquiv_apply (σ : Cₛ^n⟮IB; F, AssociatedBundle G P F⟯) (b : B) :
    φ.associatedSectionEquiv F hφ σ b = φ.associatedContinuousLinearEquiv 𝕜 F b (σ b) :=
  ContMDiffSection.mapEquiv_apply _ _ _ σ b

/-- The inverse action on sections is taken pointwise. -/
@[simp]
theorem associatedSectionEquiv_symm_apply (σ : Cₛ^n⟮IB; F, AssociatedBundle G Q F⟯) (b : B) :
    (φ.associatedSectionEquiv F hφ).symm σ b =
      (φ.associatedContinuousLinearEquiv 𝕜 F b).symm (σ b) := by
  obtain ⟨σ, rfl⟩ := (φ.associatedSectionEquiv F hφ).surjective σ
  rw [LinearEquiv.symm_apply_apply, associatedSectionEquiv_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The identity equivalence acts on sections as the identity. -/
@[simp]
theorem associatedSectionEquiv_refl :
    (Equiv.refl G P).associatedSectionEquiv (IB := IB) (IG := IG) (n := n) F
      contMDiff_fiberwiseMap_refl = LinearEquiv.refl _ _ := by
  ext σ b
  simp

/-- The inverse equivalence acts on sections by the inverse isomorphism. -/
theorem associatedSectionEquiv_symm :
    φ.symm.associatedSectionEquiv F (φ.contMDiff_fiberwiseMap_symm hφ) =
      (φ.associatedSectionEquiv F hφ).symm := by
  ext σ b
  simp

/-- A composite equivalence acts on sections by the composite isomorphism. -/
theorem associatedSectionEquiv_trans
    {R : B → Type*} [TopologicalSpace (TotalSpace G R)] [∀ b, TopologicalSpace (R b)]
    [FiberBundle G R] [∀ b, MulAction Gᵐᵒᵖ (R b)] [PrincipalBundle G R] (ψ : Equiv G Q R)
    (hψ : ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := G) (F' := G) fun b ↦ ψ.toEquiv b)) :
    (φ.trans ψ).associatedSectionEquiv F (φ.contMDiff_fiberwiseMap_trans ψ hφ hψ) =
      (φ.associatedSectionEquiv F hφ).trans (ψ.associatedSectionEquiv F hψ) := by
  ext σ b
  simp

end Smooth

variable {B G F : Type*}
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
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DistribMulAction G F] [SMulCommClass G ℝ F]
  [ContinuousSMul G F]
  (φ : Equiv G P Q)
  (hφ : ContMDiff (IB.prod IG) (IB.prod IG) ∞
    (fiberwiseMap (F := G) (F' := G) fun b ↦ φ.toEquiv b))

variable [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffFiberBundle ∞ G Q IB IG]
  [FiniteDimensional ℝ F] [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

/-- **A smooth equivalence of principal bundles intertwines the covariant derivatives of related
connections.** If `φ^* A' = A` for a connection form `A'` on `Q`, then, for a section `σ` of
`P ×_G F` differentiable at `x`, `∇^{A'}_v (Φ σ) = Φ (∇^A_v σ)`. -/
theorem covariantDerivative_associatedContinuousLinearEquiv
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G Q) EG 1}
    (hA' : IsConnectionForm A') (hAA' : SmoothForm.mpullback _ hφ A' = A)
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative A'
        (fun y ↦ φ.associatedContinuousLinearEquiv ℝ F y (σ y)) x v =
      φ.associatedContinuousLinearEquiv ℝ F x
        (AssociatedBundle.covariantDerivative A σ x v) := by
  refine AssociatedBundle.covariantDerivative_comp_of_apply_mk_eq_mk (MonoidHom.id G)
    mdifferentiableAt_id (fun b ↦ φ.toEquiv b) hφ (ContinuousLinearMap.id ℝ F) (fun _ _ ↦ rfl)
    (fun b ↦ φ.associatedContinuousLinearEquiv ℝ F b)
    (fun _ p v ↦ φ.associatedContinuousLinearEquiv_mk p v) hA' ?_ hσ v
  have hd : (MonoidHom.id G).groupLieAlgebraMap IG IG = ContinuousLinearMap.id ℝ EG := by
    rw [MonoidHom.groupLieAlgebraMap_id]
    -- The Lie algebra `GroupLieAlgebra IG G` is the model space `EG`.
    rfl
  rw [hAA', hd, SmoothForm.mapCoeff_id, LinearMap.id_apply]

end TauCeti.PrincipalBundle.Equiv
