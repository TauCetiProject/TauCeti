/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Functor
public import TauCeti.RepresentationTheory.Automorphic.DerivedAction

/-!
# Pulling back smooth functions of finite level along homomorphisms

Let `φ : P → G` be a smooth homomorphism of real Lie groups and `ψ : D' → D` a continuous
homomorphism of topological groups. Composition with `φ × ψ` takes smooth functions of finite level
on `G × D` to smooth functions of finite level on `P × D'`. In the adelic application `P × D'` is
the group of adelic points of an algebraic subgroup, such as a parabolic subgroup, and the map is
restriction to it; or it is the group of adelic points of a parabolic subgroup mapping to those of
its Levi quotient, and the map is inflation.

The pullback `TauCeti.adelicSmoothFunctions.comap` is a homomorphism of complex algebras. It
intertwines right translation by the image of `y` with right translation by `y`
(`comap_rightTranslate`), and right differentiation along `dφ X` with right differentiation along
`X` (`comap_derivedAction`, and `comap_lie` for the bracket of the Lie module).
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct
open Manifold

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {D' : Type*} [Group D'] [TopologicalSpace D']

section Monoid

variable [Monoid G] [Monoid P] (φ : ContMDiffMonoidMorphism I' I ∞ P G) (ψ : D' →ₜ* D)

/-- Pulling back along `φ × ψ` takes level `J` to the level `ψ ⁻¹ J`. -/
theorem comp_prodMap_mem_level {J : Subgroup D} {f : G × D → ℂ} (hf : f ∈ level I G J) :
    f ∘ Prod.map φ ψ ∈ level I' P (J.comap ψ.toMonoidHom) := by
  rw [mem_level_iff] at hf
  refine mem_level_iff.2 ⟨fun t ↦ (hf.1 (ψ t)).comp φ.contMDiff_toFun, fun x u hu ↦ ?_⟩
  refine mem_rightTranslationStabilizer.2 fun t ↦ ?_
  simpa using mem_rightTranslationStabilizer.1 (hf.2 (φ x) hu) (ψ t)

/-- The **pullback** of smooth functions of finite level along a smooth homomorphism `φ` in the
archimedean variable and a continuous homomorphism `ψ` in the finite variable. -/
def comap : adelicSmoothFunctions I G D →ₐ[ℂ] adelicSmoothFunctions I' P D' where
  toFun f := ⟨f.val ∘ Prod.map φ ψ, by
    obtain ⟨J, hJ⟩ := mem_iff.1 f.property
    exact level_le (J.comap ψ.toMonoidHom ψ.continuous) (comp_prodMap_mem_level φ ψ hJ)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem comap_apply (f : adelicSmoothFunctions I G D) (x : P × D') :
    (comap φ ψ f).val x = f.val (φ x.1, ψ x.2) :=
  (rfl)

/-- The pullback of a function of level `J` has level `ψ ⁻¹ J`. -/
theorem comap_mem_level {J : Subgroup D} {f : adelicSmoothFunctions I G D}
    (hf : f.val ∈ level I G J) : (comap φ ψ f).val ∈ level I' P (J.comap ψ.toMonoidHom) :=
  comp_prodMap_mem_level φ ψ hf

@[simp]
theorem comap_id : comap (ContMDiffMonoidMorphism.id (I := I) (n := ∞) (G := G))
    (ContinuousMonoidHom.id D) = AlgHom.id ℂ (adelicSmoothFunctions I G D) :=
  AlgHom.ext fun f ↦ Subtype.ext (funext fun x ↦ by simp)

/-- Pulling back twice is pulling back along the composite. -/
theorem comap_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace H'' Q] [Monoid Q] {D'' : Type*} [Group D''] [TopologicalSpace D'']
    (φ' : ContMDiffMonoidMorphism I'' I' ∞ Q P) (ψ' : D'' →ₜ* D') :
    comap (φ.comp φ') (ψ.comp ψ') = (comap φ' ψ').comp (comap φ ψ) :=
  AlgHom.ext fun f ↦ Subtype.ext (funext fun x ↦ by simp)

/-- The archimedean slices of the pullback are the pullbacks of the slices. -/
theorem coe_slice_comap (f : adelicSmoothFunctions I G D) (t : D') :
    ⇑(slice I' P t (comap φ ψ f)) = slice I G (ψ t) f ∘ φ := by
  funext x
  simp

/-- Pullback intertwines right translations. -/
theorem comap_rightTranslate [ContMDiffMul I ∞ G] [ContMDiffMul I' ∞ P]
    [ContinuousConstSMul (ConjAct D) D] [ContinuousConstSMul (ConjAct D') D'] (y : P × D')
    (f : adelicSmoothFunctions I G D) :
    comap φ ψ (rightTranslate I G D (φ y.1, ψ y.2) f) =
      rightTranslate I' P D' y (comap φ ψ f) :=
  Subtype.ext (funext fun x ↦ by simp)

/-- Pullback intertwines right translations in the finite variable. -/
theorem comap_finiteRightTranslate [ContinuousConstSMul (ConjAct D) D]
    [ContinuousConstSMul (ConjAct D') D'] (t : D') (f : adelicSmoothFunctions I G D) :
    comap φ ψ (finiteRightTranslate I G D (ψ t) f) =
      finiteRightTranslate I' P D' t (comap φ ψ f) :=
  Subtype.ext (funext fun x ↦ by simp)

variable [ContMDiffMul I ∞ G] [ContinuousConstSMul (ConjAct D) D] {φ ψ}

/-- The pullbacks of the translates of `f` give the values of `f`. -/
theorem comap_rightTranslate_apply (f : adelicSmoothFunctions I G D) (g : G) (t : D)
    (x : P × D') :
    (comap φ ψ (rightTranslate I G D (g, t) f)).val x = f.val (φ x.1 * g, ψ x.2 * t) := by
  simp

/-- If every element of `G` is the product of an element of the image of `P` and a member of a
family `κ`, then a function on `G × D` is determined by the pullbacks of its translates by the
members of the family and by `D`. -/
theorem ext_of_comap_rightTranslate_eq {K : Type*} {κ : K → G}
    (hG : ∀ g : G, ∃ p k, φ p * κ k = g) {f f' : adelicSmoothFunctions I G D}
    (h : ∀ k t, comap φ ψ (rightTranslate I G D (κ k, t) f) =
      comap φ ψ (rightTranslate I G D (κ k, t) f')) : f = f' := by
  refine Subtype.ext (funext fun ⟨g, t⟩ ↦ ?_)
  obtain ⟨p, k, rfl⟩ := hG g
  simpa using congrFun (congrArg Subtype.val (h k t)) (p, 1)

end Monoid

section Group

variable [Group G] [Group P] (φ : ContMDiffMonoidMorphism I' I ∞ P G) (ψ : D' →ₜ* D)

/-- The pullback of a left `Γ`-invariant function is left invariant under the preimage of `Γ`. -/
theorem comap_mem_leftInvariant {Γ : Subgroup (G × D)} {f : adelicSmoothFunctions I G D}
    (hf : f ∈ leftInvariant I Γ) :
    comap φ ψ f ∈ leftInvariant I' (Γ.comap (φ.toMonoidHom.prodMap ψ.toMonoidHom)) :=
  mem_leftInvariant_iff.2 fun γ hγ x ↦ by
    simpa [Prod.map] using mem_leftInvariant_iff.1 hf _ hγ (φ x.1, ψ x.2)

variable [LieGroup I ∞ G] [CompleteSpace E] [LieGroup I' ∞ P] [CompleteSpace E']

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

omit φ ψ in
/-- **Right differentiation of a pullback composed with a left translation.** If `F (x, t)` is
`f (b * φ x, θ t)` for a smooth homomorphism `φ`, a fixed `b` and any map `θ` of the finite
variable, then the derivative of `F` along `X` is obtained in the same way from the derivative of
`f` along `dφ X`, because left-invariant vector fields are invariant under translation by `b`. -/
theorem lie_apply_of_forall_apply_eq_mul (φ : ContMDiffMonoidMorphism I' I ∞ P G)
    {f : adelicSmoothFunctions I G D} {F : adelicSmoothFunctions I' P D'} {b : G} {θ : D' → D}
    (h : ∀ x t, F.val (x, t) = f.val (b * φ x, θ t)) (X : ℂ ⊗[ℝ] GroupLieAlgebra I' P) (x : P)
    (t : D') :
    ⁅X, F⁆.val (x, t) =
      ⁅(φ.toMonoidHom.groupLieAlgebraMap I' I).toLinearMap.baseChange ℂ X, f⁆.val
        (b * φ x, θ t) := by
  rw [lie_eq_derivedAction, lie_eq_derivedAction]
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    have hslice : ⇑(slice I' P t F) = (slice I G (θ t) f ∘ fun y ↦ b * y) ∘ φ := by
      funext x
      simp [h]
    have hφ : MDifferentiableAt I' I φ x := φ.contMDiff_toFun.mdifferentiableAt (by simp)
    have hf := (slice I G (θ t) f).contMDiff.mdifferentiableAt (x := b * φ x) (by simp)
    have hb : MDifferentiableAt I I (fun y ↦ b * y) (φ x) := mdifferentiableAt_mul_left
    have key : (derivedAction I' P D' (1 ⊗ₜ[ℝ] X) F).val (x, t) =
        (derivedAction I G D (1 ⊗ₜ[ℝ] φ.toMonoidHom.groupLieAlgebraMap I' I X) f).val
          (b * φ x, θ t) := by
      rw [derivedAction_one_tmul_apply, derivedAction_one_tmul_apply, hslice,
        mvfderiv_comp_apply x (hf.comp (φ x) hb) hφ, φ.mfderiv_mulInvariantVectorField,
        mvfderiv_comp_apply (φ x) hf hb, mfderiv_mul_left_mulInvariantVectorField]
    rw [LinearMap.baseChange_tmul, TensorProduct.tmul_eq_smul_one_tmul z X,
      TensorProduct.tmul_eq_smul_one_tmul z]
    simp only [map_smul, LinearMap.smul_apply]
    exact congrArg (z • ·) key
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply]
    exact congrArg₂ (· + ·) hX hY

/-- Pullback intertwines the actions of the complexified Lie algebras. -/
theorem comap_derivedAction (X : ℂ ⊗[ℝ] GroupLieAlgebra I' P)
    (f : adelicSmoothFunctions I G D) :
    comap φ ψ (derivedAction I G D
        ((φ.toMonoidHom.groupLieAlgebraMap I' I).toLinearMap.baseChange ℂ X) f) =
      derivedAction I' P D' X (comap φ ψ f) := by
  refine Subtype.ext (funext fun ⟨x, t⟩ ↦ ?_)
  have h := lie_apply_of_forall_apply_eq_mul φ (f := f) (F := comap φ ψ f) (b := 1) (θ := ψ)
    (fun x t ↦ by simp) X x t
  rw [one_mul] at h
  exact ((comap_apply φ ψ _ _).trans h.symm)

/-- Pullback intertwines right differentiation along a real tangent vector `X` with right
differentiation along its image. -/
theorem comap_derivedAction_one_tmul (X : GroupLieAlgebra I' P)
    (f : adelicSmoothFunctions I G D) :
    comap φ ψ (derivedAction I G D (1 ⊗ₜ[ℝ] φ.toMonoidHom.groupLieAlgebraMap I' I X) f) =
      derivedAction I' P D' (1 ⊗ₜ[ℝ] X) (comap φ ψ f) :=
  comap_derivedAction φ ψ (1 ⊗ₜ[ℝ] X) f

/-- Pullback intertwines the actions of the complexified Lie algebras: the form of
`comap_derivedAction` for the brackets of the Lie modules. -/
theorem comap_lie (X : ℂ ⊗[ℝ] GroupLieAlgebra I' P) (f : adelicSmoothFunctions I G D) :
    comap φ ψ ⁅(φ.toMonoidHom.groupLieAlgebraMap I' I).toLinearMap.baseChange ℂ X, f⁆ =
      ⁅X, comap φ ψ f⁆ := by
  rw [lie_eq_derivedAction, lie_eq_derivedAction, comap_derivedAction]

end Group

end TauCeti.adelicSmoothFunctions
