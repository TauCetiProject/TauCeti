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
`X` (`comap_derivedAction`).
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

/-- Pullback intertwines right differentiation along a real tangent vector `X` with right
differentiation along its image. -/
theorem comap_derivedAction_one_tmul (X : GroupLieAlgebra I' P)
    (f : adelicSmoothFunctions I G D) :
    comap φ ψ (derivedAction I G D (1 ⊗ₜ[ℝ] φ.toMonoidHom.groupLieAlgebraMap I' I X) f) =
      derivedAction I' P D' (1 ⊗ₜ[ℝ] X) (comap φ ψ f) := by
  refine Subtype.ext (funext fun ⟨x, t⟩ ↦ ?_)
  have hφ : MDifferentiableAt I' I φ x := φ.contMDiff_toFun.mdifferentiableAt (by simp)
  rw [comap_apply, derivedAction_one_tmul_apply, derivedAction_one_tmul_apply, coe_slice_comap,
    mvfderiv_comp_apply x ((slice I G (ψ t) f).contMDiff.mdifferentiableAt (by simp)) hφ,
    φ.mfderiv_mulInvariantVectorField]

/-- Pullback intertwines the actions of the complexified Lie algebras. -/
theorem comap_derivedAction (X : ℂ ⊗[ℝ] GroupLieAlgebra I' P)
    (f : adelicSmoothFunctions I G D) :
    comap φ ψ (derivedAction I G D
        ((φ.toMonoidHom.groupLieAlgebraMap I' I).toLinearMap.baseChange ℂ X) f) =
      derivedAction I' P D' X (comap φ ψ f) := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    rw [LinearMap.baseChange_tmul, TensorProduct.tmul_eq_smul_one_tmul z X,
      TensorProduct.tmul_eq_smul_one_tmul z]
    simp only [map_smul, LinearMap.smul_apply]
    exact congrArg (z • ·) (comap_derivedAction_one_tmul φ ψ X f)
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

end Group

end TauCeti.adelicSmoothFunctions
