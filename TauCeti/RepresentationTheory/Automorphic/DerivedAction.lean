/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
public import TauCeti.Geometry.Lie.Tangent.ComplexDerivation
public import TauCeti.RepresentationTheory.Automorphic.SmoothFunction
public import TauCeti.RingTheory.Derivation.Lie
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic

/-!
# Right differentiation of smooth functions of finite level

The real Lie algebra of the archimedean group acts through the left-invariant vector
fields, so the derivative in the direction `X` uses the curve `x exp(t X)`.
Complex-linear extension gives an action of the complexified Lie algebra and hence
of its universal enveloping algebra. Each operator preserves every open level.

The action is the Lie module structure on `adelicSmoothFunctions`. Use
`TauCeti.UniversalEnvelopingAlgebra.representation` for its extension to the enveloping
algebra. The formula `representation_eq_onSlices` identifies this extension with the
archimedean differential operator applied to each slice. The submodule
`leftInvariantLieSubmodule` is stable under every such operator.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), Definition 6.12.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct
open Manifold VectorField

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  {D : Type*} [Group D] [TopologicalSpace D]

variable (I G D) in
/-- Act by the same complex-linear operator on every archimedean slice. -/
def onSlices : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →ₐ[ℂ]
    Module.End ℂ (adelicSmoothFunctions I G D) where
  toFun T :=
    { toFun f := ⟨fun p ↦ T (slice I G p.2 f) p.1, by
        obtain ⟨J, h⟩ := mem_iff.mp f.property
        refine level_le J (mem_level_iff.mpr ⟨fun t ↦ (T (slice I G t f)).contMDiff, ?_⟩)
        intro x t u hu
        exact congrArg (fun a : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ ↦ T a x)
          (mem_level_iff_slice_mul.mp h t u hu)⟩
      map_add' f g := by
        refine Subtype.ext (funext fun p ↦ ?_)
        simp only [map_add, ContMDiffMap.coe_add, Subalgebra.coe_add, Pi.add_apply]
      map_smul' c f := by
        refine Subtype.ext (funext fun p ↦ ?_)
        simp only [map_smul, RingHom.id_apply, ContMDiffMap.complex_smul_apply,
          Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul] }
  map_one' := by
    ext f x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self, slice_apply]
  map_mul' S T := by
    ext f x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]
    exact congrArg (fun a : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ ↦ S a x.1)
      (ContMDiffMap.ext fun y ↦ by rw [slice_apply])
  map_zero' := by ext f x; rfl
  map_add' S T := by ext f x; rfl
  commutes' c := by
    ext f x
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, one_apply_eq_self, ContMDiffMap.complex_smul_apply, slice_apply,
      Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul]

@[simp]
theorem onSlices_apply (T : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : adelicSmoothFunctions I G D) (p : G × D) :
    (onSlices I G D T f).val p = T (slice I G p.2 f) p.1 := by rfl

@[simp]
theorem slice_onSlices (T : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : adelicSmoothFunctions I G D) (t : D) :
    slice I G t (onSlices I G D T f) = T (slice I G t f) := by
  ext x
  rw [slice_apply, onSlices_apply]

/-- Applying a fixed operator to every slice preserves even a prescribed level. -/
theorem onSlices_mem_level (T : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    {f : adelicSmoothFunctions I G D} {J : Subgroup D} (hf : f.val ∈ level I G J) :
    (onSlices I G D T f).val ∈ level I G J := by
  apply mem_level_iff_slice_mul.mpr
  intro t u hu
  rw [slice_onSlices, slice_onSlices, mem_level_iff_slice_mul.mp hf t u hu]

/-- The finite action commutes with any fixed archimedean operator. -/
theorem rightTranslate_one_mk_onSlices [Monoid G] [ContMDiffMul I ∞ G] [SeparatelyContinuousMul D]
    (t : D) (T : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (f : adelicSmoothFunctions I G D) :
    rightTranslate I G D (1, t) (onSlices I G D T f) =
      onSlices I G D T (rightTranslate I G D (1, t) f) := by
  exact ext_slice fun s ↦ by rw [slice_rightTranslate_one_mk, slice_onSlices,
    slice_onSlices, slice_rightTranslate_one_mk]

variable [Group G] [LieGroup I ∞ G] [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable (I G D) in
/-- The differentiated right action on smooth functions of finite level. -/
def derivedAction : (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆
    Module.End ℂ (adelicSmoothFunctions I G D) :=
  (onSlices I G D).toLieHom.comp
    ((Derivation.toLinearMapLieHom ℂ _).comp (Lie.complexLeftInvariantDerivation I G))

instance : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D) :=
  LieRingModule.compLieHom _ (derivedAction I G D)

instance : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D) :=
  LieModule.compLieHom _ (derivedAction I G D)

theorem lie_eq_derivedAction (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) :
    ⁅X, f⁆ = derivedAction I G D X f := by rfl

open TauCeti.UniversalEnvelopingAlgebra

/-- The canonical enveloping action applies the lifted operator to every slice. -/
theorem representation_eq_onSlices :
    representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D) =
      (onSlices I G D).comp (UniversalEnvelopingAlgebra.lift ℂ
        ((Derivation.toLinearMapLieHom ℂ _).comp (Lie.complexLeftInvariantDerivation I G))) := by
  refine UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun X ↦ ?_)
  apply LinearMap.ext
  intro f
  simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
    representation_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply, lie_eq_derivedAction,
    derivedAction, Derivation.toLinearMapLieHom_apply]

/-- Every operator in the enveloping algebra preserves the original finite level. -/
theorem representation_mem_level {J : Subgroup D}
    {f : adelicSmoothFunctions I G D} (hf : f.val ∈ level I G J)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    (representation ℂ _ (adelicSmoothFunctions I G D) u f).val ∈ level I G J := by
  rw [representation_eq_onSlices, AlgHom.comp_apply]
  exact onSlices_mem_level _ hf

/-- The action of the enveloping algebra commutes with finite translation. -/
theorem rightTranslate_one_mk_representation [SeparatelyContinuousMul D] (t : D)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : adelicSmoothFunctions I G D) :
    rightTranslate I G D (1, t) (representation ℂ _ (adelicSmoothFunctions I G D) u f) =
      representation ℂ _ (adelicSmoothFunctions I G D) u (rightTranslate I G D (1, t) f) := by
  rw [representation_eq_onSlices, AlgHom.comp_apply]
  exact rightTranslate_one_mk_onSlices _ _ _

@[simp]
theorem slice_derivedAction (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) (t : D) :
    slice I G t (derivedAction I G D X f) =
      Lie.complexLeftInvariantDerivation I G X (slice I G t f) := by
  rw [derivedAction, LieHom.comp_apply, LieHom.comp_apply, Derivation.toLinearMapLieHom_apply]
  exact slice_onSlices _ _ _

theorem derivedAction_one_tmul_apply (X : GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) (x : G) (t : D) :
    (derivedAction I G D (1 ⊗ₜ[ℝ] X) f).val (x, t) =
      mvfderiv I (slice I G t f) x (mulInvariantVectorField X x) := by
  rw [← slice_apply, slice_derivedAction, Lie.complexLeftInvariantDerivation_one_tmul_apply]

local instance instLieGroupOne : LieGroup I 1 G :=
  LieGroup.of_le (m := 1) (n := ∞) (by norm_num)

attribute [local instance] ContMDiffMul.boundarylessManifold

/-- Differentiate the archimedean component along
`x exp(s X)`, keeping the finite component `t` fixed. -/
theorem hasDerivAt_mul_mulInvariantExp_smul_zero (X : GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) (x : G) (t : D) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    HasDerivAt (fun s : ℝ ↦ f.val (x * mulInvariantExp (I := I) (G := G) (s • X), t))
      ((derivedAction I G D (1 ⊗ₜ[ℝ] X) f).val (x, t)) 0 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  rw [derivedAction_one_tmul_apply]
  have ha := ((slice I G t f).contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    |>.hasDerivAt_comp_mul_mulInvariantExp_smul_zero X
  simp only [slice_apply] at ha
  exact ha

section Translation

variable [SeparatelyContinuousMul D]

local instance instLieGroupThree : LieGroup I 3 G :=
  LieGroup.of_le (m := 3) (n := ∞) (by norm_num)

/-- Covariance of right differentiation on real tangent vectors. -/
theorem rightTranslate_derivedAction_one_tmul (y : G × D) (X : GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) :
    rightTranslate I G D y (derivedAction I G D (1 ⊗ₜ[ℝ] X) f) =
      derivedAction I G D (1 ⊗ₜ[ℝ] Lie.tangentAd (I := I) y.1 X)
        (rightTranslate I G D y f) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  refine Subtype.ext (funext fun ⟨x, t⟩ ↦ ?_)
  rw [rightTranslate_apply_mk]
  apply (hasDerivAt_mul_mulInvariantExp_smul_zero X f (x * y.1) (t * y.2)).unique
  refine (hasDerivAt_mul_mulInvariantExp_smul_zero (Lie.tangentAd (I := I) y.1 X)
    (rightTranslate I G D y f) x t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [rightTranslate_apply_mk, ← map_smul, ← Lie.conj_mulInvariantExp]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

private theorem derivedAction_one_tmul_mem_leftInvariant {Γ : Subgroup (G × D)}
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariant I Γ)
    (X : GroupLieAlgebra I G) :
    derivedAction I G D (1 ⊗ₜ[ℝ] X) f ∈ leftInvariant I Γ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  refine mem_leftInvariant_iff.mpr ?_
  rintro γ hγ ⟨x, t⟩
  apply (hasDerivAt_mul_mulInvariantExp_smul_zero X f (γ.1 * x) (γ.2 * t)).unique
  refine (hasDerivAt_mul_mulInvariantExp_smul_zero X f x t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [mul_assoc]
  exact (mem_leftInvariant_iff.mp hf) γ hγ (x * mulInvariantExp (I := I) (G := G) (s • X), t)

/-- Right differentiation is equivariant for the adjoint action of the
archimedean group. The finite coordinate of `y` acts trivially on the Lie algebra. -/
theorem rightTranslate_derivedAction (y : G × D) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) :
    rightTranslate I G D y (derivedAction I G D X f) =
      derivedAction I G D ((Lie.tangentAd (I := I) y.1).baseChange ℂ X)
        (rightTranslate I G D y f) := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    rw [LieEquiv.baseChange_tmul]
    rw [TensorProduct.tmul_eq_smul_one_tmul z X,
      TensorProduct.tmul_eq_smul_one_tmul z (Lie.tangentAd (I := I) y.1 X)]
    simp only [map_smul, LinearMap.smul_apply, rightTranslate_derivedAction_one_tmul]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

/-- Left `Γ`-invariant functions are stable under the complexified Lie algebra. -/
theorem derivedAction_mem_leftInvariant {Γ : Subgroup (G × D)}
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariant I Γ)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    derivedAction I G D X f ∈ leftInvariant I Γ := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, LinearMap.smul_apply]
    exact (leftInvariant I Γ).toSubmodule.smul_mem z (derivedAction_one_tmul_mem_leftInvariant hf X)
  | add X Y hX hY =>
    rw [map_add, LinearMap.add_apply]
    exact (leftInvariant I Γ).toSubmodule.add_mem hX hY

/-- Covariance of the whole enveloping action. -/
theorem rightTranslate_representation (y : G × D)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : adelicSmoothFunctions I G D) :
    rightTranslate I G D y (representation ℂ _ (adelicSmoothFunctions I G D) u f) =
      representation ℂ _ (adelicSmoothFunctions I G D)
        (UniversalEnvelopingAlgebra.map ℂ
          ((Lie.tangentAd (I := I) y.1).baseChange ℂ).toLieHom u)
        (rightTranslate I G D y f) :=
  UniversalEnvelopingAlgebra.map_representation_of_map_lie
    ((Lie.tangentAd (I := I) y.1).baseChange ℂ).toLieHom (rightTranslate I G D y)
    (rightTranslate_derivedAction y) u f

variable (I) in
/-- Left-invariant functions as a module for the complexified Lie algebra. -/
def leftInvariantLieSubmodule (Γ : Subgroup (G × D)) :
    LieSubmodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D) where
  toSubmodule := (leftInvariant I Γ).toSubmodule
  lie_mem {X _} hf := derivedAction_mem_leftInvariant hf X

@[simp]
theorem mem_leftInvariantLieSubmodule {Γ : Subgroup (G × D)}
    {f : adelicSmoothFunctions I G D} :
    f ∈ leftInvariantLieSubmodule I Γ ↔ f ∈ leftInvariant I Γ :=
  Iff.rfl

@[simp]
theorem leftInvariantLieSubmodule_toSubmodule (Γ : Subgroup (G × D)) :
    (leftInvariantLieSubmodule I Γ).toSubmodule = (leftInvariant I Γ).toSubmodule := by rfl

/-- Left `Γ`-invariant functions are stable under the enveloping algebra. -/
theorem representation_mem_leftInvariant {Γ : Subgroup (G × D)}
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariant I Γ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    representation ℂ _ (adelicSmoothFunctions I G D) u f ∈ leftInvariant I Γ := by
  let W := leftInvariantLieSubmodule I Γ
  let a : W := ⟨f, mem_leftInvariantLieSubmodule.mpr hf⟩
  have h := (representation ℂ _ W u a).property
  rw [← LieSubmodule.incl_apply, map_representation, LieSubmodule.incl_apply] at h
  exact mem_leftInvariantLieSubmodule.mp h

end Translation

end TauCeti.adelicSmoothFunctions
