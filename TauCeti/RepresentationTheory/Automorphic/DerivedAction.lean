/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.LeadingTerm
public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.Geometry.Lie.EnvelopingAlgebra.Center
public import TauCeti.Geometry.Lie.EnvelopingAlgebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
public import TauCeti.Geometry.Lie.Tangent.ComplexDerivation
public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
public import TauCeti.RepresentationTheory.Automorphic.SmoothFunction
public import TauCeti.RingTheory.Derivation.Lie
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.BaseChange
import TauCeti.Analysis.Calculus.IteratedDeriv.ForwardDiff
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.LinearAlgebra.End.Restrict

/-!
# Right differentiation of smooth functions of finite level

The real Lie algebra of the archimedean group acts through the left-invariant vector
fields, so the derivative in the direction `X` uses the curve `x exp(t X)`.
Complex-linear extension gives an action of the complexified Lie algebra and hence
of its universal enveloping algebra. Each operator preserves every open level.

The action is the Lie module structure on `adelicSmoothFunctions`. Use
`TauCeti.UniversalEnvelopingAlgebra.representation` for its extension to the enveloping
algebra. The formula `representation_eq_onSlices` identifies this extension with the
archimedean differential operator applied to each slice, and restriction to a slice commutes with
it (`slice_representation`). The submodules `leftInvariantLieSubmodule` and, for a character `χ`,
`leftEquivariantLieSubmodule` are stable under every such operator. A finite-dimensional space of
functions stable under right translation by a one-parameter subgroup of the archimedean group is
stable under the derivative in its direction
(`derivedAction_mem_of_forall_rightTranslate_mem`). The derivative along a one-parameter subgroup
bounds the variation of a function along it (`norm_apply_mul_mulInvariantExp_sub_le`). The
derivative along a central element of the Lie algebra is the action of an element of the centre of
the enveloping algebra (`exists_forall_derivedAction_centralAction_eq`).

On a slice, the monomials in a family of real tangent vectors act as the iterated derivatives along
the corresponding left-invariant vector fields (`slice_representation_pbwMonomial`). An element of
the enveloping algebra acts on constants through the augmentation (`representation_algebraMap`), and
right translation by `y` intertwines the action with its twist by the adjoint action of the
archimedean component of `y` (`rightTranslate_representation`, `representation_rightTranslate`, and
`rightTranslate_centralAction` for the centre).
Iterated differences along `s ↦ x exp(s X)` are bounded by iterated derivatives
(`norm_alternating_sum_apply_mul_mulInvariantExp_le`).

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), §5.1, Lemmas 5.3–5.4, and
  Definition 6.12.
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

variable [Group G] [LieGroup I ∞ G] [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable (I G D) in
/-- The differentiated right action on smooth functions of finite level. -/
def derivedAction : (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆
    Module.End ℂ (adelicSmoothFunctions I G D) :=
  (onSlices I G D).toLieHom.comp
    ((Derivation.toLinearMapLieHom ℂ _).comp (Lie.complexLeftInvariantDerivation I G))

/-- Use the differentiated action as the bracket of the complexified Lie algebra with functions. -/
instance : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D) :=
  LieRingModule.compLieHom _ (derivedAction I G D)

/-- The differentiated action gives a complex Lie module on functions of finite level. -/
instance : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D) :=
  LieModule.compLieHom _ (derivedAction I G D)

/-- Rewrite the Lie module bracket in terms of the operator `derivedAction`. -/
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

variable (D) in
/-- For a central element `X` of the Lie algebra there is an element `u` of the centre of the
enveloping algebra such that the derivative of `w f` along `X` is `(u * w) f`, for all `w` in the
centre of the enveloping algebra and all smooth functions `f`. -/
theorem exists_forall_derivedAction_centralAction_eq {X : GroupLieAlgebra I G}
    (hX : X ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G)) :
    ∃ u : Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)),
      ∀ w (f : adelicSmoothFunctions I G D),
        derivedAction I G D (1 ⊗ₜ[ℝ] X) (centralAction ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) _ w f) =
          centralAction ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) _ (u * w) f := by
  -- The element `u` is the image of `X`.
  have hu : UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X : ℂ ⊗[ℝ] GroupLieAlgebra I G) ∈
      Subalgebra.center ℂ
        (_root_.UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) := by
    rw [← UniversalEnvelopingAlgebra.baseChangeRingHom_ι]
    exact UniversalEnvelopingAlgebra.baseChangeRingHom_mem_center (ι_mem_center_of_mem_center hX)
  exact ⟨⟨_, hu⟩, fun w f ↦ by simp [mul_apply_eq_comp, lie_eq_derivedAction]⟩

/-- Every operator in the enveloping algebra preserves the original finite level. -/
theorem representation_mem_level {J : Subgroup D}
    {f : adelicSmoothFunctions I G D} (hf : f.val ∈ level I G J)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    (representation ℂ _ (adelicSmoothFunctions I G D) u f).val ∈ level I G J := by
  rw [representation_eq_onSlices, AlgHom.comp_apply]
  exact onSlices_mem_level _ hf

variable (I G) in
/-- The enveloping algebra acts on the functions of any prescribed open level.
Its unit and product laws are `map_one` and `map_mul`. -/
def representationOnLevel (J : OpenSubgroup D) :
    UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
      Module.End ℂ (level I G J.toSubgroup) :=
  let p := (level I G J.toSubgroup).toSubmodule
  let q := (adelicSmoothFunctions I G D).toSubmodule
  let e := Submodule.comapSubtypeEquivOfLe (show p ≤ q from level_le J)
  (e.conjAlgEquiv ℂ).toAlgHom.comp <|
    (representation ℂ _ (adelicSmoothFunctions I G D)).restrictEnd (p.comap q.subtype)
      (fun u f hf ↦ representation_mem_level (f := f) hf u)

/-- Inclusion into the ambient functions intertwines the two enveloping actions. -/
@[simp]
theorem inclusion_representationOnLevel (J : OpenSubgroup D)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : level I G J.toSubgroup) :
    Subalgebra.inclusion (level_le J) (representationOnLevel I G J u f) =
      representation ℂ _ (adelicSmoothFunctions I G D) u (Subalgebra.inclusion (level_le J) f) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_inclusion, representationOnLevel, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Submodule.comapSubtypeEquivOfLe_apply_coe]
  -- The action restricts to a submodule, but the functions here are subtypes of the
  -- corresponding subalgebras. Plain rw does not unfold the coercion through toSubmodule.
  erw [AlgHom.coe_restrictEnd_apply, Submodule.comapSubtypeEquivOfLe_symm_apply]
  -- Both the submodule subtype and Subalgebra.inclusion now project to the same function.
  rfl

/-- The enveloping action on a fixed level agrees with the ambient action on functions. -/
@[simp]
theorem coe_representationOnLevel (J : OpenSubgroup D)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : level I G J.toSubgroup) :
    (representationOnLevel I G J u f : G × D → ℂ) =
      (representation ℂ _ (adelicSmoothFunctions I G D) u
        (Subalgebra.inclusion (level_le J) f) : G × D → ℂ) :=
  congrArg Subtype.val (inclusion_representationOnLevel J u f)

/-- The action of the enveloping algebra commutes with finite translation. -/
theorem finiteRightTranslate_representation [ContinuousConstSMul (ConjAct D) D] (t : D)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : adelicSmoothFunctions I G D) :
    finiteRightTranslate I G D t (representation ℂ _ (adelicSmoothFunctions I G D) u f) =
      representation ℂ _ (adelicSmoothFunctions I G D) u (finiteRightTranslate I G D t f) := by
  rw [representation_eq_onSlices, AlgHom.comp_apply]
  exact finiteRightTranslate_onSlices _ _ _

/-- On a fixed slice the action is the complex left-invariant derivation. -/
@[simp]
theorem slice_derivedAction (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) (t : D) :
    slice I G t (derivedAction I G D X f) =
      Lie.complexLeftInvariantDerivation I G X (slice I G t f) := by
  rw [derivedAction, LieHom.comp_apply, LieHom.comp_apply, Derivation.toLinearMapLieHom_apply]
  exact slice_onSlices _ _ _

/-- Restriction to a slice, as a homomorphism of modules for the complexified Lie algebra. -/
def sliceLieModuleHom (d : D) : adelicSmoothFunctions I G D →ₗ⁅ℂ, ℂ ⊗[ℝ] GroupLieAlgebra I G⁆
    C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ where
  toLinearMap := (slice I G d).toLinearMap
  map_lie' {X f} := by
    simp [lie_eq_derivedAction, Lie.lie_eq_complexLeftInvariantDerivation]

@[simp]
theorem sliceLieModuleHom_apply (d : D) (f : adelicSmoothFunctions I G D) :
    sliceLieModuleHom d f = slice I G d f := by rfl

/-- Restriction to a slice commutes with the enveloping algebra. -/
@[simp]
theorem slice_representation (d : D)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : adelicSmoothFunctions I G D) :
    slice I G d (representation ℂ _ _ u f) = representation ℂ _ _ u (slice I G d f) :=
  map_representation _ _ _ _ (sliceLieModuleHom d) u f

/-- On a slice, the derivative along a monomial of the enveloping algebra in real tangent vectors
`X j` is the iterated derivative along the corresponding left-invariant vector fields. -/
theorem slice_representation_pbwMonomial {ι : Type*}
    (X : ι → GroupLieAlgebra I G) (w : List ι) (f : adelicSmoothFunctions I G D)
    (t : D) :
    ⇑(slice I G t (UniversalEnvelopingAlgebra.representation ℂ _ (adelicSmoothFunctions I G D)
      (UniversalEnvelopingAlgebra.pbwMonomial ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
        (fun j ↦ 1 ⊗ₜ[ℝ] X j) w) f)) =
      frameDerivWord I (fun j ↦ mulInvariantVectorField (X j)) w (slice I G t f) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    funext x
    simp only [UniversalEnvelopingAlgebra.pbwMonomial_cons, map_mul, mul_apply_eq_comp,
      UniversalEnvelopingAlgebra.representation_ι_apply, lie_eq_derivedAction,
      slice_derivedAction,
      Lie.complexLeftInvariantDerivation_one_tmul_apply, ih, frameDerivWord_cons, frameDeriv_apply]

/-- The differentiated action satisfies Leibniz's rule for the pointwise product. -/
theorem derivedAction_mul (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (f g : adelicSmoothFunctions I G D) :
    derivedAction I G D X (f * g) =
      f * derivedAction I G D X g + g * derivedAction I G D X f := by
  refine ext fun t ↦ ?_
  simp only [map_mul, map_add, slice_derivedAction, Derivation.leibniz, smul_eq_mul]

/-- The complexified Lie algebra annihilates the constants. -/
@[simp]
theorem derivedAction_algebraMap (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) (c : ℂ) :
    derivedAction I G D X (algebraMap ℂ (adelicSmoothFunctions I G D) c) = 0 := by
  refine ext fun t ↦ ?_
  rw [slice_derivedAction, AlgHom.commutes, Derivation.map_algebraMap, map_zero]

/-- The enveloping algebra acts on constants through the augmentation, which is its counit. -/
@[simp]
theorem representation_algebraMap (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (c : ℂ) :
    representation ℂ _ (adelicSmoothFunctions I G D) u
        (algebraMap ℂ (adelicSmoothFunctions I G D) c) =
      Coalgebra.counit (R := ℂ) u • algebraMap ℂ (adelicSmoothFunctions I G D) c := by
  refine ext fun t ↦ ?_
  rw [slice_representation, map_smul, AlgHom.commutes, algebraMap_eq_complexSmoothConstants,
    Lie.representation_complexSmoothConstants]

/-- Constants are finite under the centre of the enveloping algebra. -/
@[simp]
theorem isCenterFinite_algebraMap (c : ℂ) :
    IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (algebraMap ℂ (adelicSmoothFunctions I G D) c) :=
  .of_mem_centerEigenspace (mem_centerEigenspace.2 fun z ↦ representation_algebraMap z.val c)

/-- At a real tangent vector, the action evaluates to the directional derivative
along the corresponding left-invariant vector field on the fixed slice. -/
@[simp]
theorem derivedAction_one_tmul_apply (X : GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) (x : G) (t : D) :
    (derivedAction I G D (1 ⊗ₜ[ℝ] X) f).val (x, t) =
      mvfderiv I (slice I G t f) x (mulInvariantVectorField X x) := by
  rw [← slice_apply, slice_derivedAction, Lie.complexLeftInvariantDerivation_one_tmul_apply]

/-- The derived action of an element of the real Lie algebra, expanded in a real basis. -/
theorem derivedAction_one_tmul_eq_sum {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℝ (GroupLieAlgebra I G)) (X : GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) :
    derivedAction I G D (1 ⊗ₜ[ℝ] X) f = ∑ i, ((b.repr X i : ℝ) : ℂ) •
      representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D)
        (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] b i)) f := by
  conv_lhs => rw [← (b.baseChange ℂ).sum_repr (1 ⊗ₜ[ℝ] X), map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [representation_ι_apply, lie_eq_derivedAction, Module.Basis.baseChange_repr_tmul,
    Module.Basis.baseChange_apply, map_smul, LinearMap.smul_apply, Complex.real_smul, mul_one]

local instance instLieGroupOne : LieGroup I 1 G :=
  LieGroup.of_le (m := 1) (n := ∞) (by norm_num)

attribute [local instance] ContMDiffMul.boundarylessManifold

/-- Differentiate the archimedean component along
`x exp(s X)`, keeping the finite component `t` fixed. -/
theorem hasDerivAt_apply_mul_mulInvariantExp_smul_zero (X : GroupLieAlgebra I G)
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

/-- Differentiate `f` along `x exp(s X)` at any time `s`, keeping the finite component `t` fixed. -/
theorem hasDerivAt_apply_mul_mulInvariantExp_smul (X : GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) (x : G) (t : D) (s : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    HasDerivAt (fun s : ℝ ↦ f.val (x * mulInvariantExp (I := I) (G := G) (s • X), t))
      ((derivedAction I G D (1 ⊗ₜ[ℝ] X) f).val
        (x * mulInvariantExp (I := I) (G := G) (s • X), t)) s := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have h := hasDerivAt_apply_mul_mulInvariantExp_smul_zero X f
    (x * mulInvariantExp (I := I) (G := G) (s • X)) t
  rw [← sub_self s] at h
  refine (h.comp_sub_const s s).congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
  simp only [mul_assoc, ← mulInvariantExp_add_smul, add_sub_cancel]

/-- **Iterated differences along a one-parameter subgroup.** The alternating `N`-th difference of
`s ↦ f (x exp(s X), t)` at the integers `0, …, N` is bounded by any bound for the `N`-th iterated
derivative of `f` along `X` at the points `(x exp(s X), t)` with `0 ≤ s ≤ N`. -/
theorem norm_alternating_sum_apply_mul_mulInvariantExp_le (X : GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) (x : G) (t : D) (N : ℕ) {B : ℝ} :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    (∀ s ∈ Set.Icc (0 : ℝ) N, ‖((derivedAction I G D (1 ⊗ₜ[ℝ] X) ^ N) f).val
      (x * mulInvariantExp (I := I) (G := G) (s • X), t)‖ ≤ B) →
    ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j *
      f.val (x * mulInvariantExp (I := I) (G := G) ((j : ℝ) • X), t)‖ ≤ B := by
  intro _ hB
  let h (i : ℕ) (s : ℝ) : ℂ := ((derivedAction I G D (1 ⊗ₜ[ℝ] X) ^ i) f).val
    (x * mulInvariantExp (I := I) (G := G) (s • X), t)
  have hd (i s) : HasDerivAt (h i) (h (i + 1) s) s := by
    simpa only [h, pow_succ', mul_apply_eq_comp] using
      hasDerivAt_apply_mul_mulInvariantExp_smul X ((derivedAction I G D (1 ⊗ₜ[ℝ] X) ^ i) f) x t s
  have hsum := neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum N (h 0) (1 : ℝ) 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at hsum
  have hle := norm_fwdDiff_iter_le_of_forall_hasDerivWithinAt (k := N) (x := 0)
    (fun i _ s _ ↦ (hd i s).hasDerivWithinAt) zero_le_one (by simpa using hB)
  rw [one_pow, one_mul] at hle
  have h0 (s : ℝ) : f.val (x * mulInvariantExp (I := I) (G := G) (s • X), t) = h 0 s := by
    simp only [h, pow_zero, one_apply_eq_self]
  simp only [h0]
  rwa [← hsum, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- **The mean value theorem along a one-parameter subgroup**: a bound for the derivative of `f`
along `X` at the points `(x exp (s X), t)` with `0 ≤ s ≤ 1` bounds the difference of the values of
`f` at `(x exp X, t)` and `(x, t)`. -/
theorem norm_apply_mul_mulInvariantExp_sub_le [T2Space G] (f : adelicSmoothFunctions I G D)
    (X : GroupLieAlgebra I G) (x : G) (t : D) {C : ℝ} (hC : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(derivedAction I G D (1 ⊗ₜ[ℝ] X) f).val (x * mulInvariantExp (s • X), t)‖ ≤ C) :
    ‖f.val (x * mulInvariantExp X, t) - f.val (x, t)‖ ≤ C := by
  simpa using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ ↦ (hasDerivAt_apply_mul_mulInvariantExp_smul X f x t s).hasDerivWithinAt)
      fun s hs ↦ hC s (Set.Ico_subset_Icc_self hs)

section Translation

variable [ContinuousConstSMul (ConjAct D) D]

/-- Right differentiation is equivariant for the adjoint action of the
archimedean group. The finite coordinate of `y` acts trivially on the Lie algebra. -/
theorem rightTranslate_derivedAction (y : G × D) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) :
    rightTranslate I G D y (derivedAction I G D X f) =
      derivedAction I G D ((Lie.tangentAd (I := I) y.1).baseChange ℂ X)
        (rightTranslate I G D y f) := by
  refine Subtype.ext (funext fun ⟨x, t⟩ ↦ ?_)
  have h := congrArg (· x) (Lie.smoothRightTranslate_lie y.1 X (slice I G (t * y.2) f))
  simpa only [Lie.lie_eq_complexLeftInvariantDerivation, Lie.complexAd_apply, ← slice_derivedAction,
    ← slice_rightTranslate, slice_apply] using h

/-- Right translation is covariant for the complexified adjoint representation: the form of
`rightTranslate_derivedAction` for the bracket of the Lie module. -/
theorem rightTranslate_lie (y : G × D) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) :
    rightTranslate I G D y ⁅X, f⁆ = ⁅Lie.complexAd I G y.1 X, rightTranslate I G D y f⁆ := by
  rw [lie_eq_derivedAction, lie_eq_derivedAction, rightTranslate_derivedAction,
    Lie.complexAd_apply]

/-- Right translation in the finite variable commutes with the complexified Lie algebra. -/
theorem finiteRightTranslate_lie (t : D) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) :
    finiteRightTranslate I G D t ⁅X, f⁆ = ⁅X, finiteRightTranslate I G D t f⁆ := by
  simpa using rightTranslate_lie (1, t) X f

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
    (fun X a ↦ by
      rw [lie_eq_derivedAction, lie_eq_derivedAction]
      exact rightTranslate_derivedAction y X a) u f

/-- **Derivatives of a right translate**: `R(u) R(y) f = R(y) R(Ad(y∞⁻¹) u) f`. -/
theorem representation_rightTranslate (y : G × D)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : adelicSmoothFunctions I G D) :
    representation ℂ _ (adelicSmoothFunctions I G D) u (rightTranslate I G D y f) =
      rightTranslate I G D y (representation ℂ _ (adelicSmoothFunctions I G D)
        (UniversalEnvelopingAlgebra.map ℂ
          ((Lie.tangentAd (I := I) y.1⁻¹).baseChange ℂ).toLieHom u) f) := by
  have h := rightTranslate_representation y⁻¹ u (rightTranslate I G D y f)
  rw [Representation.inv_self_apply, Prod.fst_inv] at h
  rw [← h, Representation.self_inv_apply]

/-- Covariance of the action of the centre of the enveloping algebra. The adjoint action
`TauCeti.Lie.centerAd` on the centre may be nontrivial, if the group is not connected. -/
theorem rightTranslate_centralAction (y : G × D)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))
    (f : adelicSmoothFunctions I G D) :
    rightTranslate I G D y (centralAction ℂ _ (adelicSmoothFunctions I G D) z f) =
      centralAction ℂ _ (adelicSmoothFunctions I G D) (Lie.centerAd I G y.1 z)
        (rightTranslate I G D y f) := by
  rw [Lie.centerAd_apply]
  exact map_centralAction_of_map_lie _ _ (fun X v ↦ by
    rw [lie_eq_derivedAction, lie_eq_derivedAction, rightTranslate_derivedAction]) z f

/-- Right translation preserves finiteness under the centre of the enveloping algebra. The
translation may act nontrivially on the centre, if the group is not connected. -/
theorem isCenterFinite_rightTranslate
    {f : adelicSmoothFunctions I G D}
    (hf : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) (y : G × D) :
    IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (rightTranslate I G D y f) :=
  hf.map_of_intertwining (rightTranslate I G D y) (AlgEquiv.surjective _)
    fun z ↦ rightTranslate_centralAction y z f

/-- **A finite-dimensional space of functions stable under right translation by the one-parameter
subgroup `exp (s X)` is stable under the derivative in the direction `X`.** The derivative is a
pointwise limit of difference quotients in the space, and a finite-dimensional space of functions is
closed for pointwise convergence. -/
theorem derivedAction_mem_of_forall_rightTranslate_mem [T2Space G]
    {W : Submodule ℂ (adelicSmoothFunctions I G D)} [FiniteDimensional ℂ W]
    {X : GroupLieAlgebra I G} (hW : ∀ s : ℝ, ∀ w ∈ W,
      rightTranslate I G D (mulInvariantExp (I := I) (G := G) (s • X), 1) w ∈ W)
    {w : adelicSmoothFunctions I G D} (hw : w ∈ W) :
    derivedAction I G D (1 ⊗ₜ[ℝ] X) w ∈ W := by
  -- `W`, as a finite-dimensional space of functions, is closed for pointwise convergence.
  let W' := W.map (adelicSmoothFunctions I G D).val.toLinearMap
  have hW' : IsClosed (W' : Set (G × D → ℂ)) := W'.isClosed_of_finiteDimensional
  suffices h : (derivedAction I G D (1 ⊗ₜ[ℝ] X) w).val ∈ W' by
    obtain ⟨v, hv, hvw⟩ := h
    rwa [← Subtype.ext hvw]
  refine hW'.mem_of_tendsto (b := nhdsWithin (0 : ℝ) {0}ᶜ) (tendsto_pi_nhds.2 fun p ↦
    hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_apply_mul_mulInvariantExp_smul_zero X w p.1 p.2))
    (.of_forall fun s ↦ ?_)
  refine ⟨((s : ℂ)⁻¹) • (rightTranslate I G D (mulInvariantExp (I := I) (G := G) (s • X), 1) w - w),
    W.smul_mem _ (W.sub_mem (hW s _ hw) hw), funext fun p ↦ ?_⟩
  simp [slope_def_module]

end Translation

section LeftEquivariant

variable {Δ : Subgroup (G × D)} {χ : Δ →* ℂˣ}

/-- The functions that transform by a character under left multiplication by `Δ` are stable under
the complexified Lie algebra. -/
theorem derivedAction_mem_leftEquivariant {f : adelicSmoothFunctions I G D}
    (hf : f ∈ leftEquivariant I χ) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    derivedAction I G D X f ∈ leftEquivariant I χ := by
  rw [mem_leftEquivariant_iff_slice] at hf ⊢
  intro δ t
  rw [slice_derivedAction, slice_derivedAction, ← Lie.lie_eq_complexLeftInvariantDerivation,
    ← Lie.lie_eq_complexLeftInvariantDerivation, Lie.smoothLeftTranslate_lie, hf δ, lie_smul]

variable (I χ) in
/-- The functions that transform by `χ` under left multiplication by `Δ`, as a module for the
complexified Lie algebra. -/
def leftEquivariantLieSubmodule :
    LieSubmodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D) where
  toSubmodule := leftEquivariant I χ
  lie_mem {X _} hf := by
    rw [lie_eq_derivedAction]
    exact derivedAction_mem_leftEquivariant hf X

@[simp]
theorem mem_leftEquivariantLieSubmodule {f : adelicSmoothFunctions I G D} :
    f ∈ leftEquivariantLieSubmodule I χ ↔ f ∈ leftEquivariant I χ :=
  Iff.rfl

@[simp]
theorem leftEquivariantLieSubmodule_toSubmodule :
    (leftEquivariantLieSubmodule I χ).toSubmodule = leftEquivariant I χ := by rfl

/-- The functions that transform by a character under left multiplication by `Δ` are stable under
the enveloping algebra. -/
theorem representation_mem_leftEquivariant {f : adelicSmoothFunctions I G D}
    (hf : f ∈ leftEquivariant I χ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    representation ℂ _ (adelicSmoothFunctions I G D) u f ∈ leftEquivariant I χ := by
  let _ := asModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D)
  rw [← asModule_smul_def]
  apply mem_leftEquivariantLieSubmodule.mp
  apply (mem_lieSubmoduleOrderIsoAsModule ℂ _ _).mp
  exact (lieSubmoduleOrderIsoAsModule ℂ _ _ (leftEquivariantLieSubmodule I χ)).smul_mem u
    ((mem_lieSubmoduleOrderIsoAsModule ℂ _ _).mpr (mem_leftEquivariantLieSubmodule.mpr hf))

end LeftEquivariant

/-- Left `Γ`-invariant functions are stable under the complexified Lie algebra. -/
theorem derivedAction_mem_leftInvariant {Γ : Subgroup (G × D)}
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariant I Γ)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    derivedAction I G D X f ∈ leftInvariant I Γ := by
  rw [← leftEquivariant_one] at hf ⊢
  exact derivedAction_mem_leftEquivariant hf X

variable (I) in
/-- Left-invariant functions as a module for the complexified Lie algebra, the case of the trivial
character of `leftEquivariantLieSubmodule`. -/
def leftInvariantLieSubmodule (Γ : Subgroup (G × D)) :
    LieSubmodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D) :=
  leftEquivariantLieSubmodule I (1 : Γ →* ℂˣ)

/-- For the trivial character, the module of equivariant functions is that of invariant ones. -/
@[simp]
theorem leftEquivariantLieSubmodule_one (Γ : Subgroup (G × D)) :
    leftEquivariantLieSubmodule I (1 : Γ →* ℂˣ) = leftInvariantLieSubmodule I Γ :=
  (rfl)

@[simp]
theorem mem_leftInvariantLieSubmodule {Γ : Subgroup (G × D)}
    {f : adelicSmoothFunctions I G D} :
    f ∈ leftInvariantLieSubmodule I Γ ↔ f ∈ leftInvariant I Γ := by
  rw [← leftEquivariantLieSubmodule_one, mem_leftEquivariantLieSubmodule, leftEquivariant_one]

@[simp]
theorem leftInvariantLieSubmodule_toSubmodule (Γ : Subgroup (G × D)) :
    (leftInvariantLieSubmodule I Γ).toSubmodule = leftInvariant I Γ := by
  rw [← leftEquivariantLieSubmodule_one, leftEquivariantLieSubmodule_toSubmodule,
    leftEquivariant_one]

/-- Left `Γ`-invariant functions are stable under the enveloping algebra. -/
theorem representation_mem_leftInvariant {Γ : Subgroup (G × D)}
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariant I Γ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    representation ℂ _ (adelicSmoothFunctions I G D) u f ∈ leftInvariant I Γ := by
  rw [← leftEquivariant_one] at hf ⊢
  exact representation_mem_leftEquivariant hf u

/-- The enveloping algebra preserves left invariance and the level. -/
theorem representation_mem_leftInvariantLevel {Γ : Subgroup (G × D)} {J : Subgroup D}
    {f : adelicSmoothFunctions I G D}
    (hf : f ∈ leftInvariantLevel I Γ J)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    representation ℂ _ _ u f ∈ leftInvariantLevel I Γ J := by
  rw [mem_leftInvariantLevel_iff] at hf ⊢
  exact ⟨representation_mem_leftInvariant hf.1 u, representation_mem_level hf.2 u⟩

end TauCeti.adelicSmoothFunctions
