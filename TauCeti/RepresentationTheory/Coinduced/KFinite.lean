/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import TauCeti.RepresentationTheory.Coinduced.ContMDiff
public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.Character.Twist

/-!
# Compact-finite vectors in differentiable induction

A vector in the compact-finite part is still a function on the whole group.
We allow any homomorphism κ into the group. The usual choice is the inclusion
of a maximal compact subgroup.
Its derivative in the direction of a Lie algebra element is specified by
differentiating its right translates at the identity. This description avoids
a choice of topology on the space of functions. The derivative, when
it exists in the compact-finite part, is unique and linear in both arguments separately.

For normalized induction keep the character twist in the inducing action.
The covariance law then displays its scalar factor explicitly.
-/

public noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace Representation

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {P G : Type*} [Monoid P] [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [ContMDiffMul I ∞ G] (φ : P →* G)
  {R V : Type*} [Field R] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Module R V]
  [SMulCommClass 𝕜 R V] [ContinuousConstSMul R V] (σ : Representation R P V)
  {K : Type*} [Monoid K] (κ : K →* G)

/-- Restrict right translation on smooth covariant functions along κ
and take its locally finite vectors. -/
abbrev kFiniteCoind : Subrepresentation
    ((contMDiffCoind I ∞ φ σ).toRepresentation.comp κ) :=
  gFiniteSubrepresentation (k := R) (G := K) (V := (contMDiffCoind I ∞ φ σ).toSubmodule)
    ((contMDiffCoind I ∞ φ σ).toRepresentation.comp κ)

variable {I φ σ κ}

namespace kFiniteCoind

/-- View a compact-finite vector as a function on the whole group. -/
def value : (kFiniteCoind I φ σ κ).toSubmodule →ₗ[R] (G → V) :=
  (coindV φ σ).subtype.comp ((contMDiffCoind I ∞ φ σ).toSubmodule.subtype.comp
    (kFiniteCoind I φ σ κ).toSubmodule.subtype)

theorem value_apply (f : (kFiniteCoind I φ σ κ).toSubmodule) (x : G) :
    value f x = f.val.val.val x :=
  (rfl)

theorem value_injective :
    Function.Injective (value (I := I) (φ := φ) (σ := σ) (κ := κ)) :=
  (coindV φ σ).subtype_injective.comp
    ((contMDiffCoind I ∞ φ σ).toSubmodule.subtype_injective.comp
      (kFiniteCoind I φ σ κ).toSubmodule.subtype_injective)

theorem contMDiff (f : (kFiniteCoind I φ σ κ).toSubmodule) :
    ContMDiff I 𝓘(𝕜, V) ∞ (value f) :=
  (mem_contMDiffCoind f.val.val).mp f.val.property

theorem covariance (f : (kFiniteCoind I φ σ κ).toSubmodule) (p : P) (x : G) :
    value f (φ p * x) = σ p (value f x) :=
  mem_coindV.mp f.val.val.property p x

/-- The modulus character multiplies the action on the inducing space. -/
theorem covariance_twist (χ : P →* Rˣ)
    (f : (kFiniteCoind I φ (charTwist χ σ) κ).toSubmodule) (p : P) (x : G) :
    value f (φ p * x) = (χ p : R) • σ p (value f x) := by
  rw [covariance, charTwist_apply_apply]

@[simp]
theorem value_toRepresentation_apply (f : (kFiniteCoind I φ σ κ).toSubmodule)
    (k : K) (x : G) :
    value ((kFiniteCoind I φ σ κ).toRepresentation k f) x = value f (x * κ k) := by
  rw [value_apply, value_apply]
  exact coe_coind_apply φ σ (κ k) x f.val.val

/-- The differential of right translation at one, evaluated at each point. -/
def HasDerivative (X : GroupLieAlgebra I G) (f f' : (kFiniteCoind I φ σ κ).toSubmodule) :
    Prop :=
  ∀ x : G, value f' x = mfderiv I 𝓘(𝕜, V) (fun g ↦ value f (x * g)) 1 X

theorem hasDerivative_iff (X : GroupLieAlgebra I G)
    (f g : (kFiniteCoind I φ σ κ).toSubmodule) :
    HasDerivative X f g ↔
      ∀ x, value g x = mfderiv I 𝓘(𝕜, V) (fun a ↦ value f (x * a)) 1 X :=
  Iff.rfl

/-- Differentiability of the orbit map after evaluation at a fixed point. -/
theorem mdifferentiable_mul_left (f : (kFiniteCoind I φ σ κ).toSubmodule) (x : G) :
    MDifferentiable I 𝓘(𝕜, V) (fun a ↦ value f (x * a)) :=
  ((contMDiff f).comp (contMDiff_mul_left (a := x))).mdifferentiable (by simp)

theorem HasDerivative.zero (X : GroupLieAlgebra I G) :
    HasDerivative (φ := φ) (σ := σ) (κ := κ) X 0 0 := by
  intro _
  -- The underlying function of the zero vector is the constant zero function.
  exact (DFunLike.congr_fun
    (mfderiv_const (I := I) (I' := 𝓘(𝕜, V)) (x := (1 : G)) (c := (0 : V))) X).symm

theorem HasDerivative.add {X : GroupLieAlgebra I G}
    {f g f' g' : (kFiniteCoind I φ σ κ).toSubmodule}
    (hf : HasDerivative X f f') (hg : HasDerivative X g g') :
    HasDerivative X (f + g) (f' + g') := by
  intro x
  simp only [map_add, Pi.add_apply, hf x, hg x]
  -- Addition is pointwise and the tangent space of the target identifies with V.
  exact (DFunLike.congr_fun
    (mfderiv_add (mdifferentiable_mul_left f x 1) (mdifferentiable_mul_left g x 1)) X).symm

theorem HasDerivative.smul {X : GroupLieAlgebra I G}
    {f g : (kFiniteCoind I φ σ κ).toSubmodule} (hf : HasDerivative X f g) (a : R) :
    HasDerivative X (a • f) (a • g) := by
  intro x
  simp only [map_smul, Pi.smul_apply, hf x]
  let L : V →L[𝕜] V := a • ContinuousLinearMap.id 𝕜 V
  have he := mfderiv_comp (1 : G) L.mdifferentiableAt (mdifferentiable_mul_left f x 1)
  rw [ContinuousLinearMap.mfderiv_eq] at he
  -- Composing with L is pointwise scalar multiplication, including on tangent vectors.
  exact (DFunLike.congr_fun he X).symm

theorem ext {f g : (kFiniteCoind I φ σ κ).toSubmodule}
    (h : ∀ x, value f x = value g x) : f = g :=
  value_injective (funext h)

theorem HasDerivative.unique {X : GroupLieAlgebra I G}
    {f g h : (kFiniteCoind I φ σ κ).toSubmodule}
    (hg : HasDerivative X f g) (hh : HasDerivative X f h) : g = h :=
  ext fun x ↦ (hg x).trans (hh x).symm

/-- The derivative in the zero direction vanishes. -/
theorem HasDerivative.zero_direction (f : (kFiniteCoind I φ σ κ).toSubmodule) :
    HasDerivative 0 f 0 := by
  intro x
  rw [map_zero, Pi.zero_apply]
  exact (map_zero (mfderiv I 𝓘(𝕜, V) (fun a ↦ value f (x * a)) 1)).symm

/-- Derivatives of the same vector add when their directions are added. -/
theorem HasDerivative.add_direction {X Y : GroupLieAlgebra I G}
    {f g h : (kFiniteCoind I φ σ κ).toSubmodule}
    (hg : HasDerivative X f g) (hh : HasDerivative Y f h) :
    HasDerivative (X + Y) f (g + h) := by
  intro x
  rw [map_add, Pi.add_apply, hg x, hh x]
  exact (map_add (mfderiv I 𝓘(𝕜, V) (fun a ↦ value f (x * a)) 1) X Y).symm

/-- Scaling the direction by a scalar in the ground field scales the derivative
via the coefficient algebra. This includes real directions and complex coefficients. -/
theorem HasDerivative.smul_direction [Algebra 𝕜 R] [IsScalarTower 𝕜 R V]
    {X : GroupLieAlgebra I G} {f g : (kFiniteCoind I φ σ κ).toSubmodule}
    (hg : HasDerivative X f g) (a : 𝕜) :
    HasDerivative (a • X) f (algebraMap 𝕜 R a • g) := by
  intro x
  rw [map_smul, Pi.smul_apply, algebraMap_smul, hg x]
  exact (map_smul (mfderiv I 𝓘(𝕜, V) (fun b ↦ value f (x * b)) 1) a X).symm

end kFiniteCoind

end Representation
