/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Group.NullSubmodule
public import TauCeti.Analysis.InnerProductSpace.Positive.VectorFunctional
import Mathlib.Analysis.Complex.Order
import TauCeti.Algebra.Star.Basic

/-!
# Algebraic GNS representations

A complex-linear functional on a possibly non-unital star algebra is positive when it is
nonnegative on all squares `star a * a`. Its null space is a left ideal, and the quotient is an
inner product space with an action by left multiplication. In the unital case this action is
cyclic. The adjoint identity holds on this space, but the operators need not be bounded and the
space need not be complete.

The construction applies in particular to positive noncommutative star-polynomial distributions.
It needs no norm, order, faithfulness or traciality on the original algebra. Normalization is
required only to make the cyclic vector a unit vector. `StarPositiveFunctional.comp` pulls positive
functionals back along (possibly non-unital) `⋆`-algebra homomorphisms,
`StarPositiveFunctional.smulOfNonneg` scales them by a nonnegative constant, which for a positive
constant keeps the null space (`StarPositiveFunctional.nullSubmodule_smulOfNonneg`),
`StarPositiveFunctional.ofPositiveLinearMap` views any order-positive functional on a
`StarOrderedRing` as a `StarPositiveFunctional`, whose null space is then a left ideal
(`TauCeti.map_star_mul_mul_self_eq_zero`), and
`StarPositiveFunctional.algebraicPositiveLinearMap` realizes a unital positive functional as the
positive vector functional at `cyclicVector` on `Module.End ℂ φ.GNS`.
A positive functional on a unital star algebra vanishes if its value at `1` is zero
(`StarPositiveFunctional.apply_eq_zero_of_apply_one_eq_zero`), in particular when `-1` is a
star-square (`StarPositiveFunctional.apply_eq_zero_of_star_mul_self_eq_neg_one`).

The seminormed construction uses Mathlib's `PreInnerProductSpace.Core`, as in
`PositiveLinearMap.PreGNS`, followed by `SeparationQuotient` and its inner-product instance.
Positivity here is positivity on squares in an arbitrary star algebra rather than order
preservation on a C⋆-algebra.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 4.
* G. J. Murphy, *C⋆-Algebras and Operator Theory*, §3.3 (the algebraic GNS argument).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace TauCeti

section NonUnital

variable (A : Type*) [NonUnitalRing A] [Module ℂ A] [StarRing A]

/-- A complex-linear functional nonnegative on every square `star a * a`.
The algebra is not assumed to carry a norm or an order. -/
structure StarPositiveFunctional extends A →ₗ[ℂ] ℂ where
  /-- Positivity on algebraic squares. -/
  square_nonneg : ∀ a, 0 ≤ toLinearMap (star a * a)

namespace StarPositiveFunctional

variable {A}

instance : FunLike (StarPositiveFunctional A) A ℂ where
  coe φ := φ.toLinearMap
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

instance : LinearMapClass (StarPositiveFunctional A) ℂ A ℂ where
  map_add φ := φ.toLinearMap.map_add
  map_smulₛₗ φ := φ.toLinearMap.map_smul

/-- Positive functionals are determined by their values. -/
@[ext]
theorem ext {φ ψ : StarPositiveFunctional A} (h : ∀ a, φ a = ψ a) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp]
theorem toLinearMap_apply (φ : StarPositiveFunctional A) (a : A) : φ.toLinearMap a = φ a :=
  (rfl)

@[simp]
theorem mk_apply (f : A →ₗ[ℂ] ℂ) (h : ∀ a, 0 ≤ f (star a * a)) (a : A) :
    (StarPositiveFunctional.mk f h) a = f a := (rfl)

/-- Pull a `StarPositiveFunctional` back along any (possibly non-unital) `⋆`-algebra
homomorphism. -/
def comp {B : Type*} [NonUnitalRing B] [Module ℂ B] [StarRing B]
    (φ : StarPositiveFunctional B) {F : Type*} [FunLike F A B]
    [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (f : F) : StarPositiveFunctional A where
  toLinearMap :=
    { toFun a := φ (f a)
      map_add' a b := by simp
      map_smul' c a := by simp }
  square_nonneg a := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, StarHomClass.map_star]
    exact φ.square_nonneg (f a)

@[simp]
theorem comp_apply {B : Type*} [NonUnitalRing B] [Module ℂ B] [StarRing B]
    (φ : StarPositiveFunctional B) {F : Type*} [FunLike F A B]
    [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (f : F) (a : A) :
    φ.comp f a = φ (f a) :=
  (rfl)

/-- Every order-positive linear functional on a `StarOrderedRing` is nonnegative on squares
`star a * a`. -/
def ofPositiveLinearMap {C : Type*} [NonUnitalRing C] [PartialOrder C] [StarRing C]
    [StarOrderedRing C] [Module ℂ C] (ω : C →ₚ[ℂ] ℂ) : StarPositiveFunctional C where
  toLinearMap := ω.toLinearMap
  square_nonneg a := ω.map_nonneg (star_mul_self_nonneg a)

@[simp]
theorem ofPositiveLinearMap_apply {C : Type*} [NonUnitalRing C] [PartialOrder C] [StarRing C]
    [StarOrderedRing C] [Module ℂ C] (ω : C →ₚ[ℂ] ℂ) (a : C) :
    ofPositiveLinearMap ω a = ω a :=
  (rfl)

@[simp]
theorem toLinearMap_ofPositiveLinearMap {C : Type*} [NonUnitalRing C] [PartialOrder C]
    [StarRing C] [StarOrderedRing C] [Module ℂ C] (ω : C →ₚ[ℂ] ℂ) :
    (ofPositiveLinearMap ω).toLinearMap = ω.toLinearMap :=
  (rfl)

/-- Every complex-valued `⋆`-algebra character defines a `StarPositiveFunctional`. -/
def ofStarAlgHom {F : Type*} [FunLike F A ℂ] [NonUnitalAlgHomClass F ℂ A ℂ]
    [StarHomClass F A ℂ] (χ : F) : StarPositiveFunctional A :=
  (ofPositiveLinearMap (.id ℂ ℂ)).comp χ

@[simp]
theorem ofStarAlgHom_apply {F : Type*} [FunLike F A ℂ] [NonUnitalAlgHomClass F ℂ A ℂ]
    [StarHomClass F A ℂ] (χ : F) (a : A) :
    ofStarAlgHom χ a = χ a :=
  (rfl)

/-- A positive functional scaled by a nonnegative complex number `c`, `a ↦ c * φ a`. -/
def smulOfNonneg (φ : StarPositiveFunctional A) {c : ℂ} (hc : 0 ≤ c) :
    StarPositiveFunctional A where
  toLinearMap := c • φ.toLinearMap
  square_nonneg a := by
    simpa [LinearMap.smul_apply] using mul_nonneg hc (φ.square_nonneg a)

/-- `smulOfNonneg` evaluates as `c * φ a`. -/
@[simp]
theorem smulOfNonneg_apply (φ : StarPositiveFunctional A) {c : ℂ} (hc : 0 ≤ c) (a : A) :
    φ.smulOfNonneg hc a = c * φ a :=
  (rfl)

variable (φ : StarPositiveFunctional A)

variable [StarModule ℂ A] [IsScalarTower ℂ A A]

/-- Positivity implies conjugate symmetry of the associated sesquilinear form. -/
theorem star_apply_star_mul (a b : A) : star (φ (star a * b)) = φ (star b * a) := by
  have him (x : A) : (φ (star x * x)).im = 0 := (φ.square_nonneg x).2.symm
  have hsum := him (a + b)
  have hI := him (a + Complex.I • b)
  simp [add_mul, mul_add, him] at hsum
  simp [add_mul, mul_add, smul_mul_assoc, mul_smul_comm_of_starModule, him] at hI
  rw [Complex.ext_iff]
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
  constructor <;> linarith

/-- A copy of the algebra carrying the seminorm induced by the positive functional. -/
def PreGNS (_φ : StarPositiveFunctional A) := A

instance : AddCommGroup φ.PreGNS := inferInstanceAs (AddCommGroup A)

instance : Module ℂ φ.PreGNS := inferInstanceAs (Module ℂ A)

/-- Identify the algebra with the space carrying its GNS seminorm. -/
def toPreGNS : A ≃ₗ[ℂ] φ.PreGNS := LinearEquiv.refl ℂ A

/-- The positive semidefinite inner product before dividing out the null space. -/
private abbrev preInner : PreInnerProductSpace.Core ℂ φ.PreGNS where
  inner a b := φ (star (φ.toPreGNS.symm a) * φ.toPreGNS.symm b)
  conj_inner_symm a b := φ.star_apply_star_mul _ _
  re_inner_nonneg a := (φ.square_nonneg _).1
  add_left a b c := by simp [add_mul]
  smul_left a b c := by simp [smul_mul_assoc]

instance : SeminormedAddCommGroup φ.PreGNS :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun x := √(RCLike.re (φ (star (φ.toPreGNS.symm x) * φ.toPreGNS.symm x)))
      map_zero' := by
        exact @norm_zero φ.PreGNS
          (InnerProductSpace.Core.toSeminormedAddCommGroup (c := φ.preInner)).toSeminormedAddGroup
      add_le' x y := by
        exact @norm_add_le φ.PreGNS
          (InnerProductSpace.Core.toSeminormedAddCommGroup (c := φ.preInner)).toSeminormedAddGroup
          x y
      neg' x := by
        exact @norm_neg φ.PreGNS
          (InnerProductSpace.Core.toSeminormedAddCommGroup (c := φ.preInner)).toSeminormedAddGroup
          x }

instance : InnerProductSpace ℂ φ.PreGNS where
  inner a b := φ (star (φ.toPreGNS.symm a) * φ.toPreGNS.symm b)
  norm_smul_le := by
    exact (InnerProductSpace.ofCore φ.preInner).norm_smul_le
  norm_sq_eq_re_inner := by
    exact (InnerProductSpace.ofCore φ.preInner).norm_sq_eq_re_inner
  conj_inner_symm := by exact φ.preInner.conj_inner_symm
  add_left := by exact φ.preInner.add_left
  smul_left := by exact φ.preInner.smul_left

/-- The inner product before taking the separation quotient is the original pairing. -/
@[simp]
theorem inner_toPreGNS (a b : A) :
    ⟪φ.toPreGNS a, φ.toPreGNS b⟫_ℂ = φ (star a * b) := (rfl)

/-- A vector has zero square value exactly when it pairs to zero with every vector.
This is the null-space consequence of Cauchy–Schwarz, without a boundedness assumption. -/
theorem apply_star_mul_self_eq_zero_iff (a : A) :
    φ (star a * a) = 0 ↔ ∀ b, φ (star b * a) = 0 := by
  constructor
  · intro ha b
    have hnorm : ‖φ.toPreGNS a‖ = 0 := by
      rw [← sq_eq_zero_iff, norm_sq_eq_re_inner (𝕜 := ℂ), φ.inner_toPreGNS]
      exact congrArg (RCLike.re (K := ℂ)) ha
    simpa using inner_eq_zero_of_right (𝕜 := ℂ) (φ.toPreGNS b) hnorm
  · intro h
    exact h a

/-- The null space of the GNS seminorm, transported back to the original algebra. -/
def nullSubmodule : Submodule ℂ A :=
  (_root_.nullSubmodule ℂ φ.PreGNS).comap φ.toPreGNS.toLinearMap

/-- An algebra element is null exactly when its GNS seminorm vanishes. -/
theorem mem_nullSubmodule_iff_norm_eq_zero (a : A) :
    a ∈ φ.nullSubmodule ↔ ‖φ.toPreGNS a‖ = 0 := by
  rw [nullSubmodule, Submodule.mem_comap, _root_.mem_nullSubmodule_iff,
    LinearEquiv.coe_toLinearMap]

/-- The null space is precisely the zero set of the quadratic form. -/
@[simp]
theorem mem_nullSubmodule_iff_apply_star_mul_self_eq_zero (a : A) :
    a ∈ φ.nullSubmodule ↔ φ (star a * a) = 0 := by
  rw [φ.mem_nullSubmodule_iff_norm_eq_zero]
  constructor
  · intro h
    rw [← φ.inner_toPreGNS]
    exact inner_eq_zero_of_right (𝕜 := ℂ) (φ.toPreGNS a) h
  · intro h
    rw [← sq_eq_zero_iff, norm_sq_eq_re_inner (𝕜 := ℂ), φ.inner_toPreGNS, h]
    simp

/-- A positive functional with trivial GNS null space detects zero by a single square. -/
@[simp]
theorem apply_star_mul_self_eq_zero_iff_of_nullSubmodule_eq_bot
    (hφ : φ.nullSubmodule = ⊥) (a : A) : φ (star a * a) = 0 ↔ a = 0 := by
  rw [← φ.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero, hφ, Submodule.mem_bot]

/-- A positive functional with trivial GNS null space is strictly positive on nonzero squares. -/
theorem apply_star_mul_self_pos_of_nullSubmodule_eq_bot
    (hφ : φ.nullSubmodule = ⊥) {a : A} (ha : a ≠ 0) : 0 < φ (star a * a) :=
  (φ.square_nonneg a).lt_of_ne' fun hz =>
    ha ((φ.apply_star_mul_self_eq_zero_iff_of_nullSubmodule_eq_bot hφ a).mp hz)

/-- Scaling by a positive constant does not change the GNS null space. -/
@[simp]
theorem nullSubmodule_smulOfNonneg {c : ℂ} (hc : 0 < c) :
    (φ.smulOfNonneg hc.le).nullSubmodule = φ.nullSubmodule := by
  ext a
  simp [hc.ne']

/-- Membership in the null space is vanishing of all pairings. -/
theorem mem_nullSubmodule (a : A) : a ∈ φ.nullSubmodule ↔ ∀ b, φ (star b * a) = 0 := by
  rw [φ.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero,
    φ.apply_star_mul_self_eq_zero_iff]

/-- The null space is a left ideal, even when the functional is not tracial. -/
theorem mul_mem_nullSubmodule (a : A) {b : A} (hb : b ∈ φ.nullSubmodule) :
    a * b ∈ φ.nullSubmodule := by
  rw [φ.mem_nullSubmodule] at hb ⊢
  intro c
  simpa [mul_assoc] using hb (star a * c)

/-- The algebraic GNS space: the separation quotient of the GNS seminorm, without completion. -/
abbrev GNS := SeparationQuotient φ.PreGNS

/-- The canonical linear map into the algebraic GNS space. -/
def classMap : A →ₗ[ℂ] φ.GNS :=
  (SeparationQuotient.mkCLM ℂ φ.PreGNS).toLinearMap.comp φ.toPreGNS.toLinearMap

/-- The canonical map sends an algebra element to its separation class. -/
theorem classMap_apply (a : A) :
    φ.classMap a = SeparationQuotient.mk (φ.toPreGNS a) := (rfl)

/-- Every vector of the algebraic GNS space is the class of an algebra element. -/
theorem classMap_surjective : Function.Surjective φ.classMap :=
  SeparationQuotient.surjective_mk.comp φ.toPreGNS.surjective

/-- Two algebra elements have the same class exactly when their difference is null. -/
theorem classMap_eq_classMap_iff (a b : A) :
    φ.classMap a = φ.classMap b ↔ a - b ∈ φ.nullSubmodule := by
  rw [← sub_eq_zero, ← map_sub]
  rw [φ.classMap_apply, φ.mem_nullSubmodule_iff_norm_eq_zero]
  exact SeparationQuotient.mk_eq_zero_iff

/-- The GNS class map is injective exactly when its null space is trivial. -/
theorem classMap_injective_iff : Function.Injective φ.classMap ↔ φ.nullSubmodule = ⊥ := by
  constructor
  · intro hφ
    apply eq_bot_iff.mpr
    intro a ha
    have h : φ.classMap a = φ.classMap 0 :=
      (φ.classMap_eq_classMap_iff a 0).mpr (by simpa using ha)
    simpa only [Submodule.mem_bot] using hφ h
  · intro hφ a b h
    exact sub_eq_zero.mp (by simpa [hφ] using (φ.classMap_eq_classMap_iff a b).mp h)

/-- Linear maps out of the GNS space are determined by their values on algebra classes. -/
@[ext]
theorem classMap_ext {E : Type*} [AddCommMonoid E] [Module ℂ E]
    {f g : φ.GNS →ₗ[ℂ] E} (h : ∀ a, f (φ.classMap a) = g (φ.classMap a)) : f = g :=
  LinearMap.ext <| φ.classMap_surjective.forall.mpr h

/-- The class of an element is zero exactly when its square value is zero. -/
@[simp]
theorem classMap_eq_zero_iff (a : A) : φ.classMap a = 0 ↔ φ (star a * a) = 0 := by
  rw [← map_zero φ.classMap, φ.classMap_eq_classMap_iff, sub_zero,
    φ.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero]

/-- Inner products of classes are the original square pairings. -/
@[simp]
theorem inner_classMap (a b : A) :
    ⟪φ.classMap a, φ.classMap b⟫_ℂ = φ (star a * b) :=
  SeparationQuotient.inner_mk_mk (φ.toPreGNS a) (φ.toPreGNS b)

/-- The GNS norm of a class is determined by the quadratic form. -/
theorem norm_classMap_sq (a : A) : ‖φ.classMap a‖ ^ 2 = (φ (star a * a)).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), φ.inner_classMap, RCLike.re_to_complex]

/-- Left multiplication on the algebraic GNS space, without a continuity assertion. -/
def leftMul (a : A) : Module.End ℂ φ.GNS where
  toFun := SeparationQuotient.lift
    (fun b => φ.classMap (a * φ.toPreGNS.symm b)) (by
      intro b c h
      rw [φ.classMap_eq_classMap_iff, ← mul_sub]
      apply φ.mul_mem_nullSubmodule
      rw [φ.mem_nullSubmodule_iff_norm_eq_zero]
      simpa [dist_eq_norm] using h.dist_eq_zero)
  map_add' := by
    intro x y
    obtain ⟨b, rfl⟩ := φ.classMap_surjective x
    obtain ⟨c, rfl⟩ := φ.classMap_surjective y
    -- On representatives, the quotient lift computes to multiplication.
    change φ.classMap (a * (b + c)) = φ.classMap (a * b) + φ.classMap (a * c)
    simp [mul_add]
  map_smul' := by
    intro r x
    obtain ⟨b, rfl⟩ := φ.classMap_surjective x
    -- On representatives, the quotient lift computes to multiplication.
    change φ.classMap (a * (r • b)) = r • φ.classMap (a * b)
    simp [mul_smul_comm_of_starModule]

/-- Left multiplication acts on classes by the original multiplication. -/
@[simp]
theorem leftMul_classMap (a b : A) :
    φ.leftMul a (φ.classMap b) = φ.classMap (a * b) := (rfl)

/-- The non-unital algebra acts on its GNS space by algebraic linear endomorphisms. -/
def nonUnitalRepresentation : A →ₙₐ[ℂ] Module.End ℂ φ.GNS where
  toFun := φ.leftMul
  map_mul' a b := by
    apply φ.classMap_ext
    intro c
    simp [mul_apply_eq_comp, mul_assoc]
  map_zero' := by
    apply φ.classMap_ext
    intro b
    simp
  map_add' a b := by
    apply φ.classMap_ext
    intro c
    simp [add_mul]
  map_smul' r a := by
    apply φ.classMap_ext
    intro b
    simp [smul_mul_assoc]

/-- Evaluating the non-unital representation at an element gives left multiplication. -/
theorem nonUnitalRepresentation_apply (a : A) :
    φ.nonUnitalRepresentation a = φ.leftMul a :=
  (rfl)

/-- The non-unital representation acts on classes by left multiplication. -/
@[simp]
theorem nonUnitalRepresentation_classMap (a b : A) :
    φ.nonUnitalRepresentation a (φ.classMap b) = φ.classMap (a * b) := (rfl)

/-- Left multiplication respects adjoints on the algebraic GNS domain. -/
theorem inner_leftMul (a : A) (x y : φ.GNS) :
    ⟪φ.leftMul a x, y⟫_ℂ = ⟪x, φ.leftMul (star a) y⟫_ℂ := by
  obtain ⟨b, rfl⟩ := φ.classMap_surjective x
  obtain ⟨c, rfl⟩ := φ.classMap_surjective y
  simp [mul_assoc]

end StarPositiveFunctional

/-- For an order-positive functional `ω` on a `StarOrderedRing`, `ω (star b * b) = 0` implies
`ω (star (a * b) * (a * b)) = 0`: the null space of `ω` is a left ideal
(`StarPositiveFunctional.mul_mem_nullSubmodule`). -/
theorem map_star_mul_mul_self_eq_zero {C F : Type*} [NonUnitalRing C] [PartialOrder C]
    [StarRing C] [StarOrderedRing C] [Module ℂ C] [StarModule ℂ C] [IsScalarTower ℂ C C]
    [FunLike F C ℂ] [LinearMapClass F ℂ C ℂ] [OrderHomClass F C ℂ] (ω : F) (a : C) {b : C}
    (hb : ω (star b * b) = 0) : ω (star (a * b) * (a * b)) = 0 := by
  let φ := StarPositiveFunctional.ofPositiveLinearMap (.ofClass ω)
  exact (φ.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero _).mp <|
    φ.mul_mem_nullSubmodule a ((φ.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero b).mpr hb)

end NonUnital

namespace StarPositiveFunctional

section Ring

variable {A : Type*} [Ring A] [Module ℂ A] [StarRing A] [StarModule ℂ A]
  [IsScalarTower ℂ A A] (φ : StarPositiveFunctional A)

/-- Left multiplication by `1` acts as the identity on the algebraic GNS space. -/
@[simp]
theorem leftMul_one : φ.leftMul (1 : A) = LinearMap.id :=
  φ.classMap_ext fun b => by simp

end Ring

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (φ : StarPositiveFunctional A)

/-- A positive functional on a unital star algebra vanishes at every element if it vanishes at
`1`. -/
theorem apply_eq_zero_of_apply_one_eq_zero (hφ : φ 1 = 0) (x : A) : φ x = 0 := by
  have hsq : φ (star (1 : A) * 1) = 0 := by
    simpa only [star_one, mul_one] using hφ
  have hx : φ (star (star x) * 1) = 0 :=
    (φ.apply_star_mul_self_eq_zero_iff 1).mp hsq (star x)
  simpa only [star_star, mul_one] using hx

/-- A positive functional vanishes at every element if `-1` is a star-square. -/
theorem apply_eq_zero_of_star_mul_self_eq_neg_one {a : A} (ha : star a * a = -1) (x : A) :
    φ x = 0 := by
  have hnonneg : 0 ≤ φ 1 := by
    simpa only [star_one, mul_one, toLinearMap_apply] using φ.square_nonneg 1
  have hneg : 0 ≤ -φ 1 := by
    simpa only [ha, map_neg, toLinearMap_apply] using φ.square_nonneg a
  exact φ.apply_eq_zero_of_apply_one_eq_zero (le_antisymm (nonpos_of_neg_nonneg hneg) hnonneg) x

/-- A positive functional preserves the involution. -/
@[simp]
theorem map_star (a : A) : φ (star a) = star (φ a) := by
  simpa using (φ.star_apply_star_mul 1 a).symm

/-- The algebra acts on its algebraic GNS space by left multiplication.
The endomorphisms are algebraic linear maps and are not asserted to be continuous. -/
def representation : A →ₐ[ℂ] Module.End ℂ φ.GNS where
  __ := φ.nonUnitalRepresentation
  map_one' := by
    apply φ.classMap_ext
    intro b
    simp
  commutes' r := by
    apply φ.classMap_ext
    intro b
    simp [Algebra.algebraMap_eq_smul_one]

/-- Evaluating the unital representation at an element gives left multiplication. -/
theorem representation_apply (a : A) :
    φ.representation a = φ.leftMul a :=
  (rfl)

/-- The action on classes is left multiplication. -/
@[simp]
theorem representation_classMap (a b : A) :
    φ.representation a (φ.classMap b) = φ.classMap (a * b) := (rfl)

/-- The representation respects adjoints on the algebraic GNS domain. -/
theorem inner_representation (a : A) (x y : φ.GNS) :
    ⟪φ.representation a x, y⟫_ℂ = ⟪x, φ.representation (star a) y⟫_ℂ :=
  φ.inner_leftMul a x y

/-- The canonical cyclic vector is the class of the unit. -/
def cyclicVector : φ.GNS := φ.classMap 1

/-- The cyclic vector is the class of the unit. -/
theorem cyclicVector_def : φ.cyclicVector = φ.classMap 1 := (rfl)

/-- Left multiplication acts on the cyclic vector by taking the class of the acting element. -/
@[simp]
theorem leftMul_cyclicVector (a : A) :
    φ.leftMul a φ.cyclicVector = φ.classMap a := by
  simp [cyclicVector_def]

/-- Acting on the cyclic vector produces the class of the acting element. -/
@[simp]
theorem representation_cyclicVector (a : A) :
    φ.representation a φ.cyclicVector = φ.classMap a := by
  simp [cyclicVector_def]

/-- An injective GNS class map gives a faithful algebraic representation.
No boundedness of the representing endomorphisms is asserted. -/
theorem representation_injective_of_classMap_injective
    (hφ : Function.Injective φ.classMap) : Function.Injective φ.representation := by
  intro a b hab
  apply hφ
  simpa only [φ.representation_cyclicVector] using
    congrArg (fun T : Module.End ℂ φ.GNS => T φ.cyclicVector) hab

/-- The orbit of the canonical vector consists of every vector of the algebraic GNS space. -/
theorem representation_cyclicVector_surjective :
    Function.Surjective (fun a => φ.representation a φ.cyclicVector) := by
  simpa using φ.classMap_surjective

/-- The original functional is the vector functional of its algebraic GNS representation. -/
@[simp]
theorem inner_cyclicVector_classMap (a : A) :
    ⟪φ.cyclicVector, φ.classMap a⟫_ℂ = φ a := by
  simp [cyclicVector_def]

/-- Pairing a class with the cyclic vector evaluates the involution of its representative. -/
@[simp]
theorem inner_classMap_cyclicVector (a : A) :
    ⟪φ.classMap a, φ.cyclicVector⟫_ℂ = φ (star a) := by
  simp [cyclicVector_def]

/-- The square pairing of the cyclic vector is the mass of the functional. -/
@[simp high]
theorem inner_cyclicVector_self : ⟪φ.cyclicVector, φ.cyclicVector⟫_ℂ = φ 1 := by
  rw [cyclicVector_def, φ.inner_classMap]
  simp

/-- The squared norm of the cyclic vector is the mass of the functional. -/
theorem norm_cyclicVector_sq : ‖φ.cyclicVector‖ ^ 2 = (φ 1).re := by
  rw [cyclicVector_def, φ.norm_classMap_sq]
  simp

/-- A normalized positive functional is realized at a unit cyclic vector. -/
theorem norm_cyclicVector (hφ : φ 1 = 1) : ‖φ.cyclicVector‖ = 1 := by
  have h := φ.norm_cyclicVector_sq
  rw [hφ, Complex.one_re] at h
  nlinarith [norm_nonneg φ.cyclicVector]

/-- The positive vector functional `T ↦ ⟪φ.cyclicVector, T φ.cyclicVector⟫_ℂ` on algebraic linear
endomorphisms of the pre-Hilbert GNS space `φ.GNS`. -/
def algebraicPositiveLinearMap : Module.End ℂ φ.GNS →ₚ[ℂ] ℂ :=
  LinearMap.innerPositiveLinearMap ℂ φ.cyclicVector

theorem algebraicPositiveLinearMap_def :
    φ.algebraicPositiveLinearMap = LinearMap.innerPositiveLinearMap ℂ φ.cyclicVector :=
  (rfl)

@[simp]
theorem algebraicPositiveLinearMap_apply (T : Module.End ℂ φ.GNS) :
    φ.algebraicPositiveLinearMap T = ⟪φ.cyclicVector, T φ.cyclicVector⟫_ℂ := by
  simp [algebraicPositiveLinearMap]

theorem algebraicPositiveLinearMap_one : φ.algebraicPositiveLinearMap 1 = φ 1 := by
  simp

theorem algebraicPositiveLinearMap_representation (a : A) :
    φ.algebraicPositiveLinearMap (φ.representation a) = φ a := by
  simp

end StarPositiveFunctional

end TauCeti
