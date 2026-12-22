/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.Algebra.Module.Injective.SelfInjective
public import TauCeti.LinearAlgebra.Dual.RightAction

/-!
# Frobenius functionals

Let `A` be an algebra over a commutative ring `k`. A linear functional `φ : A →ₗ[k] k` is a
**Frobenius functional** when the bilinear form `(a, b) ↦ φ (a * b)` is nondegenerate, and a
**symmetric Frobenius functional** when moreover `φ (a * b) = φ (b * a)`. A finite-dimensional
algebra over a field carrying a Frobenius functional is a Frobenius algebra; carrying a symmetric
one, a symmetric algebra. Frobenius algebras are the basic examples of self-injective algebras,
whose stable module categories are the first examples of stable categories of Frobenius exact
categories.

For `A` finite-dimensional over a field this file proves the standard characterizations.

* Nondegeneracy on one side already implies nondegeneracy on the other, and a Frobenius functional
  makes `(a, b) ↦ φ (a * b)` a perfect pairing.
* The existence of a Frobenius functional is equivalent to an isomorphism of right `A`-modules
  `A ≅ A⁺` between the regular module and the `k`-dual `A⁺ = Module.Dual k A`, on which `A` acts on
  the right by `(ψ · c) b = ψ (c * b)`. That right action is written with Mathlib's domain action
  `DomMulAct.mk c • ψ`. The isomorphism attached to `φ` is `a ↦ φ (a * ·)`, and conversely an
  isomorphism `e` recovers the functional `e 1`. These two constructions are inverse to each other,
  so Frobenius functionals and such isomorphisms correspond one to one.
* A Frobenius functional determines its **Nakayama automorphism** `ν`, the unique map with
  `φ (a * b) = φ (b * ν a)`; it is a `k`-algebra automorphism, and it is the identity exactly when
  `φ` is symmetric.
* A Frobenius algebra is self-injective on both sides: `A` is injective as a left and as a right
  module over itself.

The trace of square matrices is the basic example; see `TauCeti.Algebra.Algebra.Frobenius.Matrix`.

## Main definitions

* `LinearMap.IsFrobeniusFunctional`: the form `(a, b) ↦ φ (a * b)` is nondegenerate.
* `LinearMap.IsSymmetricFrobeniusFunctional`: a Frobenius functional with `φ (a * b) = φ (b * a)`.
* `LinearMap.IsFrobeniusFunctional.toDualEquiv`: the isomorphism `A ≅ A⁺` of right `A`-modules
  attached to a Frobenius functional on a finite-dimensional algebra.
* `TauCeti.frobeniusFunctionalEquivDualEquiv`: the resulting bijection between Frobenius
  functionals and isomorphisms `A ≅ A⁺` of right `A`-modules.
* `LinearMap.IsFrobeniusFunctional.nakayamaAut`: the Nakayama automorphism of a Frobenius
  functional on a finite-dimensional algebra.

## Main results

* `Algebra.isFrobeniusFunctional_trace_iff`: the ordinary algebra trace is a Frobenius
  functional exactly when the trace form is nondegenerate.
* `LinearMap.IsFrobeniusFunctional.of_left`, `LinearMap.IsFrobeniusFunctional.of_right`: in finite
  dimension one-sided nondegeneracy suffices.
* `LinearMap.exists_isFrobeniusFunctional_iff`: a Frobenius functional exists if and only if the
  regular right module is isomorphic to the dual.
* `LinearMap.IsFrobeniusFunctional.apply_mul_nakayamaAut` and
  `LinearMap.IsFrobeniusFunctional.coe_nakayamaAut_eq`: the defining identity of the Nakayama
  automorphism and its uniqueness.
* `LinearMap.IsFrobeniusFunctional.nakayamaAut_eq_refl_iff`: the Nakayama automorphism is trivial
  if and only if the functional is symmetric.
* `LinearMap.IsFrobeniusFunctional.moduleInjective_self` and
  `LinearMap.IsFrobeniusFunctional.moduleInjective_op_self`: a Frobenius algebra is left and right
  self-injective.

## References

* T. Y. Lam, *Lectures on modules and rings*, Section 16 (Frobenius and symmetric algebras, the
  Nakayama automorphism, self-injectivity).
* A. Skowroński, K. Yamagata, *Frobenius algebras I*, Chapter IV, Section 2.
-/

public section

open Function TauCeti

universe u v

namespace LinearMap

section CommSemiring

variable {k : Type v} [CommSemiring k] {A : Type u} [Semiring A] [Algebra k A]
  {φ : A →ₗ[k] k}

/-- A linear functional `φ` on a `k`-algebra `A` is a **Frobenius functional** when the bilinear
form `(a, b) ↦ φ (a * b)` is nondegenerate: `φ (a * b) = 0` for all `b` forces `a = 0`, and
`φ (a * b) = 0` for all `a` forces `b = 0`. -/
def IsFrobeniusFunctional (φ : A →ₗ[k] k) : Prop :=
  ((mul k A).compr₂ φ).Nondegenerate

/-- A **symmetric Frobenius functional** is a Frobenius functional `φ` with
`φ (a * b) = φ (b * a)` for all `a` and `b`. -/
structure IsSymmetricFrobeniusFunctional (φ : A →ₗ[k] k) : Prop where
  /-- The functional is a Frobenius functional. -/
  isFrobeniusFunctional : φ.IsFrobeniusFunctional
  /-- The functional is symmetric in the factors of a product. -/
  apply_mul_comm : ∀ a b : A, φ (a * b) = φ (b * a)

/-- Unfolding the nondegeneracy of `(a, b) ↦ φ (a * b)` into its two separating conditions. -/
theorem isFrobeniusFunctional_iff :
    φ.IsFrobeniusFunctional ↔
      (∀ a : A, (∀ b, φ (a * b) = 0) → a = 0) ∧ ∀ b : A, (∀ a, φ (a * b) = 0) → b = 0 := by
  simp [IsFrobeniusFunctional, Nondegenerate, SeparatingLeft,
    SeparatingRight]

/-- An element pairing to zero from the left against a Frobenius functional is zero. -/
theorem IsFrobeniusFunctional.eq_zero_of_forall_left
    (hφ : φ.IsFrobeniusFunctional) {a : A} (h : ∀ b, φ (a * b) = 0) : a = 0 :=
  (isFrobeniusFunctional_iff.mp hφ).1 a h

/-- An element pairing to zero from the right against a Frobenius functional is zero. -/
theorem IsFrobeniusFunctional.eq_zero_of_forall_right
    (hφ : φ.IsFrobeniusFunctional) {b : A} (h : ∀ a, φ (a * b) = 0) : b = 0 :=
  (isFrobeniusFunctional_iff.mp hφ).2 b h

/-- Multiplication by a unit preserves Frobenius functionals. -/
theorem IsFrobeniusFunctional.comp_mulLeft_unit {k A : Type*}
    [CommSemiring k] [Semiring A] [Algebra k A]
    {φ : A →ₗ[k] k} (hφ : φ.IsFrobeniusFunctional) (u : Aˣ) :
    (φ.comp (LinearMap.mulLeft k (u : A))).IsFrobeniusFunctional := by
  refine isFrobeniusFunctional_iff.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have h : (u : A) * a = 0 := hφ.eq_zero_of_forall_left fun b => by
      simpa only [comp_apply, mulLeft_apply, mul_assoc] using ha b
    simpa using congrArg (fun x => (↑u⁻¹ : A) * x) h
  · exact hφ.eq_zero_of_forall_right fun a => by
      simpa [← mul_assoc] using
        hb ((↑u⁻¹ : A) * a)

/-- A Frobenius functional on `A` is a Frobenius functional on `Aᵐᵒᵖ`, through `unop`. -/
theorem IsFrobeniusFunctional.op (hφ : φ.IsFrobeniusFunctional) :
    (φ ∘ₗ (MulOpposite.opLinearEquiv k (M := A)).symm.toLinearMap).IsFrobeniusFunctional := by
  refine isFrobeniusFunctional_iff.mpr ⟨fun a h => ?_, fun b h => ?_⟩
  · refine MulOpposite.unop_injective (hφ.eq_zero_of_forall_right fun c => ?_)
    simpa using h (MulOpposite.op c)
  · refine MulOpposite.unop_injective (hφ.eq_zero_of_forall_left fun c => ?_)
    simpa using h (MulOpposite.op c)

end CommSemiring

section Ring

variable {k : Type v} [CommSemiring k] {A : Type u} [Ring A] [Algebra k A] {φ : A →ₗ[k] k}

/-- Two elements pairing identically from the right against a Frobenius functional are equal. -/
theorem IsFrobeniusFunctional.eq_of_forall_apply_mul_eq
    (hφ : φ.IsFrobeniusFunctional) {x y : A} (h : ∀ b, φ (b * x) = φ (b * y)) : x = y :=
  sub_eq_zero.mp <| hφ.eq_zero_of_forall_right fun b => by
    rw [mul_sub, sub_eq_add_neg, map_add, h, ← map_add, add_neg_cancel, map_zero]

end Ring

section Projective

variable {k : Type v} [CommSemiring k] {A : Type u} [Semiring A] [Algebra k A]
  [Module.Projective k A]

/-- The value at `1` of an isomorphism of right `A`-modules from `A` to its dual is a Frobenius
functional. -/
theorem isFrobeniusFunctional_apply_one {e : A ≃ₗ[k] Module.Dual k A}
    (he : ∀ a c : A, e (a * c) = DomMulAct.mk c • e a) : (e 1).IsFrobeniusFunctional := by
  constructor
  · intro a ha
    refine e.injective (LinearMap.ext fun b => ?_)
    rw [map_zero, LinearMap.zero_apply, apply_apply_eq_apply_one_mul he]
    simpa using ha b
  · intro b hb
    exact (Module.forall_dual_apply_eq_zero_iff k b).mp fun f => by
      rw [← e.apply_symm_apply f, apply_apply_eq_apply_one_mul he]
      simpa using hb _

end Projective

end LinearMap

/-- The algebra trace is a Frobenius functional precisely when the trace form is
nondegenerate. This comparison needs neither a basis nor a finiteness hypothesis. -/
theorem Algebra.isFrobeniusFunctional_trace_iff {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] :
    (Algebra.trace R S).IsFrobeniusFunctional ↔ (Algebra.traceForm R S).Nondegenerate := by
  have h : Algebra.traceForm R S = (LinearMap.mul R S).compr₂ (Algebra.trace R S) := by
    ext x y
    simp
  rw [LinearMap.IsFrobeniusFunctional, h]

/-! ### Finite-dimensional algebras -/

section FiniteDimensional

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]
  {φ : A →ₗ[k] k}

namespace LinearMap

/-- In finite dimension, nondegeneracy of `(a, b) ↦ φ (a * b)` in the first variable suffices. -/
theorem IsFrobeniusFunctional.of_left
    (h : ∀ a : A, (∀ b, φ (a * b) = 0) → a = 0) : φ.IsFrobeniusFunctional :=
  LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun a ha => h a fun b => by simpa using ha b

/-- In finite dimension, nondegeneracy of `(a, b) ↦ φ (a * b)` in the second variable suffices. -/
theorem IsFrobeniusFunctional.of_right
    (h : ∀ b : A, (∀ a, φ (a * b) = 0) → b = 0) : φ.IsFrobeniusFunctional :=
  LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun b hb => h b fun a => by simpa using hb a

/-- A Frobenius functional on a finite-dimensional algebra makes `(a, b) ↦ φ (a * b)` a perfect
pairing. -/
theorem IsFrobeniusFunctional.isPerfPair (hφ : φ.IsFrobeniusFunctional) :
    ((LinearMap.mul k A).compr₂ φ).IsPerfPair :=
  .of_injective (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hφ.1))
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hφ.2))

/-- On a finite-dimensional algebra, `φ` is a Frobenius functional if and only if
`a ↦ φ (a * ·)` is a bijection from `A` onto its dual. -/
theorem isFrobeniusFunctional_iff_bijective :
    φ.IsFrobeniusFunctional ↔ Bijective ((LinearMap.mul k A).compr₂ φ) :=
  ⟨fun hφ => hφ.isPerfPair.bijective_left,
    fun h => .of_left fun a ha => h.injective (LinearMap.ext fun b => by simpa using ha b)⟩

/-! ### Frobenius functionals and the dual module -/

/-- The isomorphism of right `A`-modules `A ≃ₗ[k] Module.Dual k A` attached to a Frobenius
functional `φ` on a finite-dimensional algebra: it sends `a` to `b ↦ φ (a * b)`. Its
right-linearity is `LinearMap.IsFrobeniusFunctional.toDualEquiv_mul`. -/
noncomputable def IsFrobeniusFunctional.toDualEquiv
    (hφ : φ.IsFrobeniusFunctional) : A ≃ₗ[k] Module.Dual k A :=
  have := hφ.isPerfPair
  ((LinearMap.mul k A).compr₂ φ).toPerfPair

@[simp]
theorem IsFrobeniusFunctional.toDualEquiv_apply_apply
    (hφ : φ.IsFrobeniusFunctional) (a b : A) : hφ.toDualEquiv a b = φ (a * b) := by
  simp [IsFrobeniusFunctional.toDualEquiv]

/-- The isomorphism attached to a Frobenius functional is an isomorphism of right `A`-modules,
where `c : A` acts on the right of a functional `ψ` by `b ↦ ψ (c * b)`, that is by
`DomMulAct.mk c • ψ`. -/
theorem IsFrobeniusFunctional.toDualEquiv_mul (hφ : φ.IsFrobeniusFunctional)
    (a c : A) : hφ.toDualEquiv (a * c) = DomMulAct.mk c • hφ.toDualEquiv a := by
  ext b
  simp [DomMulAct.smul_linearMap_apply, mul_assoc]

/-- The isomorphism attached to a Frobenius functional gives it back at `1`. -/
@[simp]
theorem IsFrobeniusFunctional.toDualEquiv_one (hφ : φ.IsFrobeniusFunctional) :
    hφ.toDualEquiv 1 = φ := by
  ext b
  simp

/-- Any two Frobenius functionals differ by left multiplication by a unit. -/
theorem IsFrobeniusFunctional.exists_unit_apply_eq_apply_mul {k A : Type*}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) :
    ∃ u : Aˣ, ∀ x : A, ψ x = φ ((u : A) * x) := by
  let a := hφ.toDualEquiv.symm ψ
  have ha (x : A) : φ (a * x) = ψ x := by
    simpa only [toDualEquiv_apply_apply] using
      DFunLike.congr_fun (hφ.toDualEquiv.apply_symm_apply ψ) x
  have he : (fun x : A => a * x) = hφ.toDualEquiv.symm ∘ hψ.toDualEquiv := by
    funext x
    apply hφ.toDualEquiv.injective
    ext y
    simp only [Function.comp_apply, LinearEquiv.apply_symm_apply,
      toDualEquiv_apply_apply, mul_assoc, ha]
  have hu : IsUnit a := IsUnit.isUnit_iff_mulLeft_bijective.mpr <| by
    rw [he]
    exact hφ.toDualEquiv.symm.bijective.comp hψ.toDualEquiv.bijective
  obtain ⟨u, hu⟩ := hu
  exact ⟨u, fun x => by rw [hu]; exact (ha x).symm⟩

/-- **Frobenius functionals and the dual module.** A finite-dimensional algebra carries a Frobenius
functional if and only if its regular right module is isomorphic to the dual `Module.Dual k A`,
where `c : A` acts on the right of a functional `ψ` by `b ↦ ψ (c * b)`, that is by
`DomMulAct.mk c • ψ`. The two constructions are inverse to each other, see
`TauCeti.frobeniusFunctionalEquivDualEquiv`. -/
theorem exists_isFrobeniusFunctional_iff :
    (∃ φ : A →ₗ[k] k, φ.IsFrobeniusFunctional) ↔
      ∃ e : A ≃ₗ[k] Module.Dual k A, ∀ a c : A, e (a * c) = DomMulAct.mk c • e a :=
  ⟨fun ⟨_, hφ⟩ => ⟨hφ.toDualEquiv, hφ.toDualEquiv_mul⟩,
    fun ⟨_, he⟩ => ⟨_, isFrobeniusFunctional_apply_one he⟩⟩

end LinearMap

namespace TauCeti

/-- The isomorphism attached to the Frobenius functional recovered from an isomorphism of right
`A`-modules is that isomorphism again. -/
theorem toDualEquiv_isFrobeniusFunctional_apply_one {e : A ≃ₗ[k] Module.Dual k A}
    (he : ∀ a c : A, e (a * c) = DomMulAct.mk c • e a) :
    (LinearMap.isFrobeniusFunctional_apply_one he).toDualEquiv = e :=
  LinearEquiv.ext fun a => LinearMap.ext fun b => by
    rw [LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply]
    exact (apply_apply_eq_apply_one_mul he a b).symm

variable (k A) in
/-- **Frobenius functionals are the isomorphisms `A ≅ A⁺` of right modules.** The pointwise form of
`LinearMap.exists_isFrobeniusFunctional_iff`: a Frobenius functional `φ` on a finite-dimensional
algebra goes to the isomorphism `a ↦ φ (a * ·)` of the regular right module with the dual, an
isomorphism `e` goes back to the functional `e 1`, and these are inverse to each other. -/
noncomputable def frobeniusFunctionalEquivDualEquiv :
    {φ : A →ₗ[k] k // φ.IsFrobeniusFunctional} ≃
      {e : A ≃ₗ[k] Module.Dual k A // ∀ a c : A, e (a * c) = DomMulAct.mk c • e a} where
  toFun φ := ⟨φ.property.toDualEquiv, φ.property.toDualEquiv_mul⟩
  invFun e := ⟨e.val 1, LinearMap.isFrobeniusFunctional_apply_one e.property⟩
  left_inv φ := Subtype.ext φ.property.toDualEquiv_one
  right_inv e := Subtype.ext (toDualEquiv_isFrobeniusFunctional_apply_one e.property)

@[simp]
theorem frobeniusFunctionalEquivDualEquiv_apply_coe
    (φ : {φ : A →ₗ[k] k // φ.IsFrobeniusFunctional}) :
    (frobeniusFunctionalEquivDualEquiv k A φ : A ≃ₗ[k] Module.Dual k A) =
      φ.property.toDualEquiv := (rfl)

@[simp]
theorem frobeniusFunctionalEquivDualEquiv_symm_apply_coe
    (e : {e : A ≃ₗ[k] Module.Dual k A // ∀ a c : A, e (a * c) = DomMulAct.mk c • e a}) :
    ((frobeniusFunctionalEquivDualEquiv k A).symm e : A →ₗ[k] k) = e.val 1 := (rfl)

end TauCeti

namespace LinearMap

/-! ### The Nakayama automorphism -/

section Nakayama

variable (hφ : φ.IsFrobeniusFunctional)
include hφ

/-- The Nakayama map as a linear map: `a` goes to the element pairing from the right as `a` pairs
from the left. -/
private noncomputable def nakayamaLinearMap : A →ₗ[k] A :=
  (LinearEquiv.ofBijective _ hφ.isPerfPair.bijective_right).symm.toLinearMap ∘ₗ
    (LinearMap.mul k A).compr₂ φ

private theorem apply_mul_nakayamaLinearMap (a b : A) :
    φ (b * nakayamaLinearMap hφ a) = φ (a * b) := by
  have h := LinearMap.congr_fun
    ((LinearEquiv.ofBijective _ hφ.isPerfPair.bijective_right).apply_symm_apply
      ((LinearMap.mul k A).compr₂ φ a)) b
  rw [LinearEquiv.ofBijective_apply] at h
  simp only [LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.mul_apply'] at h
  exact h

/-- The **Nakayama automorphism** of a Frobenius functional `φ` on a finite-dimensional algebra:
the unique map `ν` with `φ (a * b) = φ (b * ν a)` for all `a` and `b`
(`LinearMap.IsFrobeniusFunctional.apply_mul_nakayamaAut`,
`LinearMap.IsFrobeniusFunctional.coe_nakayamaAut_eq`). It is a `k`-algebra automorphism. -/
noncomputable def IsFrobeniusFunctional.nakayamaAut : A ≃ₐ[k] A :=
  AlgEquiv.ofBijective
    (AlgHom.ofLinearMap (nakayamaLinearMap hφ)
      (hφ.eq_of_forall_apply_mul_eq fun b => by
        rw [apply_mul_nakayamaLinearMap, one_mul, mul_one])
      fun x y => hφ.eq_of_forall_apply_mul_eq fun b => by
        -- `φ (b * ν (x * y)) = φ (x * (y * b)) = φ (b * (ν x * ν y))`, moving one factor at a time.
        rw [apply_mul_nakayamaLinearMap, ← mul_assoc, apply_mul_nakayamaLinearMap, ← mul_assoc,
          apply_mul_nakayamaLinearMap, mul_assoc])
    (by
      have hinj : Injective (nakayamaLinearMap hφ) := fun x y hxy =>
        sub_eq_zero.mp <| hφ.eq_zero_of_forall_left fun b => by
          rw [sub_mul, map_sub, ← apply_mul_nakayamaLinearMap hφ x,
            ← apply_mul_nakayamaLinearMap hφ y, hxy, sub_self]
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)

/-- The defining identity of the Nakayama automorphism: `φ (b * ν a) = φ (a * b)`. -/
@[simp]
theorem IsFrobeniusFunctional.apply_mul_nakayamaAut (a b : A) :
    φ (b * hφ.nakayamaAut a) = φ (a * b) :=
  apply_mul_nakayamaLinearMap hφ a b

/-- A Frobenius functional is invariant under its Nakayama automorphism. -/
@[simp]
theorem IsFrobeniusFunctional.apply_nakayamaAut (a : A) :
    φ (hφ.nakayamaAut a) = φ a := by
  simpa using hφ.apply_mul_nakayamaAut a 1

/-- **Uniqueness of the Nakayama automorphism.** Any map `σ` with `φ (b * σ a) = φ (a * b)` is the
Nakayama automorphism. -/
theorem IsFrobeniusFunctional.coe_nakayamaAut_eq {σ : A → A}
    (hσ : ∀ a b, φ (b * σ a) = φ (a * b)) : ⇑hφ.nakayamaAut = σ :=
  funext fun a => hφ.eq_of_forall_apply_mul_eq fun b => by rw [hφ.apply_mul_nakayamaAut, hσ]

/-- The Nakayama automorphism of a Frobenius functional is the identity if and only if the
functional is symmetric. -/
theorem IsFrobeniusFunctional.nakayamaAut_eq_refl_iff :
    hφ.nakayamaAut = AlgEquiv.refl ↔ ∀ a b : A, φ (a * b) = φ (b * a) := by
  refine ⟨fun h a b => ?_, fun h => AlgEquiv.ext fun a => ?_⟩
  · have hab := hφ.apply_mul_nakayamaAut a b
    rw [h, AlgEquiv.coe_refl, id_eq] at hab
    exact hab.symm
  · exact congrFun (hφ.coe_nakayamaAut_eq (σ := _root_.id) fun a b => (h a b).symm) a

omit hφ in
/-- The Nakayama automorphism of a symmetric Frobenius functional is the identity. -/
@[simp]
theorem IsSymmetricFrobeniusFunctional.nakayamaAut_eq_refl
    (hφ : φ.IsSymmetricFrobeniusFunctional) :
    hφ.isFrobeniusFunctional.nakayamaAut = AlgEquiv.refl :=
  (hφ.isFrobeniusFunctional.nakayamaAut_eq_refl_iff).mpr hφ.apply_mul_comm

end Nakayama

/-! ### Self-injectivity -/

section SelfInjective

/-- **A Frobenius algebra is left self-injective**: it is an injective left module over itself. -/
theorem IsFrobeniusFunctional.moduleInjective_self
    (hφ : φ.IsFrobeniusFunctional) : Module.Injective A A :=
  Function.Bijective.moduleInjective_self hφ.isPerfPair.bijective_right fun x y z => by
    simp [mul_assoc]

/-- **A Frobenius algebra is right self-injective**: it is an injective right module over itself,
that is an injective module over `Aᵐᵒᵖ`. -/
theorem IsFrobeniusFunctional.moduleInjective_op_self
    (hφ : φ.IsFrobeniusFunctional) : Module.Injective Aᵐᵒᵖ A := by
  have hB : Module.Baer Aᵐᵒᵖ Aᵐᵒᵖ :=
    Function.Bijective.moduleBaer_self hφ.op.isPerfPair.bijective_right fun x y z => by
      simp [mul_assoc]
  -- The regular left `Aᵐᵒᵖ`-module is the regular right `A`-module, through `unop`: Mathlib's
  -- module structure on `Aᵐᵒᵖ` induced from the right action on `A` is the regular one.
  exact (hB.of_equiv (MulOpposite.opLinearEquiv Aᵐᵒᵖ (M := A)).symm).injective

end SelfInjective

end LinearMap

end FiniteDimensional
