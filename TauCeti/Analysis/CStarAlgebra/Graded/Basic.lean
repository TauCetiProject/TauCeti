/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# `ℤ/2`-graded star algebras

A `ℤ/2`-grading of a complex star algebra `A` is an involutive `⋆`-automorphism `γ`
(Blackadar, *K-Theory for Operator Algebras*, Definition 14.1.1; OperatorKTheory roadmap K5.1).
Equivalently, `A` splits as the direct sum of the even part `{a | γ a = a}` and the odd part
`{a | γ a = -a}`, with the parity rules of a superalgebra. A grading need not be inner; when it is,
it is conjugation by a self-adjoint unitary.

## Main declarations

* `TauCeti.StarGrading A`: a grading, an involutive `⋆`-automorphism; `StarGrading.trivial`.
* `TauCeti.StarGrading.even`, `odd`: the even `⋆`-subalgebra and the odd subspace, with the parity
  rules `mul_mem_even_of_mem_odd`, `mul_mem_odd_of_mem_even_of_mem_odd`,
  `mul_mem_odd_of_mem_odd_of_mem_even`, `star_mem_odd`.
* `TauCeti.StarGrading.evenPart`, `oddPart`: the projections `a ↦ (a ± γ a) / 2`, with
  `evenPart_add_oddPart`, `eq_zero_of_mem_even_of_mem_odd` and the uniqueness of the even/odd
  decomposition `evenPart_eq_of_add`, `oddPart_eq_of_add`.
* `TauCeti.StarGrading.ofSelfAdjointUnitary`: the inner grading `a ↦ u a u` of a self-adjoint
  unitary `u`.
* `TauCeti.StarGrading.IsGradedHom`: star homomorphisms commuting with the gradings, with
  `IsGradedHom.map_mem_even`, `map_mem_odd`, `IsGradedHom.id`, `IsGradedHom.comp`.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Definition 14.1.1 and Examples 14.1.2.
-/

public section

namespace TauCeti

/-- A `ℤ/2`-grading of a complex star algebra `A`: an involutive `⋆`-automorphism of `A`. -/
structure StarGrading (A : Type*) [NonUnitalRing A] [StarRing A] [Module ℂ A] where
  /-- The grading automorphism. -/
  toStarAlgEquiv : A ≃⋆ₐ[ℂ] A
  /-- The grading automorphism is an involution. -/
  apply_apply' : ∀ a, toStarAlgEquiv (toStarAlgEquiv a) = a

namespace StarGrading

variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]

instance instCoeFun : CoeFun (StarGrading A) (fun _ ↦ A → A) := ⟨fun γ ↦ γ.toStarAlgEquiv⟩

variable (γ : StarGrading A)

@[simp] theorem apply_apply (a : A) : γ (γ a) = a := γ.apply_apply' a

@[ext] theorem ext {γ₁ γ₂ : StarGrading A} (h : ∀ a, γ₁ a = γ₂ a) : γ₁ = γ₂ := by
  rcases γ₁ with ⟨e₁, _⟩; rcases γ₂ with ⟨e₂, _⟩
  congr 1
  exact StarAlgEquiv.ext h

@[simp] theorem map_add (a b : A) : γ (a + b) = γ a + γ b := _root_.map_add γ.toStarAlgEquiv a b

@[simp] theorem map_zero : γ 0 = 0 := _root_.map_zero γ.toStarAlgEquiv

@[simp] theorem map_neg (a : A) : γ (-a) = -γ a := _root_.map_neg γ.toStarAlgEquiv a

@[simp] theorem map_sub (a b : A) : γ (a - b) = γ a - γ b := _root_.map_sub γ.toStarAlgEquiv a b

@[simp] theorem map_mul (a b : A) : γ (a * b) = γ a * γ b := _root_.map_mul γ.toStarAlgEquiv a b

theorem map_smul (c : ℂ) (a : A) : γ (c • a) = c • γ a :=
  _root_.map_smul γ.toStarAlgEquiv c a

@[simp] theorem map_star (a : A) : γ (star a) = star (γ a) := γ.toStarAlgEquiv.map_star' a

theorem injective : Function.Injective γ := γ.toStarAlgEquiv.injective

@[simp] theorem symm_toStarAlgEquiv : γ.toStarAlgEquiv.symm = γ.toStarAlgEquiv :=
  StarAlgEquiv.ext fun a ↦ by
    rw [StarAlgEquiv.symm_apply_eq]; exact (γ.apply_apply a).symm

variable (A) in
/-- The trivial grading, by the identity automorphism: every element is even. -/
def trivial : StarGrading A where
  toStarAlgEquiv := StarAlgEquiv.refl ℂ A
  apply_apply' _ := rfl

@[simp] theorem trivial_apply (a : A) : trivial A a = a := (rfl)

/-! ### Even and odd elements -/

/-- The even part `{a | γ a = a}` of a grading, a `⋆`-subalgebra. -/
def even : NonUnitalStarSubalgebra ℂ A where
  carrier := {a | γ a = a}
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := γ.map_zero
  mul_mem' {a b} ha hb := by simp_all
  smul_mem' c a ha := by simp_all
  star_mem' {a} ha := by simp_all

/-- The odd part `{a | γ a = -a}` of a grading, a complex subspace. -/
def odd : Submodule ℂ A where
  carrier := {a | γ a = -a}
  add_mem' {a b} ha hb := by simp_all [add_comm]
  zero_mem' := by simp
  smul_mem' c a ha := by simp_all

variable {γ}

@[simp] theorem mem_even {a : A} : a ∈ γ.even ↔ γ a = a := Iff.rfl

@[simp] theorem mem_odd {a : A} : a ∈ γ.odd ↔ γ a = -a := Iff.rfl

/-- The product of two odd elements is even. -/
theorem mul_mem_even_of_mem_odd {a b : A} (ha : a ∈ γ.odd) (hb : b ∈ γ.odd) : a * b ∈ γ.even := by
  simp_all

/-- The product of an even and an odd element is odd. -/
theorem mul_mem_odd_of_mem_even_of_mem_odd {a b : A} (ha : a ∈ γ.even) (hb : b ∈ γ.odd) :
    a * b ∈ γ.odd := by
  simp_all

/-- The product of an odd and an even element is odd. -/
theorem mul_mem_odd_of_mem_odd_of_mem_even {a b : A} (ha : a ∈ γ.odd) (hb : b ∈ γ.even) :
    a * b ∈ γ.odd := by
  simp_all

/-- The adjoint of an odd element is odd. -/
theorem star_mem_odd {a : A} (ha : a ∈ γ.odd) : star a ∈ γ.odd := by
  simp_all

/-- An element both even and odd vanishes. -/
theorem eq_zero_of_mem_even_of_mem_odd {a : A} (he : a ∈ γ.even) (ho : a ∈ γ.odd) : a = 0 := by
  have h : (2 : ℂ) • a = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← mem_even.mp he]
    rw [mem_odd.mp ho, neg_add_cancel]
  simpa using h

theorem mem_even_trivial (a : A) : a ∈ (trivial A).even := mem_even.mpr (trivial_apply a)

/-! ### The even/odd decomposition -/

variable (γ)

/-- The even part `(a + γ a) / 2` of an element. -/
noncomputable def evenPart : A →ₗ[ℂ] A where
  toFun a := (2 : ℂ)⁻¹ • (a + γ a)
  map_add' a b := by simp only [map_add, ← smul_add]; congr 1; abel
  map_smul' c a := by simp [smul_add, smul_comm (2 : ℂ)⁻¹ c]

/-- The odd part `(a - γ a) / 2` of an element. -/
noncomputable def oddPart : A →ₗ[ℂ] A where
  toFun a := (2 : ℂ)⁻¹ • (a - γ a)
  map_add' a b := by simp only [map_add, ← smul_add]; congr 1; abel
  map_smul' c a := by simp [smul_sub, smul_comm (2 : ℂ)⁻¹ c]

theorem evenPart_apply (a : A) : γ.evenPart a = (2 : ℂ)⁻¹ • (a + γ a) := (rfl)

theorem oddPart_apply (a : A) : γ.oddPart a = (2 : ℂ)⁻¹ • (a - γ a) := (rfl)

theorem evenPart_mem_even (a : A) : γ.evenPart a ∈ γ.even := by
  simp [evenPart_apply, add_comm]

theorem oddPart_mem_odd (a : A) : γ.oddPart a ∈ γ.odd := by
  simp [oddPart_apply, ← smul_neg]

/-- Every element is the sum of its even and odd parts. -/
@[simp] theorem evenPart_add_oddPart (a : A) : γ.evenPart a + γ.oddPart a = a := by
  rw [evenPart_apply, oddPart_apply, ← smul_add, add_add_sub_cancel, ← two_smul ℂ a, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

theorem evenPart_of_mem_even {a : A} (ha : a ∈ γ.even) : γ.evenPart a = a := by
  rw [evenPart_apply, mem_even.mp ha, ← two_smul ℂ a, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

theorem oddPart_of_mem_odd {a : A} (ha : a ∈ γ.odd) : γ.oddPart a = a := by
  rw [oddPart_apply, mem_odd.mp ha, sub_neg_eq_add, ← two_smul ℂ a, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- The even/odd decomposition is unique: the even summand is the even part. -/
theorem evenPart_eq_of_add {a e o : A} (he : e ∈ γ.even) (ho : o ∈ γ.odd) (h : e + o = a) :
    γ.evenPart a = e := by
  have hd : γ.evenPart a - e ∈ γ.even := sub_mem (γ.evenPart_mem_even a) he
  have ho' : γ.evenPart a - e ∈ γ.odd := by
    have : γ.evenPart a - e = o - γ.oddPart a := by
      rw [sub_eq_sub_iff_add_eq_add, γ.evenPart_add_oddPart, ← h, add_comm]
    rw [this]
    exact sub_mem ho (γ.oddPart_mem_odd a)
  exact sub_eq_zero.mp (eq_zero_of_mem_even_of_mem_odd hd ho')

/-- The even/odd decomposition is unique: the odd summand is the odd part. -/
theorem oddPart_eq_of_add {a e o : A} (he : e ∈ γ.even) (ho : o ∈ γ.odd) (h : e + o = a) :
    γ.oddPart a = o := by
  have := γ.evenPart_add_oddPart a
  rw [γ.evenPart_eq_of_add he ho h] at this
  exact add_left_cancel (this.trans h.symm)

/-! ### Inner gradings -/

section Inner

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The inner grading `a ↦ u a u` given by a self-adjoint unitary `u`. -/
def ofSelfAdjointUnitary (u : unitary A) (hu : IsSelfAdjoint (u : A)) : StarGrading A where
  toStarAlgEquiv := Unitary.conjStarAlgAut ℂ A u
  apply_apply' a := by
    have h : (u : A) * u = 1 := by
      nth_rewrite 2 [← hu.star_eq]; exact Unitary.mul_star_self_of_mem u.property
    simp only [Unitary.conjStarAlgAut_apply, hu.star_eq]
    rw [show (u : A) * ((u : A) * a * u) * u = ((u : A) * u) * a * ((u : A) * u) by
      simp only [mul_assoc], h, one_mul, mul_one]

@[simp] theorem ofSelfAdjointUnitary_apply (u : unitary A) (hu : IsSelfAdjoint (u : A)) (a : A) :
    ofSelfAdjointUnitary u hu a = u * a * u := by
  simp [ofSelfAdjointUnitary, hu.star_eq]

end Inner

/-! ### Graded homomorphisms -/

section Hom

variable {B C : Type*} [NonUnitalRing B] [StarRing B] [Module ℂ B]
  [NonUnitalRing C] [StarRing C] [Module ℂ C]

/-- A star homomorphism `φ` is graded for gradings `γ` of `A` and `δ` of `B` if `φ ∘ γ = δ ∘ φ`. -/
def IsGradedHom (γ : StarGrading A) (δ : StarGrading B) (φ : A →⋆ₙₐ[ℂ] B) : Prop :=
  ∀ a, φ (γ a) = δ (φ a)

variable {γ} {δ : StarGrading B} {ε : StarGrading C}

theorem IsGradedHom.map_mem_even {φ : A →⋆ₙₐ[ℂ] B} (hφ : IsGradedHom γ δ φ) {a : A}
    (ha : a ∈ γ.even) : φ a ∈ δ.even := by
  rw [mem_even, ← hφ, mem_even.mp ha]

theorem IsGradedHom.map_mem_odd {φ : A →⋆ₙₐ[ℂ] B} (hφ : IsGradedHom γ δ φ) {a : A}
    (ha : a ∈ γ.odd) : φ a ∈ δ.odd := by
  rw [mem_odd, ← hφ, mem_odd.mp ha, _root_.map_neg]

variable (γ) in
theorem IsGradedHom.id : IsGradedHom γ γ (.id ℂ A) := fun _ ↦ rfl

theorem IsGradedHom.comp {φ : A →⋆ₙₐ[ℂ] B} {ψ : B →⋆ₙₐ[ℂ] C} (hψ : IsGradedHom δ ε ψ)
    (hφ : IsGradedHom γ δ φ) : IsGradedHom γ ε (ψ.comp φ) := fun a ↦ by
  simp [hφ a, hψ (φ a)]

/-- Every star homomorphism is graded for the trivial gradings. -/
theorem isGradedHom_trivial (φ : A →⋆ₙₐ[ℂ] B) : IsGradedHom (trivial A) (trivial B) φ :=
  fun _ ↦ rfl

end Hom

end StarGrading

end TauCeti
