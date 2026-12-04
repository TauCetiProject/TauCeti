/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import TauCeti.Algebra.Star.Unitary.Basic
public import TauCeti.RingTheory.Idempotents.SquareRootOne
public import TauCeti.LinearAlgebra.Eigenspace.Separation

/-!
# `ℤ/2`-graded star algebras

A `ℤ/2`-grading of a complex star algebra `A` is an involutive `⋆`-automorphism `γ`
(Blackadar, *K-Theory for Operator Algebras*, Definition 14.1.1), as used for Kasparov cycles.
Equivalently, `A` splits as the direct sum of the even part `{a | γ a = a}` and the odd part
`{a | γ a = -a}`, with the parity rules of a superalgebra. A grading is called inner if it is
conjugation `a ↦ u a u` by a self-adjoint unitary `u`.

## Main declarations

* `TauCeti.StarGrading A`: a grading, an involutive `⋆`-automorphism, coerced to functions through
  `EquivLike`, `AlgEquivClass` and `StarRingEquivClass` instances; `StarGrading.trivial`, and
  `StarGrading.op`, the grading of `Aᵐᵒᵖ` induced by a grading of `A`.
* `TauCeti.StarGrading.even`, `odd`: the even `⋆`-subalgebra and the odd subspace, with the parity
  rules `mul_mem_even_of_mem_odd`, `mul_mem_odd_of_mem_even_of_mem_odd`,
  `mul_mem_odd_of_mem_odd_of_mem_even`, `star_mem_odd`.
* `TauCeti.StarGrading.evenPart`, `oddPart`: the projections `a ↦ (a ± γ a) / 2`, with
  `evenPart_add_oddPart`, `eq_zero_of_mem_even_of_mem_odd`, the direct-sum decomposition
  `isCompl_even_odd` and its uniqueness `evenPart_eq_of_add`, `oddPart_eq_of_add`, specialised from
  the idempotents `TauCeti.halfOneAdd` of `±γ` and the eigenspace decomposition of an involution
  (`TauCeti.isCompl_eigenspace_one_neg_one`, through `toSubmodule_even_eq_eigenspace` and
  `odd_eq_eigenspace`).
* `TauCeti.StarGrading.ofSelfAdjointUnitary`: the inner grading `a ↦ u a u` of a self-adjoint
  unitary `u`; its even elements commute with `u` (`mem_even_ofSelfAdjointUnitary_iff`) and its
  odd elements anticommute with `u` (`mem_odd_ofSelfAdjointUnitary_iff`).
* `TauCeti.StarGrading.IsGradedHom`: star homomorphisms commuting with the gradings, with
  `isGradedHom_iff`, `IsGradedHom.map_apply`, `IsGradedHom.map_mem_even`, `map_mem_odd`,
  `IsGradedHom.id`, `IsGradedHom.comp`.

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

instance instEquivLike : EquivLike (StarGrading A) A A where
  coe γ := γ.toStarAlgEquiv
  inv γ := γ.toStarAlgEquiv.symm
  left_inv γ := γ.toStarAlgEquiv.left_inv
  right_inv γ := γ.toStarAlgEquiv.right_inv
  coe_injective' γ₁ γ₂ h _ := by
    rcases γ₁ with ⟨e₁, _⟩; rcases γ₂ with ⟨e₂, _⟩
    congr 1
    exact DFunLike.coe_injective h

instance instAlgEquivClass : AlgEquivClass (StarGrading A) ℂ A A where
  map_mul γ := map_mul γ.toStarAlgEquiv
  map_add γ := map_add γ.toStarAlgEquiv
  map_smulₛₗ γ := map_smul γ.toStarAlgEquiv

instance instStarRingEquivClass : StarRingEquivClass (StarGrading A) A A where
  map_star γ := map_star γ.toStarAlgEquiv

variable (γ : StarGrading A)

@[simp] theorem coe_toStarAlgEquiv : ⇑γ.toStarAlgEquiv = γ := rfl

@[simp] theorem apply_apply (a : A) : γ (γ a) = a := γ.apply_apply' a

@[ext] theorem ext {γ₁ γ₂ : StarGrading A} (h : ∀ a, γ₁ a = γ₂ a) : γ₁ = γ₂ :=
  DFunLike.ext _ _ h

@[simp] theorem symm_toStarAlgEquiv : γ.toStarAlgEquiv.symm = γ.toStarAlgEquiv :=
  StarAlgEquiv.ext fun a ↦ by
    rw [StarAlgEquiv.symm_apply_eq]; exact (γ.apply_apply a).symm

variable (A) in
/-- The trivial grading, by the identity automorphism: every element is even. -/
def trivial : StarGrading A where
  toStarAlgEquiv := StarAlgEquiv.refl ℂ A
  apply_apply' _ := rfl

@[simp] theorem trivial_apply (a : A) : trivial A a = a := (rfl)

/-- The grading `op a ↦ op (γ a)` of `Aᵐᵒᵖ`, the coefficient algebra of right `A`-modules. -/
def op : StarGrading Aᵐᵒᵖ where
  toStarAlgEquiv :=
    { toFun a := MulOpposite.op (γ (MulOpposite.unop a))
      invFun a := MulOpposite.op (γ (MulOpposite.unop a))
      left_inv a := by simp
      right_inv a := by simp
      map_mul' a b := by simp
      map_add' a b := by simp
      map_smul' c a := by simp
      map_star' a := by rw [MulOpposite.unop_star, map_star, MulOpposite.op_star] }
  apply_apply' a := by simp

@[simp] theorem op_apply (a : Aᵐᵒᵖ) : γ.op a = MulOpposite.op (γ (MulOpposite.unop a)) := (rfl)

@[simp] theorem op_trivial : (trivial A).op = trivial Aᵐᵒᵖ := ext fun _ ↦ by simp

/-! ### Even and odd elements -/

/-- The even part `{a | γ a = a}` of a grading, a `⋆`-subalgebra: the equalizer of `γ` and the
identity. -/
def even : NonUnitalStarSubalgebra ℂ A :=
  NonUnitalStarAlgHom.equalizer γ.toStarAlgEquiv.toNonUnitalStarAlgHom (.id ℂ A)

/-- The odd part `{a | γ a = -a}` of a grading, a complex subspace: the locus where `γ` agrees
with `-id`. -/
def odd : Submodule ℂ A :=
  LinearMap.eqLocus (γ : A →ₗ[ℂ] A) (-LinearMap.id)

variable {γ}

@[simp] theorem mem_even {a : A} : a ∈ γ.even ↔ γ a = a := by
  simp [even, NonUnitalStarAlgHom.mem_equalizer]

@[simp] theorem mem_odd {a : A} : a ∈ γ.odd ↔ γ a = -a := by
  simp [odd, LinearMap.mem_eqLocus]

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
  rw [mem_odd, map_star, mem_odd.mp ha, star_neg]

theorem mem_even_trivial (a : A) : a ∈ (trivial A).even := mem_even.mpr (trivial_apply a)

/-! ### The even/odd decomposition -/

variable (γ)

/-- The even part of a grading is the `1`-eigenspace of `γ`. -/
theorem toSubmodule_even_eq_eigenspace :
    γ.even.toSubmodule = Module.End.eigenspace (γ : A →ₗ[ℂ] A) 1 :=
  Submodule.ext fun _ ↦ by simp

/-- The odd part of a grading is the `-1`-eigenspace of `γ`. -/
theorem odd_eq_eigenspace : γ.odd = Module.End.eigenspace (γ : A →ₗ[ℂ] A) (-1) :=
  Submodule.ext fun _ ↦ by simp

/-- The even and odd parts of a grading are complementary subspaces. -/
theorem isCompl_even_odd : IsCompl γ.even.toSubmodule γ.odd := by
  rw [toSubmodule_even_eq_eigenspace, odd_eq_eigenspace]
  exact isCompl_eigenspace_one_neg_one (isUnit_of_invertible 2) fun _ ↦ by simp

variable {γ} in
/-- An element both even and odd vanishes. -/
theorem eq_zero_of_mem_even_of_mem_odd {a : A} (he : a ∈ γ.even) (ho : a ∈ γ.odd) : a = 0 :=
  Submodule.disjoint_def.mp γ.isCompl_even_odd.disjoint a he ho

/-- The even part `(a + γ a) / 2` of an element: the idempotent `TauCeti.halfOneAdd` of
`γ`, which projects onto the `1`-eigenspace of `γ`. -/
noncomputable def evenPart : A →ₗ[ℂ] A :=
  halfOneAdd ℂ (γ : Module.End ℂ A)

/-- The odd part `(a - γ a) / 2` of an element: the idempotent `TauCeti.halfOneAdd` of
`-γ`, which projects onto the `-1`-eigenspace of `γ`. -/
noncomputable def oddPart : A →ₗ[ℂ] A :=
  halfOneAdd ℂ (-(γ : Module.End ℂ A))

theorem evenPart_apply (a : A) : γ.evenPart a = (2 : ℂ)⁻¹ • (a + γ a) := by
  simp [evenPart, halfOneAdd_def, invOf_eq_inv]

theorem oddPart_apply (a : A) : γ.oddPart a = (2 : ℂ)⁻¹ • (a - γ a) := by
  simp [oddPart, halfOneAdd_def, invOf_eq_inv, sub_eq_add_neg]

/-- The even part is the action of the idempotent `TauCeti.halfOneAdd` of `γ` on `Module.End`. -/
theorem evenPart_apply_eq_smul (a : A) :
    γ.evenPart a = halfOneAdd ℂ (γ : Module.End ℂ A) • a := by
  rw [evenPart, Module.End.smul_def]

/-- The odd part is the action of the idempotent `TauCeti.halfOneAdd` of `-γ` on `Module.End`. -/
theorem oddPart_apply_eq_smul (a : A) :
    γ.oddPart a = halfOneAdd ℂ (-(γ : Module.End ℂ A)) • a := by
  rw [oddPart, Module.End.smul_def]

/-- A grading squares to the identity as a linear endomorphism. -/
theorem coe_mul_self : (γ : Module.End ℂ A) * γ = 1 :=
  LinearMap.ext fun a ↦ by
    rw [mul_apply_eq_comp, LinearMap.coe_ofClass, γ.apply_apply, one_apply_eq_self]

@[simp] theorem map_evenPart (a : A) : γ (γ.evenPart a) = γ.evenPart a := by
  rw [evenPart_apply_eq_smul, ← LinearMap.coe_ofClass (f := γ), ← Module.End.smul_def,
    ← mul_smul, mul_halfOneAdd ℂ γ.coe_mul_self]

@[simp] theorem map_oddPart (a : A) : γ (γ.oddPart a) = -γ.oddPart a := by
  rw [oddPart_apply_eq_smul, ← LinearMap.coe_ofClass (f := γ), ← Module.End.smul_def,
    ← mul_smul, mul_halfOneAdd_neg ℂ γ.coe_mul_self, neg_smul]

theorem evenPart_mem_even (a : A) : γ.evenPart a ∈ γ.even := mem_even.mpr (γ.map_evenPart a)

theorem oddPart_mem_odd (a : A) : γ.oddPart a ∈ γ.odd := mem_odd.mpr (γ.map_oddPart a)

/-- Every element is the sum of its even and odd parts. -/
@[simp] theorem evenPart_add_oddPart (a : A) : γ.evenPart a + γ.oddPart a = a := by
  rw [evenPart_apply_eq_smul, oddPart_apply_eq_smul]
  exact halfOneAdd_smul_add_halfOneAdd_neg_smul ℂ _ a

theorem evenPart_eq_self_of_mem_even {a : A} (ha : a ∈ γ.even) : γ.evenPart a = a := by
  rw [evenPart_apply_eq_smul, halfOneAdd_smul_eq_self_iff, Module.End.smul_def,
    LinearMap.coe_ofClass]
  exact mem_even.mp ha

theorem oddPart_eq_self_of_mem_odd {a : A} (ha : a ∈ γ.odd) : γ.oddPart a = a := by
  rw [oddPart_apply_eq_smul, halfOneAdd_smul_eq_self_iff, neg_smul, Module.End.smul_def,
    LinearMap.coe_ofClass, mem_odd.mp ha, neg_neg]

theorem evenPart_eq_zero_of_mem_odd {a : A} (ha : a ∈ γ.odd) : γ.evenPart a = 0 := by
  rw [evenPart_apply_eq_smul, halfOneAdd_smul_eq_zero_iff, Module.End.smul_def,
    LinearMap.coe_ofClass]
  exact mem_odd.mp ha

theorem oddPart_eq_zero_of_mem_even {a : A} (ha : a ∈ γ.even) : γ.oddPart a = 0 := by
  rw [oddPart_apply_eq_smul, halfOneAdd_smul_eq_zero_iff, neg_smul, Module.End.smul_def,
    LinearMap.coe_ofClass, mem_even.mp ha]

/-- The even/odd decomposition is unique: the even summand is the even part. -/
theorem evenPart_eq_of_add {a e o : A} (he : e ∈ γ.even) (ho : o ∈ γ.odd) (h : e + o = a) :
    γ.evenPart a = e := by
  rw [← h, map_add, γ.evenPart_eq_self_of_mem_even he, γ.evenPart_eq_zero_of_mem_odd ho, add_zero]

/-- The even/odd decomposition is unique: the odd summand is the odd part. -/
theorem oddPart_eq_of_add {a e o : A} (he : e ∈ γ.even) (ho : o ∈ γ.odd) (h : e + o = a) :
    γ.oddPart a = o := by
  rw [← h, map_add, γ.oddPart_eq_zero_of_mem_even he, γ.oddPart_eq_self_of_mem_odd ho, zero_add]

/-! ### Inner gradings -/

section Inner

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The inner grading `a ↦ u a u` given by a self-adjoint unitary `u`. -/
def ofSelfAdjointUnitary (u : unitary A) (hu : IsSelfAdjoint (u : A)) : StarGrading A where
  toStarAlgEquiv := Unitary.conjStarAlgAut ℂ A u
  apply_apply' a := by
    have h := Unitary.coe_mul_self_of_isSelfAdjoint u hu
    simp only [Unitary.conjStarAlgAut_apply, hu.star_eq]
    -- `u (u a u) u = (u u) a (u u)`, and `u u = 1`.
    simp only [← mul_assoc, h, one_mul]
    simp only [mul_assoc, h, mul_one]

@[simp] theorem ofSelfAdjointUnitary_apply (u : unitary A) (hu : IsSelfAdjoint (u : A)) (a : A) :
    ofSelfAdjointUnitary u hu a = u * a * u := by
  rw [← coe_toStarAlgEquiv]
  simp [ofSelfAdjointUnitary, hu.star_eq]

/-- For an inner grading by `u`, an element is even exactly when it commutes with `u`. -/
theorem mem_even_ofSelfAdjointUnitary_iff (u : unitary A) (hu : IsSelfAdjoint (u : A)) {a : A} :
    a ∈ (ofSelfAdjointUnitary u hu).even ↔ (u : A) * a = a * u := by
  have h := Unitary.coe_mul_self_of_isSelfAdjoint u hu
  rw [mem_even, ofSelfAdjointUnitary_apply]
  constructor <;> intro ha
  · conv_lhs => rw [← ha]
    rw [← mul_assoc, ← mul_assoc, h, one_mul]
  · rw [ha, mul_assoc, h, mul_one]

/-- For an inner grading by `u`, an element is odd exactly when it anticommutes with `u`. -/
theorem mem_odd_ofSelfAdjointUnitary_iff (u : unitary A) (hu : IsSelfAdjoint (u : A)) {a : A} :
    a ∈ (ofSelfAdjointUnitary u hu).odd ↔ (u : A) * a = -(a * u) := by
  have h := Unitary.coe_mul_self_of_isSelfAdjoint u hu
  rw [mem_odd, ofSelfAdjointUnitary_apply]
  constructor <;> intro ha
  · rw [← mul_one ((u : A) * a), ← h, ← mul_assoc, ha, neg_mul]
  · rw [ha, neg_mul, mul_assoc, h, mul_one]

/-- The unitary defining an inner grading is even. -/
theorem coe_mem_even_ofSelfAdjointUnitary (u : unitary A) (hu : IsSelfAdjoint (u : A)) :
    (u : A) ∈ (ofSelfAdjointUnitary u hu).even :=
  (mem_even_ofSelfAdjointUnitary_iff u hu).mpr rfl

end Inner

/-! ### Graded homomorphisms -/

section Hom

variable {B C : Type*} [NonUnitalRing B] [StarRing B] [Module ℂ B]
  [NonUnitalRing C] [StarRing C] [Module ℂ C]

/-- A star homomorphism `φ` is graded for gradings `γ` of `A` and `δ` of `B` if `φ ∘ γ = δ ∘ φ`. -/
def IsGradedHom (γ : StarGrading A) (δ : StarGrading B) (φ : A →⋆ₙₐ[ℂ] B) : Prop :=
  ∀ a, φ (γ a) = δ (φ a)

variable {γ} {δ : StarGrading B} {ε : StarGrading C}

theorem isGradedHom_iff {φ : A →⋆ₙₐ[ℂ] B} : IsGradedHom γ δ φ ↔ ∀ a, φ (γ a) = δ (φ a) :=
  Iff.rfl

theorem IsGradedHom.map_apply {φ : A →⋆ₙₐ[ℂ] B} (hφ : IsGradedHom γ δ φ) (a : A) :
    φ (γ a) = δ (φ a) :=
  hφ a

theorem IsGradedHom.map_mem_even {φ : A →⋆ₙₐ[ℂ] B} (hφ : IsGradedHom γ δ φ) {a : A}
    (ha : a ∈ γ.even) : φ a ∈ δ.even := by
  rw [mem_even, ← hφ.map_apply, mem_even.mp ha]

theorem IsGradedHom.map_mem_odd {φ : A →⋆ₙₐ[ℂ] B} (hφ : IsGradedHom γ δ φ) {a : A}
    (ha : a ∈ γ.odd) : φ a ∈ δ.odd := by
  rw [mem_odd, ← hφ.map_apply, mem_odd.mp ha, map_neg]

variable (γ) in
theorem IsGradedHom.id : IsGradedHom γ γ (.id ℂ A) := isGradedHom_iff.mpr fun _ ↦ rfl

theorem IsGradedHom.comp {φ : A →⋆ₙₐ[ℂ] B} {ψ : B →⋆ₙₐ[ℂ] C} (hψ : IsGradedHom δ ε ψ)
    (hφ : IsGradedHom γ δ φ) : IsGradedHom γ ε (ψ.comp φ) :=
  isGradedHom_iff.mpr fun a ↦ by simp [hφ.map_apply, hψ.map_apply]

/-- Every star homomorphism is graded for the trivial gradings. -/
theorem isGradedHom_trivial (φ : A →⋆ₙₐ[ℂ] B) : IsGradedHom (trivial A) (trivial B) φ :=
  isGradedHom_iff.mpr fun _ ↦ rfl

end Hom

end StarGrading

end TauCeti
