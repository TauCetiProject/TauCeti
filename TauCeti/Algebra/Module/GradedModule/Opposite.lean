/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.Algebra.Module.GradedModule.Trivial

/-!
# Opposites of internally graded modules

This file applies transport of an internal grading across a linear equivalence to the multiplicative
opposite. The degree of an element is unchanged by `MulOpposite.op`, and an internal graded algebra
therefore induces an internal graded algebra on its opposite. The order of homogeneous factors
reverses, but their total degree is unchanged because the grading group is `ℤ`.

The Koszul twist commutes with passage to the opposite. This is the compatibility needed to form
opposite DG and `A∞` objects without changing their sign convention.

## Main definitions

* `InternalGrading.opposite`: the induced grading on the multiplicative opposite.

## Main results

* `InternalGrading.op_mem_opposite_piece_iff`: `op` preserves each degree.
* `InternalGrading.oppositeGradedAlgebra` and
  `InternalGrading.ofDecompositionOppositeGradedAlgebra`: a graded algebra induces one on its
  opposite.
* `instGradedSMulOppositeSelf`: right multiplication respects an internal grading whenever
  multiplication does, including for nonunital multiplication.
* `TauCeti.gradedSMul_trivialGrading_of_smul_eq_zero`: a right module on which the homogeneous
  elements of nonzero degree act by zero is a graded right module in degree zero.
* `instGradedSMulTrivialGradingOpposite`: any action of an opposite module that vanishes when
  either argument is zero respects the trivial gradings.
* `instGradedSMulTrivialGradingOppositeOfIsCentralScalar`: right scalar multiplication by the
  trivially graded base ring preserves every grading when `op r` acts as `r`.
* `TauCeti.op_smul_mem_of_mem_graded`: right scalar multiplication by a homogeneous element of
  degree `e` shifts module degrees by `e`.
* `InternalGrading.op_koszulTwist`: the Koszul twist commutes with `op`.
* `InternalGrading.opLinearEquiv_comp_quadraticTwist`, `InternalGrading.op_quadraticTwist`, and
  `InternalGrading.unop_quadraticTwist`: the quadratic twist commutes with passage to and from the
  opposite.

The conventions follow B. Keller, *Introduction to A-infinity algebras and modules*, Sections 3
and 7.
-/

public section

open MulOpposite
open scoped DirectSum

namespace TauCeti

universe u v w

namespace InternalGrading

section Opposite

variable {R : Type u} {M : Type v}
  [Semiring R] [AddCommMonoid M] [Module R M]

/-- The internal grading on the multiplicative opposite, with `op x` in the same degree as `x`. -/
noncomputable def opposite (G : InternalGrading R M ℤ) : InternalGrading R Mᵐᵒᵖ ℤ :=
  G.map (opLinearEquiv R)

/-- The degree-`p` opposite piece is the image of the original piece under `op`. -/
@[simp]
theorem opposite_piece (G : InternalGrading R M ℤ) (p : ℤ) :
    G.opposite.piece p = (G.piece p).map (opLinearEquiv R).toLinearMap :=
  G.map_piece (opLinearEquiv R) p

/-- A homogeneous piece vanishes exactly when its opposite piece vanishes. -/
theorem opposite_piece_eq_bot_iff (G : InternalGrading R M ℤ) (p : ℤ) :
    G.opposite.piece p = ⊥ ↔ G.piece p = ⊥ := by
  simp

/-- If the original grading vanishes in negative degrees, so does its opposite. -/
theorem opposite_piece_eq_bot_of_neg (G : InternalGrading R M ℤ)
    (hn : ∀ p < 0, G.piece p = ⊥) : ∀ p < 0, G.opposite.piece p = ⊥ :=
  fun p hp => (G.opposite_piece_eq_bot_iff p).2 (hn p hp)

/-- An opposite element belongs to degree `p` exactly when the original element does. This is the
special case of `mem_opposite_piece_iff` that `simp` already reaches. -/
theorem op_mem_opposite_piece_iff (G : InternalGrading R M ℤ) (p : ℤ) (x : M) :
    op x ∈ G.opposite.piece p ↔ x ∈ G.piece p := by
  simp [opposite]

/-- Membership in an opposite piece is membership of the underlying element in the original piece.

This is not a `simp` lemma: `opposite_piece` already rewrites the left-hand side to a
`Submodule.map`, from which the `simp` set reaches the same right-hand side. -/
theorem mem_opposite_piece_iff (G : InternalGrading R M ℤ) (p : ℤ) (x : Mᵐᵒᵖ) :
    x ∈ G.opposite.piece p ↔ x.unop ∈ G.piece p := by
  simp [opposite]

/-- The canonical double-opposite map preserves and reflects every internal degree. -/
theorem doubleOp_mem [Mul M] (G : InternalGrading R M ℤ) ⦃j : ℤ⦄ ⦃a : M⦄ :
    AlgEquiv.opOp R M a ∈ G.opposite.opposite.piece j ↔ a ∈ G.piece j := by
  simp only [mem_opposite_piece_iff, AlgEquiv.opOp_apply, unop_op]

/-- Passage to the multiplicative opposite is homogeneous of degree zero. -/
theorem isHomogeneous_op (G : InternalGrading R M ℤ) :
    LinearMap.IsHomogeneous
      (opLinearEquiv R).toLinearMap G.piece G.opposite.piece 0 :=
  G.isHomogeneous_map (opLinearEquiv R)

/-- Returning from the multiplicative opposite is homogeneous of degree zero. -/
theorem isHomogeneous_unop (G : InternalGrading R M ℤ) :
    LinearMap.IsHomogeneous
      (opLinearEquiv R).symm.toLinearMap G.opposite.piece G.piece 0 :=
  G.isHomogeneous_map_symm (opLinearEquiv R)

/-- Taking a homogeneous component commutes with returning from the multiplicative opposite. -/
theorem unop_decompose_opposite (G : InternalGrading R M ℤ) (p : ℤ) (y : Mᵐᵒᵖ) :
    (_root_.DirectSum.decompose G.opposite.piece y p : Mᵐᵒᵖ).unop =
      (_root_.DirectSum.decompose G.piece y.unop p : M) := by
  have h := G.isHomogeneous_unop.map_decompose p y
  simp only [coe_opLinearEquiv_symm_toLinearMap] at h
  exact h.trans (congrArg (fun q => (_root_.DirectSum.decompose G.piece y.unop q : M))
    (add_zero p))

end Opposite

section KoszulTwist

variable {R : Type u} {M : Type v}
  [Ring R] [AddCommMonoid M] [Module R M]

/-- The Koszul twist commutes with the linear equivalence to the multiplicative opposite. -/
theorem opLinearEquiv_comp_koszulTwist (G : InternalGrading R M ℤ) (q : ℤ) :
    (opLinearEquiv R).toLinearMap ∘ₗ G.koszulTwist q =
      G.opposite.koszulTwist q ∘ₗ (opLinearEquiv R).toLinearMap := by
  ext x
  simpa using ((G.isHomogeneous_op).koszulTwist_apply q x).symm

/-- Applying the Koszul twist and then `op` agrees with twisting the opposite element. -/
@[simp]
theorem op_koszulTwist (G : InternalGrading R M ℤ) (q : ℤ) (x : M) :
    op (G.koszulTwist q x) = G.opposite.koszulTwist q (op x) := by
  exact LinearMap.congr_fun (G.opLinearEquiv_comp_koszulTwist q) x

/-- Applying the Koszul twist to an opposite element and then `unop` agrees with twisting its
underlying element. -/
@[simp]
theorem unop_koszulTwist (G : InternalGrading R M ℤ) (q : ℤ) (x : Mᵐᵒᵖ) :
    unop (G.opposite.koszulTwist q x) = G.koszulTwist q x.unop := by
  have h := congrArg unop (G.op_koszulTwist q x.unop)
  simpa only [op_unop, unop_op] using h.symm

end KoszulTwist

section QuadraticTwist

variable {R : Type u} {M : Type v}
  [CommRing R] [AddCommMonoid M] [Module R M]

/-- The quadratic twist commutes with the linear equivalence to the multiplicative opposite. -/
theorem opLinearEquiv_comp_quadraticTwist (G : InternalGrading R M ℤ) :
    (opLinearEquiv R).toLinearMap ∘ₗ G.quadraticTwist =
      G.opposite.quadraticTwist ∘ₗ (opLinearEquiv R).toLinearMap := by
  apply G.linearMap_ext
  intro p x hx
  have hop := (G.op_mem_opposite_piece_iff p x).2 hx
  simp [G.quadraticTwist_apply_of_mem hx, G.opposite.quadraticTwist_apply_of_mem hop]

/-- Applying the quadratic twist and then `op` agrees with twisting the opposite element. -/
@[simp]
theorem op_quadraticTwist (G : InternalGrading R M ℤ) (x : M) :
    op (G.quadraticTwist x) = G.opposite.quadraticTwist (op x) := by
  exact LinearMap.congr_fun G.opLinearEquiv_comp_quadraticTwist x

/-- Applying the quadratic twist to an opposite element and then `unop` agrees with twisting its
underlying element. -/
@[simp]
theorem unop_quadraticTwist (G : InternalGrading R M ℤ) (x : Mᵐᵒᵖ) :
    unop (G.opposite.quadraticTwist x) = G.quadraticTwist x.unop := by
  have h := congrArg unop (G.op_quadraticTwist x.unop)
  simpa only [op_unop, unop_op] using h.symm

end QuadraticTwist

section GradedMonoid

variable {R : Type u} {A : Type v}
  [Semiring R] [AddCommMonoid A] [Module R A] [Monoid A]

variable (G : InternalGrading R A ℤ) [SetLike.GradedMonoid G.piece]

/-- The opposite pieces are multiplicative: reversing the factors reverses their degrees, which
does not change their sum in the integer grading. -/
noncomputable instance oppositeGradedMonoid : SetLike.GradedMonoid G.opposite.piece where
  one_mem := by
    rw [G.mem_opposite_piece_iff]
    exact SetLike.one_mem_graded G.piece
  mul_mem := by
    intro p q x y hx hy
    rw [G.mem_opposite_piece_iff] at hx hy ⊢
    rw [unop_mul, add_comm]
    exact SetLike.mul_mem_graded hy hx

end GradedMonoid

section GradedAlgebra

variable {R : Type u} {A : Type v}
  [CommSemiring R] [Semiring A] [Algebra R A]

variable (G : InternalGrading R A ℤ) [SetLike.GradedMonoid G.piece]

/-- An internally graded algebra induces the internal graded algebra on its multiplicative
opposite. -/
noncomputable instance oppositeGradedAlgebra : GradedAlgebra G.opposite.piece :=
  G.opposite.isInternal.gradedAlgebra

/-- The degree-zero ring of the ordinary opposite is the opposite of the degree-zero ring. -/
def opGradeZeroRingEquiv : (G.piece 0)ᵐᵒᵖ ≃+* G.opposite.piece 0 where
  toFun x := ⟨MulOpposite.op (x.unop : A), (G.op_mem_opposite_piece_iff _ _).2 x.unop.prop⟩
  invFun x := MulOpposite.op ⟨x.val.unop, (G.mem_opposite_piece_iff _ _).1 x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The forward equivalence takes the opposite of the underlying degree-zero element. -/
@[simp] theorem opGradeZeroRingEquiv_apply (x : (G.piece 0)ᵐᵒᵖ) :
    (G.opGradeZeroRingEquiv x : Aᵐᵒᵖ) = op (x.unop : A) := by
  unfold opGradeZeroRingEquiv
  rfl

/-- The inverse equivalence recovers the underlying degree-zero element. -/
@[simp] theorem opGradeZeroRingEquiv_symm_apply (x : G.opposite.piece 0) :
    ((G.opGradeZeroRingEquiv.symm x).unop : A) = (x : Aᵐᵒᵖ).unop := by
  unfold opGradeZeroRingEquiv
  rfl

/-- A graded algebra induces the internal graded algebra on the multiplicative opposite of
`InternalGrading.ofDecomposition 𝒜`. -/
noncomputable instance ofDecompositionOppositeGradedAlgebra (𝒜 : ℤ → Submodule R A)
    [GradedAlgebra 𝒜] : GradedAlgebra (InternalGrading.ofDecomposition 𝒜).opposite.piece :=
  (InternalGrading.ofDecomposition 𝒜).oppositeGradedAlgebra

end GradedAlgebra

end InternalGrading

section TrivialGrading

variable (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A]

variable {R A} in
/-- A right module on which the homogeneous elements of nonzero degree act by zero is a graded
right module when placed in degree zero. -/
theorem gradedSMul_trivialGrading_of_smul_eq_zero {𝒜 : ℤ → Submodule R A}
    [DirectSum.Decomposition 𝒜] {K : Type*} [AddCommMonoid K] [Module R K]
    [SMulZeroClass Aᵐᵒᵖ K] (hK : ∀ i ≠ 0, ∀ a ∈ 𝒜 i, ∀ x : K, op a • x = 0) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece
      (InternalGrading.ofDecomposition (trivialGrading R K)).piece where
  smul_mem {i j} a x ha hx := by
    simp only [InternalGrading.ofDecomposition_piece, mem_trivialGrading_iff] at hx ⊢
    rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece] at ha
    rcases hx with rfl | rfl
    · by_cases hi : i = 0
      · exact Or.inl (by simp [hi])
      · exact Or.inr (by simpa using hK i hi _ ha x)
    · exact Or.inr (smul_zero a)

/-- Any action of the opposite of a trivially graded module on another trivially graded module
that vanishes when either argument is zero respects the gradings: everything sits in degree zero. -/
instance instGradedSMulTrivialGradingOpposite {M : Type*} [AddCommMonoid M] [Module R M]
    [SMulWithZero Aᵐᵒᵖ M] :
    SetLike.GradedSMul (InternalGrading.ofDecomposition (trivialGrading R A)).opposite.piece
      (trivialGrading R M) := by
  have := gradedSMul_trivialGrading_of_smul_eq_zero (𝒜 := trivialGrading R A) (K := M)
    fun i hi a ha x ↦ by
      rw [((mem_trivialGrading_iff R A).1 ha).resolve_left hi, op_zero, zero_smul]
  rwa [InternalGrading.ofDecomposition_piece (trivialGrading R M)] at this

/-- Right scalar multiplication by the trivially graded base ring preserves every piece of any
family closed under scalar multiplication and containing zero, when `op r` acts as `r`. This is the
right-handed counterpart of `instGradedSMulTrivialGrading`. -/
instance instGradedSMulTrivialGradingOppositeOfIsCentralScalar {M σ : Type*} [Zero M]
    [SMulWithZero R M] [SMul Rᵐᵒᵖ M] [IsCentralScalar R M] [SetLike σ M] [ZeroMemClass σ M]
    [SMulMemClass σ R M] (ℳ : ℤ → σ) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition (trivialGrading R R)).opposite.piece ℳ where
  smul_mem := by
    intro p q r m hr hm
    obtain ⟨r, rfl⟩ := op_surjective r
    rcases (mem_trivialGrading_iff R R).mp (by simpa using hr) with rfl | rfl
    · simpa [op_smul_eq_smul] using SMulMemClass.smul_mem r hm
    · rw [op_smul_eq_smul, zero_smul]
      exact zero_mem _

end TrivialGrading

section RightSelfAction

variable {R : Type u} {A : Type v}
  [Semiring R] [AddCommMonoid A] [Module R A] [Mul A]

/-- Right multiplication respects the grading: the degrees of the two factors add, in the order
fixed by the opposite grading. Multiplication need not be unital or associative. -/
instance instGradedSMulOppositeSelf (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMul 𝒜] :
    SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒜 where
  smul_mem := by
    intro i j a b ha hb
    rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece 𝒜] at ha
    rw [← op_unop a, op_smul_eq_mul, vadd_eq_add, add_comm i j]
    exact SetLike.mul_mem_graded hb ha

end RightSelfAction

section GradedSMul

variable {R : Type u} {A : Type v} {M : Type w}
  [Semiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid M] [Module R M] [SMul Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

/-- A homogeneous element `α` of degree `q`, acted on by a homogeneous `a` of degree `e`, has
degree `q + e`. -/
theorem op_smul_mem_of_mem_graded {e : ℤ} {a : A} (ha : a ∈ 𝒜 e) {q : ℤ} {α : M}
    (hα : α ∈ ℳ q) : op a • α ∈ ℳ (q + e) := by
  have hop : op a ∈ (InternalGrading.ofDecomposition 𝒜).opposite.piece e := by
    rw [InternalGrading.op_mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece]
    exact ha
  have := SetLike.GradedSMul.smul_mem hop hα
  rwa [vadd_eq_add, add_comm] at this

/-- An element of degree zero of the algebra preserves the degrees of the module. -/
theorem op_smul_mem_of_mem_zero {a : A} (ha : a ∈ 𝒜 0) {k : ℤ} {x : M} (hx : x ∈ ℳ k) :
    op a • x ∈ ℳ k := by
  simpa using op_smul_mem_of_mem_graded ha hx

end GradedSMul

section Koszul

variable {R : Type u} {A : Type v} {M : Type w}
  [CommRing R] [AddCommMonoid A] [Module R A] [AddCommMonoid M] [Module R M]
  {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]

section SMul

variable [SMul Aᵐᵒᵖ M] [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

/-- The right action of an element of degree zero commutes with every Koszul twist on homogeneous
module elements. -/
theorem koszulTwist_op_smul_of_mem_zero [SMulCommClass R Aᵐᵒᵖ M] {a : A} (ha : a ∈ 𝒜 0)
    {k : ℤ} {x : M} (hx : x ∈ ℳ k) (q : ℤ) :
    (InternalGrading.ofDecomposition ℳ).koszulTwist q (op a • x) =
      op a • (InternalGrading.ofDecomposition ℳ).koszulTwist q x := by
  rw [InternalGrading.koszulTwist_apply_of_mem _ (e := k)
      (by rw [InternalGrading.ofDecomposition_piece]; exact op_smul_mem_of_mem_zero ha hx),
    InternalGrading.koszulTwist_apply_of_mem _ (e := k)
      (by rwa [InternalGrading.ofDecomposition_piece]), smul_comm]

/-- The right action of an element of degree zero after a Koszul twist preserves each piece of
the module. -/
theorem op_smul_koszulTwist_mem_of_mem_zero {a : A} (ha : a ∈ 𝒜 0) {k : ℤ} {x : M}
    (hx : x ∈ ℳ k) (q : ℤ) :
    op a • (InternalGrading.ofDecomposition ℳ).koszulTwist q x ∈ ℳ k :=
  op_smul_mem_of_mem_zero ha (InternalGrading.koszulTwist_mem_ofDecomposition ℳ hx q)

end SMul

variable [Semigroup A] [SemigroupAction Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

/-- Two successive right actions with the same Koszul twist act by their product when the first
acting element has degree zero: the twists cancel. -/
theorem op_smul_koszulTwist_op_smul_koszulTwist {a b : A} (ha : a ∈ 𝒜 0) {k : ℤ} {x : M}
    (hx : x ∈ ℳ k) (q : ℤ) :
    op b • (InternalGrading.ofDecomposition ℳ).koszulTwist q
      (op a • (InternalGrading.ofDecomposition ℳ).koszulTwist q x) = op (a * b) • x := by
  rw [koszulTwist_op_smul_of_mem_zero ha
      (InternalGrading.koszulTwist_mem_ofDecomposition ℳ hx q),
    InternalGrading.koszulTwist_koszulTwist, ← mul_smul, ← op_mul]

end Koszul

end TauCeti
