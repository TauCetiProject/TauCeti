/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
public import TauCeti.Analysis.CStarAlgebra.Module.Category.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
public import TauCeti.Analysis.CStarAlgebra.Module.Graded

/-!
# Kasparov cycles

Let `A` and `B` be `ℤ/2`-graded C⋆-algebras, with gradings `γA` and `γB`
(`TauCeti.StarGrading`). A *Kasparov `(A, B)`-cycle* `(E, φ, F)` consists of a countably generated
graded right Hilbert `B`-module `E`, a graded `⋆`-homomorphism `φ` of `A` into the adjointable
operators of `E`, and an odd adjointable operator `F`, such that the three operators

```
F φ(a) - φ(γA a) F,    (F² - 1) φ(a),    (F - F⋆) φ(a)
```

are module-compact for every `a : A`. For a homogeneous `a` the first one is the graded commutator
`F φ(a) - (-1)^(deg a) φ(a) F`. A cycle is *degenerate* if all three operators vanish.

Cycles represent elements of the group `KK(A, B)` only after passing to homotopy classes. The
unitary equivalence of cycles defined here is a finer relation than homotopy.

Following the conventions of `TauCeti.Analysis.CStarAlgebra.Module.Adjointable`, the action of the
coefficient algebra is written on the left, so `E` is a Hilbert module over `Bᵐᵒᵖ`, graded over
`γB.op`.

## Main declarations

* `TauCeti.KasparovCycle γA γB`: Kasparov `(A, B)`-cycles. The module, grading, representation
  and operator determine the cycle by `TauCeti.KasparovCycle.ext`.
* `TauCeti.KasparovCycle.commutator_mem_of_mem_even`, `commutator_mem_of_mem_odd`: the graded
  commutator condition on homogeneous elements.
* `TauCeti.KasparovCycle.IsDegenerate`: degenerate cycles.
* `TauCeti.KasparovCycle.UnitaryEquiv`: unitary equivalence of cycles, with `refl`, `symm` and
  `trans`; it preserves and reflects degeneracy.
* `TauCeti.KasparovCycle.comap`: the pullback of a cycle along a graded `⋆`-homomorphism in the
  first variable.
* `TauCeti.KasparovCycle.opposite`: the cycle `(Eᵒᵖ, φ ∘ γA, -F)` on the module with the opposite
  grading.
* `TauCeti.KasparovCycle.perturb`: the cycle obtained by adding to `F` an odd operator `T` with
  `T φ(a)` and `φ(a) T` module-compact.
* `TauCeti.KasparovCycle.ofCompact`: the zero-operator cycle of a graded representation
  by module-compact operators.
* `NonUnitalStarAlgHom.toKasparovCycle`: the cycle `(B, φ, 0)` of a graded `⋆`-homomorphism
  `φ : A → B` into a σ-unital algebra.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Definitions 17.1.1 and 17.3.1.
-/

public section

open CStarModule MulOpposite TauCeti.AdjointableMap

namespace TauCeti

universe w w₁ w₂ w₃

variable {A B D : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalRing D] [StarRing D] [Module ℂ D]

/-- A Kasparov cycle `(E, φ, F)` for the graded C⋆-algebras `(A, γA)` and `(B, γB)`: a countably
generated graded Hilbert `B`-module `E`, a graded `⋆`-homomorphism `φ` of `A` into the adjointable
operators, and an odd adjointable operator `F` such that `F φ(a) - φ(γA a) F`,
`(F² - 1) φ(a)` and `(F - F⋆) φ(a)` are module-compact for every `a`. -/
@[ext]
structure KasparovCycle (γA : StarGrading A) (γB : StarGrading B) where
  /-- The underlying Hilbert module. -/
  E : HilbertModuleCat.{w} Bᵐᵒᵖ
  /-- The underlying module is countably generated. -/
  isCountablyGenerated : IsCountablyGenerated Bᵐᵒᵖ E
  /-- The grading of the underlying module. -/
  grading : CStarModuleGrading γB.op E
  /-- The representation of `A` by adjointable operators. -/
  representation : A →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E
  /-- The representation is graded. -/
  isGradedHom_representation :
    StarGrading.IsGradedHom γA grading.operatorGrading representation
  /-- The operator of the cycle. -/
  operator : AdjointableMap Bᵐᵒᵖ E E
  /-- The operator is odd. -/
  operator_mem_odd : operator ∈ grading.operatorGrading.odd
  /-- The graded commutators of the operator with the representation are compact. -/
  commutator_mem : ∀ a,
    operator * representation a - representation (γA a) * operator ∈
      compactOperator Bᵐᵒᵖ E E
  /-- The operator squares to one modulo compact operators on the representation. -/
  mul_self_sub_one_mem : ∀ a,
    (operator * operator - 1) * representation a ∈ compactOperator Bᵐᵒᵖ E E
  /-- The operator is self-adjoint modulo compact operators on the representation. -/
  sub_star_mem : ∀ a,
    (operator - star operator) * representation a ∈ compactOperator Bᵐᵒᵖ E E

namespace KasparovCycle

variable {γA : StarGrading A} {γB : StarGrading B} {γD : StarGrading D}

variable (c : KasparovCycle.{w} γA γB)

theorem commutator_mem_of_mem_even {a : A} (ha : a ∈ γA.even) :
    c.operator * c.representation a - c.representation a * c.operator ∈
      compactOperator Bᵐᵒᵖ c.E c.E := by
  simpa only [StarGrading.mem_even.mp ha] using c.commutator_mem a

theorem commutator_mem_of_mem_odd {a : A} (ha : a ∈ γA.odd) :
    c.operator * c.representation a + c.representation a * c.operator ∈
      compactOperator Bᵐᵒᵖ c.E c.E := by
  simpa only [StarGrading.mem_odd.mp ha, map_neg, neg_mul, sub_neg_eq_add]
    using c.commutator_mem a

/-- A Kasparov cycle is *degenerate* when the three compactness conditions hold exactly:
`F φ(a) = φ(γA a) F`, `(F² - 1) φ(a) = 0` and `(F - F⋆) φ(a) = 0` for every `a`. -/
@[mk_iff]
structure IsDegenerate : Prop where
  commutator_eq : ∀ a,
    c.operator * c.representation a = c.representation (γA a) * c.operator
  mul_self_sub_one_eq : ∀ a, (c.operator * c.operator - 1) * c.representation a = 0
  sub_star_eq : ∀ a, (c.operator - star c.operator) * c.representation a = 0

/-- A unitary equivalence of Kasparov cycles: a module unitary intertwining the gradings, the
representations and the operators. -/
@[ext]
structure UnitaryEquiv (c : KasparovCycle.{w₁} γA γB) (d : KasparovCycle.{w₂} γA γB) where
  /-- The underlying module unitary. -/
  toUnitary : CStarModuleUnitary Bᵐᵒᵖ c.E d.E
  /-- The unitary intertwines the gradings. -/
  map_grading : ∀ x, toUnitary (c.grading x) = d.grading (toUnitary x)
  /-- The unitary intertwines the representations. -/
  map_representation : ∀ a x,
    toUnitary (c.representation a x) = d.representation a (toUnitary x)
  /-- The unitary intertwines the operators. -/
  map_operator : ∀ x, toUnitary (c.operator x) = d.operator (toUnitary x)

attribute [simp] UnitaryEquiv.map_grading UnitaryEquiv.map_representation UnitaryEquiv.map_operator

namespace UnitaryEquiv

/-- The identity unitary equivalence. -/
noncomputable def refl (c : KasparovCycle.{w} γA γB) : UnitaryEquiv c c where
  toUnitary := .refl Bᵐᵒᵖ c.E
  map_grading _ := by simp
  map_representation _ _ := by simp
  map_operator _ := by simp

variable {c : KasparovCycle.{w₁} γA γB} {d : KasparovCycle.{w₂} γA γB}
  {e : KasparovCycle.{w₃} γA γB}

/-- The inverse of a unitary equivalence. -/
noncomputable def symm (U : UnitaryEquiv c d) : UnitaryEquiv d c where
  toUnitary := U.toUnitary.symm
  map_grading y := by
    rw [U.toUnitary.symm_apply_eq, U.map_grading, U.toUnitary.apply_symm_apply]
  map_representation a y := by
    rw [U.toUnitary.symm_apply_eq, U.map_representation, U.toUnitary.apply_symm_apply]
  map_operator y := by
    rw [U.toUnitary.symm_apply_eq, U.map_operator, U.toUnitary.apply_symm_apply]

/-- The composite of two unitary equivalences. -/
noncomputable def trans (U : UnitaryEquiv c d) (V : UnitaryEquiv d e) : UnitaryEquiv c e where
  toUnitary := U.toUnitary.trans V.toUnitary
  map_grading x := by simp
  map_representation a x := by simp
  map_operator x := by simp

@[simp] theorem refl_toUnitary (c : KasparovCycle.{w} γA γB) :
    (refl c).toUnitary = .refl Bᵐᵒᵖ c.E :=
  (rfl)

@[simp] theorem symm_toUnitary (U : UnitaryEquiv c d) : U.symm.toUnitary = U.toUnitary.symm :=
  (rfl)

@[simp] theorem trans_toUnitary (U : UnitaryEquiv c d) (V : UnitaryEquiv d e) :
    (U.trans V).toUnitary = U.toUnitary.trans V.toUnitary :=
  (rfl)

@[simp] theorem symm_refl (c : KasparovCycle.{w} γA γB) : (refl c).symm = refl c :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem symm_symm (U : UnitaryEquiv c d) : U.symm.symm = U :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem symm_trans (U : UnitaryEquiv c d) (V : UnitaryEquiv d e) :
    (U.trans V).symm = V.symm.trans U.symm :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem refl_trans (U : UnitaryEquiv c d) : (refl c).trans U = U :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem trans_refl (U : UnitaryEquiv c d) : U.trans (refl d) = U :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem self_trans_symm (U : UnitaryEquiv c d) : U.trans U.symm = refl c :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem symm_trans_self (U : UnitaryEquiv c d) : U.symm.trans U = refl d :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem trans_assoc {f : KasparovCycle.{w} γA γB} (U : UnitaryEquiv c d)
    (V : UnitaryEquiv d e) (W : UnitaryEquiv e f) : (U.trans V).trans W = U.trans (V.trans W) :=
  UnitaryEquiv.ext (by simp [CStarModuleUnitary.trans_assoc])

/-- Transport along a unitary equivalence identifies the two module gradings. -/
@[simp] theorem grading_map_toUnitary (U : UnitaryEquiv c d) :
    c.grading.map U.toUnitary = d.grading :=
  CStarModuleGrading.ext fun _ ↦ by simp

/-- Conjugation by a unitary equivalence carries one representation to the other. -/
@[simp] theorem conjStarAlgEquiv_representation (U : UnitaryEquiv c d) (a : A) :
    U.toUnitary.conjStarAlgEquiv (c.representation a) = d.representation a :=
  AdjointableMap.ext fun y ↦ by simp

/-- Conjugation by a unitary equivalence carries one operator to the other. -/
@[simp] theorem conjStarAlgEquiv_operator (U : UnitaryEquiv c d) :
    U.toUnitary.conjStarAlgEquiv c.operator = d.operator :=
  AdjointableMap.ext fun y ↦ by simp

end UnitaryEquiv

/-- A cycle unitarily equivalent to a degenerate cycle is degenerate. -/
theorem IsDegenerate.of_unitaryEquiv {c : KasparovCycle.{w₁} γA γB}
    {d : KasparovCycle.{w₂} γA γB} (h : c.IsDegenerate) (U : UnitaryEquiv c d) :
    d.IsDegenerate where
  commutator_eq a := by
    simpa using congrArg U.toUnitary.conjStarAlgEquiv (h.commutator_eq a)
  mul_self_sub_one_eq a := by
    simpa using congrArg U.toUnitary.conjStarAlgEquiv (h.mul_self_sub_one_eq a)
  sub_star_eq a := by
    simpa [map_star] using congrArg U.toUnitary.conjStarAlgEquiv (h.sub_star_eq a)

/-- Unitary equivalence preserves and reflects degeneracy. -/
theorem UnitaryEquiv.isDegenerate_iff {c : KasparovCycle.{w₁} γA γB}
    {d : KasparovCycle.{w₂} γA γB} (U : UnitaryEquiv c d) : c.IsDegenerate ↔ d.IsDegenerate :=
  ⟨fun h ↦ h.of_unitaryEquiv U, fun h ↦ h.of_unitaryEquiv U.symm⟩

/-- The pullback `(E, φ ∘ ψ, F)` of a Kasparov cycle along a graded `⋆`-homomorphism
`ψ : D → A`. -/
@[expose, implicit_reducible]
noncomputable def comap (c : KasparovCycle.{w} γA γB) (ψ : D →⋆ₙₐ[ℂ] A)
    (hψ : StarGrading.IsGradedHom γD γA ψ) : KasparovCycle.{w} γD γB where
  E := c.E
  isCountablyGenerated := c.isCountablyGenerated
  grading := c.grading
  representation := c.representation.comp ψ
  isGradedHom_representation := c.isGradedHom_representation.comp hψ
  operator := c.operator
  operator_mem_odd := c.operator_mem_odd
  commutator_mem d := by
    simpa only [NonUnitalStarAlgHom.comp_apply, hψ.map_apply] using c.commutator_mem (ψ d)
  mul_self_sub_one_mem d := c.mul_self_sub_one_mem (ψ d)
  sub_star_mem d := c.sub_star_mem (ψ d)

section Comap

variable (ψ : D →⋆ₙₐ[ℂ] A) (hψ : StarGrading.IsGradedHom γD γA ψ)

@[simp] theorem comap_grading : (c.comap ψ hψ).grading = c.grading :=
  rfl

@[simp] theorem comap_representation (d : D) :
    (c.comap ψ hψ).representation d = c.representation (ψ d) :=
  rfl

@[simp] theorem comap_operator : (c.comap ψ hψ).operator = c.operator :=
  rfl

@[simp] theorem comap_id : c.comap (.id ℂ A) (StarGrading.IsGradedHom.id γA) = c :=
  rfl

@[simp] theorem comap_comap {D' : Type*} [NonUnitalRing D'] [StarRing D'] [Module ℂ D']
    {γD' : StarGrading D'} (χ : D' →⋆ₙₐ[ℂ] D) (hχ : StarGrading.IsGradedHom γD' γD χ) :
    (c.comap ψ hψ).comap χ hχ = c.comap (ψ.comp χ) (hψ.comp hχ) :=
  rfl

end Comap

theorem IsDegenerate.comap {c : KasparovCycle.{w} γA γB} (h : c.IsDegenerate) (ψ : D →⋆ₙₐ[ℂ] A)
    (hψ : StarGrading.IsGradedHom γD γA ψ) : (c.comap ψ hψ).IsDegenerate where
  commutator_eq d := by
    simp only [comap_operator, comap_representation, hψ.map_apply]
    exact h.commutator_eq (ψ d)
  mul_self_sub_one_eq d := h.mul_self_sub_one_eq (ψ d)
  sub_star_eq d := h.sub_star_eq (ψ d)

/-- The cycle `(Eᵒᵖ, φ ∘ γA, -F)`, where `Eᵒᵖ` is `E` with the opposite grading. In `KK(A, B)`,
where cycles are taken up to homotopy, its class is the inverse of the class of `(E, φ, F)`. -/
@[expose, implicit_reducible]
noncomputable def opposite (c : KasparovCycle.{w} γA γB) : KasparovCycle.{w} γA γB where
  E := c.E
  isCountablyGenerated := c.isCountablyGenerated
  grading := -c.grading
  representation := c.representation.comp γA.toStarAlgEquiv.toNonUnitalStarAlgHom
  isGradedHom_representation := StarGrading.isGradedHom_iff.mpr fun a ↦ by
    rw [CStarModuleGrading.operatorGrading_neg]
    exact c.isGradedHom_representation.map_apply (γA a)
  operator := -c.operator
  operator_mem_odd := by
    rw [CStarModuleGrading.operatorGrading_neg]
    exact neg_mem c.operator_mem_odd
  commutator_mem a := by
    simp only [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
      StarGrading.coe_toStarAlgEquiv]
    rw [neg_mul, mul_neg, ← neg_sub']
    exact neg_mem (c.commutator_mem (γA a))
  mul_self_sub_one_mem a := by
    simp only [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
      StarGrading.coe_toStarAlgEquiv]
    rw [neg_mul_neg]
    exact c.mul_self_sub_one_mem (γA a)
  sub_star_mem a := by
    simp only [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
      StarGrading.coe_toStarAlgEquiv]
    rw [star_neg, ← neg_sub', neg_mul]
    exact neg_mem (c.sub_star_mem (γA a))

@[simp] theorem opposite_grading : c.opposite.grading = -c.grading :=
  rfl

@[simp] theorem opposite_representation (a : A) :
    c.opposite.representation a = c.representation (γA a) := by
  simp only [opposite, NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
    StarGrading.coe_toStarAlgEquiv]

@[simp] theorem opposite_operator : c.opposite.operator = -c.operator :=
  rfl

@[simp] theorem opposite_opposite : c.opposite.opposite = c := by
  refine KasparovCycle.ext rfl ?_ ?_ ?_
  · exact heq_of_eq (by simp)
  · exact heq_of_eq (DFunLike.ext _ _ fun a ↦ by simp)
  · exact heq_of_eq (by simp)

/-- Reversing the grading commutes with pullback along a graded homomorphism. -/
theorem opposite_comap (ψ : D →⋆ₙₐ[ℂ] A) (hψ : StarGrading.IsGradedHom γD γA ψ) :
    (c.comap ψ hψ).opposite = c.opposite.comap ψ hψ := by
  refine KasparovCycle.ext rfl HEq.rfl ?_ HEq.rfl
  exact heq_of_eq (DFunLike.ext _ _ fun a ↦ by
    simp only [opposite, comap, NonUnitalStarAlgHom.comp_apply,
      StarAlgEquiv.toNonUnitalStarAlgHom_apply, StarGrading.coe_toStarAlgEquiv, hψ.map_apply])

namespace UnitaryEquiv

variable {c : KasparovCycle.{w₁} γA γB} {d : KasparovCycle.{w₂} γA γB}

/-- Pull back a unitary equivalence along a graded star homomorphism. -/
noncomputable def comap (U : UnitaryEquiv c d) (ψ : D →⋆ₙₐ[ℂ] A)
    (hψ : StarGrading.IsGradedHom γD γA ψ) :
    UnitaryEquiv (c.comap ψ hψ) (d.comap ψ hψ) where
  toUnitary := U.toUnitary
  map_grading := U.map_grading
  map_representation a := U.map_representation (ψ a)
  map_operator := U.map_operator

@[simp] theorem comap_toUnitary (U : UnitaryEquiv c d) (ψ : D →⋆ₙₐ[ℂ] A)
    (hψ : StarGrading.IsGradedHom γD γA ψ) : (U.comap ψ hψ).toUnitary = U.toUnitary :=
  (rfl)

/-- A unitary equivalence intertwines the opposite cycles. -/
noncomputable def opposite (U : UnitaryEquiv c d) : UnitaryEquiv c.opposite d.opposite where
  toUnitary := U.toUnitary
  map_grading x := by simp
  map_representation a x := by simp
  map_operator x := by simp

@[simp] theorem opposite_toUnitary (U : UnitaryEquiv c d) :
    U.opposite.toUnitary = U.toUnitary :=
  (rfl)

end UnitaryEquiv

theorem IsDegenerate.opposite {c : KasparovCycle.{w} γA γB} (h : c.IsDegenerate) :
    c.opposite.IsDegenerate where
  commutator_eq a := by
    simp only [opposite_operator, opposite_representation, neg_mul, mul_neg]
    exact congrArg Neg.neg (h.commutator_eq (γA a))
  mul_self_sub_one_eq a := by
    rw [opposite_operator, opposite_representation, neg_mul_neg]
    exact h.mul_self_sub_one_eq (γA a)
  sub_star_eq a := by
    rw [opposite_operator, opposite_representation, star_neg, ← neg_sub', neg_mul,
      h.sub_star_eq, neg_zero]

@[simp] theorem isDegenerate_opposite_iff : c.opposite.IsDegenerate ↔ c.IsDegenerate :=
  ⟨fun h ↦ c.opposite_opposite ▸ h.opposite, .opposite⟩

/-- The cycle `(E, φ, F + T)` for an odd operator `T` such that `T φ(a)` and `φ(a) T` are
module-compact for every `a`. -/
@[expose, implicit_reducible]
noncomputable def perturb (c : KasparovCycle.{w} γA γB) (T : AdjointableMap Bᵐᵒᵖ c.E c.E)
    (hT : T ∈ c.grading.operatorGrading.odd)
    (h₁ : ∀ a, T * c.representation a ∈ compactOperator Bᵐᵒᵖ c.E c.E)
    (h₂ : ∀ a, c.representation a * T ∈ compactOperator Bᵐᵒᵖ c.E c.E) :
    KasparovCycle.{w} γA γB where
  E := c.E
  isCountablyGenerated := c.isCountablyGenerated
  grading := c.grading
  representation := c.representation
  isGradedHom_representation := c.isGradedHom_representation
  operator := c.operator + T
  operator_mem_odd := add_mem c.operator_mem_odd hT
  commutator_mem a := by
    have h : (c.operator + T) * c.representation a -
        c.representation (γA a) * (c.operator + T) =
        (c.operator * c.representation a - c.representation (γA a) * c.operator) +
          (T * c.representation a - c.representation (γA a) * T) := by
      noncomm_ring
    rw [h]
    exact add_mem (c.commutator_mem a) (sub_mem (h₁ a) (h₂ (γA a)))
  mul_self_sub_one_mem a := by
    have h : ((c.operator + T) * (c.operator + T) - 1) * c.representation a =
        (c.operator * c.operator - 1) * c.representation a +
          (c.operator + T) * (T * c.representation a) +
          T * (c.operator * c.representation a - c.representation (γA a) * c.operator) +
          (T * c.representation (γA a)) * c.operator := by
      noncomm_ring
    rw [h]
    exact add_mem (add_mem (add_mem (c.mul_self_sub_one_mem a)
      (comp_mem_compactOperator_left _ (h₁ a)))
      (comp_mem_compactOperator_left T (c.commutator_mem a)))
      (comp_mem_compactOperator_right (h₁ (γA a)) c.operator)
  sub_star_mem a := by
    have h : (c.operator + T - star (c.operator + T)) * c.representation a =
        (c.operator - star c.operator) * c.representation a + T * c.representation a -
          star (c.representation (star a) * T) := by
      rw [star_add, star_mul, ← map_star, star_star]
      noncomm_ring
    rw [h]
    refine sub_mem (add_mem (c.sub_star_mem a) (h₁ a)) ?_
    rw [star_eq_adjoint]
    exact adjoint_mem_compactOperator (h₂ (star a))

section Perturb

variable (T : AdjointableMap Bᵐᵒᵖ c.E c.E) (hT : T ∈ c.grading.operatorGrading.odd)
  (h₁ : ∀ a, T * c.representation a ∈ compactOperator Bᵐᵒᵖ c.E c.E)
  (h₂ : ∀ a, c.representation a * T ∈ compactOperator Bᵐᵒᵖ c.E c.E)

@[simp] theorem perturb_grading : (c.perturb T hT h₁ h₂).grading = c.grading :=
  rfl

@[simp] theorem perturb_representation :
    (c.perturb T hT h₁ h₂).representation = c.representation :=
  rfl

@[simp] theorem perturb_operator : (c.perturb T hT h₁ h₂).operator = c.operator + T :=
  rfl

end Perturb

section OfCompact

variable (E : HilbertModuleCat.{w} Bᵐᵒᵖ) (hE : IsCountablyGenerated Bᵐᵒᵖ E)
  (S : CStarModuleGrading γB.op E) (φ : A →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E)
  (hφ : StarGrading.IsGradedHom γA S.operatorGrading φ)
  (h : ∀ a, φ a ∈ compactOperator Bᵐᵒᵖ E E)

/-- The cycle `(E, φ, 0)` of a graded representation by module-compact operators. -/
@[expose, implicit_reducible]
noncomputable def ofCompact (hE : IsCountablyGenerated Bᵐᵒᵖ E)
    (S : CStarModuleGrading γB.op E) (φ : A →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E)
    (hφ : StarGrading.IsGradedHom γA S.operatorGrading φ)
    (h : ∀ a, φ a ∈ compactOperator Bᵐᵒᵖ E E) : KasparovCycle γA γB where
  E := E
  isCountablyGenerated := hE
  grading := S
  representation := φ
  isGradedHom_representation := hφ
  operator := 0
  operator_mem_odd := zero_mem _
  commutator_mem _ := by
    rw [zero_mul, mul_zero, sub_zero]
    exact zero_mem _
  mul_self_sub_one_mem a := by
    rw [zero_mul, zero_sub, neg_one_mul]
    exact neg_mem (h a)
  sub_star_mem _ := by
    rw [star_zero, sub_zero, zero_mul]
    exact zero_mem _

@[simp] theorem ofCompact_E : (ofCompact E hE S φ hφ h).E = E := rfl

@[simp] theorem ofCompact_grading : (ofCompact E hE S φ hφ h).grading = S := rfl

@[simp] theorem ofCompact_representation : (ofCompact E hE S φ hφ h).representation = φ := rfl

@[simp] theorem ofCompact_operator : (ofCompact E hE S φ hφ h).operator = 0 := rfl

@[simp] theorem comap_ofCompact (ψ : D →⋆ₙₐ[ℂ] A) (hψ : StarGrading.IsGradedHom γD γA ψ) :
    (ofCompact E hE S φ hφ h).comap ψ hψ =
      ofCompact E hE S (φ.comp ψ) (hφ.comp hψ) (fun a ↦ h (ψ a)) :=
  (rfl)

end OfCompact

/-- The cycle `(B, φ, 0)` of a graded `⋆`-homomorphism `φ : A → B`, where `B` is the right module
over itself and `A` acts by left multiplication through `φ`. It is a cycle because `B` acts on
itself by module-compact operators. -/
@[expose, implicit_reducible]
noncomputable def _root_.NonUnitalStarAlgHom.toKasparovCycle (φ : A →⋆ₙₐ[ℂ] B)
    (hφ : StarGrading.IsGradedHom γA γB φ) (hB : IsCountablyGenerated Bᵐᵒᵖ B) :
    KasparovCycle γA γB :=
  ofCompact (.of Bᵐᵒᵖ B) hB (.self γB) ((mulLeftStarHom B).comp φ)
    (StarGrading.isGradedHom_iff.mpr fun a ↦ AdjointableMap.ext fun x ↦ by
      simp [hφ.map_apply, map_mul])
    (fun a ↦ by
      rw [NonUnitalStarAlgHom.comp_apply, mulLeftStarHom_apply]
      exact mulLeft_mem_compactOperator (φ a))

section ToKasparovCycle

variable (φ : A →⋆ₙₐ[ℂ] B) (hφ : StarGrading.IsGradedHom γA γB φ)
  (hB : IsCountablyGenerated Bᵐᵒᵖ B)

@[simp] theorem _root_.NonUnitalStarAlgHom.toKasparovCycle_grading :
    (φ.toKasparovCycle hφ hB).grading = .self γB :=
  rfl

@[simp] theorem _root_.NonUnitalStarAlgHom.toKasparovCycle_representation (a : A) :
    (φ.toKasparovCycle hφ hB).representation a = mulLeft B (φ a) :=
  mulLeftStarHom_apply (φ a)

@[simp] theorem _root_.NonUnitalStarAlgHom.toKasparovCycle_operator :
    (φ.toKasparovCycle hφ hB).operator = 0 :=
  rfl

@[simp] theorem comap_toKasparovCycle (ψ : D →⋆ₙₐ[ℂ] A)
    (hψ : StarGrading.IsGradedHom γD γA ψ) :
    (φ.toKasparovCycle hφ hB).comap ψ hψ = (φ.comp ψ).toKasparovCycle (hφ.comp hψ) hB :=
  (rfl)

end ToKasparovCycle

end KasparovCycle

end TauCeti
