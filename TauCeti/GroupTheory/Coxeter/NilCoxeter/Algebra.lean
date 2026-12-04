/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# The nilCoxeter algebra

For a Coxeter system `cs` on `W`, the nilCoxeter algebra has a basis `T_w` indexed by `W`,
with `T_v * T_w = T_(v * w)` when Coxeter lengths add and zero otherwise.
It is realized as the span of the left regular operators on the free module `W →₀ R`.
Evaluation at the basis vector of the identity proves linear independence over any
commutative semiring, including rings with zero divisors.

The simple generators square to zero and satisfy the braid relations. This algebra
provides the crossing part of the associated graded of a quiver Hecke algebra.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilCoxeter multiplication and its role in the nilHecke algebra.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, §3.3, for reduced expressions.
* N. Iwahori, *On the structure of a Hecke ring of a Chevalley group over a finite field*,
  J. Fac. Sci. Univ. Tokyo Sect. I 10 (1964), 215–236. The independence and coordinate proofs
  by evaluating regular operators at `single 1 1` follow Iwahori's argument as formalized in
  `CoxeterMatrix.HeckeAlgebra.linearIndependent_Tw` and
  `CoxeterMatrix.HeckeAlgebra.basisTw_repr_apply` in
  `TauCeti.GroupTheory.Coxeter.Hecke.Basis`.
* The extension of a basis assignment to an algebra map follows
  `TauCeti.BrauerAlgebra.lift`.
-/

public section

namespace CoxeterSystem

open Finsupp

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable (R : Type*) [CommSemiring R]

open scoped Classical in
/-- The regular nilCoxeter operator attached to `v`: it takes the basis vector of `w`
to that of `v * w` if lengths add, and to zero otherwise. -/
noncomputable def nilCoxeterOperator (v : W) : Module.End R (W →₀ R) :=
  linearCombination R fun w =>
    if cs.length (v * w) = cs.length v + cs.length w then single (v * w) 1 else 0

open scoped Classical in
/-- The action of a regular nilCoxeter operator on a basis vector. -/
theorem nilCoxeterOperator_single (v w : W) (r : R) :
    cs.nilCoxeterOperator R v (single w r) =
      if cs.length (v * w) = cs.length v + cs.length w then single (v * w) r else 0 := by
  simp [nilCoxeterOperator, smul_ite]

/-- The operator of the identity is the identity. -/
@[simp]
theorem nilCoxeterOperator_one : cs.nilCoxeterOperator R (1 : W) = 1 := by
  apply Finsupp.lhom_ext
  intro w r
  simp [nilCoxeterOperator_single]

/-- Evaluation at the identity recovers the label of a regular operator. -/
@[simp]
theorem nilCoxeterOperator_single_one (w : W) :
    cs.nilCoxeterOperator R w (single 1 1) = single w 1 := by
  simp [nilCoxeterOperator_single]

open scoped Classical in
/-- Regular nilCoxeter operators multiply by the length-additivity rule. -/
theorem nilCoxeterOperator_mul (u v : W) :
    cs.nilCoxeterOperator R u * cs.nilCoxeterOperator R v =
      if cs.length (u * v) = cs.length u + cs.length v then
        cs.nilCoxeterOperator R (u * v) else 0 := by
  apply Finsupp.lhom_ext
  intro w r
  have h₁ := cs.length_mul_le u v
  have h₂ := cs.length_mul_le v w
  have h₃ := cs.length_mul_le (u * v) w
  have h₄ := cs.length_mul_le u (v * w)
  rw [mul_assoc] at h₃
  have h :
      (cs.length (v * w) = cs.length v + cs.length w ∧
        cs.length (u * (v * w)) = cs.length u + cs.length (v * w)) ↔
      (cs.length (u * v) = cs.length u + cs.length v ∧
        cs.length (u * (v * w)) = cs.length (u * v) + cs.length w) := by omega
  simp only [mul_apply_eq_comp, nilCoxeterOperator_single]
  split_ifs <;> simp_all [nilCoxeterOperator_single, mul_assoc]

/-- The regular nilCoxeter operators are linearly independent. -/
theorem linearIndependent_nilCoxeterOperator : LinearIndependent R (cs.nilCoxeterOperator R) := by
  apply LinearIndependent.of_comp (LinearMap.applyₗ (single 1 1))
  have h : (⇑(LinearMap.applyₗ (single 1 1)) ∘ cs.nilCoxeterOperator R) =
      ⇑(Finsupp.basisSingleOne : Module.Basis W R (W →₀ R)) := by
    funext w
    simp [Finsupp.coe_basisSingleOne]
  rw [h]
  exact Finsupp.basisSingleOne.linearIndependent

/-- The nilCoxeter algebra, realized faithfully as the span of its regular operators. -/
noncomputable def nilCoxeterAlgebra : Subalgebra R (Module.End R (W →₀ R)) where
  carrier := Submodule.span R (Set.range (cs.nilCoxeterOperator R))
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  one_mem' := by
    rw [← cs.nilCoxeterOperator_one R]
    exact Submodule.subset_span ⟨1, rfl⟩
  mul_mem' {x y} hx hy := by
    classical
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      rw [nilCoxeterOperator_mul]
      split_ifs
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact Submodule.zero_mem _
    | zero_left => simp
    | zero_right => simp
    | add_left x y z _ _ _ hx hy => simpa [add_mul] using add_mem hx hy
    | add_right x y z _ _ _ hx hy => simpa [mul_add] using add_mem hx hy
    | smul_left r x y _ _ h => simpa [smul_mul_assoc] using Submodule.smul_mem _ r h
    | smul_right r x y _ _ h => simpa [mul_smul_comm] using Submodule.smul_mem _ r h
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← cs.nilCoxeterOperator_one R]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, rfl⟩)

/-- Membership in the nilCoxeter algebra is membership in the span of regular operators. -/
@[simp]
theorem mem_nilCoxeterAlgebra_iff {x : Module.End R (W →₀ R)} :
    x ∈ cs.nilCoxeterAlgebra R ↔
      x ∈ Submodule.span R (Set.range (cs.nilCoxeterOperator R)) := (Iff.rfl)

/-- The standard element `T_w` of the nilCoxeter algebra. -/
noncomputable def nilCoxeterT (w : W) : cs.nilCoxeterAlgebra R :=
  ⟨cs.nilCoxeterOperator R w, Submodule.subset_span ⟨w, rfl⟩⟩

/-- The defining faithful representation takes `T_w` to its regular operator. -/
@[simp]
theorem coe_nilCoxeterT (w : W) :
    (cs.nilCoxeterT R w : Module.End R (W →₀ R)) = cs.nilCoxeterOperator R w := (rfl)

/-- The element of the identity is the unit. -/
@[simp]
theorem nilCoxeterT_one : cs.nilCoxeterT R (1 : W) = 1 :=
  Subtype.ext (cs.nilCoxeterOperator_one R)

open scoped Classical in
/-- The multiplication rule in the standard nilCoxeter family. -/
theorem nilCoxeterT_mul (u v : W) :
    cs.nilCoxeterT R u * cs.nilCoxeterT R v =
      if cs.length (u * v) = cs.length u + cs.length v then cs.nilCoxeterT R (u * v) else 0 := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, coe_nilCoxeterT, nilCoxeterOperator_mul]
  split_ifs <;> simp

/-- Standard elements multiply to the element of the product when lengths add. -/
@[simp]
theorem nilCoxeterT_mul_of_length_eq {u v : W}
    (h : cs.length (u * v) = cs.length u + cs.length v) :
    cs.nilCoxeterT R u * cs.nilCoxeterT R v = cs.nilCoxeterT R (u * v) := by
  simp [nilCoxeterT_mul, h]

/-- Standard elements multiply to zero when lengths do not add. -/
@[simp]
theorem nilCoxeterT_mul_of_length_ne {u v : W}
    (h : cs.length (u * v) ≠ cs.length u + cs.length v) :
    cs.nilCoxeterT R u * cs.nilCoxeterT R v = 0 := by
  simp [nilCoxeterT_mul, h]

open scoped Classical in
/-- Left multiplication by a simple generator is zero in the descent case. -/
theorem nilCoxeterT_simple_mul (i : B) (w : W) :
    cs.nilCoxeterT R (cs.simple i) * cs.nilCoxeterT R w =
      if cs.IsLeftDescent w i then 0 else cs.nilCoxeterT R (cs.simple i * w) := by
  rw [nilCoxeterT_mul, cs.length_simple]
  by_cases h : cs.IsLeftDescent w i
  · have := cs.isLeftDescent_iff.mp h
    have hlen : cs.length (cs.simple i * w) ≠ 1 + cs.length w := by omega
    simp [h, hlen]
  · rw [cs.not_isLeftDescent_iff.mp h]
    simp [h, Nat.add_comm]

open scoped Classical in
/-- Right multiplication by a simple generator is zero in the descent case. -/
theorem nilCoxeterT_mul_simple (w : W) (i : B) :
    cs.nilCoxeterT R w * cs.nilCoxeterT R (cs.simple i) =
      if cs.IsRightDescent w i then 0 else cs.nilCoxeterT R (w * cs.simple i) := by
  rw [nilCoxeterT_mul, cs.length_simple]
  by_cases h : cs.IsRightDescent w i
  · have := cs.isRightDescent_iff.mp h
    have hlen : cs.length (w * cs.simple i) ≠ cs.length w + 1 := by omega
    simp [h, hlen]
  · rw [cs.not_isRightDescent_iff.mp h]
    simp [h]

/-- The underlying module of the nilCoxeter algebra is the span of the regular operators. -/
theorem nilCoxeterAlgebra_toSubmodule :
    (cs.nilCoxeterAlgebra R).toSubmodule =
      Submodule.span R (Set.range (cs.nilCoxeterOperator R)) := (rfl)

/-- Linear combinations of standard elements give coordinates on the nilCoxeter algebra. -/
private noncomputable def nilCoxeterLinearEquiv : (W →₀ R) ≃ₗ[R] cs.nilCoxeterAlgebra R :=
  (cs.linearIndependent_nilCoxeterOperator R).linearCombinationEquiv.trans
    (LinearEquiv.ofEq _ _ (cs.nilCoxeterAlgebra_toSubmodule R).symm) |>.trans
    (Subalgebra.toSubmoduleEquiv _)

/-- The standard nilCoxeter basis, indexed by all elements of the Coxeter group. -/
noncomputable def nilCoxeterBasis : Module.Basis W R (cs.nilCoxeterAlgebra R) :=
  (Finsupp.basisSingleOne : Module.Basis W R (W →₀ R)).map (cs.nilCoxeterLinearEquiv R)

/-- The basis vectors are the elements `T_w`. -/
@[simp]
theorem nilCoxeterBasis_apply (w : W) : cs.nilCoxeterBasis R w = cs.nilCoxeterT R w := by
  rw [nilCoxeterBasis, Module.Basis.map_apply]
  apply Subtype.ext
  simp [nilCoxeterLinearEquiv, Subalgebra.toSubmoduleEquiv,
    Finsupp.coe_basisSingleOne, LinearEquiv.trans_apply]

/-- Basis coordinates can be read off by applying an element to the identity basis vector. -/
@[simp]
theorem nilCoxeterBasis_repr (x : cs.nilCoxeterAlgebra R) :
    (cs.nilCoxeterBasis R).repr x = (x : Module.End R (W →₀ R)) (single 1 1) := by
  have h : (cs.nilCoxeterBasis R).repr.toLinearMap =
      (LinearMap.applyₗ (single 1 1)).comp (cs.nilCoxeterAlgebra R).val.toLinearMap := by
    apply (cs.nilCoxeterBasis R).ext
    intro w
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.repr_self, LinearMap.comp_apply,
      nilCoxeterBasis_apply]
    simp
  exact LinearMap.congr_fun h x

/-- The nilCoxeter algebra is free over the coefficient semiring. -/
noncomputable instance : Module.Free R (cs.nilCoxeterAlgebra R) :=
  .of_basis (cs.nilCoxeterBasis R)

/-- A finite Coxeter group gives a finite nilCoxeter algebra. -/
noncomputable instance [Finite W] : Module.Finite R (cs.nilCoxeterAlgebra R) :=
  .of_basis (cs.nilCoxeterBasis R)

/-- The rank of the nilCoxeter algebra is the order of the Coxeter group.
For an infinite group, both natural-number values are zero. -/
theorem finrank_nilCoxeterAlgebra [StrongRankCondition R] :
    Module.finrank R (cs.nilCoxeterAlgebra R) = Nat.card W :=
  Module.finrank_eq_nat_card_basis (cs.nilCoxeterBasis R)

/-- A standard nilCoxeter element is the product of the simple generators along any
reduced expression. -/
theorem nilCoxeterT_wordProd {ω : List B} (hω : cs.IsReduced ω) :
    cs.nilCoxeterT R (cs.wordProd ω) = (ω.map (fun i => cs.nilCoxeterT R (cs.simple i))).prod := by
  classical
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    have hlen : cs.length (cs.simple i * cs.wordProd ω) =
        cs.length (cs.simple i) + cs.length (cs.wordProd ω) := by
      rw [← cs.wordProd_cons, hω.eq, hω'.eq, List.length_cons, cs.length_simple, Nat.add_comm]
    simp [cs.wordProd_cons, ← ih hω', hlen]

/-- The simple generators of the nilCoxeter algebra square to zero. -/
theorem nilCoxeterT_simple_mul_self (i : B) :
    cs.nilCoxeterT R (cs.simple i) * cs.nilCoxeterT R (cs.simple i) = 0 := by
  simp

/-- The simple generators of the nilCoxeter algebra satisfy the braid relations. -/
theorem prod_map_nilCoxeterT_braidWord (i j : B) :
    ((braidWord M i j).map (fun k => cs.nilCoxeterT R (cs.simple k))).prod =
      ((braidWord M j i).map (fun k => cs.nilCoxeterT R (cs.simple k))).prod := by
  rw [← cs.nilCoxeterT_wordProd R (cs.isReduced_braidWord i j),
    ← cs.nilCoxeterT_wordProd R (cs.isReduced_braidWord j i), cs.wordProd_braidWord_eq]

/-- The nilCoxeter algebra is generated by the simple regular operators. -/
theorem nilCoxeterAlgebra_eq_adjoin :
    cs.nilCoxeterAlgebra R =
      Algebra.adjoin R (Set.range fun i => cs.nilCoxeterOperator R (cs.simple i)) := by
  apply le_antisymm
  · intro x hx
    rw [mem_nilCoxeterAlgebra_iff] at hx
    suffices h : Submodule.span R (Set.range (cs.nilCoxeterOperator R)) ≤
        (Algebra.adjoin R (Set.range fun i => cs.nilCoxeterOperator R (cs.simple i))).toSubmodule
        from h hx
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    have hp := congrArg (cs.nilCoxeterAlgebra R).val (cs.nilCoxeterT_wordProd R hω)
    simp only [map_list_prod, List.map_map, Function.comp_def, Subalgebra.val_apply,
      coe_nilCoxeterT] at hp
    rw [hp]
    exact Subalgebra.list_prod_mem _ (by
      rintro _ hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact Algebra.subset_adjoin ⟨i, rfl⟩)
  · apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact (cs.nilCoxeterT R (cs.simple i)).property

/-- The simple standard elements generate the nilCoxeter algebra. -/
@[simp]
theorem adjoin_range_nilCoxeterT_simple :
    Algebra.adjoin R (Set.range fun i => cs.nilCoxeterT R (cs.simple i)) = ⊤ := by
  apply Subalgebra.map_injective (f := (cs.nilCoxeterAlgebra R).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
  simp only [← Set.range_comp, Function.comp_def, Subalgebra.val_apply, coe_nilCoxeterT]
  exact (cs.nilCoxeterAlgebra_eq_adjoin R).symm

section Lift

variable {A : Type*} [Semiring A] [Algebra R A]

/-- The linear extension of a basis assignment has the prescribed value on `T_w`. -/
@[simp]
theorem nilCoxeterBasis_constr_nilCoxeterT (F : W → A) (w : W) :
    (cs.nilCoxeterBasis R).constr R F (cs.nilCoxeterT R w) = F w := by
  rw [← nilCoxeterBasis_apply, Module.Basis.constr_basis]

open scoped Classical in
private theorem nilCoxeterBasis_constr_mul (F : W → A)
    (h_mul : ∀ u v, F u * F v =
      if cs.length (u * v) = cs.length u + cs.length v then F (u * v) else 0)
    (x y : cs.nilCoxeterAlgebra R) :
    (cs.nilCoxeterBasis R).constr R F (x * y) =
      (cs.nilCoxeterBasis R).constr R F x * (cs.nilCoxeterBasis R).constr R F y := by
  exact LinearMap.congr_fun₂
    (f := (LinearMap.mul R _).compr₂ ((cs.nilCoxeterBasis R).constr R F))
    (g := (LinearMap.mul R A).compl₁₂
      ((cs.nilCoxeterBasis R).constr R F) ((cs.nilCoxeterBasis R).constr R F))
    ((cs.nilCoxeterBasis R).ext fun u => (cs.nilCoxeterBasis R).ext fun v => by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        nilCoxeterBasis_apply, nilCoxeterT_mul]
      split_ifs <;> simp_all) x y

open scoped Classical in
/-- An assignment to the standard basis extends to an algebra map if it preserves the unit
and the length-additivity multiplication rule. -/
noncomputable def nilCoxeterLift (F : W → A) (h_one : F 1 = 1)
    (h_mul : ∀ u v, F u * F v =
      if cs.length (u * v) = cs.length u + cs.length v then F (u * v) else 0) :
    cs.nilCoxeterAlgebra R →ₐ[R] A :=
  AlgHom.ofLinearMap ((cs.nilCoxeterBasis R).constr R F)
    (by rw [← cs.nilCoxeterT_one R, nilCoxeterBasis_constr_nilCoxeterT]; exact h_one)
    (cs.nilCoxeterBasis_constr_mul R F h_mul)

/-- A lift has the prescribed value on every standard element. -/
@[simp]
theorem nilCoxeterLift_nilCoxeterT (F : W → A) (h_one) (h_mul) (w : W) :
    cs.nilCoxeterLift R F h_one h_mul (cs.nilCoxeterT R w) = F w := by
  rw [nilCoxeterLift, AlgHom.ofLinearMap_apply,
    nilCoxeterBasis_constr_nilCoxeterT]

/-- Algebra maps from the nilCoxeter algebra are determined by the standard basis. -/
theorem nilCoxeterAlgebra_hom_ext {f g : cs.nilCoxeterAlgebra R →ₐ[R] A}
    (h : ∀ w, f (cs.nilCoxeterT R w) = g (cs.nilCoxeterT R w)) : f = g :=
  AlgHom.toLinearMap_injective ((cs.nilCoxeterBasis R).ext fun w => by simpa using h w)

/-- Algebra maps from the nilCoxeter algebra are determined by the simple generators. -/
@[ext]
theorem nilCoxeterAlgebra_hom_ext_simple {f g : cs.nilCoxeterAlgebra R →ₐ[R] A}
    (h : ∀ i, f (cs.nilCoxeterT R (cs.simple i)) = g (cs.nilCoxeterT R (cs.simple i))) :
    f = g := by
  apply AlgHom.ext_of_adjoin_eq_top (cs.adjoin_range_nilCoxeterT_simple R)
  rintro _ ⟨i, rfl⟩
  exact h i

end Lift

end CoxeterSystem
