/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.NilCoxeter.Skew
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# The nilCoxeter algebra

For a Coxeter system `cs` on `W`, the nilCoxeter algebra has a basis `T_w` indexed by `W`,
with `T_v * T_w = T_(v * w)` when Coxeter lengths add and zero otherwise.
It is the trivial-action specialization of the skew nilCoxeter construction, realized as
the span of the left regular operators on the free module `W →₀ R`.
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
  cs.skewNilCoxeterOperator (1 : W →* (R ≃ₐ[R] R)) v

open scoped Classical in
/-- The action of a regular nilCoxeter operator on a basis vector. -/
theorem nilCoxeterOperator_single (v w : W) (r : R) :
    cs.nilCoxeterOperator R v (single w r) =
      if cs.length (v * w) = cs.length v + cs.length w then single (v * w) r else 0 := by
  simpa [nilCoxeterOperator, MonoidHom.one_apply, AlgEquiv.one_apply] using
    cs.skewNilCoxeterOperator_single (1 : W →* (R ≃ₐ[R] R)) v w r

/-- The operator of the identity is the identity. -/
@[simp]
theorem nilCoxeterOperator_one : cs.nilCoxeterOperator R (1 : W) = 1 :=
  cs.skewNilCoxeterOperator_one (1 : W →* (R ≃ₐ[R] R))

/-- Evaluation at the identity recovers the label of a regular operator. -/
@[simp]
theorem nilCoxeterOperator_single_one (w : W) :
    cs.nilCoxeterOperator R w (single 1 1) = single w 1 := by
  simp [nilCoxeterOperator]

open scoped Classical in
/-- Regular nilCoxeter operators multiply by the length-additivity rule. -/
theorem nilCoxeterOperator_mul (u v : W) :
    cs.nilCoxeterOperator R u * cs.nilCoxeterOperator R v =
      if cs.length (u * v) = cs.length u + cs.length v then
        cs.nilCoxeterOperator R (u * v) else 0 :=
  cs.skewNilCoxeterOperator_mul (1 : W →* (R ≃ₐ[R] R)) u v

/-- The regular nilCoxeter operators are linearly independent. -/
theorem linearIndependent_nilCoxeterOperator : LinearIndependent R (cs.nilCoxeterOperator R) :=
  cs.linearIndependent_skewNilCoxeterOperator (1 : W →* (R ≃ₐ[R] R))

/-- The nilCoxeter algebra, realized faithfully as the span of its regular operators. -/
noncomputable def nilCoxeterAlgebra : Subalgebra R (Module.End R (W →₀ R)) :=
  cs.skewNilCoxeterAlgebra (1 : W →* (R ≃ₐ[R] R))

/-- Membership is membership in the span of the regular nilCoxeter operators. -/
@[simp]
theorem mem_nilCoxeterAlgebra_iff {f : Module.End R (W →₀ R)} :
    f ∈ cs.nilCoxeterAlgebra R ↔
      f ∈ Submodule.span R (Set.range (cs.nilCoxeterOperator R)) := by
  simp only [nilCoxeterAlgebra, mem_skewNilCoxeterAlgebra_iff, Set.range, nilCoxeterOperator]

/-- The standard element `T_w` of the nilCoxeter algebra. -/
noncomputable def nilCoxeterT (w : W) : cs.nilCoxeterAlgebra R :=
  cs.skewNilCoxeterT (1 : W →* (R ≃ₐ[R] R)) w

/-- The defining faithful representation takes `T_w` to its regular operator. -/
@[simp]
theorem coe_nilCoxeterT (w : W) :
    (cs.nilCoxeterT R w : Module.End R (W →₀ R)) = cs.nilCoxeterOperator R w :=
  cs.coe_skewNilCoxeterT (1 : W →* (R ≃ₐ[R] R)) w

/-- The element of the identity is the unit. -/
@[simp]
theorem nilCoxeterT_one : cs.nilCoxeterT R (1 : W) = 1 :=
  cs.skewNilCoxeterT_one (1 : W →* (R ≃ₐ[R] R))

open scoped Classical in
/-- The multiplication rule in the standard nilCoxeter family. -/
theorem nilCoxeterT_mul (u v : W) :
    cs.nilCoxeterT R u * cs.nilCoxeterT R v =
      if cs.length (u * v) = cs.length u + cs.length v then cs.nilCoxeterT R (u * v) else 0 :=
  cs.skewNilCoxeterT_mul (1 : W →* (R ≃ₐ[R] R)) u v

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

/-- The standard nilCoxeter basis, indexed by all elements of the Coxeter group. -/
noncomputable def nilCoxeterBasis : Module.Basis W R (cs.nilCoxeterAlgebra R) :=
  cs.skewNilCoxeterBasis (1 : W →* (R ≃ₐ[R] R))

/-- The basis vectors are the elements `T_w`. -/
@[simp]
theorem nilCoxeterBasis_apply (w : W) : cs.nilCoxeterBasis R w = cs.nilCoxeterT R w := by
  apply Subtype.ext
  exact congrArg Subtype.val (cs.skewNilCoxeterBasis_apply (1 : W →* (R ≃ₐ[R] R)) w)

/-- Basis coordinates can be read off by applying an element to the identity basis vector. -/
@[simp]
theorem nilCoxeterBasis_repr (x : cs.nilCoxeterAlgebra R) :
    (cs.nilCoxeterBasis R).repr x = (x : Module.End R (W →₀ R)) (single 1 1) :=
  cs.skewNilCoxeterBasis_repr (1 : W →* (R ≃ₐ[R] R)) x

/-- The nilCoxeter algebra is free over the coefficient semiring. -/
noncomputable instance : Module.Free R (cs.nilCoxeterAlgebra R) :=
  .of_basis (cs.nilCoxeterBasis R)

/-- A finite Coxeter group gives a finite nilCoxeter module. -/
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
    simpa only [SetLike.mem_coe, coe_nilCoxeterT] using (cs.nilCoxeterT R (cs.simple i)).property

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
/-- An assignment to the standard basis extends to an algebra map if it preserves the unit
and the length-additivity multiplication rule. -/
noncomputable def nilCoxeterLift (F : W → A) (h_one : F 1 = 1)
    (h_mul : ∀ u v, F u * F v =
      if cs.length (u * v) = cs.length u + cs.length v then F (u * v) else 0) :
    cs.nilCoxeterAlgebra R →ₐ[R] A :=
  cs.skewNilCoxeterLift (1 : W →* (R ≃ₐ[R] R)) (Algebra.ofId R A) F h_one h_mul
    (fun w a => (Algebra.commutes a (F w)).symm)

/-- A lift has the prescribed value on every standard element. -/
@[simp]
theorem nilCoxeterLift_nilCoxeterT (F : W → A) (h_one) (h_mul) (w : W) :
    cs.nilCoxeterLift R F h_one h_mul (cs.nilCoxeterT R w) = F w :=
  cs.skewNilCoxeterLift_skewNilCoxeterT (1 : W →* (R ≃ₐ[R] R))
    (Algebra.ofId R A) F h_one h_mul _ w

/-- Algebra maps from the nilCoxeter algebra are determined by the standard basis. -/
theorem nilCoxeterAlgebra_hom_ext {f g : cs.nilCoxeterAlgebra R →ₐ[R] A}
    (h : ∀ w, f (cs.nilCoxeterT R w) = g (cs.nilCoxeterT R w)) : f = g := by
  apply AlgHom.toLinearMap_injective
  apply (cs.nilCoxeterBasis R).ext
  simpa only [AlgHom.toLinearMap_apply, nilCoxeterBasis_apply] using h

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
