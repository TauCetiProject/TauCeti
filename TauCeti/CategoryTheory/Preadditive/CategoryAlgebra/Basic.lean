/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Mathlib.Data.DFinsupp.BigOperators
public import Mathlib.Data.DFinsupp.Ext
public import Mathlib.Data.DFinsupp.Small
public import Mathlib.RingTheory.Idempotents

/-!
# The category algebra of a preadditive category

For a preadditive category `C`, the *category algebra* `TauCeti.CategoryAlgebra C` is the abelian
group `⊕_{x, y} Hom(x, y)` of finitely supported families of morphisms, with the diagrammatic
product `(a * b)(x, z) = ∑_y a(x, y) ≫ b(y, z)`. It is a non-unital ring, whose non-unital ring
homomorphisms are determined by their values on the matrix units `single x y f`. The matrix units
`single x x (𝟙 x)` are pairwise orthogonal idempotents whose finite sums give two-sided local
units. When `C` has finitely many objects, their sum is the unit `1` of the category algebra,
which is then a ring, and an `R`-algebra when `C` is `R`-linear.

By [Mitchell, Theorem 7.1], when `C` has finitely many objects, `F ↦ ⊕_x F(x)` identifies modules
over `C` with modules over its category algebra. For a ring `A`, the one-object category
`SingleObj Aᵐᵒᵖ`, in which `f ≫ g = op (unop f * unop g)`, has category algebra `A`
(`TauCeti.categoryAlgebraSingleObjRingEquiv`).

## Main definitions

* `TauCeti.CategoryAlgebra C`: the category algebra, with entries `a (x, y) : x ⟶ y`.
* `TauCeti.CategoryAlgebra.single x y`: the element with the single nonzero entry `f : x ⟶ y`.
* `TauCeti.CategoryAlgebra.lift`: the non-unital ring homomorphism out of the category algebra
  given by additive maps on the Hom groups that are multiplicative on composites and vanish on
  non-composable products.
* The instances `NonUnitalRing (CategoryAlgebra C)`, and for `[Finite C]`,
  `Ring (CategoryAlgebra C)` and `Algebra R (CategoryAlgebra C)` when `[Linear R C]`.
* `TauCeti.categoryAlgebraSingleObjRingEquiv A : CategoryAlgebra (SingleObj Aᵐᵒᵖ) ≃+* A`.
* `TauCeti.CategoryAlgebra.opRingEquiv C : CategoryAlgebra Cᵒᵖ ≃+* (CategoryAlgebra C)ᵐᵒᵖ`: the
  category algebra of the opposite category is the opposite ring.

## Main results

* `TauCeti.CategoryAlgebra.mul_apply`: `(a * b)(x, z) = ∑ᶠ y, a(x, y) ≫ b(y, z)`.
* `TauCeti.CategoryAlgebra.single_mul_single_same`: matrix units multiply by composition, and
  `TauCeti.CategoryAlgebra.single_mul_single_of_ne`: non-composable ones multiply to `0`.
* `TauCeti.CategoryAlgebra.lift_single` and `TauCeti.CategoryAlgebra.nonUnitalRingHom_ext`: the
  universal property.
* `TauCeti.CategoryAlgebra.single_id_mul_mul_single_id`: the corner `e_x a e_y` of `a`, for
  `e_x = single x x (𝟙 x)`, is the matrix unit of its entry `a(x, y)`.
* `TauCeti.CategoryAlgebra.sum_single_id_mul_apply` and
  `TauCeti.CategoryAlgebra.mul_sum_single_id_apply`: multiplying by a finite sum of the `e_x`
  on the left or right retains the corresponding rows or columns, respectively.
* `TauCeti.CategoryAlgebra.exists_sum_single_id_forall_mul_eq_self`: one such idempotent fixes
  every element of a given finite set on both sides.
* `TauCeti.CategoryAlgebra.completeOrthogonalIdempotents_single_id`: for finitely many objects,
  the `e_x` form a complete family of orthogonal idempotents.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §7, p. 33 (the ring
  `[𝒞]` of an additive category, with the identities as orthogonal idempotents, complete when
  `𝒞` has finitely many objects; Mitchell uses row- and column-finite matrices, which are the
  finitely supported ones when `𝒞` has finitely many objects) and Theorem 7.1, p. 33.
* M. Harada, *Perfect categories I*, Osaka J. Math. 10 (1973), 329–341, pp. 338–339 (the ring
  `⊕_{X, Y} [X, Y]`, without identity in general) and Remark 1, p. 339.
-/

public section

noncomputable section

universe w v u

open CategoryTheory

namespace TauCeti

/-- The *category algebra* `⊕_{x, y} Hom(x, y)` of a preadditive category `C`: the finitely
supported families of morphisms `a (x, y) : x ⟶ y`, with the diagrammatic product
`(a * b)(x, z) = ∑_y a(x, y) ≫ b(y, z)`. -/
@[expose] def CategoryAlgebra (C : Type u) [Category.{v} C] [Preadditive C] : Type (max u v) :=
  Π₀ p : C × C, (p.1 ⟶ p.2)

namespace CategoryAlgebra

variable {C : Type u} [Category.{v} C] [Preadditive C]

instance : AddCommGroup (CategoryAlgebra C) :=
  inferInstanceAs (AddCommGroup (Π₀ p : C × C, (p.1 ⟶ p.2)))

instance : DFunLike (CategoryAlgebra C) (C × C) fun p ↦ p.1 ⟶ p.2 :=
  inferInstanceAs (DFunLike (Π₀ p : C × C, (p.1 ⟶ p.2)) (C × C) fun p ↦ p.1 ⟶ p.2)

instance {R : Type*} [Semiring R] [Linear R C] : Module R (CategoryAlgebra C) :=
  inferInstanceAs (Module R (Π₀ p : C × C, (p.1 ⟶ p.2)))

/-- If `C` has a `w`-small set of objects and `w`-small Hom sets, its category algebra is
`w`-small. -/
instance [Small.{w} C] [LocallySmall.{w} C] : Small.{w} (CategoryAlgebra C) :=
  inferInstanceAs (Small.{w} (Π₀ p : C × C, (p.1 ⟶ p.2)))

@[ext]
theorem ext {a b : CategoryAlgebra C} (h : ∀ x y, a (x, y) = b (x, y)) : a = b :=
  DFinsupp.ext fun p ↦ h p.1 p.2

@[simp]
theorem zero_apply (x y : C) : (0 : CategoryAlgebra C) (x, y) = 0 :=
  (rfl)

@[simp]
theorem add_apply (a b : CategoryAlgebra C) (x y : C) : (a + b) (x, y) = a (x, y) + b (x, y) :=
  (rfl)

@[simp]
theorem neg_apply (a : CategoryAlgebra C) (x y : C) : (-a) (x, y) = -a (x, y) :=
  (rfl)

@[simp]
theorem sub_apply (a b : CategoryAlgebra C) (x y : C) : (a - b) (x, y) = a (x, y) - b (x, y) :=
  (rfl)

@[simp]
theorem smul_apply {R : Type*} [Semiring R] [Linear R C] (r : R) (a : CategoryAlgebra C)
    (x y : C) : (r • a) (x, y) = r • a (x, y) :=
  (rfl)

/-! ### Matrix units -/

open Classical in
/-- The element of the category algebra whose only nonzero entry is `f : x ⟶ y`, at `(x, y)`. -/
def single (x y : C) : (x ⟶ y) →+ CategoryAlgebra C :=
  DFinsupp.singleAddHom (fun p : C × C ↦ p.1 ⟶ p.2) (x, y)

@[simp]
theorem single_apply_same {x y : C} (f : x ⟶ y) : single x y f (x, y) = f :=
  by classical exact DFinsupp.single_eq_same

theorem single_apply_of_ne {x y x' y' : C} (h : (x, y) ≠ (x', y')) (f : x ⟶ y) :
    single x y f (x', y') = 0 :=
  by classical exact DFinsupp.single_eq_of_ne h.symm

/-- The entries of `single x y f`: `f` at `(x, y)`, transported along the equalities of
objects, and `0` elsewhere. -/
theorem single_apply [DecidableEq C] {x y : C} (f : x ⟶ y) (x' y' : C) :
    single x y f (x', y') =
      if h : x = x' ∧ y = y' then eqToHom h.1.symm ≫ f ≫ eqToHom h.2 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · exact single_apply_of_ne (fun h' ↦ h (Prod.ext_iff.1 h')) f

@[simp]
theorem finsetSum_apply {ι : Type*} (s : Finset ι) (a : ι → CategoryAlgebra C) (x y : C) :
    (∑ i ∈ s, a i) (x, y) = ∑ i ∈ s, a i (x, y) :=
  DFinsupp.finsetSum_apply (β := fun p : C × C ↦ p.1 ⟶ p.2) s a (x, y)

/-- Two additive maps out of the category algebra agree once they agree on matrix units. -/
@[ext]
theorem addHom_ext {M : Type*} [AddZeroClass M] {φ ψ : CategoryAlgebra C →+ M}
    (h : ∀ x y, φ.comp (single x y) = ψ.comp (single x y)) : φ = ψ :=
  by classical exact DFinsupp.addHom_ext' fun p ↦ h p.1 p.2

/-- Induction on elements of the category algebra: a property that holds for `0`, for matrix
units and for sums holds for every element. -/
@[elab_as_elim]
theorem induction_on {p : CategoryAlgebra C → Prop} (a : CategoryAlgebra C) (h0 : p 0)
    (hsingle : ∀ (x y : C) (f : x ⟶ y), p (single x y f))
    (hadd : ∀ a b, p a → p b → p (a + b)) : p a := by
  classical
  exact DFinsupp.induction a h0 fun q f _ _ _ hb ↦ hadd _ _ (hsingle q.1 q.2 f) hb

/-! ### The product -/

/-- A finite set of objects containing every `y` with some nonzero entry `a (x, y)`. -/
private def targets (a : CategoryAlgebra C) : Finset C := by
  classical
  exact (DFinsupp.support (β := fun p : C × C ↦ p.1 ⟶ p.2) a).image Prod.snd

private theorem apply_eq_zero_of_notMem_targets {a : CategoryAlgebra C} {x y : C}
    (hy : y ∉ targets a) : a (x, y) = 0 := by
  classical
  by_contra h
  exact hy (Finset.mem_image.2 ⟨(x, y), DFinsupp.mem_support_iff.2 h, rfl⟩)

/-- A finite set of objects containing every `x` with some nonzero entry `a (x, y)`. -/
private def sources (a : CategoryAlgebra C) : Finset C := by
  classical
  exact (DFinsupp.support (β := fun p : C × C ↦ p.1 ⟶ p.2) a).image Prod.fst

private theorem apply_eq_zero_of_notMem_sources {a : CategoryAlgebra C} {x y : C}
    (hx : x ∉ sources a) : a (x, y) = 0 := by
  classical
  by_contra h
  exact hx (Finset.mem_image.2 ⟨(x, y), DFinsupp.mem_support_iff.2 h, rfl⟩)

/-- The diagrammatic product `(a * b)(x, z) = ∑_y a(x, y) ≫ b(y, z)` of the category algebra,
see `TauCeti.CategoryAlgebra.mul_apply`. -/
instance : Mul (CategoryAlgebra C) where
  mul a b := by
    classical
    -- The finsets below are the bodies of the private `sources a`, `targets b` and `targets a`,
    -- written out because an instance body is exposed and cannot mention private declarations.
    -- `mul_apply_eq_sum` unfolds them back to `sources a ×ˢ targets b` and `targets a`.
    exact DFinsupp.mk
      ((DFinsupp.support (β := fun p : C × C ↦ p.1 ⟶ p.2) a).image Prod.fst ×ˢ
        (DFinsupp.support (β := fun p : C × C ↦ p.1 ⟶ p.2) b).image Prod.snd)
      fun p ↦ ∑ y ∈ (DFinsupp.support (β := fun p : C × C ↦ p.1 ⟶ p.2) a).image Prod.snd,
        a (p.val.1, y) ≫ b (y, p.val.2)

/-- The entry `(a * b)(x, z)` as the sum of `a(x, y) ≫ b(y, z)` over any finite set of objects
`y` outside which these composites vanish. -/
theorem mul_apply_eq_sum (a b : CategoryAlgebra C) (x z : C) (s : Finset C)
    (hs : ∀ y ∉ s, a (x, y) ≫ b (y, z) = 0) :
    (a * b) (x, z) = ∑ y ∈ s, a (x, y) ≫ b (y, z) := by
  classical
  -- Both the defining sum over `targets a` and the sum over `s` agree with the sum over the union.
  have hunion : ∑ y ∈ targets a, a (x, y) ≫ b (y, z) = ∑ y ∈ s, a (x, y) ≫ b (y, z) :=
    (Finset.sum_subset Finset.subset_union_left fun y _ hy ↦ by
        rw [apply_eq_zero_of_notMem_targets hy, Limits.zero_comp]).trans
      (Finset.sum_subset Finset.subset_union_right fun y _ hy ↦ hs y hy).symm
  -- Unfold the product: the instance is the `DFinsupp.mk` above, whose support and summation
  -- finsets are by definition `sources a ×ˢ targets b` and `targets a`.
  have hmul : (a * b) (x, z) = if (x, z) ∈ sources a ×ˢ targets b then
      ∑ y ∈ targets a, a (x, y) ≫ b (y, z) else 0 := DFinsupp.mk_apply
  rw [hmul]
  split_ifs with h
  · exact hunion
  · rw [← hunion]
    refine (Finset.sum_eq_zero fun y _ ↦ ?_).symm
    rcases not_and_or.1 (Finset.mem_product.not.1 h) with hx | hz
    · rw [apply_eq_zero_of_notMem_sources hx, Limits.zero_comp]
    · rw [apply_eq_zero_of_notMem_targets hz, Limits.comp_zero]

private theorem mul_apply_eq_sum_targets (a b : CategoryAlgebra C) (x z : C) :
    (a * b) (x, z) = ∑ y ∈ targets a, a (x, y) ≫ b (y, z) :=
  mul_apply_eq_sum a b x z _ fun _ hy ↦ by
    rw [apply_eq_zero_of_notMem_targets hy, Limits.zero_comp]

/-- **The product of the category algebra.** The entry `(a * b)(x, z)` is the sum of the
composites `a(x, y) ≫ b(y, z)`, of which only finitely many are nonzero. -/
theorem mul_apply (a b : CategoryAlgebra C) (x z : C) :
    (a * b) (x, z) = ∑ᶠ y, a (x, y) ≫ b (y, z) := by
  rw [mul_apply_eq_sum_targets, finsum_eq_sum_of_support_subset]
  intro y hy
  by_contra h
  exact hy (by simp [apply_eq_zero_of_notMem_targets h])

private theorem apply_mul_eq_zero_of_notMem_targets {a b : CategoryAlgebra C} {x z : C}
    (hz : z ∉ targets b) : (a * b) (x, z) = 0 := by
  rw [mul_apply_eq_sum_targets]
  exact Finset.sum_eq_zero fun y _ ↦ by
    rw [apply_eq_zero_of_notMem_targets hz, Limits.comp_zero]

instance : NonUnitalRing (CategoryAlgebra C) where
  left_distrib a b c := by
    ext x z
    simp only [add_apply, mul_apply_eq_sum_targets, Preadditive.comp_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    classical
    ext x z
    have hs (d : CategoryAlgebra C) (hd : ∀ y ∉ targets a ∪ targets b, d (x, y) = 0) :=
      mul_apply_eq_sum d c x z (targets a ∪ targets b) fun y hy ↦ by
        rw [hd y hy, Limits.zero_comp]
    have ha (y : C) (hy : y ∉ targets a ∪ targets b) : a (x, y) = 0 :=
      apply_eq_zero_of_notMem_targets (Finset.notMem_union.1 hy).1
    have hb (y : C) (hy : y ∉ targets a ∪ targets b) : b (x, y) = 0 :=
      apply_eq_zero_of_notMem_targets (Finset.notMem_union.1 hy).2
    rw [add_apply, hs _ fun y hy ↦ by rw [add_apply, ha y hy, hb y hy, add_zero], hs a ha, hs b hb]
    simp only [add_apply, Preadditive.add_comp, Finset.sum_add_distrib]
  zero_mul a := by
    ext x z
    rw [mul_apply_eq_sum _ _ x z ∅ fun y _ ↦ by rw [zero_apply, Limits.zero_comp]]
    simp
  mul_zero a := by
    ext x z
    rw [mul_apply_eq_sum _ _ x z ∅ fun y _ ↦ by rw [zero_apply, Limits.comp_zero]]
    simp
  mul_assoc a b c := by
    -- Both sides are `∑_y ∑_z a(x, y) ≫ b(y, z) ≫ c(z, w)`.
    ext x w
    rw [mul_apply_eq_sum _ _ x w (targets b) fun z hz ↦ by
        rw [apply_mul_eq_zero_of_notMem_targets hz, Limits.zero_comp],
      mul_apply_eq_sum_targets a]
    simp only [mul_apply_eq_sum_targets, mul_apply_eq_sum_targets b, Preadditive.sum_comp,
      Preadditive.comp_sum, Category.assoc]
    exact Finset.sum_comm

/-- A matrix unit times an element: `(single x y f * a)(x, z) = f ≫ a(y, z)`. -/
@[simp]
theorem single_mul_apply_same {x y : C} (f : x ⟶ y) (a : CategoryAlgebra C) (z : C) :
    (single x y f * a) (x, z) = f ≫ a (y, z) := by
  rw [mul_apply_eq_sum _ _ x z {y} fun y' hy' ↦ by
    rw [single_apply_of_ne (fun h ↦ hy' (Finset.mem_singleton.2 (Prod.ext_iff.1 h).2.symm)),
      Limits.zero_comp]]
  simp

theorem single_mul_apply_of_ne {x y x' : C} (h : x ≠ x') (f : x ⟶ y) (a : CategoryAlgebra C)
    (z : C) : (single x y f * a) (x', z) = 0 := by
  rw [mul_apply_eq_sum _ _ x' z ∅ fun y' _ ↦ by
    rw [single_apply_of_ne (by simp [h]), Limits.zero_comp]]
  simp

/-- An element times a matrix unit: `(a * single y z g)(x, z) = a(x, y) ≫ g`. -/
@[simp]
theorem mul_single_apply_same (a : CategoryAlgebra C) {y z : C} (g : y ⟶ z) (x : C) :
    (a * single y z g) (x, z) = a (x, y) ≫ g := by
  rw [mul_apply_eq_sum _ _ x z {y} fun y' hy' ↦ by
    rw [single_apply_of_ne (fun h ↦ hy' (Finset.mem_singleton.2 (Prod.ext_iff.1 h).1.symm)),
      Limits.comp_zero]]
  simp

theorem mul_single_apply_of_ne (a : CategoryAlgebra C) {y z z' : C} (h : z ≠ z') (g : y ⟶ z)
    (x : C) : (a * single y z g) (x, z') = 0 := by
  rw [mul_apply_eq_sum _ _ x z' ∅ fun y' _ ↦ by
    rw [single_apply_of_ne (by simp [h]), Limits.comp_zero]]
  simp

/-- Matrix units multiply by composition. -/
@[simp]
theorem single_mul_single_same {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    single x y f * single y z g = single x z (f ≫ g) := by
  ext x' z'
  by_cases hx : x = x'
  · subst hx
    by_cases hz : z = z'
    · subst hz
      simp
    · rw [mul_single_apply_of_ne _ hz, single_apply_of_ne (by simp [hz])]
  · rw [single_mul_apply_of_ne hx, single_apply_of_ne (by simp [hx])]

/-- The idempotent `e_x = single x x (𝟙 x)` fixes the matrix unit of `f : x ⟶ y` on the left. -/
theorem single_id_mul_single {x y : C} (f : x ⟶ y) :
    single x x (𝟙 x) * single x y f = single x y f := by
  rw [single_mul_single_same, Category.id_comp]

/-- Matrix units whose inner objects differ multiply to `0`. -/
theorem single_mul_single_of_ne {x y y' z : C} (h : y ≠ y') (f : x ⟶ y) (g : y' ⟶ z) :
    single x y f * single y' z g = 0 := by
  ext x' z'
  by_cases hx : x = x'
  · subst hx
    rw [single_mul_apply_same, single_apply_of_ne (fun h' ↦ h (Prod.ext_iff.1 h').1.symm),
      Limits.comp_zero, zero_apply]
  · rw [single_mul_apply_of_ne hx, zero_apply]

/-- The corner `e_x a e_y` of an element `a`, for the idempotents `e_x = single x x (𝟙 x)`, is
the matrix unit of its entry `a(x, y)`. -/
@[simp]
theorem single_id_mul_mul_single_id (a : CategoryAlgebra C) (x y : C) :
    single x x (𝟙 x) * a * single y y (𝟙 y) = single x y (a (x, y)) := by
  ext x' y'
  by_cases hy : y = y'
  · subst hy
    by_cases hx : x = x'
    · subst hx
      simp
    · rw [mul_single_apply_same, single_mul_apply_of_ne hx, Limits.zero_comp,
        single_apply_of_ne (by simp [hx])]
  · rw [mul_single_apply_of_ne _ hy, single_apply_of_ne (by simp [hy])]

/-- The identity `single x x (𝟙 x)` is an idempotent of the category algebra of any preadditive
category. These idempotents are pairwise orthogonal by
`TauCeti.CategoryAlgebra.single_mul_single_of_ne`. -/
theorem isIdempotentElem_single_id (x : C) : IsIdempotentElem (single x x (𝟙 x)) := by
  simp [IsIdempotentElem]

/-! ### The universal property -/

section Lift

variable {S : Type*} [NonUnitalNonAssocSemiring S]

open Classical in
/-- The additive map underlying `TauCeti.CategoryAlgebra.lift`. -/
private def liftAddHom (φ : ∀ x y : C, (x ⟶ y) →+ S) : CategoryAlgebra C →+ S :=
  DFinsupp.sumAddHom (β := fun p : C × C ↦ p.1 ⟶ p.2) fun p ↦ φ p.1 p.2

private theorem liftAddHom_single (φ : ∀ x y : C, (x ⟶ y) →+ S) {x y : C} (f : x ⟶ y) :
    liftAddHom φ (single x y f) = φ x y f := by
  classical
  exact DFinsupp.sumAddHom_single (β := fun p : C × C ↦ p.1 ⟶ p.2) (fun p ↦ φ p.1 p.2) (x, y) f

/-- **The universal property of the category algebra.** A family of additive maps
`φ x y : (x ⟶ y) →+ S` into a non-unital semiring that sends composites to products and products
of non-composable morphisms to `0` extends to a non-unital ring homomorphism out of the category
algebra, sending `single x y f` to `φ x y f` (`TauCeti.CategoryAlgebra.lift_single`); it is the
only one, by `TauCeti.CategoryAlgebra.nonUnitalRingHom_ext`. -/
def lift (φ : ∀ x y : C, (x ⟶ y) →+ S)
    (hcomp : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z), φ x z (f ≫ g) = φ x y f * φ y z g)
    (hzero : ∀ {x y y' z : C} (f : x ⟶ y) (g : y' ⟶ z), y ≠ y' → φ x y f * φ y' z g = 0) :
    CategoryAlgebra C →ₙ+* S where
  __ := liftAddHom φ
  map_mul' := by
    refine (AddMonoidHom.map_mul_iff (liftAddHom φ)).2 ?_
    ext x y f x' y' g
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.mul_apply, liftAddHom_single]
    by_cases h : y = x'
    · subst h
      rw [single_mul_single_same, liftAddHom_single, hcomp]
    · rw [single_mul_single_of_ne h, map_zero, hzero f g h]

@[simp]
theorem lift_single (φ : ∀ x y : C, (x ⟶ y) →+ S)
    (hcomp : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z), φ x z (f ≫ g) = φ x y f * φ y z g)
    (hzero : ∀ {x y y' z : C} (f : x ⟶ y) (g : y' ⟶ z), y ≠ y' → φ x y f * φ y' z g = 0)
    {x y : C} (f : x ⟶ y) : lift φ hcomp hzero (single x y f) = φ x y f :=
  liftAddHom_single φ f

/-- Two non-unital ring homomorphisms out of the category algebra agree once they agree on matrix
units. -/
@[ext]
theorem nonUnitalRingHom_ext {ψ₁ ψ₂ : CategoryAlgebra C →ₙ+* S}
    (h : ∀ (x y : C) (f : x ⟶ y), ψ₁ (single x y f) = ψ₂ (single x y f)) : ψ₁ = ψ₂ :=
  NonUnitalRingHom.toAddMonoidHom_injective <| addHom_ext fun x y ↦ AddMonoidHom.ext (h x y)

end Lift

/-! ### Scalars -/

section Linear

variable {R : Type*} [Semiring R] [Linear R C]

@[simp]
theorem smul_single (r : R) {x y : C} (f : x ⟶ y) : r • single x y f = single x y (r • f) := by
  classical
  exact (DFinsupp.single_smul (β := fun p : C × C ↦ p.1 ⟶ p.2) (i := (x, y)) r f).symm

instance : IsScalarTower R (CategoryAlgebra C) (CategoryAlgebra C) where
  smul_assoc r a b := by
    ext x z
    simp only [smul_eq_mul, smul_apply,
      mul_apply_eq_sum (r • a) b x z (targets a) fun y hy ↦ by
        rw [smul_apply, apply_eq_zero_of_notMem_targets hy, smul_zero, Limits.zero_comp],
      mul_apply_eq_sum_targets a, Linear.smul_comp, Finset.smul_sum]

instance : SMulCommClass R (CategoryAlgebra C) (CategoryAlgebra C) where
  smul_comm r a b := by
    ext x z
    simp only [smul_eq_mul, smul_apply, mul_apply_eq_sum_targets, Linear.comp_smul,
      Finset.smul_sum]

end Linear

/-! ### Local units -/

open Classical in
/-- Left multiplication by the sum of the identities in `s` keeps the rows indexed by `s`
and zeros the other rows. -/
theorem sum_single_id_mul_apply (s : Finset C) (a : CategoryAlgebra C) (x y : C) :
    ((∑ z ∈ s, single z z (𝟙 z)) * a) (x, y) = if x ∈ s then a (x, y) else 0 := by
  rw [Finset.sum_mul, finsetSum_apply, Finset.sum_eq_ite x]
  · simp
  · exact fun _ _ h ↦ single_mul_apply_of_ne h _ _ _

open Classical in
/-- Right multiplication by the sum of the identities in `s` keeps the columns indexed by `s`
and zeros the other columns. -/
theorem mul_sum_single_id_apply (a : CategoryAlgebra C) (s : Finset C) (x y : C) :
    (a * ∑ z ∈ s, single z z (𝟙 z)) (x, y) = if y ∈ s then a (x, y) else 0 := by
  rw [Finset.mul_sum, finsetSum_apply, Finset.sum_eq_ite y]
  · simp
  · exact fun _ _ h ↦ mul_single_apply_of_ne _ h _ _

/-- The sum of the identities of any finite set of objects is idempotent. -/
theorem isIdempotentElem_sum_single_id (s : Finset C) :
    IsIdempotentElem (∑ x ∈ s, single x x (𝟙 x)) := by
  rw [IsIdempotentElem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem x hx, (isIdempotentElem_single_id x).eq]
  exact fun _ _ h ↦ single_mul_single_of_ne h _ _

/-- Every finite subset of the category algebra has a common idempotent two-sided local unit
given by a finite sum of identities. -/
theorem exists_sum_single_id_forall_mul_eq_self (t : Finset (CategoryAlgebra C)) :
    ∃ s : Finset C,
      let e := ∑ x ∈ s, single x x (𝟙 x)
      IsIdempotentElem e ∧ ∀ a ∈ t, e * a = a ∧ a * e = a := by
  classical
  let s := t.biUnion fun a ↦ sources a ∪ targets a
  refine ⟨s, isIdempotentElem_sum_single_id s, fun a ha ↦ ?_⟩
  have hs : sources a ∪ targets a ⊆ s := Finset.subset_biUnion_of_mem _ ha
  constructor
  · ext x y
    rw [sum_single_id_mul_apply, ite_eq_left_iff]
    exact fun hx ↦ (apply_eq_zero_of_notMem_sources fun h ↦
      hx (Finset.union_subset_left hs h)).symm
  · ext x y
    rw [mul_sum_single_id_apply, ite_eq_left_iff]
    exact fun hy ↦ (apply_eq_zero_of_notMem_targets fun h ↦
      hy (Finset.union_subset_right hs h)).symm

/-! ### The unit for finitely many objects -/

section Finite

variable [Finite C]

/-- The unit `1 = ∑_x 𝟙 x` of the category algebra of a category with finitely many objects. -/
instance : One (CategoryAlgebra C) where
  one := ∑ᶠ x, single x x (𝟙 x)

omit [Finite C] in
/-- The unit of the category algebra is the sum of the idempotents `single x x (𝟙 x)`. -/
theorem one_eq_sum [Fintype C] : (1 : CategoryAlgebra C) = ∑ x, single x x (𝟙 x) :=
  finsum_eq_sum_of_fintype _

@[simp]
theorem one_apply_eq (x : C) : (1 : CategoryAlgebra C) (x, x) = 𝟙 x := by
  have := Fintype.ofFinite C
  rw [one_eq_sum, finsetSum_apply, Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
    fun y _ hy ↦ single_apply_of_ne (by simpa using hy) _, single_apply_same]

theorem one_apply_ne {x y : C} (h : x ≠ y) : (1 : CategoryAlgebra C) (x, y) = 0 := by
  have := Fintype.ofFinite C
  rw [one_eq_sum, finsetSum_apply]
  exact Finset.sum_eq_zero fun z _ ↦ single_apply_of_ne (fun h' ↦ h (by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
    rfl)) _

/-- The entries of the unit: the identity morphisms on the diagonal, transported along the
equality of objects, and `0` elsewhere. -/
theorem one_apply [DecidableEq C] (x y : C) :
    (1 : CategoryAlgebra C) (x, y) = if h : x = y then eqToHom h else 0 := by
  split_ifs with h
  · subst h
    simp
  · exact one_apply_ne h

instance : Ring (CategoryAlgebra C) where
  one_mul a := by
    have := Fintype.ofFinite C
    ext x y
    simp only [one_eq_sum, sum_single_id_mul_apply, Finset.mem_univ, ↓reduceIte]
  mul_one a := by
    have := Fintype.ofFinite C
    ext x y
    simp only [one_eq_sum, mul_sum_single_id_apply, Finset.mem_univ, ↓reduceIte]
  natCast n := n • (1 : CategoryAlgebra C)
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast n := n • (1 : CategoryAlgebra C)
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc n := negSucc_zsmul _ n

@[simp]
theorem natCast_apply (n : ℕ) (x y : C) :
    (n : CategoryAlgebra C) (x, y) = n • (1 : CategoryAlgebra C) (x, y) :=
  (rfl)

@[simp]
theorem intCast_apply (n : ℤ) (x y : C) :
    (n : CategoryAlgebra C) (x, y) = n • (1 : CategoryAlgebra C) (x, y) :=
  (rfl)

/-- The identities `single x x (𝟙 x)` form a family of orthogonal idempotents of the category
algebra. Mathlib's `OrthogonalIdempotents` is stated in a unital semiring, hence `[Finite C]`
here; for any `C`, see `TauCeti.CategoryAlgebra.isIdempotentElem_single_id` and
`TauCeti.CategoryAlgebra.single_mul_single_of_ne`. -/
theorem orthogonalIdempotents_single_id :
    OrthogonalIdempotents fun x : C ↦ single x x (𝟙 x) where
  idem := isIdempotentElem_single_id
  ortho _ _ h := single_mul_single_of_ne h _ _

/-- The identities `single x x (𝟙 x)` form a complete family of orthogonal idempotents of the
category algebra of a category with finitely many objects. -/
theorem completeOrthogonalIdempotents_single_id [Fintype C] :
    CompleteOrthogonalIdempotents fun x : C ↦ single x x (𝟙 x) where
  toOrthogonalIdempotents := orthogonalIdempotents_single_id
  complete := one_eq_sum.symm

/-- For an `R`-linear category with finitely many objects, the category algebra is an
`R`-algebra, with `algebraMap R (CategoryAlgebra C) r = r • 1`
(`Algebra.algebraMap_eq_smul_one`). -/
instance {R : Type*} [CommSemiring R] [Linear R C] : Algebra R (CategoryAlgebra C) :=
  .ofModule smul_mul_assoc mul_smul_comm

end Finite

/-! ### The opposite category -/

section Opposite

open Opposite

/-- A morphism `f : x ⟶ y` of `Cᵒᵖ` gives the matrix unit of `f.unop` in the opposite ring. -/
private def opSingle (x y : Cᵒᵖ) : (x ⟶ y) →+ (CategoryAlgebra C)ᵐᵒᵖ where
  toFun f := MulOpposite.op (single y.unop x.unop f.unop)
  map_zero' := by simp
  map_add' f g := by simp

private theorem opSingle_comp {x y z : Cᵒᵖ} (f : x ⟶ y) (g : y ⟶ z) :
    opSingle x z (f ≫ g) = opSingle x y f * opSingle y z g := by
  simp [opSingle, ← MulOpposite.op_mul]

private theorem opSingle_mul_eq_zero {x y y' z : Cᵒᵖ} (f : x ⟶ y) (g : y' ⟶ z) (h : y ≠ y') :
    opSingle x y f * opSingle y' z g = 0 := by
  simp [opSingle, ← MulOpposite.op_mul, single_mul_single_of_ne (Ne.symm (unop_injective.ne h))]

/-- A morphism `f : x ⟶ y` of `C` gives the matrix unit of `f.op` in the opposite ring of the
category algebra of `Cᵒᵖ`. -/
private def unopSingle (x y : C) : (x ⟶ y) →+ (CategoryAlgebra Cᵒᵖ)ᵐᵒᵖ where
  toFun f := MulOpposite.op (single (op y) (op x) f.op)
  map_zero' := by simp
  map_add' f g := by simp

private theorem unopSingle_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    unopSingle x z (f ≫ g) = unopSingle x y f * unopSingle y z g := by
  simp [unopSingle, ← MulOpposite.op_mul]

private theorem unopSingle_mul_eq_zero {x y y' z : C} (f : x ⟶ y) (g : y' ⟶ z) (h : y ≠ y') :
    unopSingle x y f * unopSingle y' z g = 0 := by
  simp [unopSingle, ← MulOpposite.op_mul, single_mul_single_of_ne (Ne.symm (op_injective.ne h))]

/-- The non-unital ring homomorphism `CategoryAlgebra Cᵒᵖ → (CategoryAlgebra C)ᵐᵒᵖ` underlying
`TauCeti.CategoryAlgebra.opRingEquiv`. -/
private def opNonUnitalRingHom : CategoryAlgebra Cᵒᵖ →ₙ+* (CategoryAlgebra C)ᵐᵒᵖ :=
  lift opSingle opSingle_comp opSingle_mul_eq_zero

/-- The non-unital ring homomorphism `CategoryAlgebra C → (CategoryAlgebra Cᵒᵖ)ᵐᵒᵖ` underlying
the inverse of `TauCeti.CategoryAlgebra.opRingEquiv`. -/
private def unopNonUnitalRingHom : CategoryAlgebra C →ₙ+* (CategoryAlgebra Cᵒᵖ)ᵐᵒᵖ :=
  lift unopSingle unopSingle_comp unopSingle_mul_eq_zero

private theorem opNonUnitalRingHom_single {x y : Cᵒᵖ} (f : x ⟶ y) :
    opNonUnitalRingHom (single x y f) = MulOpposite.op (single y.unop x.unop f.unop) := by
  unfold opNonUnitalRingHom
  exact lift_single opSingle opSingle_comp opSingle_mul_eq_zero f

private theorem unopNonUnitalRingHom_single {x y : C} (f : x ⟶ y) :
    unopNonUnitalRingHom (single x y f) = MulOpposite.op (single (op y) (op x) f.op) := by
  unfold unopNonUnitalRingHom
  exact lift_single unopSingle unopSingle_comp unopSingle_mul_eq_zero f

variable (C) in
/-- The category algebra of the opposite category is the opposite ring of the category algebra:
the matrix unit of `f : x ⟶ y` in `Cᵒᵖ` corresponds to that of `f.unop : y.unop ⟶ x.unop` in `C`
(`TauCeti.CategoryAlgebra.opRingEquiv_single`). -/
def opRingEquiv : CategoryAlgebra Cᵒᵖ ≃+* (CategoryAlgebra C)ᵐᵒᵖ where
  toFun := opNonUnitalRingHom
  invFun b := (unopNonUnitalRingHom b.unop).unop
  left_inv a := by
    induction a using induction_on with
    | h0 => simp
    | hsingle x y f => simp [opNonUnitalRingHom_single, unopNonUnitalRingHom_single]
    | hadd a b ha hb => simp [ha, hb]
  right_inv b := by
    induction b using MulOpposite.rec' with | _ b => ?_
    induction b using induction_on with
    | h0 => simp
    | hsingle x y f => simp [opNonUnitalRingHom_single, unopNonUnitalRingHom_single]
    | hadd a b ha hb =>
      simp only [MulOpposite.op_add, MulOpposite.unop_add, map_add] at ha hb ⊢
      rw [ha, hb]
  map_mul' := map_mul opNonUnitalRingHom
  map_add' := map_add opNonUnitalRingHom

@[simp]
theorem opRingEquiv_single {x y : Cᵒᵖ} (f : x ⟶ y) :
    opRingEquiv C (single x y f) = MulOpposite.op (single y.unop x.unop f.unop) :=
  opNonUnitalRingHom_single f

@[simp]
theorem opRingEquiv_symm_op_single {x y : C} (f : x ⟶ y) :
    (opRingEquiv C).symm (MulOpposite.op (single x y f)) = single (op y) (op x) f.op := by
  simp [RingEquiv.symm_apply_eq]

end Opposite

end CategoryAlgebra

open CategoryAlgebra MulOpposite

/-- The category algebra of the one-object category `SingleObj Aᵐᵒᵖ` of a ring `A`, in which
`f ≫ g = op (unop f * unop g)`, is `A`: an element corresponds to its single entry. -/
def categoryAlgebraSingleObjRingEquiv (A : Type u) [Ring A] :
    CategoryAlgebra (SingleObj Aᵐᵒᵖ) ≃+* A where
  toFun a := unop (a (SingleObj.star Aᵐᵒᵖ, SingleObj.star Aᵐᵒᵖ))
  invFun r := single (SingleObj.star Aᵐᵒᵖ) (SingleObj.star Aᵐᵒᵖ) (op r)
  left_inv a := by
    ext x y
    obtain rfl : x = SingleObj.star Aᵐᵒᵖ := Subsingleton.elim _ _
    obtain rfl : y = SingleObj.star Aᵐᵒᵖ := Subsingleton.elim _ _
    simp
  right_inv r := by simp
  map_mul' a b := by
    rw [mul_apply_eq_sum _ _ _ _ {SingleObj.star Aᵐᵒᵖ} fun y hy ↦
      (hy (Finset.mem_singleton.2 (Subsingleton.elim _ _))).elim]
    simp only [Finset.sum_singleton, SingleObj.comp_as_mul]
    exact unop_mul _ _
  map_add' a b := by
    rw [CategoryAlgebra.add_apply]
    exact unop_add _ _

@[simp]
theorem categoryAlgebraSingleObjRingEquiv_apply (A : Type u) [Ring A]
    (a : CategoryAlgebra (SingleObj Aᵐᵒᵖ)) :
    categoryAlgebraSingleObjRingEquiv A a =
      unop (a (SingleObj.star Aᵐᵒᵖ, SingleObj.star Aᵐᵒᵖ)) :=
  (rfl)

@[simp]
theorem categoryAlgebraSingleObjRingEquiv_symm_apply (A : Type u) [Ring A] (r : A) :
    (categoryAlgebraSingleObjRingEquiv A).symm r =
      single (SingleObj.star Aᵐᵒᵖ) (SingleObj.star Aᵐᵒᵖ) (op r) :=
  (rfl)

end TauCeti
