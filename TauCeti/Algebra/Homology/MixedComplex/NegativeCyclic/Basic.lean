/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.Algebra.Homology.MixedComplex.Basic

/-!
# The negative cyclic complex of a mixed complex

For a mixed complex `(M, b, B)` and a formal variable `u` of homological degree `-2`, the
negative cyclic complex is `CC⁻(M) = (M⟦u⟧, b + u B)`: its term in degree `n` is the product
`∏_{i ≥ 0} M_{n + 2 i}`, the coefficient of `u ^ i` lying in `M_{n + 2 i}`. On a family
`(x_i)_i` the differential has `u ^ i`-coefficient `b x_i + B x_{i - 1}` (and `b x_0` for
`i = 0`). It squares to zero because `b² = 0`, `b B + B b = 0` and `B² = 0`. Its homology is the
negative cyclic homology `HC⁻_n(M)`.

The totalisation is a product, not a direct sum: for the mixed complex with `M_n = k` in every
degree and `b = B = 0`, the degree-zero term is `∏_{i ≥ 0} k`, which contains the family with
every coefficient `1`. A morphism of mixed complexes acts coefficientwise, since it commutes with
`b` and `B`; this makes `CC⁻` a functor.

The `(b, u B)` bicomplex is not a double complex in Mathlib's sense (its operators anticommute,
and the column of `u ^ i` is `M` shifted by `2 i`), so the product total complex
`HomologicalComplex₂.totalProduct` is not used; the product is formed directly in each degree.

## Main definitions

* `TauCeti.MixedComplex.negativeCyclic`: the negative cyclic complex `CC⁻(M)`, a chain complex
  indexed by `ℤ`, in a preadditive category with products indexed by `ℕ`.
* `TauCeti.MixedComplex.negativeCyclicπ`: the coefficient of `u ^ i`, the projection
  `CC⁻(M)_n ⟶ M_{n + 2 i}`.
* `TauCeti.MixedComplex.negativeCyclicLift`: the morphism into `CC⁻(M)_n` with given
  coefficients.
* `TauCeti.MixedComplex.negativeCyclicιZero`: the inclusion `M_n ⟶ CC⁻(M)_n` of the
  `u ^ 0`-coefficient.
* `TauCeti.MixedComplex.negativeCyclicMap`: the chain map induced by a morphism of mixed
  complexes.
* `TauCeti.MixedComplex.negativeCyclicFunctor`: `CC⁻` as a functor to chain complexes.

## Main results

* `TauCeti.MixedComplex.negativeCyclic_d_π_zero`,
  `TauCeti.MixedComplex.negativeCyclic_d_π_succ`: the coefficients of the differential.
* `TauCeti.MixedComplex.negativeCyclic_d_eq_zero`: the differential vanishes if `b = B = 0`.
* `TauCeti.MixedComplex.negativeCyclicMap_f_π`: the coefficients of an induced map.
* `TauCeti.MixedComplex.isZero_negativeCyclic_X`: `CC⁻(M)_n` vanishes when its coefficients do.
* `TauCeti.MixedComplex.negativeCyclic_ext`, `TauCeti.MixedComplex.exists_negativeCyclicπ_eq`: in
  a concrete category whose forgetful functor preserves products indexed by `ℕ`, an element of
  `CC⁻(M)_n` is determined by its coefficients, and every family of coefficients occurs.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984), Definition, p. 568.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, p. 4.
-/

@[expose] public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable [HasProductsOfShape ℕ C] (M : MixedComplex C)

/-- The term `∏_{i ≥ 0} M_{n + 2 i}` of the negative cyclic complex in degree `n`. -/
noncomputable abbrev negativeCyclicX (n : ℤ) : C :=
  ∏ᶜ fun i : ℕ ↦ M.complex.X (n + 2 * i)

/-- The `u ^ i`-coefficient of the differential `b + u B` from degree `n` to degree `m`:
`b x_0` for `i = 0` and `b x_i + B x_{i - 1}` for `i ≥ 1`. -/
noncomputable def negativeCyclicDCoeff (n m : ℤ) :
    (i : ℕ) → (M.negativeCyclicX n ⟶ M.complex.X (m + 2 * i))
  | 0 => Pi.π _ 0 ≫ M.complex.d _ _
  | i + 1 => Pi.π _ (i + 1) ≫ M.complex.d _ _ + Pi.π _ i ≫ M.B _ _

/-- The **negative cyclic complex** `CC⁻(M) = (M⟦u⟧, b + u B)` of a mixed complex, with `u` of
degree `-2`: the product totalisation `∏_{i ≥ 0} M_{n + 2 i}` in degree `n` (Loday and Quillen,
Definition, p. 568). -/
noncomputable def negativeCyclic : ChainComplex C ℤ where
  X := M.negativeCyclicX
  d n m := Pi.lift (M.negativeCyclicDCoeff n m)
  shape n m h := by
    simp only [ComplexShape.down_Rel] at h
    refine Pi.hom_ext _ _ fun i ↦ ?_
    rcases i with _ | i <;>
      simp (disch := (try simp only [ComplexShape.down_Rel]); omega)
        [negativeCyclicDCoeff, M.shape_B]
  d_comp_d' n m l hnm hml := by
    simp only [ComplexShape.down_Rel] at hnm hml
    subst hnm hml
    refine Pi.hom_ext _ _ fun i ↦ ?_
    rcases i with _ | _ | i <;>
      simp only [negativeCyclicDCoeff, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Preadditive.comp_add,
        Preadditive.add_comp, Category.assoc, HomologicalComplex.d_comp_d, B_B, comp_zero,
        zero_comp, zero_add, add_zero]
    all_goals
      rw [← Preadditive.comp_add, add_comm (M.B _ _ ≫ _), M.d_B_add_B_d_of_eq ?_ ?_ ?_,
        comp_zero] <;> omega

/-- The term of `CC⁻(M)` in degree `n` is `∏_{i ≥ 0} M_{n + 2 i}`. -/
lemma negativeCyclic_X (n : ℤ) :
    M.negativeCyclic.X n = ∏ᶜ fun i : ℕ ↦ M.complex.X (n + 2 * i) :=
  (rfl)

/-- The coefficient of `u ^ i` in degree `n`, the projection `CC⁻(M)_n ⟶ M_{n + 2 i}`. -/
noncomputable def negativeCyclicπ (n : ℤ) (i : ℕ) :
    M.negativeCyclic.X n ⟶ M.complex.X (n + 2 * i) :=
  Pi.π (fun i : ℕ ↦ M.complex.X (n + 2 * i)) i

/-- The morphism into `CC⁻(M)_n` with the coefficients `c`. -/
noncomputable def negativeCyclicLift (n : ℤ) {Z : C} (c : ∀ i : ℕ, Z ⟶ M.complex.X (n + 2 * i)) :
    Z ⟶ M.negativeCyclic.X n :=
  Pi.lift c

/-- The coefficients of `negativeCyclicLift n c` are the given ones. -/
@[reassoc (attr := simp)]
lemma negativeCyclicLift_π (n : ℤ) {Z : C} (c : ∀ i : ℕ, Z ⟶ M.complex.X (n + 2 * i)) (i : ℕ) :
    M.negativeCyclicLift n c ≫ M.negativeCyclicπ n i = c i :=
  Pi.lift_comp_π c i

/-- Two morphisms into `CC⁻(M)_n` with the same coefficients are equal. -/
@[ext]
lemma negativeCyclic_hom_ext {n : ℤ} {Z : C} {f g : Z ⟶ M.negativeCyclic.X n}
    (h : ∀ i, f ≫ M.negativeCyclicπ n i = g ≫ M.negativeCyclicπ n i) : f = g :=
  Pi.hom_ext _ _ h

/-- `CC⁻(M)_n = ∏_{i ≥ 0} M_{n + 2 i}` vanishes when each of its coefficients does. -/
lemma isZero_negativeCyclic_X {n : ℤ} (h : ∀ i : ℕ, IsZero (M.complex.X (n + 2 * i))) :
    IsZero (M.negativeCyclic.X n) :=
  (IsZero.iff_id_eq_zero _).2 (M.negativeCyclic_hom_ext fun i ↦ (h i).eq_of_tgt _ _)

/-- The `u ^ 0`-coefficient of the differential of `CC⁻(M)` is `b x_0`. -/
@[simp, reassoc, elementwise (attr := simp)]
lemma negativeCyclic_d_π_zero (n m : ℤ) :
    M.negativeCyclic.d n m ≫ M.negativeCyclicπ m 0 = M.negativeCyclicπ n 0 ≫ M.complex.d _ _ :=
  Pi.lift_comp_π _ _

/-- The `u ^ (i + 1)`-coefficient of the differential of `CC⁻(M)` is `b x_{i + 1} + B x_i`. -/
@[simp, reassoc]
lemma negativeCyclic_d_π_succ (n m : ℤ) (i : ℕ) :
    M.negativeCyclic.d n m ≫ M.negativeCyclicπ m (i + 1) =
      M.negativeCyclicπ n (i + 1) ≫ M.complex.d _ _ + M.negativeCyclicπ n i ≫ M.B _ _ :=
  Pi.lift_comp_π _ _

/-- If `b = B = 0`, the differential of `CC⁻(M)` vanishes. -/
lemma negativeCyclic_d_eq_zero (hb : ∀ i j, M.complex.d i j = 0) (hB : ∀ i j, M.B i j = 0)
    (n m : ℤ) : M.negativeCyclic.d n m = 0 :=
  M.negativeCyclic_hom_ext fun i ↦ by cases i <;> simp [hb, hB]

/-- Transporting along an equality of degrees commutes with taking coefficients. -/
@[reassoc (attr := simp)]
lemma XIsoOfEq_hom_negativeCyclicπ {n n' : ℤ} (h : n = n') (i : ℕ) :
    (M.negativeCyclic.XIsoOfEq h).hom ≫ M.negativeCyclicπ n' i =
      M.negativeCyclicπ n i ≫ (M.complex.XIsoOfEq (by omega)).hom := by
  subst h
  simp

/-- The inclusion `M_n ⟶ CC⁻(M)_n` of the `u ^ 0`-coefficient: the family with `u ^ 0`-coefficient
the given element and all other coefficients zero. -/
noncomputable def negativeCyclicιZero (n : ℤ) : M.complex.X n ⟶ M.negativeCyclic.X n :=
  M.negativeCyclicLift _ fun i ↦ match i with
    | 0 => (M.complex.XIsoOfEq (by simp)).hom
    | _ + 1 => 0

/-- The `u ^ 0`-coefficient of `negativeCyclicιZero` is the identity. -/
@[reassoc (attr := simp)]
lemma negativeCyclicιZero_π_zero (n : ℤ) :
    M.negativeCyclicιZero n ≫ M.negativeCyclicπ n 0 = (M.complex.XIsoOfEq (by simp)).hom :=
  M.negativeCyclicLift_π _ _ _

/-- The coefficients of `negativeCyclicιZero` at `u ^ (i + 1)` vanish. -/
@[reassoc (attr := simp)]
lemma negativeCyclicιZero_π_succ (n : ℤ) (i : ℕ) :
    M.negativeCyclicιZero n ≫ M.negativeCyclicπ n (i + 1) = 0 :=
  M.negativeCyclicLift_π _ _ _

/-- Transporting along an equality of degrees commutes with the inclusion of the
`u ^ 0`-coefficient. -/
@[reassoc]
lemma negativeCyclicιZero_XIsoOfEq_hom {n n' : ℤ} (h : n = n') :
    M.negativeCyclicιZero n ≫ (M.negativeCyclic.XIsoOfEq h).hom =
      (M.complex.XIsoOfEq h).hom ≫ M.negativeCyclicιZero n' := by
  subst h
  simp

section Elements

variable {FC : C → C → Type*} {CC : C → Type v} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory.{v} C FC] [PreservesLimitsOfShape (Discrete ℕ) (CategoryTheory.forget C)]

/-- In a concrete category whose forgetful functor preserves products indexed by `ℕ`, two
elements of `CC⁻(M)_n` with the same coefficients are equal. -/
@[ext]
lemma negativeCyclic_ext {n : ℤ} {x y : ToType (M.negativeCyclic.X n)}
    (h : ∀ i, M.negativeCyclicπ n i x = M.negativeCyclicπ n i y) : x = y :=
  (Concrete.productEquiv fun i : ℕ ↦ M.complex.X (n + 2 * i)).injective <| funext fun i ↦
    (Concrete.productEquiv_apply_apply _ x i).trans
      ((h i).trans (Concrete.productEquiv_apply_apply _ y i).symm)

/-- In a concrete category whose forgetful functor preserves products indexed by `ℕ`, every
family of coefficients is that of an element of `CC⁻(M)_n`. -/
lemma exists_negativeCyclicπ_eq {n : ℤ} (c : ∀ i : ℕ, ToType (M.complex.X (n + 2 * i))) :
    ∃ x : ToType (M.negativeCyclic.X n), ∀ i, M.negativeCyclicπ n i x = c i :=
  ⟨(Concrete.productEquiv fun i : ℕ ↦ M.complex.X (n + 2 * i)).symm c,
    Concrete.productEquiv_symm_apply_π _ c⟩

end Elements

variable {M} {N P : MixedComplex C}

/-- The chain map `CC⁻(M) ⟶ CC⁻(N)` induced by a morphism of mixed complexes, acting on each
coefficient. -/
noncomputable def negativeCyclicMap (f : M ⟶ N) : M.negativeCyclic ⟶ N.negativeCyclic where
  f n := Limits.Pi.map fun i : ℕ ↦ f.hom.f (n + 2 * i)
  comm' n m _ := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    rcases i with _ | i
    · simp [negativeCyclic, negativeCyclicDCoeff]
    · simp [negativeCyclic, negativeCyclicDCoeff, Preadditive.add_comp, Preadditive.comp_add]

/-- The coefficients of the chain map induced by a morphism of mixed complexes. -/
@[simp, reassoc, elementwise (attr := simp)]
lemma negativeCyclicMap_f_π (f : M ⟶ N) (n : ℤ) (i : ℕ) :
    (negativeCyclicMap f).f n ≫ N.negativeCyclicπ n i =
      M.negativeCyclicπ n i ≫ f.hom.f (n + 2 * i) :=
  Limits.Pi.map_π (fun i : ℕ ↦ f.hom.f (n + 2 * i)) i

/-- The identity of a mixed complex induces the identity of `CC⁻`. -/
@[simp]
lemma negativeCyclicMap_id : negativeCyclicMap (𝟙 M) = 𝟙 M.negativeCyclic := by
  ext n : 1
  simp only [negativeCyclicMap, id_hom, HomologicalComplex.id_f]
  exact Limits.Pi.map_id

/-- `CC⁻` takes composites of morphisms of mixed complexes to composites. -/
@[simp]
lemma negativeCyclicMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    negativeCyclicMap (f ≫ g) = negativeCyclicMap f ≫ negativeCyclicMap g := by
  ext n : 1
  simp only [negativeCyclicMap, comp_hom, HomologicalComplex.comp_f]
  exact (Limits.Pi.map_comp_map _ _).symm

variable (C) in
/-- The negative cyclic complex as a functor from mixed complexes to chain complexes. -/
@[simps]
noncomputable def negativeCyclicFunctor : MixedComplex C ⥤ ChainComplex C ℤ where
  obj M := M.negativeCyclic
  map f := negativeCyclicMap f

end MixedComplex

end TauCeti
