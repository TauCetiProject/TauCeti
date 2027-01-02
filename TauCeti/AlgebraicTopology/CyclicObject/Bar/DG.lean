/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.MonObj
public import TauCeti.AlgebraicTopology.CyclicObject.Total
public import TauCeti.Algebra.Homology.Embedding.Regrade
public import TauCeti.Algebra.Homology.Monoidal.Braiding

/-!
# The cyclic bar construction of a differential graded algebra

Let `C` be a symmetric monoidal preadditive category such as the category of modules over a
commutative ring `k`. A monoid object `A` of the category `CochainComplex C ℤ` is a differential
graded algebra. Its *cyclic DG bar construction* is the cyclic object of complexes

```text
[n] ↦ A^{⊗ (n + 1)},
```

that is, the cyclic bar construction `TauCeti.monObjCyclicBar` in the symmetric monoidal category of
cochain complexes. Its structure maps are those of the cyclic bar construction of an algebra, with
the signs of the Koszul rule: the symmetry of `CochainComplex C ℤ` exchanges homogeneous elements
of degrees `p` and `q` with the sign `(-1) ^ (p * q)`. So on `n + 1` homogeneous elements

```text
t(a₀ ⊗ ⋯ ⊗ aₙ) = (-1) ^ (|aₙ| * (|a₀| + ⋯ + |aₙ₋₁|)) aₙ ⊗ a₀ ⊗ ⋯ ⊗ aₙ₋₁,
```

which is `TauCeti.ιTensorObj_tensorPowSuccIso_hom_tensorPowShiftIso_inv`, and the last face is `t`
followed by the multiplication of the first two factors. The additional sign `(-1) ^ n` of the
cyclic operator in Connes' complexes is not part of the cyclic object; it is introduced by
`TauCeti.PrecyclicObject.cyclicOperator`.

Mixed complexes in Tau Ceti have a homological underlying complex. We therefore regard the terms
of the cyclic DG bar construction as chain complexes, with `A^{⊗ (n + 1)}` in homological degree
`q` being its part of cohomological degree `-q`. The direct-sum totalization
`TauCeti.CyclicObject.totalMixedComplex` is then a mixed complex `TauCeti.dgHochschildMixedComplex`.
Its underlying complex is the *Hochschild complex* of the DG algebra, with differential
`b + (-1) ^ n d` on `A^{⊗ (n + 1)}`, where `b` is the Hochschild boundary and `d` the internal
differential, and its second differential is Connes' operator. No flatness is assumed. Derived
Hochschild chains are computed by this complex if the tensor powers of `A` compute the derived ones,
for example if `A` is K-flat.

## Main definitions

* `TauCeti.dgCyclicBar A`: the cyclic DG bar construction, a cyclic object of chain complexes;
  `TauCeti.dgCyclicBarFunctor` is its functoriality in `A`.
* `TauCeti.dgHochschildMixedComplex A`: its total mixed complex;
  `TauCeti.dgHochschildMixedComplexFunctor` is its functoriality in `A`.

## Main results

* `TauCeti.ιTensorObj_tensorPowSuccIso_hom_tensorPowShiftIso_inv`: the Koszul sign of the cyclic
  operator.
* `TauCeti.dgCyclicBar_obj_X`, `TauCeti.dgCyclicBar_obj_d`: the terms and the internal differential.
* `TauCeti.dgCyclicBar_δ`, `TauCeti.dgCyclicBar_σ`, `TauCeti.dgCyclicBar_t`: the structure maps. In
  homological degree `q` they are the components in degree `-q` of those of
  `TauCeti.monObjCyclicBar A`, by `ChainComplex.cochainComplexEquivalence_inverse_map_f`.

## References

* B. Keller, *Invariance and localization for cyclic homology of DG algebras*, J. Pure Appl.
  Algebra 123 (1998), 223–273.
* J.-L. Loday, *Cyclic homology*, 2nd ed., Grundlehren der mathematischen Wissenschaften 301,
  Springer, 1998, §5.3.
-/

public section

open CategoryTheory MonoidalCategory MonObj Limits

namespace TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasZeroObject C] [SymmetricCategory C]
  [∀ (X Y : GradedObject ℤ C), GradedObject.HasTensor X Y]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ (W X Y Z : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt W X Y Z]

/-- **The Koszul sign of the cyclic operator.** The cyclic operator of the cyclic DG bar
construction is the inverse of the cyclic shift `tensorPowShiftIso A n`. On the summand of
`A^{⊗ n} ⊗ A` of bidegree `(p, q)`, it exchanges the two factors with the sign `(-1) ^ (p * q)`. -/
@[reassoc]
lemma ιTensorObj_tensorPowSuccIso_hom_tensorPowShiftIso_inv (A : CochainComplex C ℤ) (n : ℕ)
    (p q j : ℤ) (h : p + q = j) :
    HomologicalComplex.ιTensorObj (tensorPow A n) A p q j h ≫ (tensorPowSuccIso A n).hom.f j ≫
        (tensorPowShiftIso A n).inv.f j =
      (p * q).negOnePow • ((β_ ((tensorPow A n).X p) (A.X q)).hom ≫
        HomologicalComplex.ιTensorObj A (tensorPow A n) q p j ((add_comm q p).trans h)) := by
  have e : (tensorPowSuccIso A n).hom ≫ (tensorPowShiftIso A n).inv =
      (β_ (tensorPow A n) A).hom := by
    rw [tensorPowShiftIso_inv, Iso.hom_inv_id_assoc,
      SymmetricCategory.braiding_swap_eq_inv_braiding]
  rw [← HomologicalComplex.comp_f, e, braiding_eq_tensorBraiding]
  simpa only [ComplexShape.σ_up_ℤ] using
    HomologicalComplex.ιTensorObj_tensorBraiding_hom_f (tensorPow A n) A p q j h

/-- **The cyclic DG bar construction** of a DG algebra `A`, a monoid object in cochain complexes:
the cyclic object of chain complexes with `n`-simplices the tensor power `A^{⊗ (n + 1)}`, of which
the part of homological degree `q` is that of cohomological degree `-q`. -/
-- The body is exposed so that the structure maps below can be stated between tensor powers.
@[expose]
noncomputable def dgCyclicBar (A : CochainComplex C ℤ) [MonObj A] :
    CyclicObject (ChainComplex C ℤ) :=
  ((ConnesCyclicObject.toCyclicObject _).obj (monObjCyclicBar A)).map
    (ChainComplex.cochainComplexEquivalence C).inverse

section StructureMaps

variable (A : CochainComplex C ℤ) [MonObj A]

/-- The terms of the cyclic DG bar construction. -/
@[simp]
lemma dgCyclicBar_obj_X (n : SimplexCategoryᵒᵖ) (q : ℤ) :
    ((dgCyclicBar A).toSimplicial.obj n).X q = (tensorPow A (n.unop.len + 1)).X (-q) :=
  rfl

/-- The internal differential of the cyclic DG bar construction is that of the tensor powers
of `A`. -/
@[simp]
lemma dgCyclicBar_obj_d (n : SimplexCategoryᵒᵖ) (i j : ℤ) :
    ((dgCyclicBar A).toSimplicial.obj n).d i j = (tensorPow A (n.unop.len + 1)).d (-i) (-j) :=
  -- The simplices of `X.map F` are the images under `F` of those of `X` by definition.
  ChainComplex.cochainComplexEquivalence_inverse_obj_d (tensorPow A (n.unop.len + 1)) i j

/-- The faces of the cyclic DG bar construction are those of `monObjCyclicBar A`, for which see
`monObjCyclicBar.map_δ_zero`, `monObjCyclicBar.map_δ_succ` and `monObjCyclicBar.map_δ_last`. -/
@[simp]
lemma dgCyclicBar_δ {n : ℕ} (i : Fin (n + 2)) : (dgCyclicBar A).toSimplicial.δ i =
    (ChainComplex.cochainComplexEquivalence C).inverse.map
      ((monObjCyclicBar A).map (CyclicCategory.fromSimplex.map (SimplexCategory.δ i)).op) :=
  -- The simplicial object underlying `X.map F` is `X.toSimplicial ⋙ F` by definition.
  congrArg (ChainComplex.cochainComplexEquivalence C).inverse.map
    (ConnesCyclicObject.toCyclicObject_obj_toSimplicial_δ (monObjCyclicBar A) i)

/-- The degeneracies of the cyclic DG bar construction are those of `monObjCyclicBar A`, for which
see `monObjCyclicBar.map_σ_zero` and `monObjCyclicBar.map_σ_succ`. -/
@[simp]
lemma dgCyclicBar_σ {n : ℕ} (i : Fin (n + 1)) : (dgCyclicBar A).toSimplicial.σ i =
    (ChainComplex.cochainComplexEquivalence C).inverse.map
      ((monObjCyclicBar A).map (CyclicCategory.fromSimplex.map (SimplexCategory.σ i)).op) :=
  -- The simplicial object underlying `X.map F` is `X.toSimplicial ⋙ F` by definition.
  congrArg (ChainComplex.cochainComplexEquivalence C).inverse.map
    (ConnesCyclicObject.toCyclicObject_obj_toSimplicial_σ (monObjCyclicBar A) i)

/-- The cyclic operator of the cyclic DG bar construction moves the last factor to the front, with
the sign given by `ιTensorObj_tensorPowSuccIso_hom_tensorPowShiftIso_inv`. -/
@[simp]
lemma dgCyclicBar_t (n : ℕ) : ((dgCyclicBar A).t n).asHom =
    (ChainComplex.cochainComplexEquivalence C).inverse.map (tensorPowShiftIso A n).inv :=
  -- The cyclic operator of `X.map F` is the image under `F` of that of `X` by definition.
  congrArg (ChainComplex.cochainComplexEquivalence C).inverse.map (monObjCyclicBar.map_τ A)

end StructureMaps

variable (C) in
/-- The cyclic DG bar construction, as a functor on DG algebras. -/
@[expose]
noncomputable def dgCyclicBarFunctor :
    Mon (CochainComplex C ℤ) ⥤ CyclicObject (ChainComplex C ℤ) :=
  monObjCyclicBarFunctor _ ⋙ ConnesCyclicObject.toCyclicObject _ ⋙
    (CyclicObject.whiskering _ _).obj (ChainComplex.cochainComplexEquivalence C).inverse

@[simp]
lemma dgCyclicBarFunctor_obj (A : Mon (CochainComplex C ℤ)) :
    (dgCyclicBarFunctor C).obj A = dgCyclicBar A.X :=
  rfl

/-- A homomorphism of DG algebras is applied to every factor. -/
@[simp]
lemma dgCyclicBarFunctor_map_app {A B : Mon (CochainComplex C ℤ)} (f : A ⟶ B)
    (n : SimplexCategoryᵒᵖ) : ((dgCyclicBarFunctor C).map f).toSimplicial.app n =
      (ChainComplex.cochainComplexEquivalence C).inverse.map
        (tensorPowMap f.hom (n.unop.len + 1)) :=
  -- The functors composed in `dgCyclicBarFunctor` evaluate by definition.
  congrArg (ChainComplex.cochainComplexEquivalence C).inverse.map
    (monObjCyclicBarMap_app f.hom (CyclicCategory.fromSimplex.op.obj n))

/-- **The Hochschild mixed complex of a DG algebra** `A`: the direct-sum totalization of the cyclic
DG bar construction. In homological degree `m` it is the direct sum of the parts of cohomological
degree `-q` of `A^{⊗ (n + 1)}` over `n + q = m`. -/
noncomputable abbrev dgHochschildMixedComplex (A : CochainComplex C ℤ) [MonObj A]
    [HomologicalComplex₂.HasTotal (dgCyclicBar A).mixedComplex.complex (ComplexShape.down ℤ)] :
    MixedComplex C :=
  (dgCyclicBar A).totalMixedComplex

variable (C) in
/-- The Hochschild mixed complex, as a functor on DG algebras. -/
@[expose]
noncomputable def dgHochschildMixedComplexFunctor
    [∀ K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ),
      K.HasTotal (ComplexShape.down ℤ)] :
    Mon (CochainComplex C ℤ) ⥤ MixedComplex C :=
  dgCyclicBarFunctor C ⋙ CyclicObject.totalMixedComplexFunctor C

@[simp]
lemma dgHochschildMixedComplexFunctor_obj
    [∀ K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ),
      K.HasTotal (ComplexShape.down ℤ)] (A : Mon (CochainComplex C ℤ)) :
    (dgHochschildMixedComplexFunctor C).obj A = dgHochschildMixedComplex A.X :=
  rfl

@[simp]
lemma dgHochschildMixedComplexFunctor_map
    [∀ K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ),
      K.HasTotal (ComplexShape.down ℤ)] {A B : Mon (CochainComplex C ℤ)} (f : A ⟶ B) :
    (dgHochschildMixedComplexFunctor C).map f =
      CyclicObject.totalMixedComplexMap ((dgCyclicBarFunctor C).map f) :=
  rfl

end TauCeti
