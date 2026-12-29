/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.PointsSubgroup
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.LinearAlgebra.Matrix.Congruence

/-!
# The subgroup scheme of `GLₙ` preserving a constant matrix

For a commutative ring `R`, a natural number `n`, and a **constant** matrix
`C : Matrix (Fin n) (Fin n) R`, the entries of the matrix relation

```text
X C Xᵀ - C
```

— `X` the localized generic matrix of `GL n`, `C` read in the coordinate Hopf algebra through
the structure morphism — generate a Hopf ideal in the coordinate Hopf algebra of `GL n`. Its
quotient represents the closed subgroup scheme of `GL n` preserving `C`. On every commutative
`R`-algebra `A`, its points are the invertible matrices `M` with `M C Mᵀ = C`. This is the row
convention of Mathlib's `Matrix.symplecticGroup`; the column convention `Mᵀ C M = C` defines the
same group for `C = 1` and `C = Jₘ`, but not for a general `C`.

Nothing is assumed of `C`: it is an arbitrary square matrix over the base, not required to be
invertible, symmetric, alternating, or nondegenerate, and the construction includes `n = 0` and
the zero ring. The classical families are the specializations at a constant form:
`TauCeti.Orthogonal` takes `C = 1` and `TauCeti.Symplectic` takes `C = Jₘ`, each adding its own
identification of the points with the corresponding matrix group. This file supplies everything
those specializations share: the relation matrix, the Hopf ideal with its three closure
conditions, the quotient, the group scheme with its closed immersion into `GLₙ`, and the
ambient membership criterion `M C Mᵀ = C`; local finite type comes from the generic
`CommHopfAlgCat.locallyOfFiniteType_quotientSpec` instance, which applies to the
reducible `groupScheme` directly.

The three Hopf-ideal closure conditions are proved by matrix algebra rather than coordinate by
coordinate. Writing `f := X C Xᵀ - C` for the matrix of generators and mapping it entrywise
through the relevant algebra morphisms — each of which fixes `C`, being an `R`-algebra
morphism:

* the counit sends `X` to the identity matrix, so it sends `f` to `1 C 1ᵀ - C = 0`;
* the comultiplication sends `X` to `Y Z`, where `Y` and `Z` are the two tensor inclusions of
  `X`, and

  ```text
  (Y Z) C (Y Z)ᵀ - C = Y (Z C Zᵀ - C) Yᵀ + (Y C Yᵀ - C),
  ```

  whose two summands are the right and left tensor inclusions of `f` framed by matrices, so
  every entry lies in the right or left tensor ideal;
* the antipode sends `X` to its inverse matrix, and

  ```text
  X⁻¹ C (X⁻¹)ᵀ - C = -(X⁻¹ (X C Xᵀ - C) (X⁻¹)ᵀ),
  ```

  so every entry of the antipode image is a combination of the generators.

That each identity holds for an arbitrary constant `C` is what makes the classical examples
specializations rather than separate constructions: no step inverts `C`, transposes it, or uses
a relation between `C` and `Cᵀ`.

## Main declarations

* `TauCeti.ConstantForm.formRelation`: the form relation `X C Xᵀ - C` of a matrix `X` over any
  `R`-algebra, with `span_formRelation_le_ker_iff` saying when an algebra morphism kills it,
  and `mul_mul_transpose_mul_inv_eq_one`: if `x C xᵀ = C` and `C` has unit determinant, then
  `C xᵀ C⁻¹` is a right inverse of `x`.
* `TauCeti.ConstantForm.relationMatrix`: the matrix of defining relations `X C Xᵀ - C`.
* `TauCeti.ConstantForm.definingHopfIdeal_toIdeal_le_ker_iff`: a coordinate morphism kills the
  defining ideal exactly when its generic matrix `X` satisfies `X C Xᵀ = C`.
* `TauCeti.ConstantForm.definingHopfIdeal`: the Hopf ideal its entries generate, finitely
  generated as an ideal by `definingHopfIdeal_toIdeal_fg`.
* `TauCeti.ConstantForm.coordinateHopfAlgebra` and `TauCeti.ConstantForm.coordinateMap`: the
  quotient coordinate Hopf algebra and the quotient morphism onto it.
* `TauCeti.ConstantForm.groupScheme` and `TauCeti.ConstantForm.inclusion`: the subgroup scheme
  preserving `C` and its closed immersion into the general linear group scheme — the generic
  `GeneralLinear.hopfIdealInclusion` at the defining Hopf ideal — with `groupScheme_def` and
  `inclusion_def` exposing the quotient-spectrum presentations.
* `TauCeti.ConstantForm.mem_definingPointsSubgroup_iff`: an ambient point is cut out exactly
  when its matrix `M` satisfies `M C Mᵀ = C`.
* `TauCeti.ConstantForm.mem_range_mapDomain_coordinateMap_iff`: a point of `GLₙ` comes from the
  subgroup exactly when its matrix preserves `C`.
* `TauCeti.ConstantForm.hopfIdealPointsSubgroup_definingHopfIdeal`: the matrix subgroup cut out
  by the defining Hopf ideal is `TauCeti.ConstantForm.pointsSubgroup` of `C` read in `A`.
* `TauCeti.ConstantForm.mul_mul_transpose_of_mem_hopfIdealPointsSubgroup`: every matrix point of
  a subgroup cut out by a Hopf ideal containing the form relations satisfies `M C Mᵀ = C`.

## References

* J. S. Milne, *Algebraic Groups* (2017), 2.10, the group-valued functor
  `R ↦ {A ∈ GLₙ(R) | AᵗCA = C}` (in the column convention).
* W. C. Waterhouse, *Introduction to Affine Group Schemes* (1979), Chapter 1, for such groups
  as representable functors on commutative rings.
* The Stacks Project, [Tag 022W](https://stacks.math.columbia.edu/tag/022W), for the ambient
  general linear group scheme.

The matrix form of the closure computations is standard, and the framing identities above are
not adapted from either reference. The proofs generalize those for `TauCeti.Symplectic`
(`C = Jₘ`) and `TauCeti.Orthogonal` (`C = 1`), which specialize this file.
-/

public section

open CategoryTheory Matrix WithConv

namespace TauCeti.ConstantForm

universe u w

variable (R : Type u) [CommRing R] (n : ℕ)

/-! ### The defining relation matrix -/

variable (C : Matrix (Fin n) (Fin n) R)

section FormRelation

variable {R n} {A : Type*} [Ring A] [Algebra R A]

/-- **The form relation** `X C Xᵀ - C` of a square matrix `X` over an `R`-algebra, with the
constant matrix `C` read through the structure map. Its entries vanish exactly when `X`
preserves `C`. -/
noncomputable def formRelation (X : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  X * C.map (algebraMap R A) * Xᵀ - C.map (algebraMap R A)

/-- The form relation of `X` is `X C Xᵀ - C`. -/
theorem formRelation_def (X : Matrix (Fin n) (Fin n) A) :
    formRelation C X = X * C.map (algebraMap R A) * Xᵀ - C.map (algebraMap R A) := by
  rw [formRelation]

/-- Mapping a form relation through an algebra morphism gives the form relation of the image:
the matrix maps entrywise, and the constant form maps to the constant form. -/
@[simp] theorem formRelation_map {T : Type*} [Ring T] [Algebra R T]
    (X : Matrix (Fin n) (Fin n) A) (phi : A →ₐ[R] T) :
    (formRelation C X).map phi = formRelation C (X.map phi) := by
  rw [formRelation, formRelation, Matrix.map_sub, Matrix.map_mul, Matrix.map_mul,
    Matrix.map_map_algebraMap, Matrix.transpose_map]
  exact fun a b => map_sub phi a b

/-- An algebra morphism kills the entries of the form relation of `X` exactly when the image of
`X` preserves `C`. -/
theorem span_formRelation_le_ker_iff {T : Type*} [Ring T] [Algebra R T]
    (X : Matrix (Fin n) (Fin n) A) (phi : A →ₐ[R] T) :
    Ideal.span (Set.range fun ij : Fin n × Fin n => formRelation C X ij.1 ij.2) ≤
        RingHom.ker (phi : A →+* T) ↔
      X.map phi * C.map (algebraMap R T) * (X.map phi)ᵀ = C.map (algebraMap R T) := by
  rw [Ideal.span_le, ← sub_eq_zero, ← formRelation_def, ← formRelation_map]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ h ⟨(i, j), rfl⟩, ?_⟩
  rintro h _ ⟨ij, rfl⟩
  exact congrFun (congrFun h ij.1) ij.2

variable {C} in
/-- If `x C xᵀ = C` for a matrix `C` with unit determinant, then `C xᵀ C⁻¹` is a right inverse
of `x`. -/
theorem mul_mul_transpose_mul_inv_eq_one (hC : IsUnit C.det) {x : Matrix (Fin n) (Fin n) A}
    (hx : x * C.map (algebraMap R A) * xᵀ = C.map (algebraMap R A)) :
    x * (C.map (algebraMap R A) * xᵀ * C⁻¹.map (algebraMap R A)) = 1 := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hx, ← Matrix.map_mul,
    Matrix.mul_nonsing_inv C hC, Matrix.map_one _ (map_zero _) (map_one _)]

end FormRelation

/-- **The matrix of defining relations** of the subgroup scheme preserving `C`:
`X C Xᵀ - C` over the coordinate Hopf algebra of `GL n`. -/
noncomputable def relationMatrix :
    Matrix (Fin n) (Fin n) (GeneralLinear.coordinateHopfAlgebra R n) :=
  formRelation C (GeneralLinear.genericMatrix R n)

/-- The relation matrix is the constant form transported by the generic matrix, minus the
form: `X C Xᵀ - C`. -/
theorem relationMatrix_def :
    relationMatrix R n C =
      GeneralLinear.genericMatrix R n *
          C.map (algebraMap R (GeneralLinear.coordinateHopfAlgebra R n)) *
          (GeneralLinear.genericMatrix R n)ᵀ -
        C.map (algebraMap R (GeneralLinear.coordinateHopfAlgebra R n)) := by
  rw [relationMatrix, formRelation_def]

/-- The set of defining relations: the entries of the relation matrix. -/
noncomputable def relationSet : Set (GeneralLinear.coordinateHopfAlgebra R n) :=
  Set.range fun ij : Fin n × Fin n => relationMatrix R n C ij.1 ij.2

/-- Every entry of the relation matrix is a defining relation. -/
theorem relationMatrix_mem_relationSet (i j : Fin n) :
    relationMatrix R n C i j ∈ relationSet R n C :=
  ⟨(i, j), rfl⟩

/-- An element is a defining relation exactly when it is an entry of the relation matrix. -/
@[simp] theorem mem_relationSet_iff {x : GeneralLinear.coordinateHopfAlgebra R n} :
    x ∈ relationSet R n C ↔ ∃ i j, relationMatrix R n C i j = x :=
  Set.mem_range.trans Prod.exists

/-- Mapping the relation matrix through an algebra morphism gives the relation of the images:
the generic matrix maps entrywise, and the constant form maps to the constant form. -/
@[simp] theorem relationMatrix_map {T : Type*} [Ring T] [Algebra R T]
    (phi : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] T) :
    (relationMatrix R n C).map phi =
      (GeneralLinear.genericMatrix R n).map phi * C.map (algebraMap R T) *
          ((GeneralLinear.genericMatrix R n).map phi)ᵀ -
        C.map (algebraMap R T) := by
  rw [relationMatrix, formRelation_map, formRelation_def]

/-! ### The three Hopf-ideal closure conditions -/

/-- The counit vanishes on every defining relation. -/
private theorem counit_relationMatrix (i j : Fin n) :
    Coalgebra.counit (R := R) (relationMatrix R n C i j) = 0 := by
  have h := congrFun (congrFun (relationMatrix_map R n C
    (Bialgebra.counitAlgHom R (GeneralLinear.coordinateHopfAlgebra R n))) i) j
  rw [Matrix.map_apply, Bialgebra.counitAlgHom_apply] at h
  rw [h, GeneralLinear.map_counit_genericMatrix, Algebra.algebraMap_self, RingHom.coe_id,
    Matrix.map_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self,
    Matrix.zero_apply]

/-- The comultiplication of the relation matrix decomposes as a right-tensor-framed copy of the
relations plus the left tensor inclusion of the relations. -/
private theorem relationMatrix_map_comul :
    (relationMatrix R n C).map
        (Bialgebra.comulAlgHom R (GeneralLinear.coordinateHopfAlgebra R n)) =
      (GeneralLinear.genericMatrix R n).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)) *
          (relationMatrix R n C).map (Algebra.TensorProduct.includeRight (R := R)) *
          ((GeneralLinear.genericMatrix R n).map
            (Algebra.TensorProduct.includeLeft (R := R) (S := R)))ᵀ +
        (relationMatrix R n C).map
          (Algebra.TensorProduct.includeLeft (R := R) (S := R)) := by
  rw [relationMatrix_map R n C, relationMatrix_map R n C, relationMatrix_map R n C,
    GeneralLinear.map_comul_genericMatrix, Matrix.transpose_mul]
  conv_rhs => rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]
  simp only [Matrix.mul_assoc]

/-- The comultiplication of every defining relation lies in the sum of the left and right tensor
ideals of the span of the relations. -/
private theorem comul_relationMatrix_mem (i j : Fin n) :
    Coalgebra.comul (R := R) (relationMatrix R n C i j) ∈
      Ideal.leftTensorIdeal (R := R)
          (B := GeneralLinear.coordinateHopfAlgebra R n)
          (Ideal.span (relationSet R n C)) ⊔
        Ideal.rightTensorIdeal (R := R)
          (A := GeneralLinear.coordinateHopfAlgebra R n)
          (Ideal.span (relationSet R n C)) := by
  have h := congrFun (congrFun (relationMatrix_map_comul R n C) i) j
  rw [Matrix.map_apply, Bialgebra.comulAlgHom_apply] at h
  rw [h, Matrix.add_apply]
  refine Ideal.add_mem _ (Ideal.mem_sup_right ?_) (Ideal.mem_sup_left ?_)
  · refine Matrix.mul_mul_apply_mem (fun k l => ?_) _ _ i j
    rw [Matrix.map_apply]
    exact Ideal.includeRight_mem_rightTensorIdeal (R := R)
      (A := GeneralLinear.coordinateHopfAlgebra R n)
      (Ideal.subset_span (relationMatrix_mem_relationSet R n C k l))
  · rw [Matrix.map_apply]
    exact Ideal.includeLeft_mem_leftTensorIdeal (R := R)
      (B := GeneralLinear.coordinateHopfAlgebra R n)
      (Ideal.subset_span (relationMatrix_mem_relationSet R n C i j))

/-- The antipode image of the relation matrix is the negative of the relation matrix framed by
the inverse matrix: `X⁻¹ C (X⁻¹)ᵀ - C = -(X⁻¹ (X C Xᵀ - C) (X⁻¹)ᵀ)`. -/
private theorem relationMatrix_map_antipode :
    (relationMatrix R n C).map
        (HopfAlgebra.antipodeAlgHom (R := R)
          (A := GeneralLinear.coordinateHopfAlgebra R n)) =
      -((GeneralLinear.genericMatrix R n)⁻¹ * relationMatrix R n C *
        ((GeneralLinear.genericMatrix R n)⁻¹)ᵀ) := by
  have hkey : (GeneralLinear.genericMatrix R n)⁻¹ * relationMatrix R n C *
      ((GeneralLinear.genericMatrix R n)⁻¹)ᵀ =
      C.map (algebraMap R (GeneralLinear.coordinateHopfAlgebra R n)) -
        (GeneralLinear.genericMatrix R n)⁻¹ *
          C.map (algebraMap R (GeneralLinear.coordinateHopfAlgebra R n)) *
          ((GeneralLinear.genericMatrix R n)⁻¹)ᵀ := by
    have h := GeneralLinear.isUnit_det_genericMatrix R n
    rw [relationMatrix_def, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ h,
      Matrix.transpose_one, Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ h]
  rw [relationMatrix_map R n C, GeneralLinear.map_antipode_genericMatrix, hkey, neg_sub]

/-- The antipode carries every defining relation into the span of the relations. -/
private theorem antipode_relationMatrix_mem (i j : Fin n) :
    HopfAlgebra.antipode R (relationMatrix R n C i j) ∈ Ideal.span (relationSet R n C) := by
  have h := congrFun (congrFun (relationMatrix_map_antipode R n C) i) j
  rw [Matrix.map_apply, HopfAlgebra.antipodeAlgHom_apply] at h
  rw [h, Matrix.neg_apply]
  exact neg_mem (Matrix.mul_mul_apply_mem
    (fun k l => Ideal.subset_span (relationMatrix_mem_relationSet R n C k l)) _ _ i j)

/-! ### The defining Hopf ideal and quotient -/

/-- **The Hopf ideal preserving `C`**: the ideal of the coordinate Hopf algebra of `GL n`
generated by the entries of `X C Xᵀ - C`, with the three closure conditions extended from the
generators across the span. -/
noncomputable def definingHopfIdeal :
    HopfIdeal R (GeneralLinear.coordinateHopfAlgebra R n) :=
  HopfIdeal.ofSpan (relationSet R n C)
    (fun x hx => by
      obtain ⟨ij, rfl⟩ := hx
      exact comul_relationMatrix_mem R n C ij.1 ij.2)
    (fun x hx => by
      obtain ⟨ij, rfl⟩ := hx
      exact counit_relationMatrix R n C ij.1 ij.2)
    (fun x hx => by
      obtain ⟨ij, rfl⟩ := hx
      exact antipode_relationMatrix_mem R n C ij.1 ij.2)

/-- The underlying ideal of the defining Hopf ideal is the span of the defining relations. -/
@[simp]
theorem definingHopfIdeal_toIdeal :
    (definingHopfIdeal R n C).toIdeal = Ideal.span (relationSet R n C) := by
  rw [definingHopfIdeal, HopfIdeal.ofSpan_toIdeal]

/-- The defining Hopf ideal is finitely generated: it is spanned by the finitely many entries of
the relation matrix. -/
theorem definingHopfIdeal_toIdeal_fg : (definingHopfIdeal R n C).toIdeal.FG := by
  rw [definingHopfIdeal_toIdeal]
  exact Submodule.fg_span (Set.finite_range _)

/-- **A coordinate morphism kills the defining ideal exactly when its generic matrix `X`
satisfies `X C Xᵀ = C`.** This is the criterion by which a subgroup of `GL n` given by generating
morphisms is shown to lie in the subgroup scheme preserving `C`: it suffices to evaluate the form
relation on the generic matrix of each generator. -/
@[simp↓]
theorem definingHopfIdeal_toIdeal_le_ker_iff {T : Type*} [Ring T] [Algebra R T]
    (phi : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] T) :
    (definingHopfIdeal R n C).toIdeal ≤ RingHom.ker (phi : _ →+* T) ↔
      (GeneralLinear.genericMatrix R n).map phi * C.map (algebraMap R T) *
          ((GeneralLinear.genericMatrix R n).map phi)ᵀ = C.map (algebraMap R T) := by
  rw [definingHopfIdeal_toIdeal, relationSet, relationMatrix]
  exact span_formRelation_le_ker_iff C _ phi

/-- The coordinate Hopf algebra of the subgroup scheme of `GL n` preserving `C`. -/
noncomputable abbrev coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra R n)
    (definingHopfIdeal R n C)

/-- The quotient coordinate morphism from `O(GL n)` to the coordinate Hopf algebra of the
subgroup scheme preserving `C`. -/
noncomputable def coordinateMap :
    GeneralLinear.coordinateHopfAlgebra R n ⟶ coordinateHopfAlgebra R n C :=
  CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R n)
    (definingHopfIdeal R n C)

/-- The coordinate map is the canonical quotient morphism by the defining Hopf ideal. -/
theorem coordinateMap_def :
    coordinateMap R n C =
      CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R n)
        (definingHopfIdeal R n C) := by
  unfold coordinateMap
  rfl

/-- The coordinate morphism is surjective. -/
theorem coordinateMap_surjective : Function.Surjective (coordinateMap R n C).hom := by
  rw [coordinateMap_def]
  exact CommHopfAlgCat.mkQuotient_surjective _ _

/-- The coordinate morphism sends an ambient coordinate to its quotient class. -/
-- Not `@[simp]`: its left-hand side subsumes that of the `@[simp]` elimination lemma
-- `coordinateMap_relationMatrix`, and the raw quotient-class form is not the normal form —
-- the named morphism is. All uses are explicit `rw`.
theorem coordinateMap_apply (h : GeneralLinear.coordinateHopfAlgebra R n) :
    (coordinateMap R n C).hom h =
      Ideal.Quotient.mkₐ R (definingHopfIdeal R n C).toIdeal h := by
  unfold coordinateMap
  exact CommHopfAlgCat.mkQuotient_apply
    (GeneralLinear.coordinateHopfAlgebra R n) (definingHopfIdeal R n C) h

/-- Every defining relation vanishes in the quotient coordinate Hopf algebra. -/
@[simp]
theorem coordinateMap_relationMatrix (i j : Fin n) :
    (coordinateMap R n C).hom (relationMatrix R n C i j) = 0 := by
  rw [coordinateMap_def]
  exact (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr
    (HopfIdeal.mem_toIdeal.mp (definingHopfIdeal_toIdeal R n C ▸
      Ideal.subset_span (relationMatrix_mem_relationSet R n C i j)))

/-- The generic matrix of the subgroup scheme, the image of the generic matrix of `GLₙ`,
preserves `C`. -/
theorem map_genericMatrix_coordinateMap_mul_mul_transpose :
    (GeneralLinear.genericMatrix R n).map (coordinateMap R n C).hom *
        C.map (algebraMap R (coordinateHopfAlgebra R n C)) *
        ((GeneralLinear.genericMatrix R n).map (coordinateMap R n C).hom)ᵀ =
      C.map (algebraMap R (coordinateHopfAlgebra R n C)) := by
  have h := relationMatrix_map R n C (coordinateMap R n C).hom.toAlgHom
  rw [BialgHom.coe_toAlgHom] at h
  rw [← sub_eq_zero, ← h]
  ext i j
  exact coordinateMap_relationMatrix R n C i j

/-! ### The group scheme and its closed immersion -/

/-- The subgroup scheme of `GL n` preserving `C`. -/
noncomputable abbrev groupScheme :=
  CommHopfAlgCat.quotientSpec (GeneralLinear.coordinateHopfAlgebra R n)
    (definingHopfIdeal R n C)

/-- The subgroup scheme preserving `C` is the quotient spectrum of its coordinate Hopf
algebra. -/
theorem groupScheme_def :
    groupScheme R n C =
      CommHopfAlgCat.quotientSpec (GeneralLinear.coordinateHopfAlgebra R n)
        (definingHopfIdeal R n C) :=
  rfl

/-- The closed-subgroup inclusion into the named general linear group scheme: the generic
Hopf-ideal closed immersion `GeneralLinear.hopfIdealInclusion` at the defining Hopf ideal. -/
noncomputable def inclusion : groupScheme R n C ⟶ GeneralLinear.groupScheme R n :=
  GeneralLinear.hopfIdealInclusion R n (definingHopfIdeal R n C)

/-- The inclusion is the generic Hopf-ideal closed immersion at the defining Hopf ideal. -/
theorem inclusion_def :
    inclusion R n C = GeneralLinear.hopfIdealInclusion R n (definingHopfIdeal R n C) := by
  unfold inclusion
  rfl

/-- The constant-form inclusion expressed through the quotient-spectrum presentations of its
source and the ambient general linear group. -/
theorem inclusion_eq_eqToHom_comp_hopfSpec_map :
    inclusion R n C =
      eqToHom (groupScheme_def R n C) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (coordinateMap R n C).op ≫
        eqToHom (GeneralLinear.groupScheme_def R n).symm := by
  rw [inclusion_def, GeneralLinear.hopfIdealInclusion_def,
    CommHopfAlgCat.quotientSpecι_def, coordinateMap_def]
  simp only [eqToHom_refl, Category.id_comp]

/-- The inclusion into the named general linear group scheme is a closed immersion. -/
instance isClosedImmersion_inclusion :
    AlgebraicGeometry.IsClosedImmersion (inclusion R n C).hom.hom.left := by
  rw [inclusion_def]
  infer_instance

/-- The quotient coordinate Hopf algebra, bundled with its finite-type property. -/
noncomputable def finiteTypeCoordinateHopfAlgebra : FiniteTypeCommHopfAlgCat R :=
  FiniteTypeCommHopfAlgCat.quotient
    -- Not `GeneralLinear.finiteTypeCoordinateHopfAlgebra`: its body is not exposed, so its
    -- underlying object matches the coordinate Hopf algebra only propositionally here, and the
    -- defining Hopf ideal would not typecheck against it. The bundle is rebuilt with the
    -- object definitionally in place.
    (⟨GeneralLinear.coordinateHopfAlgebra R n,
      inferInstanceAs (Algebra.FiniteType R (GeneralLinear.coordinateHopfAlgebra R n))⟩ :
      FiniteTypeCommHopfAlgCat R)
    (definingHopfIdeal R n C)

/-- The finite-type package has the quotient coordinate Hopf algebra as its underlying
object. -/
@[simp]
theorem finiteTypeCoordinateHopfAlgebra_obj :
    (finiteTypeCoordinateHopfAlgebra R n C).obj = coordinateHopfAlgebra R n C := by
  rw [finiteTypeCoordinateHopfAlgebra]

/-! ### Algebra-valued points -/

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

/-- Mapping a point along the quotient coordinate morphism gives its ambient general-linear
point. `CommHopfAlgCat.quotientPointsHom` is by definition the points map induced by the
quotient morphism, so this is `coordinateMap_def` read on points; it is stated here to glue
the two applied forms at a value algebra. -/
-- Not `@[simp]`: `CommHopfAlgCat.Hom.mapPointsFunctor_app_apply` already rewrites the left-hand
-- side to its composition form before this lemma could apply.
theorem mapPointsFunctor_coordinateMap_app
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C)
      (CommAlgCat.of R A)) :
    (CommHopfAlgCat.Hom.mapPointsFunctor (coordinateMap R n C)).app (CommAlgCat.of R A) f =
      CommHopfAlgCat.quotientPointsHom
        (GeneralLinear.coordinateHopfAlgebra R n) (definingHopfIdeal R n C)
        (CommAlgCat.of R A) f := by
  apply WithConv.ext
  rfl

/-- **The ambient membership criterion**: an ambient point belongs to the subgroup cut out by
the defining Hopf ideal exactly when its matrix `M` satisfies `M C Mᵀ = C`.

This is the criterion the classical specializations consume: `TauCeti.Orthogonal` restates it
as membership in `Matrix.orthogonalGroup` (the `simp` normal form there), while
`TauCeti.Symplectic` uses it internally to build its points identification. It is deliberately
not a `simp` lemma — the orthogonal restatement is the normal form a user wants on that side,
and the symplectic side rewrites with it explicitly. -/
theorem mem_definingPointsSubgroup_iff
    (g : HopfAlgebra.points (R := R)
      (H := GeneralLinear.coordinateHopfAlgebra R n) (CommAlgCat.of R A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup
        (GeneralLinear.coordinateHopfAlgebra R n) (definingHopfIdeal R n C)
        (CommAlgCat.of R A) ↔
      (GeneralLinear.pointsMulEquiv n g : Matrix (Fin n) (Fin n) A) * C.map (algebraMap R A) *
          (GeneralLinear.pointsMulEquiv n g : Matrix (Fin n) (Fin n) A)ᵀ =
        C.map (algebraMap R A) := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff, GeneralLinear.pointsMulEquiv_apply]
  have hg : (GeneralLinear.genericMatrix R n).map g.ofConv =
      (GeneralLinear.pointToGeneralLinear n g : Matrix (Fin n) (Fin n) A) :=
    GeneralLinear.map_genericMatrix_eq_coe_pointToGeneralLinear n g.ofConv
  rw [← hg]
  exact definingHopfIdeal_toIdeal_le_ker_iff R n C g.ofConv

/-- A point of `GLₙ` comes from a point of the subgroup preserving `C` exactly when its matrix
preserves `C` read in the value algebra. -/
theorem mem_range_mapDomain_coordinateMap_iff
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] A)) :
    g ∈ (BialgHom.mapDomain (A := A) (coordinateMap R n C).hom).range ↔
      GeneralLinear.pointsMulEquiv n g ∈ pointsSubgroup (C.map (algebraMap R A)) := by
  rw [coordinateMap_def, ← SetLike.mem_coe, MonoidHom.coe_range,
    CommHopfAlgCat.range_mapDomain_mkQuotient, SetLike.mem_coe, mem_pointsSubgroup_iff]
  exact mem_definingPointsSubgroup_iff R n C g

variable (A) in
/-- **The matrix points of the constant-form group scheme**: the subgroup of `GLₙ(A)` cut out by
the defining Hopf ideal is the group `ConstantForm.pointsSubgroup` of matrices preserving `C`
read in `A`. -/
theorem hopfIdealPointsSubgroup_definingHopfIdeal :
    GeneralLinear.hopfIdealPointsSubgroup n (definingHopfIdeal R n C) A =
      pointsSubgroup (C.map (algebraMap R A)) := by
  ext g
  have h := mem_definingPointsSubgroup_iff R n C ((GeneralLinear.pointsMulEquiv (R := R) n).symm g)
  rw [MulEquiv.apply_symm_apply, CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at h
  rw [GeneralLinear.mem_hopfIdealPointsSubgroup_iff, h, mem_pointsSubgroup_iff]

variable {R n C} in
/-- **Every matrix point of a subgroup cut out by a Hopf ideal containing the form relations
preserves the form**: `g C gᵀ = C`. This is the criterion through which a carrier whose defining
Hopf ideal contains `definingHopfIdeal R n C` shows that all its points preserve `C`. -/
theorem mul_mul_transpose_of_mem_hopfIdealPointsSubgroup
    {I : HopfIdeal R (GeneralLinear.coordinateHopfAlgebra R n)} (hI : definingHopfIdeal R n C ≤ I)
    {g : Matrix.GeneralLinearGroup (Fin n) A}
    (hg : g ∈ GeneralLinear.hopfIdealPointsSubgroup n I A) :
    (g : Matrix (Fin n) (Fin n) A) * C.map (algebraMap R A) * (g : Matrix (Fin n) (Fin n) A)ᵀ =
      C.map (algebraMap R A) := by
  have h := GeneralLinear.hopfIdealPointsSubgroup_le_of_le n hI A hg
  rw [GeneralLinear.mem_hopfIdealPointsSubgroup_iff] at h
  have hmem : (GeneralLinear.pointsMulEquiv (R := R) n).symm g ∈
      CommHopfAlgCat.quotientPointsSubgroup (GeneralLinear.coordinateHopfAlgebra R n)
        (definingHopfIdeal R n C) (CommAlgCat.of R A) :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr h
  rw [mem_definingPointsSubgroup_iff, MulEquiv.apply_symm_apply] at hmem
  exact hmem

end Points

end TauCeti.ConstantForm
