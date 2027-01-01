/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.QuotientKernel
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Similitude
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Representability
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.LinearAlgebra.Matrix.Congruence

/-!
# Similitudes of a constant form commuting with constant matrices

For a commutative ring `R`, a matrix `C : Matrix (Fin n) (Fin n) R` and a set `S` of matrices of
the same size, the *equivariant similitude group scheme* is the closed subgroup scheme of
`GLₙ × 𝔾_m` of pairs `(g, r)` with

```text
gᵀ C g = r C   and   g s = s g for every s ∈ S.
```

This is the matrix form of the group of automorphisms of a finite free module which commute with
a family of operators and multiply a bilinear form by a scalar. The column convention `gᵀ C g` is
the one satisfied by the matrix of an automorphism acting on column vectors, with `C` the Gram
matrix of the form. It differs from the row convention `g C gᵀ` of
`TauCeti.ConstantFormSimilitude`, and for a degenerate `C` the two groups are not related by
inversion of `C`.

Nothing is assumed of `C` or `S`, and the base ring need not be a field. The multiplier `r` is
part of the data: it is not determined by `g` when `C` vanishes in the value algebra. The
construction uses the pointwise criterion
`TauCeti.HopfIdeal.ofIdealOfPointsSubgroup`: the defining equations generate a Hopf ideal because
their solutions form a group in every value algebra.

## Main declarations

* `TauCeti.EquivariantSimilitude.pointsSubgroup`: the pairs `(g, r)` over a commutative algebra.
* `TauCeti.EquivariantSimilitude.formRelation` and `TauCeti.EquivariantSimilitude.commRelation`:
  the matrices of the defining equations, with their images under algebra maps.
* `TauCeti.EquivariantSimilitude.definingHopfIdeal`: the Hopf ideal of the defining equations,
  with `span_relationSet_le_ker_iff` and monotonicity in `S`.
* `TauCeti.EquivariantSimilitude.coordinateHopfAlgebra`, `TauCeti.EquivariantSimilitude.groupScheme`
  and `TauCeti.EquivariantSimilitude.inclusion`: the affine group scheme and its closed immersion
  into `GLₙ × 𝔾_m`.
* `TauCeti.EquivariantSimilitude.coordinateMap`: the quotient coordinate morphism, in whose target
  the defining equations hold (`coordinateMap_formRelation`, `coordinateMap_commRelation`).
* `TauCeti.EquivariantSimilitude.pointsMulEquiv`: the points of the coordinate Hopf algebra are
  the pairs `(g, r)`, naturally in the value algebra (`pointsMulEquiv_mapValue`).
* `TauCeti.EquivariantSimilitude.multiplier`: the character `(g, r) ↦ r`.
* `TauCeti.EquivariantSimilitude.multiplierKernelCoordinateHopfAlgebra`: the coordinate Hopf
  algebra of the kernel of the multiplier, with points `multiplierKernelPointsMulEquiv`, naturally
  in the value algebra (`multiplierKernelPointsMulEquiv_mapValue`). It is the instance at
  `definingHopfIdeal` of
  `TauCeti.ConstantFormSimilitude.quotientMultiplierKernelCoordinateHopfAlgebra`.

## References

* J. S. Milne, *Algebraic Groups* (2017), 2.10, for the group-valued functors cut out of `GLₙ`
  by a constant form.
-/

public section

open CategoryTheory Matrix WithConv
open scoped LaurentPolynomial

namespace TauCeti.EquivariantSimilitude

universe u w

open ConstantFormSimilitude (ambientHopfAlgebra matrixCoord multiplierCoord ambientPointsMulEquiv)

variable (R : Type u) [CommRing R] (n : ℕ) (C : Matrix (Fin n) (Fin n) R)
  (S : Set (Matrix (Fin n) (Fin n) R))

/-! ### The group of equivariant similitudes -/

section PointsSubgroup

variable (A : Type w) [CommRing A] [Algebra R A]

/-- **Equivariant similitudes over a commutative algebra**: the pairs `(g, r)` in `GLₙ(A) × Aˣ`
with `gᵀ C g = r C` such that `g` commutes with every matrix in `S`. -/
def pointsSubgroup : Subgroup (GL (Fin n) A × Aˣ) :=
  similitudeGroupOf A (RingHom.id A) (C.map (algebraMap R A)) ⊓
    (Submonoid.centralizer ((fun s ↦ s.map (algebraMap R A)) '' S)).units.comap
      (MonoidHom.fst _ _)

variable {R n C S A}

/-- Membership in the group of equivariant similitudes. -/
@[simp]
theorem mem_pointsSubgroup_iff {p : GL (Fin n) A × Aˣ} :
    p ∈ pointsSubgroup R n C S A ↔
      (p.1 : Matrix (Fin n) (Fin n) A)ᵀ * C.map (algebraMap R A) * p.1 =
          (p.2 : A) • C.map (algebraMap R A) ∧
        ∀ s ∈ S, Commute (s.map (algebraMap R A)) (p.1 : Matrix (Fin n) (Fin n) A) := by
  rw [pointsSubgroup, Subgroup.mem_inf, mem_similitudeGroupOf_id_iff, Subgroup.mem_comap,
    Submonoid.mem_units_centralizer_iff, Submonoid.mem_centralizer_iff, Set.forall_mem_image,
    MonoidHom.coe_fst]
  simp only [commute_iff_eq]

variable {B : Type*} [CommRing B] [Algebra R B]

variable (R n C S) in
/-- Change of value algebra on equivariant similitudes, applied to both components. -/
def pointsSubgroupMap (φ : A →ₐ[R] B) :
    pointsSubgroup R n C S A →* pointsSubgroup R n C S B :=
  ((MonoidHom.prodMap (GeneralLinearGroup.map (φ : A →+* B)) (Units.map (φ : A →* B))).comp
    (pointsSubgroup R n C S A).subtype).codRestrict _ fun p ↦ by
      obtain ⟨hC, hS⟩ := mem_pointsSubgroup_iff.mp p.property
      have h := congrArg (Matrix.map · φ) hC
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul φ),
        Matrix.map_map_algebraMap, Matrix.transpose_map] at h
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_prodMap,
        mem_pointsSubgroup_iff, Prod.map_fst, Prod.map_snd, GeneralLinearGroup.val_map_apply,
        Units.coe_map, RingHom.coe_coe, MonoidHom.coe_ofClass]
      refine ⟨h, fun s hs ↦ ?_⟩
      have h' := (hS s hs).map (φ : A →+* B).mapMatrix
      rwa [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.coe_coe,
        Matrix.map_map_algebraMap] at h'

@[simp]
theorem coe_pointsSubgroupMap (φ : A →ₐ[R] B) (p : pointsSubgroup R n C S A) :
    (pointsSubgroupMap R n C S φ p : GL (Fin n) B × Bˣ) =
      Prod.map (GeneralLinearGroup.map (φ : A →+* B)) (Units.map (φ : A →* B))
        (p : GL (Fin n) A × Aˣ) :=
  (rfl)

variable (R n C S A) in
/-- The multiplier `(g, r) ↦ r` on equivariant similitudes. -/
def multiplierPoints : pointsSubgroup R n C S A →* Aˣ :=
  (MonoidHom.snd _ _).comp (pointsSubgroup R n C S A).subtype

@[simp]
theorem multiplierPoints_apply (p : pointsSubgroup R n C S A) :
    multiplierPoints R n C S A p = (p : GL (Fin n) A × Aˣ).2 :=
  (rfl)

/-- An equivariant similitude lies in the kernel of the multiplier exactly when its multiplier is
`1`. -/
theorem mem_ker_multiplierPoints_iff (p : pointsSubgroup R n C S A) :
    p ∈ (multiplierPoints R n C S A).ker ↔ (p : GL (Fin n) A × Aˣ).2 = 1 := by
  rw [MonoidHom.mem_ker, multiplierPoints_apply]

end PointsSubgroup

/-! ### The defining Hopf ideal -/

/-- The matrix of similitude relations `Xᵀ C X - r C` over the coordinate algebra of
`GLₙ × 𝔾_m`. -/
noncomputable def formRelation : Matrix (Fin n) (Fin n) (ambientHopfAlgebra R n) :=
  (matrixCoord R n)ᵀ * C.map (algebraMap R (ambientHopfAlgebra R n)) * matrixCoord R n -
    multiplierCoord R n • C.map (algebraMap R (ambientHopfAlgebra R n))

theorem formRelation_def : formRelation R n C =
    (matrixCoord R n)ᵀ * C.map (algebraMap R (ambientHopfAlgebra R n)) * matrixCoord R n -
      multiplierCoord R n • C.map (algebraMap R (ambientHopfAlgebra R n)) :=
  (rfl)

/-- An algebra map sends the similitude relations to those of the images of the generic matrix and
of the multiplier coordinate. -/
theorem formRelation_map {T : Type*} [Ring T] [Algebra R T]
    (φ : ambientHopfAlgebra R n →ₐ[R] T) :
    (formRelation R n C).map φ =
      ((matrixCoord R n).map φ)ᵀ * C.map (algebraMap R T) * (matrixCoord R n).map φ -
        φ (multiplierCoord R n) • C.map (algebraMap R T) := by
  rw [formRelation_def, Matrix.map_transpose_mul_mul_sub_smul]

/-- The matrix of commutation relations `s X - X s` over the coordinate algebra of
`GLₙ × 𝔾_m`. -/
noncomputable def commRelation (s : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (ambientHopfAlgebra R n) :=
  s.map (algebraMap R (ambientHopfAlgebra R n)) * matrixCoord R n -
    matrixCoord R n * s.map (algebraMap R (ambientHopfAlgebra R n))

theorem commRelation_def (s : Matrix (Fin n) (Fin n) R) : commRelation R n s =
    s.map (algebraMap R (ambientHopfAlgebra R n)) * matrixCoord R n -
      matrixCoord R n * s.map (algebraMap R (ambientHopfAlgebra R n)) :=
  (rfl)

/-- An algebra map sends the commutation relations to those of the image of the generic matrix. -/
theorem commRelation_map (s : Matrix (Fin n) (Fin n) R) {T : Type*} [Ring T] [Algebra R T]
    (φ : ambientHopfAlgebra R n →ₐ[R] T) :
    (commRelation R n s).map φ =
      s.map (algebraMap R T) * (matrixCoord R n).map φ -
        (matrixCoord R n).map φ * s.map (algebraMap R T) := by
  rw [commRelation_def, Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul,
    Matrix.map_map_algebraMap]

/-- The defining equations: the entries of the similitude relations and of the commutation
relations with the matrices in `S`. -/
def relationSet : Set (ambientHopfAlgebra R n) :=
  {x | ∃ i j, formRelation R n C i j = x} ∪ {x | ∃ s ∈ S, ∃ i j, commRelation R n s i j = x}

@[simp]
theorem mem_relationSet_iff {x : ambientHopfAlgebra R n} :
    x ∈ relationSet R n C S ↔
      (∃ i j, formRelation R n C i j = x) ∨ ∃ s ∈ S, ∃ i j, commRelation R n s i j = x :=
  Iff.rfl

/-- **An algebra map kills the defining equations exactly when the images of the generic matrix and
of the multiplier coordinate satisfy them.** -/
theorem span_relationSet_le_ker_iff {T : Type*} [Ring T] [Algebra R T]
    (φ : ambientHopfAlgebra R n →ₐ[R] T) :
    Ideal.span (relationSet R n C S) ≤ RingHom.ker (φ : ambientHopfAlgebra R n →+* T) ↔
      ((matrixCoord R n).map φ)ᵀ * C.map (algebraMap R T) * (matrixCoord R n).map φ =
          φ (multiplierCoord R n) • C.map (algebraMap R T) ∧
        ∀ s ∈ S, Commute (s.map (algebraMap R T)) ((matrixCoord R n).map φ) := by
  rw [Ideal.span_le, relationSet, Set.union_subset_iff, ← sub_eq_zero, ← formRelation_map,
    ← Matrix.forall_mem_ker_iff_map_eq_zero]
  refine and_congr ⟨fun h i j ↦ h ⟨i, j, rfl⟩, ?_⟩ ⟨fun h s hs ↦ ?_, ?_⟩
  · rintro h _ ⟨i, j, rfl⟩
    exact h i j
  · rw [commute_iff_eq, ← sub_eq_zero, ← commRelation_map,
      ← Matrix.forall_mem_ker_iff_map_eq_zero]
    exact fun i j ↦ h ⟨s, hs, i, j, rfl⟩
  · rintro h _ ⟨s, hs, i, j, rfl⟩
    have hs' := (commute_iff_eq _ _).mp (h s hs)
    rw [← sub_eq_zero, ← commRelation_map, ← Matrix.forall_mem_ker_iff_map_eq_zero] at hs'
    exact hs' i j

/-- A point of `GLₙ × 𝔾_m` kills the defining equations exactly when its pair is an equivariant
similitude. -/
private theorem span_relationSet_le_ker_iff_mem {A : Type w} [CommRing A] [Algebra R A]
    (g : HopfAlgebra.points (R := R) (H := ambientHopfAlgebra R n) (CommAlgCat.of R A)) :
    Ideal.span (relationSet R n C S) ≤
        RingHom.ker (g.ofConv : ambientHopfAlgebra R n →+* A) ↔
      ambientPointsMulEquiv R n A g ∈ pointsSubgroup R n C S A := by
  rw [mem_pointsSubgroup_iff, ConstantFormSimilitude.coe_ambientPointsMulEquiv_fst,
    ConstantFormSimilitude.coe_ambientPointsMulEquiv_snd]
  exact span_relationSet_le_ker_iff R n C S g.ofConv

/-- **The Hopf ideal of equivariant similitudes**, generated by the entries of `Xᵀ C X - r C` and
of `s X - X s` for `s ∈ S`. -/
noncomputable def definingHopfIdeal : HopfIdeal R (ambientHopfAlgebra R n) :=
  HopfIdeal.ofIdealOfPointsSubgroup (Ideal.span (relationSet R n C S))
    (fun A ↦ (pointsSubgroup R n C S A).comap (ambientPointsMulEquiv R n A).toMonoidHom)
    fun _ g ↦ (span_relationSet_le_ker_iff_mem R n C S g).symm

@[simp]
theorem definingHopfIdeal_toIdeal :
    (definingHopfIdeal R n C S).toIdeal = Ideal.span (relationSet R n C S) :=
  HopfIdeal.ofIdealOfPointsSubgroup_toIdeal ..

/-- Imposing commutation with more matrices enlarges the defining ideal, that is, shrinks the
closed subgroup scheme. -/
theorem definingHopfIdeal_mono {S S' : Set (Matrix (Fin n) (Fin n) R)} (h : S ⊆ S') :
    definingHopfIdeal R n C S ≤ definingHopfIdeal R n C S' := by
  rw [← HopfIdeal.toIdeal_le_toIdeal, definingHopfIdeal_toIdeal, definingHopfIdeal_toIdeal]
  exact Ideal.span_mono (Set.union_subset_union_right _ fun _ ⟨s, hs, hx⟩ ↦ ⟨s, h hs, hx⟩)

/-! ### The group scheme and its multiplier -/

/-- The coordinate Hopf algebra of the equivariant similitude group scheme. -/
noncomputable abbrev coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (ambientHopfAlgebra R n) (definingHopfIdeal R n C S)

/-- The quotient coordinate morphism from `O(GLₙ × 𝔾_m)`. -/
noncomputable def coordinateMap : ambientHopfAlgebra R n ⟶ coordinateHopfAlgebra R n C S :=
  CommHopfAlgCat.mkQuotient (ambientHopfAlgebra R n) (definingHopfIdeal R n C S)

theorem coordinateMap_def : coordinateMap R n C S =
    CommHopfAlgCat.mkQuotient (ambientHopfAlgebra R n) (definingHopfIdeal R n C S) :=
  (rfl)

/-- The quotient coordinate morphism is surjective. -/
theorem coordinateMap_surjective : Function.Surjective (coordinateMap R n C S).hom := by
  rw [coordinateMap_def]
  exact CommHopfAlgCat.mkQuotient_surjective _ _

/-- The similitude relations vanish in the coordinate Hopf algebra: `Xᵀ C X = r C` holds there. -/
@[simp]
theorem coordinateMap_formRelation (i j : Fin n) :
    (coordinateMap R n C S).hom (formRelation R n C i j) = 0 := by
  rw [coordinateMap_def]
  exact (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr <| HopfIdeal.mem_toIdeal.mp <|
    definingHopfIdeal_toIdeal R n C S ▸ Ideal.subset_span (.inl ⟨i, j, rfl⟩)

/-- The commutation relations with the matrices in `S` vanish in the coordinate Hopf algebra:
`s X = X s` holds there for `s ∈ S`. -/
@[simp]
theorem coordinateMap_commRelation {s : Matrix (Fin n) (Fin n) R} (hs : s ∈ S) (i j : Fin n) :
    (coordinateMap R n C S).hom (commRelation R n s i j) = 0 := by
  rw [coordinateMap_def]
  exact (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr <| HopfIdeal.mem_toIdeal.mp <|
    definingHopfIdeal_toIdeal R n C S ▸ Ideal.subset_span (.inr ⟨s, hs, i, j, rfl⟩)

/-- **The equivariant similitude group scheme**, a closed subgroup scheme of `GLₙ × 𝔾_m`. -/
noncomputable abbrev groupScheme :=
  CommHopfAlgCat.quotientSpec (ambientHopfAlgebra R n) (definingHopfIdeal R n C S)

/-- The closed immersion of the equivariant similitude group scheme into `GLₙ × 𝔾_m`. -/
noncomputable abbrev inclusion :
    groupScheme R n C S ⟶
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (ambientHopfAlgebra R n)) :=
  CommHopfAlgCat.quotientSpecι (ambientHopfAlgebra R n) (definingHopfIdeal R n C S)

/-- The coordinate morphism of the multiplier character `(g, r) ↦ r`. -/
noncomputable def multiplierCoordinateMap :
    _root_.CommHopfAlgCat.of R R[T;T⁻¹] ⟶ coordinateHopfAlgebra R n C S :=
  ConstantFormSimilitude.inr R n ≫ coordinateMap R n C S

theorem multiplierCoordinateMap_def : multiplierCoordinateMap R n C S =
    ConstantFormSimilitude.inr R n ≫ coordinateMap R n C S :=
  (rfl)

/-- **The multiplier character** `(g, r) ↦ r` as a homomorphism of group schemes to `𝔾_m`. -/
noncomputable def multiplier :
    groupScheme R n C S ⟶
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of R R[T;T⁻¹])) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (multiplierCoordinateMap R n C S).op

theorem multiplier_def : multiplier R n C S =
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (multiplierCoordinateMap R n C S).op :=
  (rfl)

/-! ### Points of the coordinate Hopf algebra -/

section Points

variable {A : Type w} [CommRing A] [Algebra R A] {B : Type*} [CommRing B] [Algebra R B]

/-- An ambient point of `GLₙ × 𝔾_m` belongs to the subgroup cut out by the defining Hopf ideal
exactly when its pair `(g, r)` is an equivariant similitude. -/
theorem mem_definingPointsSubgroup_iff
    (g : HopfAlgebra.points (R := R) (H := ambientHopfAlgebra R n) (CommAlgCat.of R A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (ambientHopfAlgebra R n)
        (definingHopfIdeal R n C S) (CommAlgCat.of R A) ↔
      ambientPointsMulEquiv R n A g ∈ pointsSubgroup R n C S A := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker, definingHopfIdeal_toIdeal]
  exact span_relationSet_le_ker_iff_mem R n C S g

/-- **The points of the equivariant similitude group scheme** are the equivariant similitudes. -/
noncomputable def pointsMulEquiv :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C S) (CommAlgCat.of R A) ≃*
      pointsSubgroup R n C S A :=
  ConstantFormSimilitude.quotientPointsMulEquiv R n (definingHopfIdeal R n C S)
    (pointsSubgroup R n C S A) (mem_definingPointsSubgroup_iff R n C S)

/-- The matrix of a point is its value on the image of the generic matrix. -/
theorem pointsMulEquiv_fst
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C S) (CommAlgCat.of R A)) :
    ((pointsMulEquiv R n C S (A := A) f : GL (Fin n) A × Aˣ).1 : Matrix (Fin n) (Fin n) A) =
      (matrixCoord R n).map fun x ↦ f.ofConv ((coordinateMap R n C S).hom x) :=
  ConstantFormSimilitude.quotientPointsMulEquiv_fst R n _ _ _ f

/-- The multiplier of a point is its value on the image of the coordinate of `𝔾_m`. -/
theorem pointsMulEquiv_snd
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C S) (CommAlgCat.of R A)) :
    ((pointsMulEquiv R n C S (A := A) f : GL (Fin n) A × Aˣ).2 : A) =
      f.ofConv ((multiplierCoordinateMap R n C S).hom (LaurentPolynomial.T 1)) := by
  rw [pointsMulEquiv, ConstantFormSimilitude.quotientPointsMulEquiv_snd,
    multiplierCoordinateMap_def, coordinateMap_def, CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
    ConstantFormSimilitude.multiplierCoord_def]

/-- **The identification of points is natural in the value algebra.** -/
theorem pointsMulEquiv_mapValue (φ : A →ₐ[R] B)
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C S) (CommAlgCat.of R A)) :
    pointsMulEquiv R n C S (A := B)
        (AlgHom.mapValue (H := coordinateHopfAlgebra R n C S) φ f) =
      pointsSubgroupMap R n C S φ (pointsMulEquiv R n C S (A := A) f) :=
  Subtype.ext <| by
    rw [coe_pointsSubgroupMap, pointsMulEquiv, pointsMulEquiv,
      ConstantFormSimilitude.quotientPointsMulEquiv_mapValue]

end Points

/-! ### The kernel of the multiplier -/

/-- The Hopf ideal cutting out the kernel of the multiplier, the kernel Hopf ideal of its coordinate
morphism (`multiplierKernelHopfIdeal_def`). -/
noncomputable def multiplierKernelHopfIdeal : HopfIdeal R (coordinateHopfAlgebra R n C S) :=
  ConstantFormSimilitude.quotientMultiplierKernelHopfIdeal R n (definingHopfIdeal R n C S)

/-- `multiplierKernelHopfIdeal` is the instance of
`ConstantFormSimilitude.quotientMultiplierKernelHopfIdeal` for the defining Hopf ideal. -/
theorem multiplierKernelHopfIdeal_eq_quotientMultiplierKernelHopfIdeal :
    multiplierKernelHopfIdeal R n C S =
      ConstantFormSimilitude.quotientMultiplierKernelHopfIdeal R n (definingHopfIdeal R n C S) :=
  (rfl)

theorem multiplierKernelHopfIdeal_def : multiplierKernelHopfIdeal R n C S =
    CommHopfAlgCat.kernelHopfIdeal (multiplierCoordinateMap R n C S) := by
  rw [multiplierKernelHopfIdeal_eq_quotientMultiplierKernelHopfIdeal,
    ConstantFormSimilitude.quotientMultiplierKernelHopfIdeal_def,
    multiplierCoordinateMap_def, coordinateMap_def]

/-- The coordinate Hopf algebra of the equivariant isometry group scheme, the kernel of the
multiplier. -/
noncomputable abbrev multiplierKernelCoordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (coordinateHopfAlgebra R n C S) (multiplierKernelHopfIdeal R n C S)

section MultiplierKernelPoints

variable {A : Type w} [CommRing A] [Algebra R A] {B : Type*} [CommRing B] [Algebra R B]

/-- A point lies in the kernel of the multiplier exactly when its multiplier is `1`. -/
@[simp]
theorem mem_quotientPointsSubgroup_multiplierKernelHopfIdeal_iff
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C S) (CommAlgCat.of R A)) :
    f ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R n C S)
        (multiplierKernelHopfIdeal R n C S) (CommAlgCat.of R A) ↔
      pointsMulEquiv R n C S (A := A) f ∈ (multiplierPoints R n C S A).ker := by
  rw [multiplierKernelHopfIdeal,
    ConstantFormSimilitude.mem_quotientPointsSubgroup_quotientMultiplierKernelHopfIdeal_iff,
    ConstantFormSimilitude.quotientPointsMulEquiv_coe R n _ _
      (mem_definingPointsSubgroup_iff R n C S), mem_ker_multiplierPoints_iff, pointsMulEquiv]

/-- **The points of the equivariant isometry group scheme** are the equivariant similitudes with
multiplier `1`. -/
noncomputable def multiplierKernelPointsMulEquiv :
    HopfAlgebra.points (R := R) (H := multiplierKernelCoordinateHopfAlgebra R n C S)
        (CommAlgCat.of R A) ≃*
      (multiplierPoints R n C S A).ker :=
  ConstantFormSimilitude.quotientMultiplierKernelPointsMulEquiv R n (definingHopfIdeal R n C S)
    (pointsSubgroup R n C S A) (mem_definingPointsSubgroup_iff R n C S)

/-- The similitude underlying a point of the isometry group scheme is that of its image in the
similitude group scheme. -/
theorem coe_multiplierKernelPointsMulEquiv
    (f : HopfAlgebra.points (R := R) (H := multiplierKernelCoordinateHopfAlgebra R n C S)
      (CommAlgCat.of R A)) :
    (multiplierKernelPointsMulEquiv R n C S (A := A) f : pointsSubgroup R n C S A) =
      pointsMulEquiv R n C S (A := A)
        (CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra R n C S)
          (multiplierKernelHopfIdeal R n C S) (CommAlgCat.of R A) f) :=
  ConstantFormSimilitude.coe_quotientMultiplierKernelPointsMulEquiv R n _ _ _ f

/-- **The identification of the points of the isometry group scheme is natural in the value
algebra.** -/
theorem multiplierKernelPointsMulEquiv_mapValue (φ : A →ₐ[R] B)
    (f : HopfAlgebra.points (R := R) (H := multiplierKernelCoordinateHopfAlgebra R n C S)
      (CommAlgCat.of R A)) :
    (multiplierKernelPointsMulEquiv R n C S (A := B)
        (AlgHom.mapValue (H := multiplierKernelCoordinateHopfAlgebra R n C S) φ f) :
          pointsSubgroup R n C S B) =
      pointsSubgroupMap R n C S φ (multiplierKernelPointsMulEquiv R n C S (A := A) f) :=
  Subtype.ext <| (ConstantFormSimilitude.quotientMultiplierKernelPointsMulEquiv_mapValue
    R n _ φ _ _ _ _ f).trans (coe_pointsSubgroupMap φ _).symm

end MultiplierKernelPoints

end TauCeti.EquivariantSimilitude
