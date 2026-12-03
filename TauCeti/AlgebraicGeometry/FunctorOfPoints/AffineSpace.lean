/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable

/-!
# Affine space as a functor of points

For a type `σ`, affine space `𝔸^σ` over `R` is the functor `A ↦ (σ → A)` on commutative
`R`-algebras (`affineSpaceFunctor σ`). It is represented by the polynomial algebra
`R[Tᵢ : i ∈ σ]` (`affineSpaceFunctorIsoYoneda`), hence is a FOP scheme
(`isLocallyRepresentable_affineSpaceFunctor`). The coordinate hyperplane `{Tᵢ = 0}` is the closed
subfunctor `V(Tᵢ)` and its complement `{Tᵢ invertible}` is the open subfunctor `D(Tᵢ)`
(`preimage_coordinateHyperplane`, `preimage_coordinateComplement`). This is the functor-of-points
form of [Stacks 01LZ].
-/

@[expose] public section

open CategoryTheory Opposite _root_.CommAlgCat

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

variable (R) in
/-- Affine space `𝔸^σ` over `R`: an `R`-algebra `A` goes to `σ → A`. -/
def affineSpaceFunctor (σ : Type u) : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u where
  obj X := σ → X.unop.unop
  map f := TypeCat.ofHom fun x i ↦ f.unop.unop.hom (x i)

variable {σ : Type u}

@[simp]
lemma affineSpaceFunctor_map_apply {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : (affineSpaceFunctor R σ).obj (op (op A))) (i : σ) :
    (affineSpaceFunctor R σ).map φ.op.op x i = φ.hom (x i) :=
  rfl

variable (R σ) in
/-- `𝔸^σ` is represented by the polynomial algebra `R[Tᵢ : i ∈ σ]`: an algebra map out of it is
determined by the images of the variables. -/
noncomputable def affineSpaceFunctorIsoYoneda :
    yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R))) ≅ affineSpaceFunctor R σ :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun φ i := φ.unop.hom (MvPolynomial.X i)
      invFun x := (ofHom (MvPolynomial.aeval x)).op
      left_inv φ := by
        refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i ↦ ?_))
        simp
      right_inv x := by
        funext i
        exact MvPolynomial.aeval_X x i })
    fun f ↦ by
      ext φ
      funext i
      rfl

@[simp]
lemma affineSpaceFunctorIsoYoneda_hom_app_apply {A : CommAlgCat.{u} R}
    (φ : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A))) (i : σ) :
    (affineSpaceFunctorIsoYoneda R σ).hom.app _ φ i = φ.unop.hom (MvPolynomial.X i) :=
  rfl

@[simp]
lemma affineSpaceFunctorIsoYoneda_inv_app_apply {A : CommAlgCat.{u} R}
    (x : (affineSpaceFunctor R σ).obj (op (op A))) :
    (affineSpaceFunctorIsoYoneda R σ).inv.app _ x = (ofHom (MvPolynomial.aeval x)).op :=
  rfl

instance : (affineSpaceFunctor R σ).IsRepresentable :=
  isRepresentable_of_natIso _ (affineSpaceFunctorIsoYoneda R σ)

variable (R σ) in
/-- Affine space is a FOP scheme. -/
theorem isLocallyRepresentable_affineSpaceFunctor :
    IsLocallyRepresentable (affineSpaceFunctor R σ) :=
  isLocallyRepresentable_of_isRepresentable _

section Coordinates

variable (R) in
/-- The coordinate hyperplane `{Tᵢ = 0}` of `𝔸^σ`. -/
def coordinateHyperplane (i : σ) : Subfunctor (affineSpaceFunctor R σ) where
  obj _ := {x | x i = 0}
  map f x hx := by
    change f.unop.unop.hom (x i) = 0
    rw [show x i = 0 from hx, map_zero]

variable (R) in
/-- The complement `{Tᵢ invertible}` of the coordinate hyperplane of `𝔸^σ`. -/
def coordinateComplement (i : σ) : Subfunctor (affineSpaceFunctor R σ) where
  obj _ := {x | IsUnit (x i)}
  map f x hx := (show IsUnit (x i) from hx).map f.unop.unop.hom

@[simp]
lemma mem_coordinateHyperplane_iff {A : CommAlgCat.{u} R} (i : σ)
    (x : (affineSpaceFunctor R σ).obj (op (op A))) :
    x ∈ (coordinateHyperplane R i).obj (op (op A)) ↔ x i = 0 :=
  Iff.rfl

@[simp]
lemma mem_coordinateComplement_iff {A : CommAlgCat.{u} R} (i : σ)
    (x : (affineSpaceFunctor R σ).obj (op (op A))) :
    x ∈ (coordinateComplement R i).obj (op (op A)) ↔ IsUnit (x i) :=
  Iff.rfl

/-- Under `𝔸^σ ≅ h_{R[T]}`, the coordinate hyperplane `{Tᵢ = 0}` is the closed subfunctor
`V(Tᵢ)`. -/
theorem preimage_coordinateHyperplane (i : σ) :
    (coordinateHyperplane R i).preimage (affineSpaceFunctorIsoYoneda R σ).hom =
      closedSubfunctor (CommAlgCat.of R (MvPolynomial σ R))
        (Ideal.span {(MvPolynomial.X i : MvPolynomial σ R)}) := by
  refine Subfunctor.eq_iff_forall_op_mem.2 fun B φ ↦ ?_
  rw [mem_closedSubfunctor_span_singleton_iff]
  rfl

/-- Under `𝔸^σ ≅ h_{R[T]}`, the complement `{Tᵢ invertible}` is the open subfunctor `D(Tᵢ)`. -/
theorem preimage_coordinateComplement (i : σ) :
    (coordinateComplement R i).preimage (affineSpaceFunctorIsoYoneda R σ).hom =
      openSubfunctor (CommAlgCat.of R (MvPolynomial σ R))
        (Ideal.span {(MvPolynomial.X i : MvPolynomial σ R)}) := by
  refine Subfunctor.eq_iff_forall_op_mem.2 fun B φ ↦ ?_
  rw [mem_openSubfunctor_span_singleton_iff]
  rfl

/-- The coordinate hyperplane `{Tᵢ = 0}` is a closed subfunctor of `𝔸^σ`. -/
theorem isClosedSubfunctor_coordinateHyperplane (i : σ) :
    IsClosedSubfunctor (coordinateHyperplane R i) := by
  have := (isClosedSubfunctor_closedSubfunctor (CommAlgCat.of R (MvPolynomial σ R))
    (Ideal.span {(MvPolynomial.X i : MvPolynomial σ R)})).preimage
    (affineSpaceFunctorIsoYoneda R σ).inv
  rwa [← preimage_coordinateHyperplane, ← Subfunctor.preimage_comp, Iso.inv_hom_id,
    Subfunctor.preimage_id] at this

/-- The complement `{Tᵢ invertible}` of a coordinate hyperplane is an open subfunctor of `𝔸^σ`. -/
theorem isOpenSubfunctor_coordinateComplement (i : σ) :
    IsOpenSubfunctor (coordinateComplement R i) := by
  have := (isOpenSubfunctor_openSubfunctor (CommAlgCat.of R (MvPolynomial σ R))
    (Ideal.span {(MvPolynomial.X i : MvPolynomial σ R)})).preimage
    (affineSpaceFunctorIsoYoneda R σ).inv
  rwa [← preimage_coordinateComplement, ← Subfunctor.preimage_comp, Iso.inv_hom_id,
    Subfunctor.preimage_id] at this

end Coordinates

end TauCeti.FunctorOfPoints
