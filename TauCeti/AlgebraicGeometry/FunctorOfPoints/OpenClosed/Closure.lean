/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.RingTheory.FittingIdeal.TensorProduct

/-!
# The closure of a subfunctor

Let `F` be a presheaf on the algebraic affine site `(CommAlgCat R)ᵒᵖ`. Closed subfunctors of `F` are
stable under arbitrary intersections, so every subfunctor `G` of `F` lies in a smallest closed
subfunctor, the *closure* of `G`. It is the functor-of-points version of the scheme-theoretic
closure: a closed subfunctor contains `G` exactly when it contains the closure of `G`.

Formation of the closure is compatible with products with an affine scheme `Spec B` for which `B` is
projective over `R`. We state this for a morphism `a : Spec B × F ⟶ F'`: if `a` maps `Spec B × G`
into a closed subfunctor `Z` of `F'`, then it also maps `Spec B × closure G` into `Z`. For the
action of an affine group on `F` this shows that the closure of a stable subfunctor is stable.

## Main definitions

* `TauCeti.FunctorOfPoints.closedClosure F`: the closure operator on the subfunctors of `F` whose
  closed elements are the closed subfunctors.

## Main results

* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.closedClosure_le_iff`: the universal property.
* `TauCeti.FunctorOfPoints.mem_closedClosure_iff`: the points of the closure.
* `TauCeti.FunctorOfPoints.closedClosure_preimage_le`: compatibility with pullback.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.app_mem_of_mem_closedClosure`: compatibility with
  products with an affine scheme.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.map_aeval_mem`: if a point over `A[X]` lies in a
  closed subfunctor over `A[X, X⁻¹]`, then so do its values at the elements of `A`.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.range_le_of_forall_isUnit`: a closed subfunctor which
  contains the points of a curve `𝔸¹ ⟶ F` with unit parameter contains the curve.
-/

public section

open CategoryTheory Opposite
open scoped LaurentPolynomial Polynomial TensorProduct

universe u w w'

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type w}
  {F' : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type w'}

variable (F) in
/-- The closure operator on the subfunctors of `F` whose closed elements are the closed
subfunctors. The closure of `G` is the smallest closed subfunctor of `F` which contains `G`. -/
def closedClosure : ClosureOperator (Subfunctor F) :=
  .ofCompletePred IsClosedSubfunctor fun s hs ↦ by
    rw [sInf_eq_iInf']
    exact .iInf fun G ↦ hs G G.property

/-- The subfunctors closed under `closedClosure` are the closed subfunctors. -/
@[simp]
theorem closedClosure_isClosed_iff {G : Subfunctor F} :
    (closedClosure F).IsClosed G ↔ IsClosedSubfunctor G := by
  rw [closedClosure, ClosureOperator.ofCompletePred_isClosed]

/-- The closure of a subfunctor is closed. -/
@[simp]
theorem isClosedSubfunctor_closedClosure (G : Subfunctor F) :
    IsClosedSubfunctor (closedClosure F G) :=
  closedClosure_isClosed_iff.mp ((closedClosure F).isClosed_closure G)

/-- **The universal property of the closure.** A closed subfunctor contains the closure of `G`
exactly when it contains `G`. -/
theorem IsClosedSubfunctor.closedClosure_le_iff {G Z : Subfunctor F} (hZ : IsClosedSubfunctor Z) :
    closedClosure F G ≤ Z ↔ G ≤ Z :=
  (closedClosure_isClosed_iff.mpr hZ).closure_le_iff

/-- A point lies in the closure of `G` when it lies in all closed subfunctors which contain `G`. -/
theorem mem_closedClosure_iff {G : Subfunctor F} {A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ} {x : F.obj A} :
    x ∈ (closedClosure F G).obj A ↔
      ∀ Z : Subfunctor F, IsClosedSubfunctor Z → G ≤ Z → x ∈ Z.obj A :=
  ⟨fun h _ hZ hG ↦ hZ.closedClosure_le_iff.mpr hG A h,
    fun h ↦ h _ (isClosedSubfunctor_closedClosure G) ((closedClosure F).le_closure G)⟩

/-- **The closure and pullback.** The closure of the preimage of `G` lies in the preimage of the
closure of `G`. -/
theorem closedClosure_preimage_le {F' : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type w} (G : Subfunctor F)
    (p : F' ⟶ F) : closedClosure F' (G.preimage p) ≤ (closedClosure F G).preimage p :=
  ((isClosedSubfunctor_closedClosure G).preimage p).closedClosure_le_iff.mpr
    fun A _ hx ↦ (closedClosure F).le_closure G A hx

/-- **The closure and products with an affine scheme.** Let `B` be an `R`-algebra which is
projective as an `R`-module, and let `a` be a morphism `Spec B × F ⟶ F'`. If `a` maps `Spec B × G`
into a closed subfunctor `Z`, then it maps `Spec B × closure G` into `Z`. -/
theorem IsClosedSubfunctor.app_mem_of_mem_closedClosure {B : Type u} [CommRing B] [Algebra R B]
    [Module.Projective R B] {Z : Subfunctor F'} (hZ : IsClosedSubfunctor Z)
    (a : ∀ A : CommAlgCat.{u} R, (B →ₐ[R] A) → F.obj (op (op A)) → F'.obj (op (op A)))
    (ha : ∀ {A C : CommAlgCat.{u} R} (f : A ⟶ C) (φ : B →ₐ[R] A) (x : F.obj (op (op A))),
      F'.map f.op.op (a A φ x) = a C (f.hom.comp φ) (F.map f.op.op x))
    {G : Subfunctor F}
    (h : ∀ (A : CommAlgCat.{u} R) (φ : B →ₐ[R] A), ∀ x ∈ G.obj (op (op A)),
      a A φ x ∈ Z.obj (op (op A)))
    {A : CommAlgCat.{u} R} (φ : B →ₐ[R] A) {x : F.obj (op (op A))}
    (hx : x ∈ (closedClosure F G).obj (op (op A))) : a A φ x ∈ Z.obj (op (op A)) := by
  -- The points all of whose translates lie in `Z` form a closed subfunctor `Y` containing `G`.
  let Y : Subfunctor F :=
    { obj A := {x | ∀ (C : CommAlgCat.{u} R) (f : A.unop.unop ⟶ C) (φ : B →ₐ[R] C),
        a C φ (F.map f.op.op x) ∈ Z.obj (op (op C))}
      map g x hx C f φ := by
        rw [← Functor.map_comp_apply]
        exact hx C (g.unop.unop ≫ f) φ }
  have hY : IsClosedSubfunctor Y := by
    refine (isClosedSubfunctor_iff Y).mpr fun A x ↦ ?_
    -- Over `B ⊗ A` consider the translate of `x` by the universal point of `Spec B`.
    let i (A : CommAlgCat.{u} R) : A ⟶ .of R (B ⊗[R] A) :=
      CommAlgCat.ofHom Algebra.TensorProduct.includeRight
    let u (A : CommAlgCat.{u} R) (x : F.obj (op (op A))) : F'.obj (op (op (.of R (B ⊗[R] A)))) :=
      a _ Algebra.TensorProduct.includeLeft (F.map (i A).op.op x)
    have hu (A : CommAlgCat.{u} R) (x : F.obj (op (op A))) :
        x ∈ Y.obj (op (op A)) ↔ u A x ∈ Z.obj _ := by
      refine ⟨fun hx ↦ hx _ _ _, fun hx C f φ ↦ ?_⟩
      let g : CommAlgCat.of R (B ⊗[R] A) ⟶ C :=
        CommAlgCat.ofHom (Algebra.TensorProduct.lift φ f.hom fun _ _ ↦ .all _ _)
      have := Z.map g.op.op hx
      rw [Set.mem_preimage, ha, ← Functor.map_comp_apply, ← op_comp, ← op_comp] at this
      convert this using 3
      · ext; simp [g]
      · congr 2; ext; simp [g, i]
    obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff Z).mp hZ _ (u A x)
    obtain ⟨J, hJ⟩ := Ideal.exists_forall_tensorProduct_map_eq_zero_iff (A := R) (B := B) I
    refine ⟨J, fun C f ↦ ?_⟩
    let g : CommAlgCat.of R (B ⊗[R] A) ⟶ .of R (B ⊗[R] C) :=
      CommAlgCat.ofHom (Algebra.TensorProduct.map (.id R B) f.hom)
    have hg : u C (F.map f.op.op x) = F'.map g.op.op (u A x) := by
      simp only [u]
      rw [ha, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, ← op_comp,
        ← op_comp]
      congr 1
      ext
      simp [g]
    rw [hu, hg, hI, ← hJ]
    -- Both sides use the map `B ⊗ f`, as a homomorphism of `R`-algebras and of `B`-algebras.
    simp only [g, CommAlgCat.hom_ofHom, Algebra.TensorProduct.map_id_left_restrictScalars_apply]
  simpa using hY.closedClosure_le_iff.mpr (fun A x hx C f φ ↦ h C φ _ (G.map f.op.op hx)) _ hx
    A (𝟙 A) φ

/-- **Specialization in a closed subfunctor.** Let `x` be a point of `F` over `A[X]` whose image
over `A[X, X⁻¹]` lies in a closed subfunctor `Z`. Then the value of `x` at every `a ∈ A` lies in
`Z`. -/
theorem IsClosedSubfunctor.map_aeval_mem {Z : Subfunctor F} (hZ : IsClosedSubfunctor Z)
    {A : CommAlgCat.{u} R} {x : F.obj (op (op (.of R A[X])))}
    (hx : F.map (CommAlgCat.ofHom (Polynomial.toLaurentAlg.restrictScalars R) :
      .of R A[X] ⟶ .of R A[T;T⁻¹]).op.op x ∈ Z.obj _) (a : A) :
    F.map (CommAlgCat.ofHom (Y := A)
      ((Polynomial.aeval (R := A) (A := A) a).restrictScalars R)).op.op x ∈ Z.obj _ := by
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff Z).mp hZ _ x
  -- The ideal of `A[X]` which cuts out `Z` at `x` is zero, since `A[X]` embeds into `A[X, X⁻¹]`.
  refine (hI _ _).mpr fun q hq ↦ ?_
  have hq0 : q = 0 := Polynomial.toLaurent_injective (by simpa using (hI _ _).mp hx q hq)
  rw [hq0, map_zero]

/-- **A curve lies in the closure of its points with unit parameter.** Let `c` be a morphism from
the affine line to `F`. If `c` maps every unit `a ∈ A` into a closed subfunctor `Z`, then the range
of `c` lies in `Z`. -/
theorem IsClosedSubfunctor.range_le_of_forall_isUnit {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type (max u w)}
    {Z : Subfunctor F} (hZ : IsClosedSubfunctor Z)
    (c : affineLine R ⋙ uliftFunctor.{w} ⟶ F)
    (h : ∀ (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (a : A.unop.unop), IsUnit a →
      c.app A (ULift.up a) ∈ Z.obj A) :
    Subfunctor.range c ≤ Z := by
  rintro ⟨⟨A⟩⟩ _ ⟨⟨a⟩, rfl⟩
  let p (B : CommAlgCat.{u} R) (b : B) : F.obj (op (op B)) := c.app (op (op B)) (ULift.up b)
  have hp {B C : CommAlgCat.{u} R} (f : B ⟶ C) (b : B) : F.map f.op.op (p B b) = p C (f.hom b) :=
    (NatTrans.naturality_apply c f.op.op _).symm
  have := hZ.map_aeval_mem (A := A) (x := p (.of R A[X]) .X)
    (by rw [hp]; exact h _ _ (by simpa using LaurentPolynomial.isUnit_T 1)) a
  rwa [hp, CommAlgCat.hom_ofHom, AlgHom.restrictScalars_apply, Polynomial.aeval_X] at this

end TauCeti.FunctorOfPoints
