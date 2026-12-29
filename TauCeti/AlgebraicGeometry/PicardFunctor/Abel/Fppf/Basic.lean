/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Component
import TauCeti.CategoryTheory.Sites.EpiMono

/-!
# Abel–Jacobi maps into the degree-zero Picard fppf sheaf

For a smooth proper geometrically connected family of curves `f : X ⟶ S` with a section
`x₀`, the normalized Abel map sends a relative effective Cartier divisor `D` of degree `d` to
the degree-zero class `𝒪(D - d • x₀)`. Composing this map with fppf sheafification gives the
canonical map from the divisor functor to the degree-zero relative Picard fppf sheaf.

In degree one, the graph construction gives the Abel–Jacobi map from the functor of points of
`X`. It sends the base-changed section `x₀` to zero. These maps are stated before
representability; when the degree-zero Picard sheaf is represented, they are the functor-of-points
maps induced by the corresponding morphisms of schemes.

## Main declarations

* `TauCeti.AlgebraicGeometry.abelJacobiMapOfDegreeToPicZeroFppf`: the normalized degree-`d` Abel
  map into the degree-zero Picard fppf sheaf;
* `TauCeti.AlgebraicGeometry.basePointClass`: the class of `d` copies of the base-point divisor in
  the degree-`d` component of the Picard fppf sheaf;
* `relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app`:
  in the full Picard fppf sheaf, the normalized map is the degree-`d` Abel map minus the class
  of `d` copies of the base-point divisor;
* `TauCeti.AlgebraicGeometry.abelJacobiMapToPicZeroFppf`: the Abel–Jacobi map from the functor of
  points of `X` into that sheaf;
* `whiskerRight_graphDivisorDegreeOne_comp_abelJacobiMapOfDegreeToPicZeroFppf_one`:
  its expression as the degree-one map composed with the graph construction;
* `TauCeti.AlgebraicGeometry.abelJacobiMapToPicZeroFppf_app_basePoint`: the base point maps to
  zero;
* `abelJacobiMapOfDegreeToPicZeroFppf_app_prod` and
  `abelJacobiMapOfDegreeToPicZeroFppf_app_mul` evaluate the normalized map on finite products
  and on a product of two divisors;
* `abelJacobiMapOfDegreeToPicZeroFppf_app_prod_graphDivisor` evaluates the normalized map on
  the sum of the graph divisors of an ordered family of sections.

If the test scheme has trivial Picard group and sheafification is injective there, equality of
normalized fppf classes implies equality of the classes of the corresponding invertible ideals.
For points, these are the graph ideal classes on `X_T`.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Sections 9.3 and 9.5.
* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman,
  eds.), Springer, 1986, Sections 2 and 5.
-/

public section

open CategoryTheory Limits Opposite
open scoped BigOperators

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]
variable {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- **The normalized Abel map into the degree-zero Picard fppf sheaf.** A relative effective
Cartier divisor `D` of degree `d` is sent to the fppf-local class of
`𝒪(D - d • x₀)`. -/
def abelJacobiMapOfDegreeToPicZeroFppf (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor ⋙ uliftFunctor.{u + 1} ⟶
      (relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  abelJacobiMapOfDegreeToPicZero f hx₀ d ≫
    (relativePicardDegreeZeroSubfunctorIsoFunctor f).hom ≫
    relativePicardDegreeZeroToFppfSheafOfMul f

/-- The degree-`d` Abel map into the degree-zero Picard fppf sheaf is the sheafification image of
its degree-zero Picard class. -/
@[simp]
lemma abelJacobiMapOfDegreeToPicZeroFppf_app_apply (d : ℕ) {T : (Over S)ᵒᵖ}
    (D : ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor ⋙
      uliftFunctor.{u + 1}).obj T) :
    ConcreteCategory.hom (C := Type (u + 1))
        (X := ULift.{u + 1}
          ((relativeEffectiveCartierDegreeSubfunctor f d).obj T))
        (Y := ToType ((relativePicardDegreeZeroFppfSheaf f).obj.obj T))
        ((abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app T) D =
      (relativePicardDegreeZeroToFppfSheaf f).app T
        (relativePicardDegreeZeroAddPresheafAddEquiv f T
          (Additive.ofMul (relativePicardDegreeZeroFunctor.mk f
            ((abelJacobiMapOfDegreeToPicZero f hx₀ d).app T D).val
            ((abelJacobiMapOfDegreeToPicZero f hx₀ d).app T D).property))) :=
  by
    rw [abelJacobiMapOfDegreeToPicZeroFppf]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [relativePicardDegreeZeroSubfunctorIsoFunctor_hom_app,
      relativePicardDegreeZeroToFppfSheafOfMul_app_apply]

/-- Sheafifying the group-valued normalized Abel–Jacobi class gives the value of the
degree-`d` Abel map into the Picard fppf sheaf. -/
lemma relativePicardDegreeZeroToFppfSheafAddHom_abelJacobiMapOfDegreeToPicZero
    (d : ℕ) {T : (Over S)ᵒᵖ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T) :
    relativePicardDegreeZeroToFppfSheafAddHom f T (Additive.ofMul
      ((relativePicardDegreeZeroSubfunctorIsoFunctor f).hom.app T
        ((abelJacobiMapOfDegreeToPicZero f hx₀ d).app T (ULift.up D)))) =
      (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app T (ULift.up D) := by
  rw [relativePicardDegreeZeroToFppfSheafAddHom_apply,
    relativePicardDegreeZeroSubfunctorIsoFunctor_hom_app]
  exact (abelJacobiMapOfDegreeToPicZeroFppf_app_apply f hx₀ d (ULift.up D)).symm

/-- The underlying Picard fppf class of a relative effective Cartier divisor of degree `d`
commutes with pullback. -/
theorem relativePicardFppfSheaf_map_abelMapOfDegreeToPicardDegreeFppf_app {d : ℕ}
    {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T) :
    (relativePicardFppfSheaf f).obj.map φ
      ((abelMapOfDegreeToPicardDegreeFppf f d).app T (ULift.up D)).val =
      ((abelMapOfDegreeToPicardDegreeFppf f d).app T'
        (ULift.up ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map φ D))).val := by
  have h := NatTrans.naturality_apply (abelMapOfDegreeToPicardDegreeFppf f d) φ
    (ULift.up D : ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor ⋙
      uliftFunctor.{u + 1}).obj T)
  simp only [Functor.comp_map, uliftFunctor_map, TypeCat.ofHom_apply] at h
  exact (congrArg Subtype.val h).symm

/-- The class of `d • x₀_T` in the degree-`d` component of the relative Picard fppf sheaf, where
`x₀_T` is the base change to `T` of the section `x₀`. -/
def basePointClass (d : ℕ) (T : (Over S)ᵒᵖ) :
    (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj T :=
  (abelMapOfDegreeToPicardDegreeFppf f d).app T (ULift.up
    ⟨_, graphDivisor_basePoint_pow_mem_relativeEffectiveCartierDegreeSubfunctor_obj f hx₀ d T⟩)

/-- The class of `d • x₀_T` is the Abel image of the `d`-th power of the graph divisor of the base
point. -/
theorem basePointClass_val (d : ℕ) (T : (Over S)ᵒᵖ) :
    (basePointClass f hx₀ d T).val =
      (relativePicardToFppfSheafOfMul f).app T ((abelMap f).app T
        (ULift.up ((graphDivisor f).app T (basePoint hx₀ T.unop) ^ d))) :=
  abelMapOfDegreeToPicardDegreeFppf_app_val f _

/-- The class of `d • x₀_T` commutes with pullback. -/
theorem map_basePointClass_val (d : ℕ) {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T') :
    ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map φ (basePointClass f hx₀ d T).val =
      (basePointClass f hx₀ d T').val := by
  rw [basePointClass, basePointClass,
    ← relativeEffectiveCartierDegreeSubfunctor_map_pow_basePoint f hx₀ d φ]
  exact relativePicardFppfSheaf_map_abelMapOfDegreeToPicardDegreeFppf_app f φ _

/-- In the full relative Picard sheaf, the normalized Abel map is the degree-`d` Abel map
translated by the negative of the class of the degree-`d` base-point divisor. -/
theorem relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app {d : ℕ}
    {T : (Over S)ᵒᵖ} (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app T
        ((abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app T (ULift.up D)) =
      ((abelMapOfDegreeToPicardDegreeFppf f d).app T (ULift.up D)).val -
        (basePointClass f hx₀ d T).val := by
  rw [abelJacobiMapOfDegreeToPicZeroFppf_app_apply,
    relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf_mk]
  rw [abelJacobiMapOfDegreeToPicZero_app_apply_val, abelJacobiMapOfDegree_app_apply,
    relativePicardToFppfSheafOfMul_app_div]
  simp only [abelMapOfDegreeToPicardDegreeFppf_app_val, basePointClass_val,
    ← abelMapMonoidHom_apply, map_pow]

/-- An effective divisor whose Picard class is the translate of `σ` by the marked divisor
has normalized Abel class `σ`. -/
theorem abelJacobiMapOfDegreeToPicZeroFppf_app_eq_of_translate {d : ℕ} {T : (Over S)ᵒᵖ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T)
    (σ : (relativePicardDegreeZeroFppfSheaf f).obj.obj T)
    (h : (abelMapOfDegreeToPicardDegreeFppf f d).app T (ULift.up D) =
      relativePicardDegreeTranslateEquiv f 0 d (zero_add _) (basePointClass f hx₀ d T)
        ((relativePicardDegreeZeroFppfSheafIso f).hom.app T σ)) :
    (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app T (ULift.up D) = σ := by
  apply Sheaf.injective_app_of_mono (relativePicardDegreeZeroFppfSheafι f) T
  rw [relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app, h]
  simp only [relativePicardDegreeTranslateEquiv_apply_val,
    relativePicardDegreeZeroFppfSheafIso_hom_app_val]
  exact add_sub_cancel_right _ _

/-- The value of the normalized Abel map depends only on the degree and the underlying divisor. -/
lemma abelJacobiMapOfDegreeToPicZeroFppf_app_congr {d e : ℕ} (h : d = e) {T : (Over S)ᵒᵖ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T)
    (E : (relativeEffectiveCartierDegreeSubfunctor f e).toFunctor.obj T) (hDE : D.val = E.val) :
    (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app T (ULift.up D) =
      (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ e).app T (ULift.up E) := by
  subst e
  have hDE' : D = E := Subtype.ext hDE
  rw [hDE']

/-- The normalized class of a finite sum of divisors is the sum of their normalized classes
in the degree-zero Picard fppf sheaf. -/
theorem abelJacobiMapOfDegreeToPicZeroFppf_app_prod {ι : Type*} (s : Finset ι) {d : ι → ℕ}
    {T : (Over S)ᵒᵖ}
    (D : ∀ i, (relativeEffectiveCartierDegreeSubfunctor f (d i)).toFunctor.obj T) :
    (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ (∑ i ∈ s, d i)).app T
        (ULift.up ⟨∏ i ∈ s, (D i).val,
          prod_mem_relativeEffectiveCartierDegreeSubfunctor_obj f s
            (fun i _ ↦ (D i).property)⟩) =
      ∑ i ∈ s, (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ (d i)).app T (ULift.up (D i)) := by
  simp_rw [← relativePicardDegreeZeroToFppfSheafAddHom_abelJacobiMapOfDegreeToPicZero]
  rw [← map_sum, ← ofMul_prod]
  apply relativePicardDegreeZeroToFppfSheafAddHom_eq_of_ι_eq
  simpa only [map_prod, relativePicardDegreeZeroFunctorι_app_abelJacobiMapOfDegreeToPicZero] using
    abelJacobiMapOfDegree_app_prod f hx₀ s D

/-- Addition of two divisors corresponds to addition in the degree-zero Picard fppf sheaf. -/
theorem abelJacobiMapOfDegreeToPicZeroFppf_app_mul {d e : ℕ} {T : (Over S)ᵒᵖ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T)
    (E : (relativeEffectiveCartierDegreeSubfunctor f e).toFunctor.obj T) :
    (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ (d + e)).app T
        (ULift.up ⟨D.val * E.val,
          mul_mem_relativeEffectiveCartierDegreeSubfunctor_obj f D.property E.property⟩) =
      (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app T (ULift.up D) +
        (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ e).app T (ULift.up E) := by
  simp_rw [← relativePicardDegreeZeroToFppfSheafAddHom_abelJacobiMapOfDegreeToPicZero]
  rw [← map_add, ← ofMul_mul]
  apply relativePicardDegreeZeroToFppfSheafAddHom_eq_of_ι_eq
  simpa only [map_mul, relativePicardDegreeZeroFunctorι_app_abelJacobiMapOfDegreeToPicZero] using
    abelJacobiMapOfDegree_app_mul f hx₀ D E

/-- **The Abel–Jacobi map into the degree-zero Picard fppf sheaf.** It sends an `S`-point
`x : T ⟶ X` to the fppf-local class of `𝒪(Γₓ - x₀,T)`. -/
def abelJacobiMapToPicZeroFppf :
    yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1} ⟶
      (relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1} ≫
    abelJacobiMapOfDegreeToPicZeroFppf f hx₀ 1

/-- Composing the degree-one Abel map to the Picard fppf sheaf with the graph construction
gives the Abel–Jacobi map on points. -/
theorem whiskerRight_graphDivisorDegreeOne_comp_abelJacobiMapOfDegreeToPicZeroFppf_one :
    Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1} ≫
      abelJacobiMapOfDegreeToPicZeroFppf f hx₀ 1 = abelJacobiMapToPicZeroFppf f hx₀ := by
  rw [abelJacobiMapToPicZeroFppf]

/-- The degree-one Abel map on the graph divisor of a point is its Abel–Jacobi class. -/
-- Compute the graph value before the general degree-map formula expands its sheafification.
@[simp↓]
lemma abelJacobiMapOfDegreeToPicZeroFppf_one_app_graphDivisorDegreeOne
    {T : (Over S)ᵒᵖ} (x : T.unop ⟶ Over.mk f) :
    ConcreteCategory.hom (C := Type (u + 1))
        (X := ULift.{u + 1} ((relativeEffectiveCartierDegreeSubfunctor f 1).obj T))
        (Y := ToType ((relativePicardDegreeZeroFppfSheaf f).obj.obj T))
        ((abelJacobiMapOfDegreeToPicZeroFppf f hx₀ 1).app T)
        (ULift.up ((graphDivisorDegreeOne f).app T x)) =
      (abelJacobiMapToPicZeroFppf f hx₀).app T (ULift.up x) :=
  ConcreteCategory.congr_hom (C := Type (u + 1))
    (NatTrans.congr_app
      (whiskerRight_graphDivisorDegreeOne_comp_abelJacobiMapOfDegreeToPicZeroFppf_one f hx₀) T)
    (ULift.up x : (yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1}).obj T)

/-- The degree-zero Picard fppf class of `𝒪((∑ i ∈ s, Γₓᵢ) - s.card • x₀_T)` equals the sum
of the Abel–Jacobi classes of the points. Here `x₀_T` is the marked divisor on the test family. -/
theorem abelJacobiMapOfDegreeToPicZeroFppf_app_prod_graphDivisor {ι : Type*} (s : Finset ι)
    {T : (Over S)ᵒᵖ} (x : ι → (T.unop ⟶ Over.mk f)) :
    (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ s.card).app T
        (ULift.up ⟨∏ i ∈ s, (graphDivisor f).app T (x i),
          prod_graphDivisor_mem_relativeEffectiveCartierDegreeSubfunctor_obj f s x⟩) =
      ∑ i ∈ s, (abelJacobiMapToPicZeroFppf f hx₀).app T (ULift.up (x i)) := by
  let D (i : ι) := (graphDivisorDegreeOne f).app T (x i)
  let E : (relativeEffectiveCartierDegreeSubfunctor f (∑ _ ∈ s, 1)).toFunctor.obj T :=
    ⟨∏ i ∈ s, (D i).val, prod_mem_relativeEffectiveCartierDegreeSubfunctor_obj f s
      (fun i _ ↦ (D i).property)⟩
  refine (abelJacobiMapOfDegreeToPicZeroFppf_app_congr f hx₀ (Finset.card_eq_sum_ones s) _ E
    (Finset.prod_congr rfl fun i _ ↦ (graphDivisorDegreeOne_app_apply_val f (x i)).symm)).trans ?_
  refine (abelJacobiMapOfDegreeToPicZeroFppf_app_prod f hx₀ s (d := fun _ ↦ 1) D).trans ?_
  exact Finset.sum_congr rfl
    (fun i _ ↦ abelJacobiMapOfDegreeToPicZeroFppf_one_app_graphDivisorDegreeOne f hx₀ (x i))

/-- The Abel–Jacobi map into the degree-zero Picard fppf sheaf is the existing degree-zero
Abel–Jacobi class followed by the comparison with the group-valued functor and sheafification. -/
theorem abelJacobiMapToPicZeroFppf_eq :
    abelJacobiMapToPicZeroFppf f hx₀ =
      abelJacobiMapToPicZero f hx₀ ≫
        (relativePicardDegreeZeroSubfunctorIsoFunctor f).hom ≫
        relativePicardDegreeZeroToFppfSheafOfMul f := by
  rw [abelJacobiMapToPicZeroFppf, abelJacobiMapOfDegreeToPicZeroFppf,
    abelJacobiMapToPicZero_eq, Category.assoc]

/-- The value of the Abel–Jacobi map in the degree-zero Picard fppf sheaf is the sheafification
image of its existing degree-zero Picard class. -/
@[simp]
lemma abelJacobiMapToPicZeroFppf_app_apply {T : (Over S)ᵒᵖ}
    (x : (yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1}).obj T) :
    ConcreteCategory.hom (C := Type (u + 1))
        (X := ULift.{u + 1} (T.unop ⟶ Over.mk f))
        (Y := ToType ((relativePicardDegreeZeroFppfSheaf f).obj.obj T))
        ((abelJacobiMapToPicZeroFppf f hx₀).app T) x =
      (relativePicardDegreeZeroToFppfSheaf f).app T
        (relativePicardDegreeZeroAddPresheafAddEquiv f T
          (Additive.ofMul (relativePicardDegreeZeroFunctor.mk f
            ((abelJacobiMapToPicZero f hx₀).app T x).val
            ((abelJacobiMapToPicZero f hx₀).app T x).property))) := by
  rw [abelJacobiMapToPicZeroFppf_eq]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [relativePicardDegreeZeroSubfunctorIsoFunctor_hom_app,
    relativePicardDegreeZeroToFppfSheafOfMul_app_apply]

/-- Sheafifying the group-valued degree-zero class of a point gives its Abel–Jacobi value. -/
lemma relativePicardDegreeZeroToFppfSheafAddHom_abelJacobiMapToPicZero
    {T : (Over S)ᵒᵖ} (x : T.unop ⟶ Over.mk f) :
    relativePicardDegreeZeroToFppfSheafAddHom f T (Additive.ofMul
      ((relativePicardDegreeZeroSubfunctorIsoFunctor f).hom.app T
        ((abelJacobiMapToPicZero f hx₀).app T (ULift.up x)))) =
      (abelJacobiMapToPicZeroFppf f hx₀).app T (ULift.up x) := by
  rw [relativePicardDegreeZeroToFppfSheafAddHom_apply,
    relativePicardDegreeZeroSubfunctorIsoFunctor_hom_app]
  exact (abelJacobiMapToPicZeroFppf_app_apply f hx₀ (ULift.up x)).symm

/-- **The Abel–Jacobi map into the degree-zero Picard fppf sheaf sends the base point to zero.** -/
-- Use the base-point value before the general section formula expands the sheafification map.
@[simp↓]
theorem abelJacobiMapToPicZeroFppf_app_basePoint (T : (Over S)ᵒᵖ) :
    ConcreteCategory.hom (C := Type (u + 1))
      (X := ULift.{u + 1} (T.unop ⟶ Over.mk f))
      (Y := ToType ((relativePicardDegreeZeroFppfSheaf f).obj.obj T))
      ((abelJacobiMapToPicZeroFppf f hx₀).app T)
      (ULift.up (basePoint hx₀ T.unop)) = 0 := by
  rw [abelJacobiMapToPicZeroFppf]
  -- Expose the value of the composite natural transformation at the base point.
  change (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ 1).app T
    ((Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1}).app T
      (ULift.up (basePoint hx₀ T.unop))) = 0
  rw [abelJacobiMapOfDegreeToPicZeroFppf_app_apply]
  have h : relativePicardDegreeZeroFunctor.mk f
      ((abelJacobiMapOfDegreeToPicZero f hx₀ 1).app T
        ((Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1}).app T
          (ULift.up (basePoint hx₀ T.unop)))).val
      ((abelJacobiMapOfDegreeToPicZero f hx₀ 1).app T
        ((Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1}).app T
          (ULift.up (basePoint hx₀ T.unop)))).property = 1 := by
    apply relativePicardDegreeZeroFunctorι_app_injective f T
    rw [relativePicardDegreeZeroFunctorι_app_mk, map_one]
    have hcomp := ConcreteCategory.congr_hom (C := Type (u + 1))
      (NatTrans.congr_app (abelJacobiMapToPicZero_eq f hx₀) T)
      (ULift.up (basePoint hx₀ T.unop) :
        (yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1}).obj T)
    calc
      ((abelJacobiMapOfDegreeToPicZero f hx₀ 1).app T
          ((Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1}).app T
            (ULift.up (basePoint hx₀ T.unop)))).val =
          ((abelJacobiMapToPicZero f hx₀).app T
            (ULift.up (basePoint hx₀ T.unop))).val := (congrArg Subtype.val hcomp).symm
      _ = 1 := abelJacobiMapToPicZero_app_basePoint_val f hx₀ T
  rw [h, ofMul_one, map_zero, map_zero]
  rfl

/-- On a test scheme with trivial Picard group where the relative Picard presheaf injects into
its fppf sheafification, equal normalized degree-`d` classes give isomorphic invertible ideals. -/
theorem lineBundleClass_mk_toInvertibleSheaf_eq_of_abelJacobiMapOfDegreeToPicZeroFppf_eq
    {d : ℕ} {T : Over S} [Subsingleton (LineBundleClass T.left)]
    (hinj : Function.Injective ((relativePicardToFppfSheaf f).app (op T)))
    (D E : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T))
    (h : (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op T) (ULift.up D) =
      (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op T) (ULift.up E)) :
    LineBundleClass.mk ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
      D.val.property).isEffectiveCartier.toInvertibleSheaf =
    LineBundleClass.mk ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
      E.val.property).isEffectiveCartier.toInvertibleSheaf := by
  have hfull := congrArg ((relativePicardDegreeZeroFppfSheafι f).hom.app (op T)) h
  rw [relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app,
    relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app] at hfull
  have hab := sub_left_injective hfull
  rw [abelMapOfDegreeToPicardDegreeFppf_app_val, abelMapOfDegreeToPicardDegreeFppf_app_val,
    abelMap_app_apply, abelMap_app_apply, relativePicardToFppfSheafOfMul_app_mk,
    relativePicardToFppfSheafOfMul_app_mk] at hab
  have hq := (relativePicardAddPresheafMk_eq_iff f (op T) _ _).mp (hinj hab)
  apply inv_injective
  rw [← divisorBundleClass_def, ← divisorBundleClass_def]
  exact (relativePicardPresheafObjMulEquiv_mk f (op T) _).symm.trans
    ((congrArg (relativePicardPresheafObjMulEquiv f (op T)) hq).trans
      (relativePicardPresheafObjMulEquiv_mk f (op T) _))

/-- At a test scheme `T` with trivial Picard group where the relative Picard presheaf injects
into its fppf sheafification, two points with the same Abel–Jacobi class have the same graph
ideal class on `X_T`. -/
theorem graphDivisorIdealClass_eq_of_abelJacobiMapToPicZeroFppf_eq {T : Over S}
    [Subsingleton (LineBundleClass T.left)]
    (hinj : Function.Injective ((relativePicardToFppfSheaf f).app (op T)))
    (x y : T ⟶ Over.mk f) (h : (abelJacobiMapToPicZeroFppf f hx₀).app (op T) ⟨x⟩ =
      (abelJacobiMapToPicZeroFppf f hx₀).app (op T) ⟨y⟩) :
    graphDivisorIdealClass f x = graphDivisorIdealClass f y := by
  have hdegree := lineBundleClass_mk_toInvertibleSheaf_eq_of_abelJacobiMapOfDegreeToPicZeroFppf_eq
    f hx₀ hinj
    ((graphDivisorDegreeOne f).app (op T) x) ((graphDivisorDegreeOne f).app (op T) y)
    ((abelJacobiMapOfDegreeToPicZeroFppf_one_app_graphDivisorDegreeOne f hx₀ (T := op T) x).trans
      (h.trans (abelJacobiMapOfDegreeToPicZeroFppf_one_app_graphDivisorDegreeOne
        f hx₀ (T := op T) y).symm))
  rw [graphDivisorIdealClass_def, graphDivisorIdealClass_def]
  refine (LineBundleClass.mk_toInvertibleSheaf_congr _ _ ?_).trans
    (hdegree.trans (LineBundleClass.mk_toInvertibleSheaf_congr _ _ ?_))
  · exact ((congrArg Subtype.val (graphDivisorDegreeOne_app_apply_val f (T := op T) x)).trans
      (graphDivisor_app_apply_val (f := f) (T := op T) x)).symm
  · exact (congrArg Subtype.val (graphDivisorDegreeOne_app_apply_val f (T := op T) y)).trans
      (graphDivisor_app_apply_val (f := f) (T := op T) y)

end

end TauCeti.AlgebraicGeometry
