/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.PicardScheme
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Trivialization
public import TauCeti.CategoryTheory.Monoidal.Grp.Difference
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Jacobi.Morphism
import TauCeti.CategoryTheory.Yoneda

/-!
# The section-free Abel map into `Pic¹` and the curve difference

Let `f : X ⟶ S` be a smooth proper family of geometrically connected curves. No section of `f` is
assumed. A `T`-point `x` of `X` has a graph `Γₓ ⊆ X_T`, and the class `a(x) = [𝒪(Γₓ)]` in the
relative Picard fppf sheaf has degree one on every geometric fibre. So the Abel map on points
(`abelMapToPicFppf`) lands in the degree-one component `Pic¹_{X/S}` (`abelMapToPicOneFppf`).
The **curve difference** `j(x, y) = a(y) - a(x) = [𝒪(Γ_y - Γ_x)]` of two points then lands in
`Pic⁰_{X/S}` (`curveDifferenceToPicZeroFppf`). Neither map chooses a point of `X` or of `Pic¹`;
a genus-one curve without a rational point is allowed.

When the components are representable, Yoneda turns these natural transformations into
morphisms of schemes over `S`:

* the section-free Abel morphism `abelMorphismToPicardComponent f : X ⟶ Pic¹_{X/S}`, whose
  composite with the inclusion `Pic¹_{X/S} ⟶ Pic_{X/S}` is the Abel morphism `abelMorphism f`
  when the Picard scheme is representable, and whose base change along any `g : S' ⟶ S` is the
  section-free Abel morphism of `S' ×_S X ⟶ S'`
  (`abelMorphismToPicardComponent_comp_picardComponentBaseChangeIso_hom`);
* the curve difference `curveDifference f : X ×_S X ⟶ Pic⁰_{X/S}`, characterized on `T`-points by
  `j(x, y) = [y] - [x]` for every `T`, nonreduced ones included.

The curve difference vanishes on the diagonal, changes sign when the factors are swapped and
satisfies the cocycle relation `j(y, z) + j(x, y) = j(x, z)` (written multiplicatively for the
group object `Pic⁰_{X/S}`). It is the difference of the `Pic⁰`-torsor `Pic¹` applied to
`(a₁(x), a₁(y))` (`lift_comp_diff_abelMorphismToPicardComponent`).

When `f` has a section `x₀`, the image of the Abel–Jacobi class of `x` in the Picard sheaf is
`a(x) - a(x₀)`, the curve difference is the difference `(x, y) ↦ i(y) - i(x)` of the pointed
Abel–Jacobi morphism `i = i_{𝒪(x₀)}` (`curveDifference_eq_difference`), so `j(x₀, y) = i(y)`,
and the torsor difference of `a₁(x₀)` and `a₁(x)` is `i(x)`
(`lift_comp_diff_abelMorphismToPicardComponent_basePoint`). Equivalently, the section-free Abel
morphism is the pointed Abel–Jacobi morphism followed by the trivialisation `a ↦ a + a₁(x₀)` of
`Pic¹_{X/S}` by the section `a₁(x₀)` (`abelJacobi_comp_picardComponentTrivialization_hom`), so one
is an isomorphism exactly when the other is.

## Main declarations

* `TauCeti.AlgebraicGeometry.abelMapToPicOneFppf`: the Abel map into `Pic¹_{X/S}`;
* `TauCeti.AlgebraicGeometry.curveDifferenceToPicZeroFppf`: the curve difference into
  `Pic⁰_{X/S}`;
* `TauCeti.AlgebraicGeometry.abelMorphismToPicardComponent`: the section-free Abel morphism
  `X ⟶ Pic¹_{X/S}`;
* `TauCeti.AlgebraicGeometry.abelMorphismOfDegree_curveDegreeOneRepresentableBy`: it is the Abel
  morphism on divisors of degree one;
* `TauCeti.AlgebraicGeometry.abelMorphismToPicardComponent_comp_picardComponentBaseChangeIso_hom`:
  its compatibility with base change;
* `TauCeti.AlgebraicGeometry.abelJacobi_comp_picardComponentTrivialization_hom`: for a section
  `x₀`, it is the pointed Abel–Jacobi morphism followed by translation by `a₁(x₀)`;
* `TauCeti.AlgebraicGeometry.curveDifference`: the curve difference morphism
  `X ×_S X ⟶ Pic⁰_{X/S}`.

## References

* V. Dimitrov, Z. Gao, P. Habegger, *Uniformity in Mordell–Lang for curves*, Ann. of Math. 194
  (2021), arXiv:2001.10276v3, §6.1.
* X. Yuan, *Arithmetic bigness and a uniform Bogomolov-type result*, arXiv:2108.05625v4, §2.2.1
  and Theorem 2.10(2).
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.3 (the Abel map); Definition 4.6 in the arXiv version,
  arXiv:math/0504020.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

/-! ### The Abel map into `Pic¹` and the curve difference on functors of points -/

/-- **The class of the graph of a point has degree one**: for a `T`-point `x` of `X`, the class
`[𝒪(Γₓ)]` lies in `Pic¹_{X/S}(T)`. -/
theorem abelMapToPicFppf_app_mem_relativePicardDegreeFppfSubfunctor_one {T : Over S}
    (x : T ⟶ Over.mk f) :
    (abelMapToPicFppf f).app (op T) ⟨x⟩ ∈ (relativePicardDegreeFppfSubfunctor f 1).obj (op T) := by
  have h := ((abelMapOfDegreeToPicardDegreeFppf f 1).app (op T)
    (ULift.up ((graphDivisorDegreeOne f).app (op T) x))).property
  rw [abelMapOfDegreeToPicardDegreeFppf_app_val, graphDivisorDegreeOne_app_apply_val,
    ← abelMapToPicFppf_app_eq_relativePicardToFppfSheafOfMul, Nat.cast_one] at h
  exact h

/-- **The section-free Abel map into `Pic¹`**: the natural transformation from the functor of
points of `X` to the degree-one component `Pic¹_{X/S}` of the relative Picard fppf sheaf, sending
a `T`-point `x` to the class of `𝒪(Γₓ)`. It needs no section of `f`. -/
def abelMapToPicOneFppf : yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1} ⟶
    (relativePicardDegreeFppfSubfunctor f 1).toFunctor :=
  Subfunctor.lift (abelMapToPicFppf f) (by
    rintro T _ ⟨⟨x⟩, rfl⟩
    exact abelMapToPicFppf_app_mem_relativePicardDegreeFppfSubfunctor_one f x)

/-- The Abel map into `Pic¹` is the Abel map into the relative Picard fppf sheaf. -/
@[simp↓]
lemma abelMapToPicOneFppf_app_val {T : Over S} (x : T ⟶ Over.mk f) :
    ((abelMapToPicOneFppf f).app (op T) ⟨x⟩).val = (abelMapToPicFppf f).app (op T) ⟨x⟩ :=
  (rfl)

/-- The **curve difference** class `j(x, y) = [𝒪(Γ_y)] - [𝒪(Γₓ)]` of a pair of `T`-points, a
section of `Pic⁰_{X/S}(T)`. -/
private def curveDifferenceClass {T : (Over S)ᵒᵖ} (p : T.unop ⟶ Over.mk f ⊗ Over.mk f) :
    (relativePicardDegreeFppfSubfunctor f 0).toFunctor.obj T :=
  ⟨(abelMapToPicFppf f).app T ⟨p ≫ snd _ _⟩ - (abelMapToPicFppf f).app T ⟨p ≫ fst _ _⟩,
    by
      have h := sub_mem_relativePicardDegreeFppfSubfunctor_obj f
        (abelMapToPicFppf_app_mem_relativePicardDegreeFppfSubfunctor_one f (p ≫ snd _ _))
        (abelMapToPicFppf_app_mem_relativePicardDegreeFppfSubfunctor_one f (p ≫ fst _ _))
      rwa [sub_self] at h⟩

/-- **The curve difference on functors of points**: the natural transformation from the functor
of points of `X ×_S X` to `Pic⁰_{X/S}` sending a pair `(x, y)` of `T`-points to the class of
`𝒪(Γ_y - Γₓ)`. It needs no section of `f`. -/
def curveDifferenceToPicZeroFppf : yoneda.obj (Over.mk f ⊗ Over.mk f) ⋙ uliftFunctor.{u + 1} ⟶
    (relativePicardDegreeFppfSubfunctor f 0).toFunctor where
  app T := TypeCat.ofHom fun p ↦ curveDifferenceClass f p.down
  naturality T T' φ := by
    ext ⟨p⟩
    refine Subtype.ext ?_
    dsimp
    simp only [curveDifferenceClass, Category.assoc, abelMapToPicFppf_app_comp]
    exact (relativePicardFppfSheaf_forget_map_sub f φ _ _).symm

/-- The curve difference of `(x, y)` is `[𝒪(Γ_y)] - [𝒪(Γₓ)]`. -/
@[simp↓]
lemma curveDifferenceToPicZeroFppf_app_val {T : Over S} (p : T ⟶ Over.mk f ⊗ Over.mk f) :
    ((curveDifferenceToPicZeroFppf f).app (op T) ⟨p⟩).val =
      (abelMapToPicFppf f).app (op T) ⟨p ≫ snd _ _⟩ -
        (abelMapToPicFppf f).app (op T) ⟨p ≫ fst _ _⟩ :=
  (rfl)

/-- **The Abel–Jacobi class in the Picard sheaf.** For a section `x₀` of `f`, the image in the
relative Picard fppf sheaf of the Abel–Jacobi class of a `T`-point `x` is `a(x) - a(x₀_T)`, the
difference of the classes of the graphs of `x` and of the base point. -/
theorem relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapToPicZeroFppf_app {x₀ : S ⟶ X}
    (hx₀ : x₀ ≫ f = 𝟙 S) {T : Over S} (x : T ⟶ Over.mk f) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app (op T)
        ((abelJacobiMapToPicZeroFppf f hx₀).app (op T) ⟨x⟩) =
      (abelMapToPicFppf f).app (op T) ⟨x⟩ -
        (abelMapToPicFppf f).app (op T) ⟨basePoint hx₀ T⟩ := by
  rw [← abelJacobiMapOfDegreeToPicZeroFppf_one_app_graphDivisorDegreeOne,
    relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app,
    abelMapOfDegreeToPicardDegreeFppf_app_val, abelMapOfDegreeToPicardDegreeFppf_app_val,
    graphDivisorDegreeOne_app_apply_val]
  simp only [pow_one, ← abelMapToPicFppf_app_eq_relativePicardToFppfSheafOfMul]

/-! ### The section-free Abel morphism into `Pic¹` -/

section PicOne

variable [HasPicardComponent f 1]

/-- **The section-free Abel morphism** `a₁ : X ⟶ Pic¹_{X/S}`: the morphism of schemes over `S`
representing the Abel map `x ↦ [𝒪(Γₓ)]` into the degree-one component. It needs no section
of `f`. -/
def abelMorphismToPicardComponent : Over.mk f ⟶ picardComponent f 1 :=
  (Functor.RepresentableBy.uliftYoneda (Over.mk f)).homOfNatTrans
    (picardComponentRepresentableBy f 1) (abelMapToPicOneFppf f)

/-- The section-free Abel morphism corresponds to the class of the diagonal, the graph of the
identity point of `X`. -/
theorem picardComponentRepresentableBy_homEquiv_abelMorphismToPicardComponent_val :
    ((picardComponentRepresentableBy f 1).homEquiv (abelMorphismToPicardComponent f)).val =
      (abelMapToPicFppf f).app (op (Over.mk f)) ⟨𝟙 _⟩ := by
  rw [abelMorphismToPicardComponent, Functor.RepresentableBy.homEquiv_homOfNatTrans,
    Functor.RepresentableBy.uliftYoneda_homEquiv_apply, abelMapToPicOneFppf_app_val]

/-- **The section-free Abel morphism on `T`-points**: `a₁(x)` is the class of `𝒪(Γₓ)`. -/
@[simp↓]
theorem picardComponentRepresentableBy_homEquiv_comp_abelMorphismToPicardComponent_val
    {T : Over S} (x : T ⟶ Over.mk f) :
    ((picardComponentRepresentableBy f 1).homEquiv
        (x ≫ abelMorphismToPicardComponent f)).val =
      (abelMapToPicFppf f).app (op T) ⟨x⟩ := by
  rw [abelMorphismToPicardComponent, Functor.RepresentableBy.homEquiv_comp_homOfNatTrans,
    Functor.RepresentableBy.uliftYoneda_homEquiv_apply, abelMapToPicOneFppf_app_val]

/-- The Abel morphism on divisors of degree one, represented by the curve, is the section-free Abel
morphism of the curve. -/
@[simp]
theorem abelMorphismOfDegree_curveDegreeOneRepresentableBy :
    abelMorphismOfDegree f (curveDegreeOneRepresentableBy f) (picardComponentRepresentableBy f 1) =
      abelMorphismToPicardComponent f := by
  refine (picardComponentRepresentableBy f 1).homEquiv.injective (Subtype.ext ?_)
  rw [picardComponentRepresentableBy_homEquiv_abelMorphismToPicardComponent_val,
    abelMapToPicFppf_app_eq_relativePicardToFppfSheafOfMul, ← graphDivisorDegreeOne_app_apply_val,
    ← curveDegreeOneRepresentableBy_homEquiv, ← representedAbelMapOfDegree_app_apply]
  simpa only [Category.id_comp] using homEquiv_comp_abelMorphismOfDegree_val f
    (curveDegreeOneRepresentableBy f) (picardComponentRepresentableBy f 1) (𝟙 _)

/-- The section-free Abel morphism into `Pic¹` followed by the inclusion of `Pic¹` into the
Picard scheme is the Abel morphism into the Picard scheme. -/
@[reassoc (attr := simp)]
theorem abelMorphismToPicardComponent_comp_picardComponentι [HasPicardScheme f] :
    abelMorphismToPicardComponent f ≫ picardComponentι f 1 = abelMorphism f := by
  refine (picardSchemeRepresentableBy f).homEquiv.injective ?_
  rw [picardSchemeRepresentableBy_homEquiv_comp_picardComponentι,
    picardSchemeRepresentableBy_homEquiv_abelMorphism,
    picardComponentRepresentableBy_homEquiv_abelMorphismToPicardComponent_val]

/-- **Base change of the section-free Abel morphism.** For `g : S' ⟶ S`, the section-free Abel
morphism of `X' = S' ×_S X ⟶ S'`, followed by the identification of `Pic¹_{X'/S'}` with the base
change of `Pic¹_{X/S}` (`picardComponentBaseChangeIso`), is the base change along `g` of the
section-free Abel morphism of `f`, under the identification `S' ×_S X ≅ X ×_S S'`. -/
@[reassoc]
theorem abelMorphismToPicardComponent_comp_picardComponentBaseChangeIso_hom {S' : Scheme.{u}}
    (g : S' ⟶ S) :
    abelMorphismToPicardComponent (pullback.fst g f) ≫ (picardComponentBaseChangeIso f g 1).hom =
      (Over.isoMk (pullbackSymmetry g f) (pullbackSymmetry_hom_comp_snd g f)).hom ≫
        (Over.pullback g).map (abelMorphismToPicardComponent f) := by
  apply ((Over.mapPullbackAdj g).homEquiv _ _).symm.injective
  apply (picardComponentRepresentableBy f 1).homEquiv.injective
  apply Subtype.ext
  rw [picardComponentRepresentableBy_homEquiv_baseChange,
    relativePicardDegreeFppfSubfunctorBaseChangeIso_hom_app_val,
    picardComponentRepresentableBy_homEquiv_abelMorphismToPicardComponent_val,
    relativePicardFppfSheafBaseChangeIso_hom_app_abelMapToPicFppf,
    Adjunction.homEquiv_naturality_right_symm,
    picardComponentRepresentableBy_homEquiv_comp_abelMorphismToPicardComponent_val]
  congr 3
  apply Over.OverMorphism.ext
  simp [Adjunction.homEquiv_counit, Over.mapPullbackAdj_counit_app]

end PicOne

/-! ### The curve difference morphism -/

section CurveDifference

variable [HasPicardComponent f 0]

/-- **The curve difference morphism** `j : X ×_S X ⟶ Pic⁰_{X/S}`, representing
`(x, y) ↦ [𝒪(Γ_y - Γₓ)]` (`picardComponentRepresentableBy_homEquiv_lift_comp_curveDifference_val`).
It needs no section of `f`. -/
def curveDifference : Over.mk f ⊗ Over.mk f ⟶ picardComponent f 0 :=
  (Functor.RepresentableBy.uliftYoneda (Over.mk f ⊗ Over.mk f)).homOfNatTrans
    (picardComponentRepresentableBy f 0) (curveDifferenceToPicZeroFppf f)

/-- The curve difference corresponds to `[𝒪(Γ_{pr₂})] - [𝒪(Γ_{pr₁})]`, its value at the identity
point of `X ×_S X`. -/
theorem picardComponentRepresentableBy_homEquiv_curveDifference_val :
    ((picardComponentRepresentableBy f 0).homEquiv (curveDifference f)).val =
      (abelMapToPicFppf f).app (op (Over.mk f ⊗ Over.mk f)) ⟨snd _ _⟩ -
        (abelMapToPicFppf f).app (op (Over.mk f ⊗ Over.mk f)) ⟨fst _ _⟩ := by
  rw [curveDifference, Functor.RepresentableBy.homEquiv_homOfNatTrans,
    Functor.RepresentableBy.uliftYoneda_homEquiv_apply, curveDifferenceToPicZeroFppf_app_val,
    Category.id_comp, Category.id_comp]

/-- **The curve difference on `T`-points**: `j(x, y)` is the class of `𝒪(Γ_y) ⊗ 𝒪(Γₓ)⁻¹`, that
is `[y] - [x]`. -/
@[simp↓]
theorem picardComponentRepresentableBy_homEquiv_lift_comp_curveDifference_val {T : Over S}
    (x y : T ⟶ Over.mk f) :
    ((picardComponentRepresentableBy f 0).homEquiv (lift x y ≫ curveDifference f)).val =
      (abelMapToPicFppf f).app (op T) ⟨y⟩ - (abelMapToPicFppf f).app (op T) ⟨x⟩ := by
  rw [curveDifference, Functor.RepresentableBy.homEquiv_comp_homOfNatTrans,
    Functor.RepresentableBy.uliftYoneda_homEquiv_apply, curveDifferenceToPicZeroFppf_app_val,
    lift_fst, lift_snd]

/-- The curve difference vanishes on the diagonal: `j(x, x) = 0`. -/
@[simp]
theorem lift_self_comp_curveDifference {T : Over S} (x : T ⟶ Over.mk f) :
    lift x x ≫ curveDifference f = 1 := by
  refine (picardComponentRepresentableBy f 0).homEquiv.injective (Subtype.ext ?_)
  rw [picardComponentRepresentableBy_homEquiv_lift_comp_curveDifference_val, sub_self,
    picardComponentRepresentableBy_homEquiv_one_val]

/-- Swapping the two points changes the sign of the curve difference: `j(y, x) = -j(x, y)`. -/
theorem lift_comp_curveDifference_swap {T : Over S} (x y : T ⟶ Over.mk f) :
    lift y x ≫ curveDifference f = (lift x y ≫ curveDifference f)⁻¹ := by
  refine (picardComponentRepresentableBy f 0).homEquiv.injective (Subtype.ext ?_)
  rw [picardComponentRepresentableBy_homEquiv_inv_val,
    picardComponentRepresentableBy_homEquiv_lift_comp_curveDifference_val,
    picardComponentRepresentableBy_homEquiv_lift_comp_curveDifference_val, neg_sub]

/-- The **cocycle relation** of the curve difference: `j(y, z) + j(x, y) = j(x, z)`. -/
theorem lift_comp_curveDifference_mul_lift_comp_curveDifference {T : Over S}
    (x y z : T ⟶ Over.mk f) :
    (lift y z ≫ curveDifference f) * (lift x y ≫ curveDifference f) =
      lift x z ≫ curveDifference f := by
  refine (picardComponentRepresentableBy f 0).homEquiv.injective (Subtype.ext ?_)
  rw [picardComponentRepresentableBy_homEquiv_mul_val,
    picardComponentRepresentableBy_homEquiv_lift_comp_curveDifference_val,
    picardComponentRepresentableBy_homEquiv_lift_comp_curveDifference_val,
    picardComponentRepresentableBy_homEquiv_lift_comp_curveDifference_val, sub_add_sub_cancel]

/-- **The curve difference is the torsor difference of the Abel morphism**: `j(x, y)` is the
difference `δ(a₁(x), a₁(y))` in the `Pic⁰_{X/S}`-torsor `Pic¹_{X/S}`. -/
theorem lift_comp_diff_abelMorphismToPicardComponent [HasPicardComponent f 1] :
    lift (fst _ _ ≫ abelMorphismToPicardComponent f) (snd _ _ ≫ abelMorphismToPicardComponent f) ≫
        ModObj.diff (picardComponent f 0) (picardComponent f 1) = curveDifference f := by
  refine (picardComponentRepresentableBy f 0).homEquiv.injective (Subtype.ext ?_)
  rw [picardComponentRepresentableBy_homEquiv_diff_val,
    picardComponentRepresentableBy_homEquiv_comp_abelMorphismToPicardComponent_val,
    picardComponentRepresentableBy_homEquiv_comp_abelMorphismToPicardComponent_val,
    picardComponentRepresentableBy_homEquiv_curveDifference_val]

section Pointed

variable {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- **The curve difference of a pointed family.** If `f` has a section `x₀`, the curve
difference is the difference `(x, y) ↦ i(y) - i(x)` of the pointed Abel–Jacobi morphism
`i = i_{𝒪(x₀)} : X ⟶ Pic⁰_{X/S}`. -/
theorem curveDifference_eq_difference :
    curveDifference f =
      GrpObj.difference (abelJacobi f hx₀ (picardComponentZeroRepresentableBy f)) := by
  refine (picardComponentRepresentableBy f 0).homEquiv.injective (Subtype.ext ?_)
  rw [picardComponentRepresentableBy_homEquiv_curveDifference_val, GrpObj.difference_def,
    div_eq_mul_inv, picardComponentRepresentableBy_homEquiv_mul_val,
    picardComponentRepresentableBy_homEquiv_inv_val]
  simp only
    [← relativePicardDegreeZeroFppfSheafι_hom_app_picardComponentZeroRepresentableBy_homEquiv,
    homEquiv_comp_abelJacobi,
    relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapToPicZeroFppf_app]
  abel

/-- For a section `x₀`, the curve difference from the base point is the pointed Abel–Jacobi
morphism: `j(x₀, y) = i(y)`. -/
@[simp]
theorem lift_basePoint_comp_curveDifference {T : Over S} (y : T ⟶ Over.mk f) :
    lift (basePoint hx₀ T) y ≫ curveDifference f =
      y ≫ abelJacobi f hx₀ (picardComponentZeroRepresentableBy f) := by
  rw [curveDifference_eq_difference f hx₀, GrpObj.lift_comp_difference, basePoint_comp_abelJacobi,
    div_one]

/-- **The section-free Abel morphism and the pointed Abel–Jacobi morphism.** For a section `x₀`,
the torsor difference `δ(a₁(x₀), a₁(x))` in `Pic¹_{X/S}` is the pointed Abel–Jacobi class
`i(x) = [𝒪(Γₓ - x₀)]`. -/
theorem lift_comp_diff_abelMorphismToPicardComponent_basePoint [HasPicardComponent f 1]
    {T : Over S} (x : T ⟶ Over.mk f) :
    lift (basePoint hx₀ T ≫ abelMorphismToPicardComponent f)
        (x ≫ abelMorphismToPicardComponent f) ≫
        ModObj.diff (picardComponent f 0) (picardComponent f 1) =
      x ≫ abelJacobi f hx₀ (picardComponentZeroRepresentableBy f) := by
  rw [← lift_basePoint_comp_curveDifference f hx₀, ← lift_comp_diff_abelMorphismToPicardComponent,
    comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

/-- **The section-free Abel morphism of a pointed family.** For a section `x₀`, the section-free
Abel morphism `a₁ : X ⟶ Pic¹_{X/S}`, `x ↦ [𝒪(Γₓ)]`, is the pointed Abel–Jacobi morphism
`i : X ⟶ Pic⁰_{X/S}`, `x ↦ [𝒪(Γₓ - x₀)]`, followed by the trivialisation `a ↦ a + a₁(x₀)` of the
torsor `Pic¹_{X/S}` by its section `a₁(x₀) = [𝒪(x₀)]`. -/
@[reassoc]
theorem abelJacobi_comp_picardComponentTrivialization_hom [HasPicardComponent f 1] :
    abelJacobi f hx₀ (picardComponentZeroRepresentableBy f) ≫
        (picardComponentTrivialization
          (basePoint hx₀ (𝟙_ (Over S)) ≫ abelMorphismToPicardComponent f)).hom =
      abelMorphismToPicardComponent f := by
  refine (picardComponentRepresentableBy f 1).homEquiv.injective (Subtype.ext ?_)
  rw [← Category.id_comp (abelJacobi f hx₀ _ ≫ _), ← Category.assoc,
    picardComponentRepresentableBy_homEquiv_comp_picardComponentTrivialization_hom_val,
    ← lift_comp_diff_abelMorphismToPicardComponent_basePoint f hx₀,
    picardComponentRepresentableBy_homEquiv_diff_val, ← Category.assoc, comp_basePoint,
    sub_add_cancel, Category.id_comp]

end Pointed

end CurveDifference

end

end TauCeti.AlgebraicGeometry
