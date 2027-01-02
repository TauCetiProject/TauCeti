/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.CurveDifference
import TauCeti.CategoryTheory.Limits.Shapes.IsTerminal
import TauCeti.CategoryTheory.Yoneda

/-!
# The Abel–Jacobi morphism normalized by a global class of degree `d`

Let `f : X ⟶ S` be a smooth proper family of geometrically connected curves, with no section
assumed. Fix an integer `d` and a global section `α` of the degree-`d` component `Picᵈ_{X/S}` of
the relative Picard fppf sheaf, for instance the class of an actual line bundle on `X` of
constant relative degree `d` (`picardSheafPoints.ofLineBundleClass`). Sending a `T`-point `x` of
`X` to the class

  `i_α(x) = d • [𝒪(Γₓ)] - α_T = [𝒪(d Γₓ) ⊗ α_T⁻¹]`

gives a natural transformation from the functor of points of `X` to `Pic⁰_{X/S}`
(`abelJacobiMapOfClassToPicZeroFppf`), and, when `Pic⁰_{X/S}` is representable, the
**Abel–Jacobi morphism normalized by `α`**, `abelJacobiOfClass f α : X ⟶ Pic⁰_{X/S}`. It exists
for every `d`, including `d = 0` and negative `d`. It needs no section of `f`, only a global
class of degree `d`; for `d ≠ 1` this is weaker than a rational point of `Pic¹_{X/S}`.

The file proves the following properties. The identities between morphisms over `S` hold on
`T`-points for every test scheme `T`, nonreduced ones included:

* the point formula `i_α(x) = d • [𝒪(Γₓ)] - α_T`
  (`picardComponentRepresentableBy_homEquiv_comp_abelJacobiOfClass_val`), and for the class of
  an actual line bundle `L` on `X`, `i_α(x) = [𝒪(d Γₓ) ⊗ L_T⁻¹]`
  (`picardComponentRepresentableBy_homEquiv_comp_abelJacobiOfClass_val_ofLineBundleClass`);
* changing the normalizing class translates: for `α`, `β` of the same degree,
  `i_β = i_α · (α - β)` (`abelJacobiOfClass_eq_mul`);
* in degree zero the morphism is the constant section `-α` (`abelJacobiOfClass_of_degree_zero`);
* in degree one it is the torsor difference `δ(α, a₁(x))` in `Pic¹_{X/S}` of `α` and the
  section-free Abel morphism `a₁` (`lift_toUnit_comp_diff_abelMorphismToPicardComponent`), that
  is, the translate of `a₁` to degree zero by `α`
  (`abelMorphismToPicardComponent_comp_picardComponentIsoOfSection_hom`);
* its difference `(x, y) ↦ i_α(y) - i_α(x)` is `d` times the curve difference
  `j(x, y) = [y] - [x]` (`difference_abelJacobiOfClass`), so it is the curve difference itself
  for `d = 1` (`difference_abelJacobiOfClass_of_degree_one`);
* **pointed factorization**: if `f` has a section `x₀`, then
  `i_α = i^d · β` with `i = i_{𝒪(x₀)}` the pointed Abel–Jacobi morphism and
  `β = d • [𝒪(x₀)] - α` (`abelJacobiOfClass_eq_abelJacobi_zpow_mul`), and for `α = [𝒪(x₀)]`
  this is the pointed Abel–Jacobi morphism itself
  (`abelJacobiOfClass_abelMapToPicOneFppf_basePoint`).

## Main declarations

* `TauCeti.AlgebraicGeometry.abelJacobiMapOfClassToPicZeroFppf`: the natural transformation
  `x ↦ d • [𝒪(Γₓ)] - α_T` into `Pic⁰_{X/S}`;
* `TauCeti.AlgebraicGeometry.abelJacobiOfClass`: the represented morphism `X ⟶ Pic⁰_{X/S}`.

## References

* X. Yuan, *Arithmetic bigness and a uniform Bogomolov-type result*, arXiv:2108.05625v4,
  §2.2.1, and the proof of Proposition 2.6.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.4 (the Abel map); arXiv:math/0504020.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

/-! ### The normalized Abel–Jacobi map on functors of points -/

section FunctorOfPoints

variable {f} {d : ℤ}
  (α : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj (op (Over.mk (𝟙 S))))

/-- The class `d • [𝒪(Γₓ)] - α_T` of a `T`-point `x`, a section of `Pic⁰_{X/S}(T)`. -/
private def abelJacobiOfClassClass {T : (Over S)ᵒᵖ} (x : T.unop ⟶ Over.mk f) :
    (relativePicardDegreeFppfSubfunctor f 0).toFunctor.obj T :=
  ⟨d • (abelMapToPicFppf f).app T ⟨x⟩ - ((relativePicardFppfSheaf f).obj ⋙
      forget AddCommGrpCat).map (Over.mkIdTerminal.from T.unop).op α.val, by
    have h := sub_mem_relativePicardDegreeFppfSubfunctor_obj f
      (zsmul_mem_relativePicardDegreeFppfSubfunctor_obj f
        (abelMapToPicFppf_app_mem_relativePicardDegreeFppfSubfunctor_one f x) d)
      (((relativePicardDegreeFppfSubfunctor f d).toFunctor.map
        (Over.mkIdTerminal.from T.unop).op α).property)
    rwa [_root_.mul_one, sub_self] at h⟩

variable (f) in
/-- **The Abel–Jacobi map normalized by a global class `α` of degree `d`**, on functors of points:
the natural transformation from the functor of points of `X` to `Pic⁰_{X/S}` sending a `T`-point
`x` to the class `d • [𝒪(Γₓ)] - α_T` of `𝒪(d Γₓ) ⊗ α_T⁻¹`. It needs no section of `f`. -/
def abelJacobiMapOfClassToPicZeroFppf :
    yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1} ⟶
      (relativePicardDegreeFppfSubfunctor f 0).toFunctor where
  app T := TypeCat.ofHom fun x ↦ abelJacobiOfClassClass α x.down
  naturality T T' φ := by
    ext ⟨x⟩
    refine Subtype.ext ?_
    dsimp only [TypeCat.Fun.toFun_apply, yoneda_obj_map, uliftFunctor_map, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk, types_comp_apply, Subfunctor.toFunctor_map, abelJacobiOfClassClass]
    rw [relativePicardFppfSheaf_forget_map_sub, relativePicardFppfSheaf_forget_map_zsmul,
      ← abelMapToPicFppf_app_comp,
      ← Over.mkIdTerminal.map_op_map_from_op_apply
        ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat) φ.unop α.val, Quiver.Hom.op_unop]
    -- The two sides now differ only by `(yoneda.obj _ ⋙ uliftFunctor).map φ ⟨x⟩ = ⟨φ.unop ≫ x⟩`.
    rfl

/-- The normalized Abel–Jacobi map sends `x` to `d • [𝒪(Γₓ)] - α_T`. -/
@[simp↓]
lemma abelJacobiMapOfClassToPicZeroFppf_app_val {T : Over S} (x : T ⟶ Over.mk f) :
    ((abelJacobiMapOfClassToPicZeroFppf f α).app (op T) ⟨x⟩).val =
      d • (abelMapToPicFppf f).app (op T) ⟨x⟩ - ((relativePicardFppfSheaf f).obj ⋙
        forget AddCommGrpCat).map (Over.mkIdTerminal.from T).op α.val :=
  (rfl)

end FunctorOfPoints

/-! ### The represented normalized Abel–Jacobi morphism -/

variable [HasPicardComponent f 0]

section Represented

variable {f} {d : ℤ}
  (α : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj (op (Over.mk (𝟙 S))))

variable (f) in
/-- **The Abel–Jacobi morphism normalized by a global class `α` of degree `d`**,
`i_α : X ⟶ Pic⁰_{X/S}`, the morphism of schemes over `S` representing `x ↦ [𝒪(d Γₓ) ⊗ α_T⁻¹]`
(`picardComponentRepresentableBy_homEquiv_comp_abelJacobiOfClass_val`). It needs no section of
`f`, and exists for every integer `d`. -/
def abelJacobiOfClass : Over.mk f ⟶ picardComponent f 0 :=
  (Functor.RepresentableBy.uliftYoneda (Over.mk f)).homOfNatTrans
    (picardComponentRepresentableBy f 0) (abelJacobiMapOfClassToPicZeroFppf f α)

/-- The normalized Abel–Jacobi morphism corresponds to the class `d • [𝒪(Δ)] - α_X` of the
universal point, the identity point of `X` with graph the diagonal `Δ`. -/
theorem picardComponentRepresentableBy_homEquiv_abelJacobiOfClass_val :
    ((picardComponentRepresentableBy f 0).homEquiv (abelJacobiOfClass f α)).val =
      d • (abelMapToPicFppf f).app (op (Over.mk f)) ⟨𝟙 _⟩ - ((relativePicardFppfSheaf f).obj ⋙
        forget AddCommGrpCat).map (Over.mkIdTerminal.from (Over.mk f)).op α.val := by
  rw [abelJacobiOfClass, Functor.RepresentableBy.homEquiv_homOfNatTrans,
    Functor.RepresentableBy.uliftYoneda_homEquiv_apply, abelJacobiMapOfClassToPicZeroFppf_app_val]

/-- **The normalized Abel–Jacobi morphism on `T`-points**: `i_α(x)` is the class
`d • [𝒪(Γₓ)] - α_T` of `𝒪(d Γₓ) ⊗ α_T⁻¹`. -/
@[simp↓]
theorem picardComponentRepresentableBy_homEquiv_comp_abelJacobiOfClass_val {T : Over S}
    (x : T ⟶ Over.mk f) :
    ((picardComponentRepresentableBy f 0).homEquiv (x ≫ abelJacobiOfClass f α)).val =
      d • (abelMapToPicFppf f).app (op T) ⟨x⟩ - ((relativePicardFppfSheaf f).obj ⋙
        forget AddCommGrpCat).map (Over.mkIdTerminal.from T).op α.val := by
  rw [abelJacobiOfClass, Functor.RepresentableBy.homEquiv_comp_homOfNatTrans,
    Functor.RepresentableBy.uliftYoneda_homEquiv_apply,
    abelJacobiMapOfClassToPicZeroFppf_app_val]

/-- **The Abel–Jacobi morphism normalized by an actual line bundle.** If `α` is the class of a
line bundle `L` on `X` of constant relative degree `d`, then `i_α(x)` is the class
`d • [𝒪(Γₓ)] - [L_T]` of `𝒪(d Γₓ) ⊗ L_T⁻¹`, where `L_T` is the pullback of `L` to `X_T`. -/
theorem picardComponentRepresentableBy_homEquiv_comp_abelJacobiOfClass_val_ofLineBundleClass
    (a : LineBundleClass X)
    (ha : picardSheafPoints.ofLineBundleClass f (Additive.ofMul a) ∈
      (relativePicardDegreeFppfSubfunctor f d).obj (op (Over.mk (𝟙 S))))
    {T : Over S} (x : T ⟶ Over.mk f) :
    ((picardComponentRepresentableBy f 0).homEquiv (x ≫ abelJacobiOfClass f ⟨_, ha⟩)).val =
      d • (abelMapToPicFppf f).app (op T) ⟨x⟩ -
        (Functor.whiskerRight (relativePicardToFppfSheaf f) (forget AddCommGrpCat)).app (op T)
          (relativePicardAddPresheafMk f (op T)
            (LineBundleClass.pullback (pullback.snd T.hom f) a)) := by
  rw [picardComponentRepresentableBy_homEquiv_comp_abelJacobiOfClass_val]
  congr 1
  exact picardSheafPoints.map_ofLineBundleClass f _ (Additive.ofMul a)

/-- **Changing the normalizing class translates the Abel–Jacobi morphism**: for global classes
`α`, `β` of the same degree `d`, `i_β = i_α · c`, where `c` is the global point of `Pic⁰_{X/S}`
with class `α - β`. -/
theorem abelJacobiOfClass_eq_mul
    (β : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj (op (Over.mk (𝟙 S))))
    (c : 𝟙_ (Over S) ⟶ picardComponent f 0)
    (hc : ((picardComponentRepresentableBy f 0).homEquiv c).val = α.val - β.val) :
    abelJacobiOfClass f β = abelJacobiOfClass f α * (toUnit _ ≫ c) := by
  refine (picardComponentRepresentableBy f 0).homEquiv.injective (Subtype.ext ?_)
  rw [picardComponentRepresentableBy_homEquiv_abelJacobiOfClass_val,
    picardComponentRepresentableBy_homEquiv_mul_val,
    picardComponentRepresentableBy_homEquiv_abelJacobiOfClass_val,
    picardComponentRepresentableBy_homEquiv_toUnit_comp_val, hc,
    relativePicardFppfSheaf_forget_map_sub]
  abel

/-- **The degree-zero Abel–Jacobi morphism is constant**: for a global class `α` of degree zero,
`i_α` is the constant section `-α`, that is, `x ↦ c` for the global point `c` of `Pic⁰_{X/S}`
with class `-α`. -/
theorem abelJacobiOfClass_of_degree_zero
    (α : (relativePicardDegreeFppfSubfunctor f 0).toFunctor.obj (op (Over.mk (𝟙 S))))
    (c : 𝟙_ (Over S) ⟶ picardComponent f 0)
    (hc : ((picardComponentRepresentableBy f 0).homEquiv c).val = -α.val) :
    abelJacobiOfClass f α = toUnit _ ≫ c := by
  refine (picardComponentRepresentableBy f 0).homEquiv.injective (Subtype.ext ?_)
  rw [picardComponentRepresentableBy_homEquiv_abelJacobiOfClass_val,
    picardComponentRepresentableBy_homEquiv_toUnit_comp_val, hc,
    relativePicardFppfSheaf_forget_map_neg, zero_smul, zero_sub]

/-- **The difference of the normalized Abel–Jacobi morphism is `d` times the curve difference**:
`i_α(y) - i_α(x) = d • j(x, y)`. It does not depend on `α`. -/
theorem difference_abelJacobiOfClass :
    GrpObj.difference (abelJacobiOfClass f α) = curveDifference f ^ d := by
  refine (picardComponentRepresentableBy f 0).homEquiv.injective (Subtype.ext ?_)
  rw [GrpObj.difference_def, div_eq_mul_inv, picardComponentRepresentableBy_homEquiv_mul_val,
    picardComponentRepresentableBy_homEquiv_inv_val,
    picardComponentRepresentableBy_homEquiv_comp_abelJacobiOfClass_val,
    picardComponentRepresentableBy_homEquiv_comp_abelJacobiOfClass_val,
    picardComponentRepresentableBy_homEquiv_zpow_val,
    picardComponentRepresentableBy_homEquiv_curveDifference_val, smul_sub]
  abel

/-- For a global class `α` of degree one, the difference of the normalized Abel–Jacobi morphism
is the curve difference: `j(x, y) = i_α(y) - i_α(x)`. -/
theorem difference_abelJacobiOfClass_of_degree_one
    (α : (relativePicardDegreeFppfSubfunctor f 1).toFunctor.obj (op (Over.mk (𝟙 S)))) :
    GrpObj.difference (abelJacobiOfClass f α) = curveDifference f := by
  rw [difference_abelJacobiOfClass, zpow_one]

/-- **In degree one the normalized Abel–Jacobi morphism is a torsor difference**: for a global
point `α` of `Pic¹_{X/S}`, `i_α(x)` is the difference `δ(α, a₁(x))` in the `Pic⁰_{X/S}`-torsor
`Pic¹_{X/S}` of `α` and the section-free Abel morphism `a₁`. -/
theorem lift_toUnit_comp_diff_abelMorphismToPicardComponent [HasPicardComponent f 1]
    (α : 𝟙_ (Over S) ⟶ picardComponent f 1) :
    lift (toUnit _ ≫ α) (abelMorphismToPicardComponent f) ≫
        ModObj.diff (picardComponent f 0) (picardComponent f 1) =
      abelJacobiOfClass f ((picardComponentRepresentableBy f 1).homEquiv α) := by
  refine (picardComponentRepresentableBy f 0).homEquiv.injective (Subtype.ext ?_)
  rw [picardComponentRepresentableBy_homEquiv_diff_val,
    picardComponentRepresentableBy_homEquiv_abelMorphismToPicardComponent_val,
    picardComponentRepresentableBy_homEquiv_abelJacobiOfClass_val, one_smul,
    picardComponentRepresentableBy_homEquiv_toUnit_comp_val]

/-- **In degree one the normalized Abel–Jacobi morphism is a translate of the Abel morphism**: for a
global point `x` of `Pic¹_{X/S}`, translation to degree zero by `x` (`picardComponentIsoOfSection`)
carries the section-free Abel morphism `a₁` to the Abel–Jacobi morphism normalized by `x`. The
target is an arbitrary scheme `J` representing the degree-zero Picard sheaf. -/
theorem abelMorphismToPicardComponent_comp_picardComponentIsoOfSection_hom
    [HasPicardComponent f 1] (x : 𝟙_ (Over S) ⟶ picardComponent f 1) {J : Over S}
    (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙
      forget AddCommGrpCat).RepresentableBy J) :
    abelMorphismToPicardComponent f ≫ (picardComponentIsoOfSection x hPic).hom =
      abelJacobiOfClass f ((picardComponentRepresentableBy f 1).homEquiv x) ≫
        ((picardComponentZeroRepresentableBy f).uniqueUpToIso hPic).hom := by
  rw [← Iso.comp_inv_eq, Category.assoc]
  refine (picardComponentRepresentableBy f 0).homEquiv.injective (Subtype.ext ?_)
  rw [← relativePicardDegreeZeroFppfSheafι_hom_app_picardComponentZeroRepresentableBy_homEquiv,
    ← Category.assoc, Functor.RepresentableBy.homEquiv_comp_uniqueUpToIso_inv,
    relativePicardDegreeZeroFppfSheafι_hom_app_homEquiv_comp_picardComponentIsoOfSection_hom,
    picardComponentRepresentableBy_homEquiv_abelMorphismToPicardComponent_val,
    picardComponentRepresentableBy_homEquiv_abelJacobiOfClass_val, one_smul,
    picardComponentRepresentableBy_homEquiv_toUnit_comp_val]

/-! ### Comparison with the pointed Abel–Jacobi morphism -/

section Pointed

variable {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- **Pointed factorization of the normalized Abel–Jacobi morphism.** If `f` has a section
`x₀`, then `i_α = i^d · c`, where `i = i_{𝒪(x₀)}` is the pointed Abel–Jacobi morphism and `c` is
the global point of `Pic⁰_{X/S}` with class `d • [𝒪(x₀)] - α`. On points:
`[d Γₓ - α_T] = d • [Γₓ - x₀_T] + [d x₀_T - α_T]`. -/
theorem abelJacobiOfClass_eq_abelJacobi_zpow_mul (c : 𝟙_ (Over S) ⟶ picardComponent f 0)
    (hc : ((picardComponentRepresentableBy f 0).homEquiv c).val =
      d • (abelMapToPicFppf f).app (op (Over.mk (𝟙 S))) ⟨basePoint hx₀ _⟩ - α.val) :
    abelJacobiOfClass f α =
      abelJacobi f hx₀ (picardComponentZeroRepresentableBy f) ^ d * (toUnit _ ≫ c) := by
  refine (picardComponentRepresentableBy f 0).homEquiv.injective (Subtype.ext ?_)
  have key (T : Over S) :
      (abelMapToPicFppf f).app (op T) ⟨basePoint hx₀ T⟩ =
        ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map (Over.mkIdTerminal.from T).op
          ((abelMapToPicFppf f).app (op (Over.mk (𝟙 S))) ⟨basePoint hx₀ _⟩) := by
    rw [← comp_basePoint hx₀ (Over.mkIdTerminal.from T)]
    exact abelMapToPicFppf_app_comp (Over.mkIdTerminal.from T).op _
  have hi : ((picardComponentRepresentableBy f 0).homEquiv
      (abelJacobi f hx₀ (picardComponentZeroRepresentableBy f))).val =
        (abelMapToPicFppf f).app (op (Over.mk f)) ⟨𝟙 _⟩ -
          (abelMapToPicFppf f).app (op (Over.mk f)) ⟨basePoint hx₀ _⟩ := by
    rw [← relativePicardDegreeZeroFppfSheafι_hom_app_picardComponentZeroRepresentableBy_homEquiv,
      homEquiv_abelJacobi,
      relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapToPicZeroFppf_app]
  rw [picardComponentRepresentableBy_homEquiv_abelJacobiOfClass_val,
    picardComponentRepresentableBy_homEquiv_mul_val,
    picardComponentRepresentableBy_homEquiv_zpow_val, hi, smul_sub,
    picardComponentRepresentableBy_homEquiv_toUnit_comp_val, hc,
    relativePicardFppfSheaf_forget_map_sub, relativePicardFppfSheaf_forget_map_zsmul, ← key]
  abel

/-- **The normalized Abel–Jacobi morphism of a section is the pointed one**: for a section `x₀`
of `f` and `α = [𝒪(x₀)]` of degree one, `i_α` is the pointed Abel–Jacobi morphism
`x ↦ [𝒪(Γₓ - x₀_T)]`. -/
theorem abelJacobiOfClass_abelMapToPicOneFppf_basePoint :
    abelJacobiOfClass f ((abelMapToPicOneFppf f).app (op (Over.mk (𝟙 S))) ⟨basePoint hx₀ _⟩) =
      abelJacobi f hx₀ (picardComponentZeroRepresentableBy f) := by
  rw [abelJacobiOfClass_eq_abelJacobi_zpow_mul _ hx₀ 1 ?_, zpow_one, MonObj.comp_one,
    _root_.mul_one]
  rw [picardComponentRepresentableBy_homEquiv_one_val, one_smul, abelMapToPicOneFppf_app_val,
    sub_self]

end Pointed

end Represented

end

end TauCeti.AlgebraicGeometry
