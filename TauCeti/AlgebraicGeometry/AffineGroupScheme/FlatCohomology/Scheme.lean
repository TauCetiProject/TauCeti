/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.FlatCohomology
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points
public import TauCeti.AlgebraicGeometry.Sites.Fppf.AffineCohomology
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

/-!
# Flat cohomology as fppf cohomology of schemes

Let `G` be a commutative finite locally free group scheme over a commutative ring `R`. Its flat
cohomology `Hⁿ_fppf(A, G)` (`TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.flatCohomology`)
is defined on Tau Ceti's affine fppf site of `R`, with coefficients in the sheaf of convolution
points of the coordinate Hopf algebra of `G`. This file identifies it with the fppf cohomology
`Hⁿ_fppf(Spec A, G)` of the affine scheme `Spec A` on the big fppf site of schemes over `Spec R`
(`AlgebraicGeometry.Scheme.fppfCohomology`), with coefficients in the sheaf `T ↦ Hom_R(T, G)` of
points of the group scheme `G` itself.

* The points `T ↦ Hom_R(T, G)` of `G`, written additively, form a sheaf of abelian groups for the
  fpqc topology on schemes over `Spec R` (`schemePointsSheaf G`), since the underlying presheaf of
  sets is representable and the fpqc topology is subcanonical.
* On the affine site, the points of `G` with values in `Spec A` are the convolution points
  `H_G → A` of the coordinate Hopf algebra (`schemePointsMulEquiv`), naturally in `A`
  (`algSpecSchemePointsIso`). Hence the coefficient sheaf of `G` is the restriction along `algSpec`
  of the fppf lift of `schemePointsSheaf G` (`coefficientSheafIsoAlgSpec`).
* Since `algSpec` is a dense subsite, `Ext` groups on the affine site compute fppf cohomology of
  affine schemes (`AlgebraicGeometry.Scheme.fppfCohomology.algSpecEquiv`). This gives
  `flatCohomologyAddEquivFppfCohomology : Hⁿ_fppf(A, G) ≃+ Hⁿ_fppf(Spec A, G)`, natural in `A`
  (`flatCohomologyAddEquivFppfCohomology_naturality`), and in degree zero the identification of
  convolution points with scheme points
  (`zeroEquivFppfSheafLift_flatCohomologyAddEquivFppfCohomology`).

## Main declarations

* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.schemePointsSheaf`: the fpqc sheaf of points
  of `G` on the big site of schemes over `Spec R`;
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.schemePointsMulEquiv` and
  `algSpecSchemePointsIso`: points of `G` in `Spec A` are convolution points of `H_G` in `A`;
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.coefficientSheafIsoAlgSpec`: the coefficient
  sheaf of `G` is the restriction of the big-site sheaf of points;
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.flatCohomologyAddEquivFppfCohomology`: the
  comparison `Hⁿ_fppf(A, G) ≃+ Hⁿ_fppf(Spec A, G)`.

## References

* K. Česnavičius and P. Scholze, *Purity for flat cohomology*, Ann. of Math. 199 (2024),
  §5.2.5.
* J. S. Milne, *Étale cohomology*, Chapter II, §1 and Chapter III, §1.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe w u

namespace TauCeti

namespace FiniteLocallyFreeCommAffineGroupSchemeCat

variable {R : Type u} [CommRing R]
  (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))

/-! ### The big-site sheaf of points -/

/-- The sheaf of points of `G` on the big fpqc site of schemes over `Spec R`: it sends an
`R`-scheme `T` to the abelian group of morphisms `T ⟶ G` over `Spec R`, under the pointwise
group law of `G`, written additively. A morphism of `R`-schemes acts by precomposition.

The body is exposed so that its sections can be read as morphisms into `G`. -/
@[expose]
noncomputable def schemePointsSheaf :
    Sheaf (Scheme.fpqcTopology.over (Spec (CommRingCat.of R))) AddCommGrpCat.{u} :=
  ⟨CommGrp.yonedaModule (CommGrp.mk G.obj.obj.X) ⋙ forget₂ _ AddCommGrpCat, by
    refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u}) ?_
    rw [isSheaf_iff_isSheaf_of_type]
    -- Forgetting the group structure leaves the representable presheaf `T ↦ (T ⟶ G)`, up to
    -- `Additive`, and the fpqc topology is subcanonical.
    have e : (CommGrp.yonedaModule (CommGrp.mk G.obj.obj.X) ⋙ forget₂ _ AddCommGrpCat) ⋙
        forget AddCommGrpCat.{u} ≅ yoneda.obj G.obj.obj.X :=
      NatIso.ofComponents (fun _ ↦ Additive.toMul.toIso) fun _ ↦ rfl
    exact (Presieve.isSheaf_iso _ e.symm)
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)⟩

/-- A morphism of `R`-schemes acts on the points of `G` by precomposition. -/
@[simp]
lemma toMul_schemePointsSheaf_map_apply {T T' : (Over (Spec (CommRingCat.of R)))ᵒᵖ}
    (f : T ⟶ T') (x : Additive (T.unop ⟶ G.obj.obj.X)) :
    ((schemePointsSheaf G).obj.map f x).toMul = f.unop ≫ x.toMul :=
  (rfl)

/-! ### Scheme points and convolution points -/

/-- The scheme points of `G` with values in `Spec A` are the scheme points of the Hopf spectrum of
the coordinate Hopf algebra, and these are its convolution points. This is
`TauCeti.AffineGroupSchemeCat.algebraPointsFunctorIsoCoordinatePointsFunctor` for the coordinate
Hopf algebra `coordinateHopfAlgebra R G` of the finite locally free group, which is not
definitionally the coordinate Hopf algebra of the underlying affine group scheme used there. -/
private noncomputable def algebraPointsIso :
    GroupScheme.algebraPointsFunctor R G.obj.obj ≅
      HopfAlgebra.pointsFunctor (R := R) (H := (coordinateHopfAlgebra R G).obj) :=
  (Functor.isoWhiskerLeft _
      (yonedaGrp.mapIso (hopfSpecCoordinateHopfAlgebraGrpIso R G))).symm ≪≫
    (_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor _).symm

/-- **Points of `G` in `Spec A` are convolution points.** Morphisms `Spec A ⟶ G` over `Spec R` are
the `R`-algebra maps from the coordinate Hopf algebra of `G` to `A`, and the group law of `G`
corresponds to convolution. -/
noncomputable def schemePointsMulEquiv (A : CommAlgCat.{u} R) :
    ((algSpec (CommRingCat.of R)).obj (op A) ⟶ G.obj.obj.X) ≃*
      WithConv (coordinateHopfAlgebra R G →ₐ[R] A) :=
  ((algebraPointsIso G).app A).groupIsoToMulEquiv

/-- A point `x : Spec A ⟶ G` is read as a convolution point by passing to the Hopf spectrum of the
coordinate Hopf algebra and applying `Spec.mapMulEquiv`. -/
lemma schemePointsMulEquiv_apply (A : CommAlgCat.{u} R)
    (x : (algSpec (CommRingCat.of R)).obj (op A) ⟶ G.obj.obj.X) :
    schemePointsMulEquiv G A x =
      Spec.mapMulEquiv.symm (x ≫ (hopfSpecCoordinateHopfAlgebraGrpIso R G).inv.hom.hom) :=
  CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor_inv_app_apply _ A _

/-- A convolution point `p : H_G → A` gives the point `Spec A ⟶ G` obtained from
`Spec.mapMulEquiv` and the comparison of the Hopf spectrum of the coordinate Hopf algebra
with `G`. -/
lemma schemePointsMulEquiv_symm_apply (A : CommAlgCat.{u} R)
    (p : WithConv (coordinateHopfAlgebra R G →ₐ[R] A)) :
    (schemePointsMulEquiv G A).symm p =
      Spec.mapMulEquiv p ≫ (hopfSpecCoordinateHopfAlgebraGrpIso R G).hom.hom.hom :=
  congrArg (fun q ↦ q ≫ (hopfSpecCoordinateHopfAlgebraGrpIso R G).hom.hom.hom)
    (CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor_hom_app_apply _ A p)

/-- `schemePointsMulEquiv`, written additively: the identification of the sections of
`schemePointsSheaf G` over `Spec A` with the points `pointsAddFunctor G` of `G` in `A`. -/
noncomputable def schemePointsAddEquiv (A : CommAlgCat.{u} R) :
    Additive ((algSpec (CommRingCat.of R)).obj (op A) ⟶ G.obj.obj.X) ≃+
      (pointsAddFunctor G).obj A :=
  -- Elaborating `MulEquiv.toAdditive` against `pointsAddFunctor G` directly is slow; the
  -- intermediate type is its value, unfolded.
  let e : Additive ((algSpec (CommRingCat.of R)).obj (op A) ⟶ G.obj.obj.X) ≃+
      Additive (WithConv (coordinateHopfAlgebra R G →ₐ[R] A)) :=
    MulEquiv.toAdditive (schemePointsMulEquiv G A)
  e

/-- `schemePointsAddEquiv` is `schemePointsMulEquiv` on underlying points. -/
@[simp]
lemma toMul_schemePointsAddEquiv_apply (A : CommAlgCat.{u} R)
    (x : Additive ((algSpec (CommRingCat.of R)).obj (op A) ⟶ G.obj.obj.X)) :
    Additive.toMul (schemePointsAddEquiv G A x) = schemePointsMulEquiv G A x.toMul :=
  (rfl)

/-- **The scheme points of `G` restricted to the affine site are its convolution points.** The
restriction of `schemePointsSheaf G` along `algSpec`, `A ↦ Hom_R(Spec A, G)`, is isomorphic to
`pointsAddFunctor G`, naturally in `A`, through `schemePointsAddEquiv`. -/
noncomputable def algSpecSchemePointsIso :
    opOp (CommAlgCat.{u} R) ⋙ (algSpec (CommRingCat.of R)).op ⋙ (schemePointsSheaf G).obj ≅
      pointsAddFunctor G :=
  NatIso.ofComponents (fun A ↦ (schemePointsAddEquiv G A).toAddCommGrpIso)
    (fun {A B} f ↦ AddCommGrpCat.ext fun x ↦ by
      have := ConcreteCategory.congr_hom ((algebraPointsIso G).hom.naturality f) x.toMul
      exact congrArg Additive.ofMul this)

/-! ### The coefficient sheaf -/

/-- The universe-lifted points presheaf of `G` is the restriction along `algSpec` of the fppf
lift of `schemePointsSheaf G`. -/
private noncomputable def pointsAddPresheafIsoAlgSpec :
    pointsAddPresheaf G ≅ (((algSpec (CommRingCat.of R)).sheafPushforwardContinuous
      AddCommGrpCat.{u + 1} (CommAlgCat.fppfTopology R)
        (Scheme.fppfTopology.over (Spec (CommRingCat.of R)))).obj
          ((Scheme.fppfSheafLift _).obj (schemePointsSheaf G))).obj :=
  Functor.isoWhiskerLeft (unopUnop (CommAlgCat.{u} R))
    (Functor.isoWhiskerRight (algSpecSchemePointsIso G).symm
      AddCommGrpCat.uliftFunctor.{u + 1, u})

/-- **The coefficient sheaf of `G` is the restriction of its big-site sheaf of points.** The
coefficient sheaf `coefficientSheaf G` on the affine fppf site of `R` is the restriction along
`algSpec` of the fppf lift of `schemePointsSheaf G`, the sheaf of points of `G` on the big site of
schemes over `Spec R`. On sections this is the inverse of `schemePointsAddEquiv`
(`coefficientSheafIsoAlgSpec_hom_hom_app_apply`). -/
noncomputable def coefficientSheafIsoAlgSpec :
    coefficientSheaf G ≅ ((algSpec (CommRingCat.of R)).sheafPushforwardContinuous
      AddCommGrpCat.{u + 1} (CommAlgCat.fppfTopology R)
        (Scheme.fppfTopology.over (Spec (CommRingCat.of R)))).obj
          ((Scheme.fppfSheafLift _).obj (schemePointsSheaf G)) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (coefficientSheafIso G ≪≫ pointsAddPresheafIsoAlgSpec G)

/-- On sections over `Spec A`, `coefficientSheafIsoAlgSpec` sends a section, read as a point of
`G` in `A` through `coefficientSheafIso`, to the corresponding morphism `Spec A ⟶ G`. -/
lemma coefficientSheafIsoAlgSpec_hom_hom_app_apply (A : CommAlgCat.{u} R)
    (s : (coefficientSheaf G).obj.obj (op (op A))) :
    ((coefficientSheafIsoAlgSpec G).hom.hom.app (op (op A)) s).down =
      (schemePointsAddEquiv G A).symm ((coefficientSheafIso G).hom.app (op (op A)) s).down := by
  rw [coefficientSheafIsoAlgSpec, Functor.FullyFaithful.preimageIso_hom, ← ObjectProperty.ι_map,
    Functor.FullyFaithful.map_preimage, Iso.trans_hom]
  -- The remaining components are `coefficientSheafIso G` followed by the lift of the inverse of
  -- `schemePointsAddEquiv`, by definition.
  rfl

/-! ### Flat cohomology -/

section FlatCohomology

open TauCeti.CategoryTheory Abelian

variable [HasExt.{w} (Sheaf (CommAlgCat.fppfTopology R) AddCommGrpCat.{u + 1})]

/-- **Flat cohomology is fppf cohomology of affine schemes.** For an `R`-algebra `A`, the flat
cohomology `Hⁿ_fppf(A, G)`, defined on the affine fppf site of `R`, is the fppf cohomology of the
affine scheme `Spec A` on the big fppf site of schemes over `Spec R`, with coefficients in the
sheaf of points of `G`. It changes coefficients along `coefficientSheafIsoAlgSpec` and then
applies the comparison `AlgebraicGeometry.Scheme.fppfCohomology.algSpecEquiv` of the two sites. -/
noncomputable def flatCohomologyAddEquivFppfCohomology (A : CommAlgCat.{u} R) (n : ℕ) :
    (flatCohomology G n).obj A ≃+
      Scheme.fppfCohomology ((Scheme.fppfSheafLift _).obj (schemePointsSheaf G))
        ((algSpec (CommRingCat.of R)).obj (op A)) n :=
  (((Abelian.extFunctor n).flip.mapIso (coefficientSheafIsoAlgSpec G)).app
      (op ((uliftFreeYonedaSheafFunctor.{u + 1} (CommAlgCat.fppfTopology R)).obj (op A)))
    ).addCommGroupIsoToAddEquiv.trans (Scheme.fppfCohomology.algSpecEquiv.{w} _ A n).symm

/-- Read back on the affine site through `algSpecEquiv`, `flatCohomologyAddEquivFppfCohomology`
is the change of coefficients along `coefficientSheafIsoAlgSpec`. -/
lemma algSpecEquiv_flatCohomologyAddEquivFppfCohomology (A : CommAlgCat.{u} R) {n : ℕ}
    (x : (flatCohomology G n).obj A) :
    Scheme.fppfCohomology.algSpecEquiv.{w} _ A n
        (flatCohomologyAddEquivFppfCohomology G A n x) =
      x.comp (Ext.mk₀ (coefficientSheafIsoAlgSpec G).hom) (add_zero n) :=
  (Scheme.fppfCohomology.algSpecEquiv.{w} _ A n).apply_symm_apply _

/-- `flatCohomologyAddEquivFppfCohomology` is natural in the algebra: the map of flat cohomology
induced by `f : A ⟶ B` corresponds to restriction along `Spec B ⟶ Spec A`. -/
lemma flatCohomologyAddEquivFppfCohomology_naturality {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    {n : ℕ} (x : (flatCohomology G n).obj A) :
    flatCohomologyAddEquivFppfCohomology G B n ((flatCohomology G n).map f x) =
      Scheme.fppfCohomology.restrict _ ((algSpec (CommRingCat.of R)).map f.op) n
        (flatCohomologyAddEquivFppfCohomology G A n x) := by
  apply (Scheme.fppfCohomology.algSpecEquiv.{w} _ B n).injective
  rw [Scheme.fppfCohomology.algSpecEquiv_restrict,
    algSpecEquiv_flatCohomologyAddEquivFppfCohomology,
    algSpecEquiv_flatCohomologyAddEquivFppfCohomology, flatCohomology_map_apply]
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

/-- In degree zero, where flat cohomology is the group of convolution points
(`flatCohomologyZeroAddEquiv`) and fppf cohomology is the group of sections
(`AlgebraicGeometry.Scheme.fppfCohomology.zeroEquivFppfSheafLift`),
`flatCohomologyAddEquivFppfCohomology` sends a convolution point `H_G → A` to the corresponding
morphism `Spec A ⟶ G`. -/
lemma zeroEquivFppfSheafLift_flatCohomologyAddEquivFppfCohomology (A : CommAlgCat.{u} R)
    (x : (flatCohomology G 0).obj A) :
    (Scheme.fppfCohomology.zeroEquivFppfSheafLift (schemePointsSheaf G)
        ((algSpec (CommRingCat.of R)).obj (op A))
          (flatCohomologyAddEquivFppfCohomology G A 0 x)).down =
      (schemePointsAddEquiv G A).symm (flatCohomologyZeroAddEquiv G A x).down := by
  rw [Scheme.fppfCohomology.zeroEquivFppfSheafLift_apply,
    ← Scheme.fppfCohomology.zeroEquiv_algSpecEquiv,
    algSpecEquiv_flatCohomologyAddEquivFppfCohomology]
  refine (congrArg ULift.down (extZeroUliftFreeYonedaSheafEquiv_naturality_right
    (coefficientSheafIsoAlgSpec G).hom (op A) x)).trans ?_
  rw [flatCohomologyZeroAddEquiv_apply]
  exact coefficientSheafIsoAlgSpec_hom_hom_app_apply G A _

end FlatCohomology

end FiniteLocallyFreeCommAffineGroupSchemeCat

end TauCeti
