/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import Mathlib.Condensed.Limits
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialPresentation
public import TauCeti.Algebra.Category.CommAlgCat.Quotient

/-!
# Condensed points of affine schemes

Let `R` be a commutative ring, `B` a commutative `R`-algebra and `A` a condensed commutative
`R`-algebra. The condensed set of points of `Spec B` with values in `A` is
`S ↦ Hom_R(B, A(S))`, for `S` a compact Hausdorff space. The corepresented functor
`Hom_R(B, -)` preserves all limits, so composing the sheaf `A` with it is again a sheaf: no
sheafification is needed. This file constructs these points as a functor
`TauCeti.condensedPoints R`, contravariant in `B` and covariant in `A`, whose sections are
described by `TauCeti.condensedPointsSectionsEquiv`.

For a fixed `A`, the points functor sends colimits of commutative `R`-algebras, that is limits of
affine schemes, to limits of condensed sets (`TauCeti.preservesLimits_condensedPoints_flip_obj`).
Specialising this gives the basic computations of condensed points:

* `Spec R` has a single point: its condensed points are terminal
  (`TauCeti.isTerminalCondensedPointsSelf`);
* points of a product `Spec (B ⊗[R] C)` are pairs of points
  (`TauCeti.isLimitCondensedPointsBinaryFan`, `TauCeti.condensedPointsTensorIso`);
* points of the affine line `Spec R[T]` form the underlying condensed set of `A`
  (`TauCeti.condensedPointsMvPolynomialPUnitIso`), and points of affine space `Spec R[σ]` form the
  `σ`-fold power of it (`TauCeti.condensedPointsMvPolynomialIso`);
* the condensed points of a closed subscheme `Spec (B ⧸ I)` form a subobject of those of
  `Spec B`, as for any epimorphism of algebras (`TauCeti.mono_condensedPoints_map_app_of_epi`).
  For a family of equations `e : ι → B`, the points of `Spec (B ⧸ (e))` are the equalizer of the
  two maps from points of `Spec B` to points of affine `ι`-space given by `e` and by `0`
  (`TauCeti.isLimitCondensedPointsQuotientSpan`). With `B` a polynomial ring this presents the
  points of a closed subscheme of affine space as the zero locus of its equations.

These are inputs for the quasicompactness of condensed points of closed subschemes of affine
space with values in a quasiseparated condensed ring.

In the other variable, for a fixed `B`, the points functor is sectionwise `Hom_R(B, -)`, so it
preserves those colimits of condensed algebras that are computed sectionwise and that `Hom_R(B, -)`
preserves (`TauCeti.preservesColimitsOfShape_condensedPoints_obj`). For finitely presented `B`
this applies to filtered colimits.

## References

* V. Paškūnas and J. Quast, *On local Galois deformation rings: generalised reductive groups*,
  Appendix A.1 and Lemma A.8.
-/

public section

universe w u

open CategoryTheory Limits Opposite CommAlgCat

namespace TauCeti

section Definition

variable (R : Type w) [CommRing R]

/-- The condensed points `S ↦ Hom_R(B, A(S))` of the affine scheme `Spec B` with values in a
condensed commutative `R`-algebra `A`, contravariant in `B` and covariant in `A`. -/
noncomputable def condensedPoints :
    (CommAlgCat.{u + 1} R)ᵒᵖ ⥤ Condensed.{u} (CommAlgCat.{u + 1} R) ⥤ CondensedSet.{u} where
  obj B := sheafCompose _ (coyoneda.obj B)
  map f := sheafCompose_map _ (coyoneda.map f)
  map_id B := by rw [coyoneda.map_id, sheafCompose_id]
  map_comp f g := by rw [coyoneda.map_comp, sheafCompose_comp]

variable {R}

/-- A section of the condensed points of `Spec B` over `S` is an `R`-algebra map
`B → A(S)`. -/
noncomputable def condensedPointsSectionsEquiv (B : CommAlgCat.{u + 1} R)
    (A : Condensed.{u} (CommAlgCat.{u + 1} R)) (S : CompHaus.{u}ᵒᵖ) :
    (((condensedPoints R).obj (op B)).obj A).obj.obj S ≃ (B →ₐ[R] A.obj.obj S) :=
  ConcreteCategory.homEquiv (X := B) (Y := A.obj.obj S)

/-- Restriction of sections of condensed points is composition with the restriction of `A`. -/
@[simp]
lemma condensedPointsSectionsEquiv_map {B : CommAlgCat.{u + 1} R}
    {A : Condensed.{u} (CommAlgCat.{u + 1} R)} {S T : CompHaus.{u}ᵒᵖ} (g : S ⟶ T)
    (x : (((condensedPoints R).obj (op B)).obj A).obj.obj S) :
    condensedPointsSectionsEquiv B A T ((((condensedPoints R).obj (op B)).obj A).obj.map g x) =
      (A.obj.map g).hom.comp (condensedPointsSectionsEquiv B A S x) := (rfl)

/-- A morphism `f : B ⟶ C` of algebras acts on condensed points by precomposition. -/
@[simp]
lemma condensedPointsSectionsEquiv_map_app {B C : CommAlgCat.{u + 1} R} (f : B ⟶ C)
    {A : Condensed.{u} (CommAlgCat.{u + 1} R)} {S : CompHaus.{u}ᵒᵖ}
    (x : (((condensedPoints R).obj (op C)).obj A).obj.obj S) :
    condensedPointsSectionsEquiv B A S ((((condensedPoints R).map f.op).app A).hom.app S x) =
      (condensedPointsSectionsEquiv C A S x).comp f.hom := (rfl)

/-- A morphism `φ : A ⟶ A'` of condensed algebras acts on condensed points by
postcomposition. -/
@[simp]
lemma condensedPointsSectionsEquiv_obj_map {B : CommAlgCat.{u + 1} R}
    {A A' : Condensed.{u} (CommAlgCat.{u + 1} R)} (φ : A ⟶ A') {S : CompHaus.{u}ᵒᵖ}
    (x : (((condensedPoints R).obj (op B)).obj A).obj.obj S) :
    condensedPointsSectionsEquiv B A' S ((((condensedPoints R).obj (op B)).map φ).hom.app S x) =
      (φ.hom.app S).hom.comp (condensedPointsSectionsEquiv B A S x) := (rfl)

/-- For a fixed condensed algebra `A`, condensed points send colimits of commutative
`R`-algebras to limits of condensed sets. -/
instance preservesLimits_condensedPoints_flip_obj (A : Condensed.{u} (CommAlgCat.{u + 1} R)) :
    PreservesLimits ((condensedPoints R).flip.obj A) := by
  -- Sectionwise, the functor is the representable functor `B ↦ (B ⟶ A(S))`.
  have (S : CompHaus.{u}ᵒᵖ) : PreservesLimits ((condensedPoints R).flip.obj A ⋙
      sheafToPresheaf _ _ ⋙ (evaluation _ _).obj S) :=
    preservesLimits_of_natIso (G := yoneda.obj (A.obj.obj S))
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))
  have : PreservesLimits ((condensedPoints R).flip.obj A ⋙ sheafToPresheaf _ _) :=
    preservesLimits_of_evaluation _ this
  exact preservesLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

/-- If colimits of shape `J` of condensed commutative `R`-algebras are computed sectionwise and
`Hom_R(B, -)` preserves colimits of shape `J` of commutative `R`-algebras, then the condensed
points of `Spec B` preserve colimits of shape `J` of the condensed algebra of coefficients. -/
theorem preservesColimitsOfShape_condensedPoints_obj {J : Type*} [Category* J]
    [∀ S : CompHaus.{u}ᵒᵖ, PreservesColimitsOfShape J
      (sheafToPresheaf (coherentTopology CompHaus.{u}) (CommAlgCat.{u + 1} R) ⋙
        (evaluation _ _).obj S)]
    (B : CommAlgCat.{u + 1} R) [PreservesColimitsOfShape J (coyoneda.obj (op B))] :
    PreservesColimitsOfShape J ((condensedPoints R).obj (op B)) := by
  -- Sectionwise, the functor is `Hom_R(B, -)` applied to the sections over `S`.
  have (S : CompHaus.{u}ᵒᵖ) : PreservesColimitsOfShape J
      ((condensedPoints R).obj (op B) ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj S) :=
    preservesColimitsOfShape_of_natIso
      (F := (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj S) ⋙ coyoneda.obj (op B))
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))
  have : PreservesColimitsOfShape J ((condensedPoints R).obj (op B) ⋙ sheafToPresheaf _ _) :=
    preservesColimitsOfShape_of_evaluation _ _ this
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf _ _)

/-- An epimorphism of algebras `f : B ⟶ C` makes the condensed points of `Spec C` a subobject of
those of `Spec B`. For `B ⟶ B ⧸ I` this says that the condensed points of the closed subscheme
`Spec (B ⧸ I)` form a subobject of those of `Spec B`. -/
instance mono_condensedPoints_map_app_of_epi {B C : CommAlgCat.{u + 1} R} (f : B ⟶ C) [Epi f]
    (A : Condensed.{u} (CommAlgCat.{u + 1} R)) :
    Mono (((condensedPoints R).map f.op).app A) :=
  ((condensedPoints R).flip.obj A).map_mono f.op

end Definition

section Computations

variable {R : Type (u + 1)} [CommRing R]

/-- The affine scheme `Spec R` has a single condensed point: its condensed points are
terminal. -/
noncomputable def isTerminalCondensedPointsSelf (A : Condensed.{u} (CommAlgCat.{u + 1} R)) :
    IsTerminal (((condensedPoints R).obj (op (of R R))).obj A) :=
  isInitialSelf.op.isTerminalObj ((condensedPoints R).flip.obj A) _

open scoped TensorProduct

/-- Condensed points of `Spec (B ⊗[R] C)` are pairs of condensed points of `Spec B` and of
`Spec C`. -/
noncomputable def isLimitCondensedPointsBinaryFan (B C : CommAlgCat.{u + 1} R)
    (A : Condensed.{u} (CommAlgCat.{u + 1} R)) :
    IsLimit (BinaryFan.mk
      (((condensedPoints R).map (binaryCofan B C).inl.op).app A)
      (((condensedPoints R).map (binaryCofan B C).inr.op).app A)) :=
  mapIsLimitOfPreservesOfIsLimit ((condensedPoints R).flip.obj A) _ _
    (BinaryCofan.IsColimit.op (binaryCofanIsColimit B C))

/-- The condensed points of `Spec (B ⊗[R] C)` are the product of those of `Spec B` and
`Spec C`. -/
noncomputable def condensedPointsTensorIso (B C : CommAlgCat.{u + 1} R)
    (A : Condensed.{u} (CommAlgCat.{u + 1} R)) :
    ((condensedPoints R).obj (op (of R (B ⊗[R] C)))).obj A ≅
      ((condensedPoints R).obj (op B)).obj A ⨯ ((condensedPoints R).obj (op C)).obj A :=
  (isLimitCondensedPointsBinaryFan B C A).conePointUniqueUpToIso (limit.isLimit _)

/-- The first component of a point of `Spec (B ⊗[R] C)` is its restriction along `B → B ⊗[R] C`. -/
@[reassoc (attr := simp)]
lemma condensedPointsTensorIso_hom_fst (B C : CommAlgCat.{u + 1} R)
    (A : Condensed.{u} (CommAlgCat.{u + 1} R)) :
    (condensedPointsTensorIso B C A).hom ≫ prod.fst =
      ((condensedPoints R).map (binaryCofan B C).inl.op).app A :=
  (isLimitCondensedPointsBinaryFan B C A).conePointUniqueUpToIso_hom_comp _ ⟨.left⟩

/-- The second component of a point of `Spec (B ⊗[R] C)` is its restriction along
`C → B ⊗[R] C`. -/
@[reassoc (attr := simp)]
lemma condensedPointsTensorIso_hom_snd (B C : CommAlgCat.{u + 1} R)
    (A : Condensed.{u} (CommAlgCat.{u + 1} R)) :
    (condensedPointsTensorIso B C A).hom ≫ prod.snd =
      ((condensedPoints R).map (binaryCofan B C).inr.op).app A :=
  (isLimitCondensedPointsBinaryFan B C A).conePointUniqueUpToIso_hom_comp _ ⟨.right⟩

variable (R) in
/-- The condensed points of the affine line `Spec R[T]` are the underlying condensed set of the
condensed algebra, by evaluation at `T`. -/
noncomputable def condensedPointsMvPolynomialPUnitIso :
    (condensedPoints R).obj (op (of R (MvPolynomial PUnit.{u + 2} R))) ≅
      sheafCompose _ (forget (CommAlgCat.{u + 1} R)) where
  hom := sheafCompose_map _ (forgetCorepresentableBy.{u + 1, u + 1} R).toIso.hom
  inv := sheafCompose_map _ (forgetCorepresentableBy.{u + 1, u + 1} R).toIso.inv
  hom_inv_id := (sheafCompose_comp ..).symm.trans (by rw [Iso.hom_inv_id]; exact sheafCompose_id _)
  inv_hom_id := (sheafCompose_comp ..).symm.trans (by rw [Iso.inv_hom_id]; exact sheafCompose_id _)

/-- A condensed point of the affine line goes to its value at the variable. -/
@[simp]
lemma condensedPointsMvPolynomialPUnitIso_hom_app_hom_app
    (A : Condensed.{u} (CommAlgCat.{u + 1} R)) (S : CompHaus.{u}ᵒᵖ)
    (x : (((condensedPoints R).obj (op (of R (MvPolynomial PUnit.{u + 2} R)))).obj A).obj.obj S) :
    dsimp% ((condensedPointsMvPolynomialPUnitIso R).hom.app A).hom.app S x =
      condensedPointsSectionsEquiv _ A S x (MvPolynomial.X PUnit.unit) :=
  forgetCorepresentableBy_homEquiv.{u + 1, u + 1} R x

/-- The condensed points of affine space `Spec R[σ]` are the `σ`-fold power of the underlying
condensed set of the condensed algebra. -/
noncomputable def condensedPointsMvPolynomialIso (σ : Type (u + 1))
    (A : Condensed.{u} (CommAlgCat.{u + 1} R)) :
    ((condensedPoints R).obj (op (of R (MvPolynomial σ R)))).obj A ≅
      ∏ᶜ fun _ : σ ↦ (sheafCompose _ (forget (CommAlgCat.{u + 1} R))).obj A :=
  IsLimit.conePointUniqueUpToIso
      (isLimitFanMkObjOfIsLimit ((condensedPoints R).flip.obj A) _ _
        (Cofan.IsColimit.op (isColimitMvPolynomialCofan.{u + 1, u + 1} R σ)))
      (productIsProduct _) ≪≫
    Pi.mapIso fun _ ↦ (condensedPointsMvPolynomialPUnitIso R).app A

/-- The `i`-th coordinate of a condensed point of affine space is obtained by restricting it to
the affine line through the `i`-th variable. -/
@[reassoc (attr := simp)]
lemma condensedPointsMvPolynomialIso_hom_π (σ : Type (u + 1))
    (A : Condensed.{u} (CommAlgCat.{u + 1} R)) (i : σ) :
    (condensedPointsMvPolynomialIso σ A).hom ≫ Pi.π _ i =
      ((condensedPoints R).map (ofHom (MvPolynomial.rename fun _ ↦ i)).op).app A ≫
        (condensedPointsMvPolynomialPUnitIso R).hom.app A := by
  simp only [condensedPointsMvPolynomialIso, Iso.trans_hom, Category.assoc, Pi.mapIso_hom_π,
    Iso.app_hom]
  exact IsLimit.conePointUniqueUpToIso_hom_comp_assoc _ (productIsProduct _) (Discrete.mk i) _

/-- For a family of equations `e : ι → B`, the condensed points of `Spec (B ⧸ (e))` are the
equalizer of the two maps from the condensed points of `Spec B` to those of affine `ι`-space
given by `e` and by `0`. -/
noncomputable def isLimitCondensedPointsQuotientSpan {B : CommAlgCat.{u + 1} R}
    {ι : Type (u + 1)} (e : ι → B) (A : Condensed.{u} (CommAlgCat.{u + 1} R)) :
    IsLimit (Fork.ofι (((condensedPoints R).map (quotientMk (Ideal.span (Set.range e))).op).app A)
      (by simp only [← NatTrans.comp_app, ← Functor.map_comp, ← op_comp,
        ofHom_aeval_comp_quotientMk_span]) :
      Fork (((condensedPoints R).map
          (ofHom (MvPolynomial.aeval e) : of R (MvPolynomial ι R) ⟶ B).op).app A)
        (((condensedPoints R).map
          (ofHom (MvPolynomial.aeval 0) : of R (MvPolynomial ι R) ⟶ B).op).app A)) :=
  have w := congr($(ofHom_aeval_comp_quotientMk_span e).op)
  isLimitForkMapOfIsLimit ((condensedPoints R).flip.obj A) w
    (Cofork.isColimitOfπEquivIsLimitOp _ _ _ w rfl (isColimitQuotientSpanCofork e))

end Computations

end TauCeti
