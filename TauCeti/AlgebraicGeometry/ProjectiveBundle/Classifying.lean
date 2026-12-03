/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne

/-!
# Classifying maps of invertible quotients

Let `F` be a quasi-coherent module on a scheme `T`. In the quotient convention, a point of the
projective bundle `P(F) = Proj_T (Sym F)` is an invertible quotient. This file constructs, for an
invertible quotient `q : F ⟶ L` (an epimorphism onto an invertible sheaf), the section
`projectiveBundle.sectionOfQuotient L q : T ⟶ P(F)` of the projection: it is the inverse of the
isomorphism `P(L) ≅ T` followed by the closed immersion `P(L) ⟶ P(F)` induced by `q`. Pulling the
tautological quotient `π^* F ⟶ 𝒪(1)` back along this section recovers `q`, up to an identification
of the pulled-back `𝒪(1)` with `L`
(`projectiveBundle.pullback_universalQuotient_sectionOfQuotient`).

For a morphism `f : T ⟶ S` and a quasi-coherent module `E` on `S`, an invertible quotient
`q : f^* E ⟶ L` gives the morphism `projectiveBundle.classifyingMap f E L q : T ⟶ P(E)` over `f`,
the section of `P(f^* E)` attached to `q` followed by the base change `P(f^* E) ⟶ P(E)`.

The key input is that the closed immersion `P(G) ⟶ P(F)` induced by an epimorphism `q : F ⟶ G`
pulls the tautological quotient of `P(F)` back to the tautological quotient of `P(G)` precomposed
with `q` (`projectiveBundle.mapOfEpi_pullback_universalQuotient`). It is checked on the affine
charts, where the twisting sheaves are those of the projective spectra of graded rings and the
tautological quotients send a section `e` to the fraction `e / 1`; for a morphism of graded algebras
`φ`, the comparison of twisting sheaves sends `e / 1` to `φ e / 1`
(`CommMon.relativeProjTwistingSheafMap_app_pullbackSections_relativeProjToTwistingSheaf`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient`: the section of
  `P(F) ⟶ T` attached to an invertible quotient of `F`.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotientTwistIso`: the
  identification of the pullback of `𝒪(1)` along this section with the quotient line bundle.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.classifyingMap`: the morphism to
  `P(E)` over `f` attached to an invertible quotient of `f^* E`.

## Main results

* `projectiveBundle.mapOfEpi_pullback_universalQuotient`: compatibility of `mapOfEpi` with the
  tautological quotients.
* `projectiveBundle.pullback_universalQuotient_sectionOfQuotient`: the section attached to `q`
  pulls the tautological quotient back to `q`.
* `projectiveBundle.classifyingMap_projection`: the morphism attached to an invertible quotient of
  `f^* E` lies over `f`.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §4.2.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A morphism out of a pullback `g^* M` is determined by its values on the pullbacks of the
sections of `M` over affine opens. -/
theorem pullback_hom_ext_of_isAffineOpen
    {X Y : Scheme.{u}} {g : Y ⟶ X} {M : X.Modules} {N : Y.Modules}
    {φ ψ : (pullback g).obj M ⟶ N}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ s : Γ(M, U),
      φ.app (g ⁻¹ᵁ U) (g.pullbackSections M U s) = ψ.app (g ⁻¹ᵁ U) (g.pullbackSections M U s)) :
    φ = ψ := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext s
  refine Scheme.Modules.sections_ext_of_isAffineOpen fun U hU hUV ↦ ?_
  rw [← Scheme.Modules.Hom.naturality_apply, ← Scheme.Modules.Hom.naturality_apply,
    pullbackPushforwardAdjunction_homEquiv_app_apply,
    pullbackPushforwardAdjunction_homEquiv_app_apply]
  exact h U hU _

end AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.CommMon

open AlgebraicGeometry Scheme.Modules TauCeti

variable {X : Scheme.{u}} {A B : CommMon (GradedObject ℕ X.Modules)}
  [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent] (φ : B ⟶ A)
  (hφ : ∀ U : X.Opens, IsAffineOpen U →
    HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ U)) {j : ℕ} {n : ℤ} (h : (j : ℤ) = n)

/-- The morphism of relative `Proj`s induced by `φ` maps the part of `Proj_X(A)` over `U` into the
part of `Proj_X(B)` over `U`. -/
theorem preimage_relativeProjToBase_le (U : X.Opens) :
    CommMon.relativeProjMap φ hφ ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U) ≤ A.relativeProjToBase ⁻¹ᵁ U := by
  rw [← CommMon.relativeProjMap_relativeProjToBase φ hφ]
  exact le_rfl

/-- **The comparison of twisting sheaves sends `b / 1` to `φ b / 1`.** For a morphism of graded
algebras `φ : B ⟶ A`, an affine open `U` of `X` and `b ∈ Γ(Bⱼ, U)`, the comparison
`f^* 𝒪_B(n) ⟶ 𝒪_A(n)` along the induced morphism `f : Proj_X(A) ⟶ Proj_X(B)` sends the pullback of
the section of `𝒪_B(n)` attached to `b` by the graded map to the section of `𝒪_A(n)` attached to
`φ b`. -/
theorem relativeProjTwistingSheafMap_app_pullbackSections_relativeProjToTwistingSheaf
    (U : X.AffineZariskiSite) (b : Γ(B.X j, U.toOpens)) :
    (CommMon.relativeProjTwistingSheafMap φ hφ n).app _
        ((CommMon.relativeProjMap φ hφ).pullbackSections (B.relativeProjTwistingSheaf n)
          (B.relativeProjToBase ⁻¹ᵁ U.toOpens)
          ((B.relativeProjToTwistingSheaf h).app U.toOpens b)) =
      (A.relativeProjTwistingSheaf n).presheaf.map
        (homOfLE (CommMon.preimage_relativeProjToBase_le φ hφ U.toOpens)).op
        ((A.relativeProjToTwistingSheaf h).app U.toOpens ((φ.hom.hom j).app U.toOpens b)) := by
  have hW : CommMon.relativeProjMap φ hφ ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.toOpens) ≤
      (Limits.colimit.ι A.relativeProjGluingData.functor U).opensRange :=
    (CommMon.preimage_relativeProjToBase_le φ hφ U.toOpens).trans
      (A.relativeProjToBase_preimage U).le
  apply ((A.relativeProjTwistingSheafGlueData n).bijective_π_app
    (A.bijective_relativeProjTwistingSheafGlueData_map_app n) hW).injective
  refine (CommMon.π_app_relativeProjTwistingSheafMap_app_pullbackSections φ hφ n U _ _).trans ?_
  refine (congrArg ((CommMon.relativeProjTwistingSheafMapChart φ hφ n U).app _)
    (CommMon.π_app_relativeProjToTwistingSheaf_app B h U b)).trans ?_
  refine (CommMon.relativeProjTwistingSheafMapChart_app_apply φ hφ n U _ _).trans ?_
  have hnat := Scheme.Modules.Hom.naturality_apply ((A.relativeProjTwistingSheafGlueData n).π U)
    (homOfLE (CommMon.preimage_relativeProjToBase_le φ hφ U.toOpens))
    ((A.relativeProjToTwistingSheaf h).app U.toOpens ((φ.hom.hom j).app U.toOpens b))
  refine Eq.trans ?_ hnat.symm
  refine Eq.trans ?_ (congrArg _ (CommMon.π_app_relativeProjToTwistingSheaf_app A h U _)).symm
  rw [Proj.twistingSheafMap_app_toTwistingSheaf]
  -- both sides are restrictions of sections `r / 1` of the chart's twisting sheaf
  refine (Proj.res_toTwistingSheaf _ _ _).trans (Eq.trans ?_ (Proj.res_toTwistingSheaf _ _ _).symm)
  exact congrArg _ (Subtype.ext ((CommMon.gradedSectionsGradedHom_apply φ U.toOpens _).trans
    (CommMon.gradedSectionsMap_of φ U.toOpens j b)))

end CategoryTheory.CommMon

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- The identification `F ≅ Sym¹ F` is natural: it intertwines a morphism `φ : F ⟶ G` with the
degree-one component of the induced morphism of graded symmetric algebras. -/
theorem gradedSymmetricAlgebraXOneIso_inv_naturality
    {X : Scheme.{u}} {F G : QuasicoherentSheaf X} (φ : F ⟶ G) :
    (gradedSymmetricAlgebraXOneIso F).inv ≫ ((gradedSymmetricAlgebra X).map φ).hom.hom.hom 1 =
      φ.hom ≫ (gradedSymmetricAlgebraXOneIso G).inv := by
  rw [gradedSymmetricAlgebraXOneIso_inv, gradedSymmetricAlgebraXOneIso_inv,
    gradedSymmetricAlgebra_map_hom_hom_hom]
  have h := (SheafOfModules.symmetricPowerOneIso X.sheaf).inv.naturality φ.hom
  -- the two transports between `Sym¹ F` and the degree-one component cancel
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans_assoc _ _ _)).trans ?_)
  refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans
    (Category.id_comp _))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))

end TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry Scheme.Modules

section MapOfEpi

variable {S : Scheme.{u}} {F G : QuasicoherentSheaf S} (q : F.obj ⟶ G.obj) [Epi q]

/-- The comparison of twists along `mapOfEpi` is the comparison of twisting sheaves of the
induced morphism of relative `Proj`s. -/
private theorem mapOfEpiTwistingSheafHom_one_eq :
    mapOfEpiTwistingSheafHom q 1 =
      eqToHom (congrArg (fun g ↦ (pullback g).obj (twistingSheaf S F.obj 1).obj) (mapOfEpi_def q)) ≫
      CommMon.relativeProjTwistingSheafMap ((gradedSymmetricAlgebra S).map
        (ObjectProperty.homMk q)).hom (irrelevant_le_map_of_epi q) 1 := by
  have h := mapOfEpiTwistingSheafHom_def q 1
  have hF : eqToHom (twistingSheaf_obj S F.obj 1) = 𝟙 (twistingSheaf S F.obj 1).obj :=
    eqToHom_refl _ _
  have hG : eqToHom (twistingSheaf_obj S G.obj 1) = 𝟙 (twistingSheaf S G.obj 1).obj :=
    eqToHom_refl _ _
  rw [hF, hG] at h
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app] at h
  exact (Category.comp_id _).symm.trans (h.trans (congrArg (_ ≫ ·)
    ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _))))

/-- Along a morphism `f` equal to `g`, the identification `f^* M = g^* M` carries pulled-back
sections to pulled-back sections. -/
private theorem eqToHom_comp_app_pullbackSections {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (M : Y.Modules) {N : X.Modules} (β : (pullback g).obj M ⟶ N) (V : Y.Opens) (t : Γ(M, V)) :
    (eqToHom (congrArg (fun k ↦ (pullback k).obj M) h) ≫ β).app (f ⁻¹ᵁ V)
        (f.pullbackSections M V t) =
      N.presheaf.map (eqToHom (by rw [h])).op (β.app (g ⁻¹ᵁ V) (g.pullbackSections M V t)) := by
  subst h
  simp

/-- The comparison of twists along `mapOfEpi` sends the pullback of the section `e / 1` of `𝒪(1)`
attached to a section `e` of `F` over an affine open to the section `q e / 1`. -/
private theorem relativeProjTwistingSheafMap_app_pullbackSections_xOne (U : S.Opens)
    (hU : IsAffineOpen U) (s : Γ(F.obj, U)) :
    (CommMon.relativeProjTwistingSheafMap ((gradedSymmetricAlgebra S).map
        (ObjectProperty.homMk q)).hom (irrelevant_le_map_of_epi q) 1).app
        (CommMon.relativeProjMap ((gradedSymmetricAlgebra S).map (ObjectProperty.homMk q)).hom
          (irrelevant_le_map_of_epi q) ⁻¹ᵁ projection S F.obj ⁻¹ᵁ U)
        ((CommMon.relativeProjMap ((gradedSymmetricAlgebra S).map (ObjectProperty.homMk q)).hom
          (irrelevant_le_map_of_epi q)).pullbackSections (twistingSheaf S F.obj 1).obj
          (projection S F.obj ⁻¹ᵁ U)
          ((((gradedSymmetricAlgebra S).obj ⟨F.obj, inferInstance⟩).obj.relativeProjToTwistingSheaf
            Nat.cast_one).app U
            ((gradedSymmetricAlgebraXOneIso ⟨F.obj, inferInstance⟩).inv.app U s))) =
      (((gradedSymmetricAlgebra S).obj G).obj.relativeProjTwistingSheaf 1).presheaf.map
        (homOfLE (CommMon.preimage_relativeProjToBase_le
          ((gradedSymmetricAlgebra S).map (ObjectProperty.homMk q)).hom
          (irrelevant_le_map_of_epi q) U)).op
        ((((gradedSymmetricAlgebra S).obj G).obj.relativeProjToTwistingSheaf Nat.cast_one).app U
          ((gradedSymmetricAlgebraXOneIso G).inv.app U (Scheme.Modules.Hom.app q U s))) := by
  have hx := gradedSymmetricAlgebraXOneIso_inv_naturality (ObjectProperty.homMk q)
  refine (CommMon.relativeProjTwistingSheafMap_app_pullbackSections_relativeProjToTwistingSheaf
    ((gradedSymmetricAlgebra S).map (ObjectProperty.homMk q)).hom (irrelevant_le_map_of_epi q)
    Nat.cast_one ⟨U, hU⟩ _).trans ?_
  exact congrArg (fun x ↦
    (((gradedSymmetricAlgebra S).obj G).obj.relativeProjTwistingSheaf 1).presheaf.map
      (homOfLE (CommMon.preimage_relativeProjToBase_le
        ((gradedSymmetricAlgebra S).map (ObjectProperty.homMk q)).hom
        (irrelevant_le_map_of_epi q) U)).op
      ((((gradedSymmetricAlgebra S).obj G).obj.relativeProjToTwistingSheaf Nat.cast_one).app U x))
    (congrArg (fun f ↦ f.app U s) hx)

/-- For equal morphisms `g = g'`, a morphism `g^* M ⟶ g'^* M ⟶ g'^* N ⟶ P` built from `q : M ⟶ N`
sends the pullback of a section `s` along `g` to the restriction of the image of the pullback of
`q s` along `g'`. -/
private theorem pullbackCongr_comp_app_pullbackSections {X Y : Scheme.{u}} {g g' : X ⟶ Y}
    (h : g = g') {M N : Y.Modules} (q : M ⟶ N) {P : X.Modules} (β : (pullback g').obj N ⟶ P)
    (U : Y.Opens) (s : Γ(M, U)) :
    ((pullbackCongr h).hom.app M ≫ (pullback g').map q ≫ β).app (g ⁻¹ᵁ U)
        (g.pullbackSections M U s) =
      P.presheaf.map (eqToHom (by rw [h])).op
        (β.app (g' ⁻¹ᵁ U) (g'.pullbackSections N U (q.app U s))) := by
  subst h
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, Scheme.Hom.pullbackSections_naturality]
  rfl

/-- **The closed immersion `P(G) ⟶ P(F)` induced by an epimorphism `q : F ⟶ G` pulls the
tautological quotient back to the tautological quotient precomposed with `q`.** Through the
identifications of pullbacks along `P(G) ⟶ P(F) ⟶ S` and `P(G) ⟶ S`, the pullback of
`π^* F ⟶ 𝒪(1)` followed by the comparison of twists `mapOfEpiTwistingSheafHom q 1` is
`π^* q : π^* F ⟶ π^* G` followed by the tautological quotient of `P(G)`. -/
theorem mapOfEpi_pullback_universalQuotient :
    (pullbackComp (mapOfEpi q) (projection S F.obj)).inv.app F.obj ≫
        (pullback (mapOfEpi q)).map (universalQuotient S F.obj) ≫ mapOfEpiTwistingSheafHom q 1 =
      (pullbackCongr (mapOfEpi_projection q)).hom.app F.obj ≫
        (pullback (projection S G.obj)).map q ≫ universalQuotient S G.obj := by
  refine pullback_hom_ext_of_isAffineOpen fun U hU s ↦ ?_
  refine (pullbackComp_inv_comp_app_pullbackSections (mapOfEpi q) (projection S F.obj)
    (universalQuotient S F.obj) (mapOfEpiTwistingSheafHom q 1) U s).trans ?_
  refine (congrArg (fun t ↦ (mapOfEpiTwistingSheafHom q 1).app _
    ((mapOfEpi q).pullbackSections (twistingSheaf S F.obj 1).obj (projection S F.obj ⁻¹ᵁ U) t))
    (universalQuotient_app_pullbackSections S F.obj U s)).trans ?_
  rw [mapOfEpiTwistingSheafHom_one_eq]
  refine (eqToHom_comp_app_pullbackSections (mapOfEpi_def q) (twistingSheaf S F.obj 1).obj
    (CommMon.relativeProjTwistingSheafMap ((gradedSymmetricAlgebra S).map
      (ObjectProperty.homMk q)).hom (irrelevant_le_map_of_epi q) 1) _ _).trans ?_
  have hV : mapOfEpi q ⁻¹ᵁ projection S F.obj ⁻¹ᵁ U =
      CommMon.relativeProjMap ((gradedSymmetricAlgebra S).map (ObjectProperty.homMk q)).hom
        (irrelevant_le_map_of_epi q) ⁻¹ᵁ projection S F.obj ⁻¹ᵁ U := by
    rw [mapOfEpi_def]
    rfl
  refine (congrArg (fun x ↦ (((gradedSymmetricAlgebra S).obj G).obj.relativeProjTwistingSheaf
    1).presheaf.map (eqToHom hV).op x)
    (relativeProjTwistingSheafMap_app_pullbackSections_xOne q U hU s)).trans ?_
  refine Eq.trans ?_ ((pullbackCongr_comp_app_pullbackSections (mapOfEpi_projection q) q
    (universalQuotient S G.obj) U s).trans
    (congrArg _ (universalQuotient_app_pullbackSections S G.obj U
      (Scheme.Modules.Hom.app q U s)))).symm
  exact (Functor.map_comp_apply _ _ _ _).symm

end MapOfEpi

/-- Pseudofunctoriality of pullback, in the form used to compute pullbacks of quotients along a
section `r ≫ m` of `π_F`: if `m^* u_F` is identified with `π_L^* q` followed by an isomorphism
`u_L`, then pulling `u_F` back along `r ≫ m` recovers `q`. -/
private theorem pullback_comp_eq_of_pullbackComp {T P Q : Scheme.{u}} {r : T ⟶ P} {m : P ⟶ Q}
    {πF : Q ⟶ T} {πL : P ⟶ T} (hm : m ≫ πF = πL) (hr : r ≫ πL = 𝟙 T)
    (hs : (r ≫ m) ≫ πF = 𝟙 T) {F L : T.Modules} {O : Q.Modules} {OL : P.Modules} (q : F ⟶ L)
    (uF : (pullback πF).obj F ⟶ O) (ψ : (pullback m).obj O ⟶ OL) (uL : (pullback πL).obj L ⟶ OL)
    [IsIso uL]
    (hM : (pullbackComp m πF).inv.app F ≫ (pullback m).map uF ≫ ψ =
      (pullbackCongr hm).hom.app F ≫ (pullback πL).map q ≫ uL) :
    (pullbackCompIsoId hs).inv.app F ≫ (pullback (r ≫ m)).map uF ≫
        (pullbackComp r m).inv.app O ≫ (pullback r).map (ψ ≫ inv uL) ≫
          (pullbackCompIsoId hr).hom.app L = q := by
  have h2 : (pullback m).map uF ≫ ψ =
      (pullbackComp m πF).hom.app F ≫ (pullbackCongr hm).hom.app F ≫ (pullback πL).map q ≫ uL :=
    (Iso.hom_inv_id_app_assoc (pullbackComp m πF) F _).symm.trans
      (congrArg ((pullbackComp m πF).hom.app F ≫ ·) hM)
  have h1 := (pullbackComp r m).inv.naturality uF
  have h3 := (pullbackCompIsoId hr).hom.naturality q
  dsimp only [Functor.comp_map, Functor.id_map] at h1 h3
  rw [reassoc_of% h1, ← Functor.map_comp_assoc, reassoc_of% h2, IsIso.hom_inv_id,
    Category.comp_id, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h3]
  subst hm
  simp [pullbackCongr, pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc]

section SectionOfQuotient

variable {T : Scheme.{u}} {F : QuasicoherentSheaf T} (L : InvertibleSheaf T) (q : F.obj ⟶ L.obj)
  [Epi q]

/-- The section of `P(F) ⟶ T` attached to an invertible quotient `q : F ⟶ L`: the inverse of the
isomorphism `P(L) ≅ T`, followed by the closed immersion `P(L) ⟶ P(F)` induced by `q`. -/
def sectionOfQuotient : T ⟶ projectiveBundle T F.obj :=
  (rankOne L).inv ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) q

/-- The section attached to `q` is the inverse of the rank-one comparison followed by the closed
immersion `P(L) ⟶ P(F)` induced by `q`. -/
theorem sectionOfQuotient_def :
    sectionOfQuotient L q = (rankOne L).inv ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) q :=
  (rfl)

/-- The morphism attached to an invertible quotient of `F` is a section of the projection of
`P(F)`. -/
@[reassoc (attr := simp)]
theorem sectionOfQuotient_projection :
    sectionOfQuotient L q ≫ projection T F.obj = 𝟙 T := by
  rw [sectionOfQuotient, Category.assoc, mapOfEpi_projection, rankOne_inv_projection]

/-- The identification of the pullback of `𝒪(1)` along the section attached to `q` with `L`: the
pullback of the twist comparison along `mapOfEpi q`, followed by the inverse of the tautological
quotient `π^* L ≅ 𝒪(1)` of `P(L)` and the identification `(π^{-1})^* π^* L ≅ L`. -/
def sectionOfQuotientTwistIso :
    (pullback (sectionOfQuotient L q)).obj (twistingSheaf T F.obj 1).obj ≅ L.obj :=
  (pullbackCongr (sectionOfQuotient_def L q)).app _ ≪≫
  (pullbackComp (rankOne L).inv (mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)).symm.app _ ≪≫
    (pullback (rankOne L).inv).mapIso
      (mapOfEpiTwistingSheafIso (G := ⟨L.obj, inferInstance⟩) q 1 ≪≫
        (asIso (universalQuotient T L.obj)).symm) ≪≫
    (pullbackCompIsoId (rankOne_inv_projection L)).app L.obj

/-- The identification `sectionOfQuotientTwistIso` as a composite. -/
theorem sectionOfQuotientTwistIso_hom :
    (sectionOfQuotientTwistIso L q).hom =
      (pullbackCongr (sectionOfQuotient_def L q)).hom.app _ ≫
      (pullbackComp (rankOne L).inv (mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)).inv.app _ ≫
        (pullback (rankOne L).inv).map (mapOfEpiTwistingSheafHom (G := ⟨L.obj, inferInstance⟩) q 1 ≫
          inv (universalQuotient T L.obj)) ≫
        (pullbackCompIsoId (rankOne_inv_projection L)).hom.app L.obj := by
  simp [sectionOfQuotientTwistIso]

/-- **The section attached to an invertible quotient classifies it.** Pulling back the tautological
quotient `π^* F ⟶ 𝒪(1)` along the section of `P(F)` attached to `q : F ⟶ L` gives `q`, up to the
identification `sectionOfQuotientTwistIso` of the pulled-back `𝒪(1)` with `L`. -/
theorem pullback_universalQuotient_sectionOfQuotient :
    (pullbackCompIsoId (sectionOfQuotient_projection L q)).inv.app F.obj ≫
        (pullback (sectionOfQuotient L q)).map (universalQuotient T F.obj) ≫
          (sectionOfQuotientTwistIso L q).hom = q := by
  have hM : (pullbackComp (mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)
      (projection T F.obj)).inv.app F.obj ≫
      (pullback (mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)).map (universalQuotient T F.obj) ≫
        mapOfEpiTwistingSheafHom (G := ⟨L.obj, inferInstance⟩) q 1 =
      (pullbackCongr (mapOfEpi_projection (G := ⟨L.obj, inferInstance⟩) q)).hom.app F.obj ≫
        (pullback (projection T L.obj)).map q ≫ universalQuotient T L.obj :=
    mapOfEpi_pullback_universalQuotient (G := ⟨L.obj, inferInstance⟩) q
  have h0 : (pullback (sectionOfQuotient L q)).map (universalQuotient T F.obj) ≫
      (pullbackCongr (sectionOfQuotient_def L q)).hom.app (twistingSheaf T F.obj 1).obj =
      (pullbackCongr (sectionOfQuotient_def L q)).hom.app
          ((pullback (projection T F.obj)).obj F.obj) ≫
        (pullback ((rankOne L).inv ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)).map
          (universalQuotient T F.obj) :=
    (pullbackCongr _).hom.naturality _
  have hs : ((rankOne L).inv ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) q) ≫ projection T F.obj =
      𝟙 T := by
    rw [← sectionOfQuotient_def, sectionOfQuotient_projection]
  -- replace the section by its defining composite in the identification `F ≅ s^* π^* F`
  have hA : ∀ {s : T ⟶ projectiveBundle T F.obj}
      (hsd : s = (rankOne L).inv ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) q)
      (hs' : s ≫ projection T F.obj = 𝟙 T),
      (pullbackCompIsoId hs').inv.app F.obj ≫
        (pullbackCongr hsd).hom.app ((pullback (projection T F.obj)).obj F.obj) =
      (pullbackCompIsoId hs).inv.app F.obj := by
    intro s hsd hs'
    subst hsd
    simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
    exact Category.comp_id _
  rw [sectionOfQuotientTwistIso_hom, reassoc_of% h0, reassoc_of% (hA (sectionOfQuotient_def L q)
    (sectionOfQuotient_projection L q))]
  exact pullback_comp_eq_of_pullbackComp (mapOfEpi_projection (G := ⟨L.obj, inferInstance⟩) q)
    (rankOne_inv_projection L) hs q (universalQuotient T F.obj)
    (mapOfEpiTwistingSheafHom (G := ⟨L.obj, inferInstance⟩) q 1) (universalQuotient T L.obj) hM

/-- The section attached to the identity of an invertible sheaf is the inverse of the rank-one
comparison `P(L) ≅ T`. -/
@[simp]
theorem sectionOfQuotient_id :
    sectionOfQuotient (F := ⟨L.obj, inferInstance⟩) L (𝟙 _) = (rankOne L).inv := by
  rw [sectionOfQuotient_def, mapOfEpi_id, Category.comp_id]

end SectionOfQuotient

section ClassifyingMap

variable {S T : Scheme.{u}} (f : T ⟶ S) (E : QuasicoherentSheaf S) (L : InvertibleSheaf T)
  (q : ((QuasicoherentSheaf.pullback f).obj E).obj ⟶ L.obj) [Epi q]

/-- The morphism `T ⟶ P(E)` over `f : T ⟶ S` attached to an invertible quotient `q : f^* E ⟶ L`:
the section of `P(f^* E) ⟶ T` attached to `q`, followed by the base change morphism
`P(f^* E) ⟶ P(E)`. -/
def classifyingMap : T ⟶ projectiveBundle S E.obj :=
  sectionOfQuotient L q ≫ pullbackHom f E

/-- The morphism attached to `q` is the section of `P(f^* E)` attached to `q` followed by the base
change morphism. -/
theorem classifyingMap_def : classifyingMap f E L q = sectionOfQuotient L q ≫ pullbackHom f E :=
  (rfl)

/-- The morphism attached to an invertible quotient of `f^* E` lies over `f`. -/
@[reassoc (attr := simp)]
theorem classifyingMap_projection : classifyingMap f E L q ≫ projection S E.obj = f := by
  rw [classifyingMap, Category.assoc, pullbackHom_projection, sectionOfQuotient_projection_assoc]

end ClassifyingMap

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
