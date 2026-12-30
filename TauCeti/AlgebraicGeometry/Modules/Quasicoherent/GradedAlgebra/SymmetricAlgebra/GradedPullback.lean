/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Pullback

/-!
# Pullback of the graded symmetric algebra

For a morphism of schemes `g : X ⟶ Y` and a quasicoherent sheaf `F` on `Y`, the pullback of the
graded symmetric algebra of `F` is the graded symmetric algebra of the pullback of `F`:

`g^* (Sym F) ≅ Sym (g^* F)`

as graded quasicoherent algebras on `X`. This refines the isomorphism
`TauCeti.AlgebraicGeometry.pullbackSymmetricAlgebraIso` of the underlying (ungraded) quasicoherent
algebras: the morphism `Sym (g^* F) ⟶ g^* (Sym F)` of graded algebras extends the pullback of
`F ≅ Sym¹ F`, and its direct sum is the inverse of `pullbackSymmetricAlgebraIso`
(`toQuasicoherentAlgebra_map_symmetricAlgebraPullbackToPullback`), so it is an isomorphism because
a morphism of graded quasicoherent algebras whose direct sum is an isomorphism is one
(`GradedQuasicoherentAlgebra.isIso_of_isIso_toQuasicoherentAlgebra_map`).

The comparison is natural in `F` (`pullbackGradedSymmetricAlgebraNatIso`), including morphisms
that are not isomorphisms. This makes it compatible with the maps of section algebras induced by
morphisms of invertible sheaves.
It is also compatible with composition of pullbacks
(`pullbackComp_hom_app_comp_pullbackGradedSymmetricAlgebraIso_hom`), as is the identification of
homogeneous components of a pullback
(`GradedQuasicoherentAlgebra.pullbackDegreeIso_inv_app_comp_degree_map_pullbackComp_inv_app`).

## Main declarations

* `TauCeti.AlgebraicGeometry.pullbackGradedSymmetricAlgebraIso`: the isomorphism
  `g^* (Sym F) ≅ Sym (g^* F)` of graded quasicoherent algebras.
* `TauCeti.AlgebraicGeometry.pullbackGradedSymmetricAlgebraNatIso`: naturality of this
  isomorphism in `F`.
* `TauCeti.AlgebraicGeometry.pullbackComp_hom_app_comp_pullbackGradedSymmetricAlgebraIso_hom`:
  compatibility of this isomorphism with composition of pullbacks.
* `TauCeti.AlgebraicGeometry.symmetricAlgebraPullbackToPullback_degreeOne`: in degree one, the
  inverse `Sym (g^* F) ⟶ g^* (Sym F)` of this isomorphism is the pullback of `F ≅ Sym¹ F`; as
  morphisms of module sheaves, this is
  `gradedSymmetricAlgebraXOneIso_inv_comp_symmetricAlgebraPullbackToPullback`.
* `TauCeti.AlgebraicGeometry.pullbackGradedSymmetricAlgebraIso_hom_app_pullbackSectionsLE`: on
  sections, the isomorphism `g^* (Sym F) ≅ Sym (g^* F)` sends the pullback of the image of a
  section `s` of `F` in `Sym¹ F` to the image of the pullback of `s` in `Sym¹ (g^* F)`.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

open GradedQuasicoherentAlgebra

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (F : QuasicoherentSheaf Y)

/-- The pullback of the identification `F ≅ Sym¹ F`, as a morphism from `g^* F` to the degree-one
component of `g^* (Sym F)`. -/
abbrev pullbackDegreeOneSymmetricAlgebra :
    (QuasicoherentSheaf.pullback g).obj F ⟶
      degreeOne.obj
        ((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)) :=
  (QuasicoherentSheaf.pullback g).map ((gradedSymmetricAlgebraDegreeOneIso Y).inv.app F) ≫
    (pullbackDegreeIso g 1).inv.app _

/-- The morphism of graded quasicoherent algebras `Sym (g^* F) ⟶ g^* (Sym F)` extending the
pullback of the identification `F ≅ Sym¹ F`. -/
def symmetricAlgebraPullbackToPullback :
    (gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F) ⟶
      (GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F) :=
  gradedSymmetricAlgebraLift (pullbackDegreeOneSymmetricAlgebra g F)

/-- On generators, the direct sum of `symmetricAlgebraPullbackToPullback`, followed by the
comparison `⨁ₙ g^* Symⁿ F ≅ g^* (⨁ₙ Symⁿ F)`, is the pullback of the inclusion `F ⟶ Sym F`. -/
theorem symmetricAlgebraι_comp_symmetricAlgebraPullbackToPullback :
    symmetricAlgebraι ((QuasicoherentSheaf.pullback g).obj F) ≫
        (toQuasicoherentAlgebra.map (symmetricAlgebraPullbackToPullback g F)).hom.hom.hom ≫
          ((pullbackToQuasicoherentAlgebraIso g).inv.app
            ((gradedSymmetricAlgebra Y).obj F)).hom.hom.hom =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj g F) ≫
        (Scheme.Modules.pullback g).map (symmetricAlgebraι F) ≫
          eqToHom (QuasicoherentAlgebra.pullback_obj_X g _).symm := by
  have h := congrArg InducedCategory.Hom.hom
    (gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift
      (pullbackDegreeOneSymmetricAlgebra g F))
  rw [symmetricAlgebraι_def, symmetricAlgebraι_def]
  rw [ObjectProperty.FullSubcategory.comp_hom, degree_map_hom] at h
  simp only [ObjectProperty.FullSubcategory.comp_hom, QuasicoherentSheaf.pullback_map_hom,
    pullbackDegreeIso_inv_app_hom] at h
  -- The goal composes `ιTotal` (typed in `X.Modules`) with the direct sums of morphisms of
  -- quasicoherent algebras (typed in `SheafOfModules X.ringCatSheaf`). These categories agree only
  -- up to unfolding `Scheme.Modules`, so already the first `Category.assoc` fails under `rw`, and
  -- every rewrite of this chain needs `erw`.
  erw [Category.assoc, Category.assoc, ιTotal_toQuasicoherentAlgebra_map_assoc, Category.assoc,
    ιTotal_pullbackToQuasicoherentAlgebraIso_inv_app, Functor.map_comp, Functor.map_comp,
    eqToHom_map]
  -- The same mismatch defeats `simp only [eqToHom_trans, ...]` on the remaining carrier
  -- transports, so they are cancelled for abstract modules, as in
  -- `pullbackToQuasicoherentAlgebraIso`: once every transport is substituted away, `key` is `h`
  -- post-composed with the pullback of the inclusion `ιTotal _ 1`.
  have key {P Q Q' R R' S T T' U V W : X.Modules} (a : P ⟶ Q) (e₁ : Q = Q') (θ : Q' ⟶ R)
      (e₂ : R = R') (e₃ : P = S) (m : S ⟶ T) (e₄ : T = T') (e₅ : T' = R') (e₆ : R = U)
      (n : U ⟶ V) (e₇ : V = W) (e₉ : T = U)
      (h : a ≫ eqToHom e₁ ≫ θ ≫ eqToHom e₂ = (eqToHom e₃ ≫ m ≫ eqToHom e₄) ≫ eqToHom e₅) :
      a ≫ eqToHom e₁ ≫ θ ≫ eqToHom e₆ ≫ n ≫ eqToHom e₇ =
        eqToHom e₃ ≫ (m ≫ eqToHom e₉ ≫ n) ≫ eqToHom e₇ := by
    subst e₁ e₃ e₄ e₇ e₉ e₂ e₅
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
    rw [reassoc_of% h]
  exact key _ _ _ _ _ _ _ _ _ _ _ _ h

/-- The direct sum of `symmetricAlgebraPullbackToPullback`, followed by the comparison
`⨁ₙ g^* Symⁿ F ≅ g^* (⨁ₙ Symⁿ F)`, is the inverse of `pullbackSymmetricAlgebraIso`. -/
theorem toQuasicoherentAlgebra_map_symmetricAlgebraPullbackToPullback :
    toQuasicoherentAlgebra.map (symmetricAlgebraPullbackToPullback g F) ≫
        (pullbackToQuasicoherentAlgebraIso g).inv.app ((gradedSymmetricAlgebra Y).obj F) =
      (pullbackSymmetricAlgebraIso g F).inv := by
  refine ObjectProperty.hom_ext _ (symmetricAlgebra_hom_ext ?_)
  rw [symmetricAlgebraι_comp_pullbackSymmetricAlgebraIso_inv]
  exact symmetricAlgebraι_comp_symmetricAlgebraPullbackToPullback g F

/-- The morphism `Sym (g^* F) ⟶ g^* (Sym F)` is an isomorphism, since its direct sum is. -/
instance isIso_symmetricAlgebraPullbackToPullback :
    IsIso (symmetricAlgebraPullbackToPullback g F) := by
  have : IsIso (toQuasicoherentAlgebra.map (symmetricAlgebraPullbackToPullback g F)) := by
    have h := toQuasicoherentAlgebra_map_symmetricAlgebraPullbackToPullback g F
    have h' : toQuasicoherentAlgebra.map (symmetricAlgebraPullbackToPullback g F) =
        (pullbackSymmetricAlgebraIso g F).inv ≫
          (pullbackToQuasicoherentAlgebraIso g).hom.app ((gradedSymmetricAlgebra Y).obj F) := by
      rw [← h, Category.assoc, Iso.inv_hom_id_app]
      exact (Category.comp_id _).symm
    rw [h']
    infer_instance
  exact isIso_of_isIso_toQuasicoherentAlgebra_map _

/-- **Pullback of the graded symmetric algebra.** For a morphism of schemes `g : X ⟶ Y` and a
quasicoherent sheaf `F` on `Y`, the pullback `g^* (Sym F)` of the graded symmetric algebra of `F`
is isomorphic, as a graded quasicoherent algebra on `X`, to the graded symmetric algebra
`Sym (g^* F)` of the pullback of `F`. -/
def pullbackGradedSymmetricAlgebraIso :
    (GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F) ≅
      (gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F) :=
  (asIso (symmetricAlgebraPullbackToPullback g F)).symm

/-- The inverse of `pullbackGradedSymmetricAlgebraIso` is the comparison morphism
`symmetricAlgebraPullbackToPullback : Sym (g^* F) ⟶ g^* (Sym F)`. -/
@[simp]
theorem pullbackGradedSymmetricAlgebraIso_inv :
    (pullbackGradedSymmetricAlgebraIso g F).inv = symmetricAlgebraPullbackToPullback g F :=
  (rfl)

/-- In degree one, `symmetricAlgebraPullbackToPullback : Sym (g^* F) ⟶ g^* (Sym F)` (the inverse
of `pullbackGradedSymmetricAlgebraIso`) is the pullback of the identification `F ≅ Sym¹ F`, through
`g^* F ≅ Sym¹ (g^* F)`. -/
@[reassoc]
theorem symmetricAlgebraPullbackToPullback_degreeOne :
    (gradedSymmetricAlgebraDegreeOneIso X).inv.app _ ≫
        degreeOne.map (symmetricAlgebraPullbackToPullback g F) =
      pullbackDegreeOneSymmetricAlgebra g F :=
  gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift _

/-- The comparison `Sym (g^* F) ⟶ g^* (Sym F)` is natural in the quasicoherent sheaf `F`. -/
@[reassoc]
theorem symmetricAlgebraPullbackToPullback_naturality {F' : QuasicoherentSheaf Y}
    (φ : F ⟶ F') :
    (gradedSymmetricAlgebra X).map ((QuasicoherentSheaf.pullback g).map φ) ≫
        symmetricAlgebraPullbackToPullback g F' =
      symmetricAlgebraPullbackToPullback g F ≫
        (GradedQuasicoherentAlgebra.pullback g).map ((gradedSymmetricAlgebra Y).map φ) := by
  rw [symmetricAlgebraPullbackToPullback, symmetricAlgebraPullbackToPullback,
    gradedSymmetricAlgebra_map_comp_lift, gradedSymmetricAlgebraLift_comp]
  congr 1
  dsimp only [pullbackDegreeOneSymmetricAlgebra]
  have h' := (gradedSymmetricAlgebraDegreeOneIso Y).inv.naturality φ
  dsimp only [Functor.id_map, Functor.comp_map] at h'
  rw [← Functor.map_comp_assoc, h', Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·)
    ((pullbackDegreeIso g 1).inv.naturality ((gradedSymmetricAlgebra Y).map φ))

/-- The isomorphism `g^* (Sym F) ≅ Sym (g^* F)` is natural in the quasicoherent sheaf `F`. -/
@[reassoc]
theorem pullbackGradedSymmetricAlgebraIso_hom_naturality {F' : QuasicoherentSheaf Y}
    (φ : F ⟶ F') :
    (GradedQuasicoherentAlgebra.pullback g).map ((gradedSymmetricAlgebra Y).map φ) ≫
        (pullbackGradedSymmetricAlgebraIso g F').hom =
      (pullbackGradedSymmetricAlgebraIso g F).hom ≫
        (gradedSymmetricAlgebra X).map ((QuasicoherentSheaf.pullback g).map φ) := by
  rw [← cancel_epi (pullbackGradedSymmetricAlgebraIso g F).inv,
    ← cancel_mono (pullbackGradedSymmetricAlgebraIso g F').inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [pullbackGradedSymmetricAlgebraIso_inv, pullbackGradedSymmetricAlgebraIso_inv]
  exact (symmetricAlgebraPullbackToPullback_naturality g F φ).symm

/-- Pulling back a graded symmetric algebra is naturally isomorphic to taking the graded
symmetric algebra of the pulled-back quasicoherent sheaf. -/
def pullbackGradedSymmetricAlgebraNatIso :
    gradedSymmetricAlgebra Y ⋙ GradedQuasicoherentAlgebra.pullback g ≅
      QuasicoherentSheaf.pullback g ⋙ gradedSymmetricAlgebra X :=
  NatIso.ofComponents (pullbackGradedSymmetricAlgebraIso g)
    (fun φ ↦ pullbackGradedSymmetricAlgebraIso_hom_naturality g _ φ)

/-- The components of the natural comparison are the pullback comparisons of graded symmetric
algebras. -/
@[simp]
theorem pullbackGradedSymmetricAlgebraNatIso_hom_app :
    (pullbackGradedSymmetricAlgebraNatIso g).hom.app F =
      (pullbackGradedSymmetricAlgebraIso g F).hom :=
  (rfl)

/-- The inverse components of the natural comparison are the maps extending the pulled-back
degree-one generators. -/
@[simp]
theorem pullbackGradedSymmetricAlgebraNatIso_inv_app :
    (pullbackGradedSymmetricAlgebraNatIso g).inv.app F =
      symmetricAlgebraPullbackToPullback g F :=
  (rfl)

/-- In degree one, `symmetricAlgebraPullbackToPullback : Sym (g^* F) ⟶ g^* (Sym F)` carries the
identification `g^* F ≅ Sym¹ (g^* F)` to the pullback of the identification `F ≅ Sym¹ F`, as
morphisms of module sheaves. -/
@[reassoc]
theorem gradedSymmetricAlgebraXOneIso_inv_comp_symmetricAlgebraPullbackToPullback :
    (gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback g).obj F)).inv ≫
        (symmetricAlgebraPullbackToPullback g F).hom.hom.hom 1 =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj g F) ≫
        (Scheme.Modules.pullback g).map (gradedSymmetricAlgebraXOneIso F).inv ≫
          eqToHom (pullback_obj_obj_X g _ 1).symm := by
  have h := congrArg InducedCategory.Hom.hom (symmetricAlgebraPullbackToPullback_degreeOne g F)
  simp only [ObjectProperty.FullSubcategory.comp_hom, degree_map_hom,
    gradedSymmetricAlgebraDegreeOneIso_inv_app_hom, QuasicoherentSheaf.pullback_map_hom,
    pullbackDegreeIso_inv_app_hom] at h
  rw [gradedSymmetricAlgebraXOneIso_inv, gradedSymmetricAlgebraXOneIso_inv]
  -- `h` and the goal mix the categories `X.Modules` and `SheafOfModules X.ringCatSheaf`, and
  -- describe `Sym¹` through different but equal objects, so the transports are cancelled for
  -- abstract modules, as in `symmetricAlgebraι_comp_symmetricAlgebraPullbackToPullback`
  have key {P Q Q' R R' T T' : X.Modules} {C C' D D' : Y.Modules} (a : P ⟶ Q) (e₁ : Q = Q')
      (e₂ : Q' = R) (θ : R ⟶ R') (e₃ : R' = T') (e₄ : P = (Scheme.Modules.pullback g).obj C')
      (b : C' ⟶ C) (eb : C = D) (eb' : C = D') (e₆ : (Scheme.Modules.pullback g).obj D = T)
      (e₇ : T = T') (e₈ : Q = R) (e₉ : (Scheme.Modules.pullback g).obj D' = R')
      (h : (a ≫ eqToHom e₁) ≫ eqToHom e₂ ≫ θ ≫ eqToHom e₃ =
        (eqToHom e₄ ≫ (Scheme.Modules.pullback g).map (b ≫ eqToHom eb) ≫ eqToHom e₆) ≫
          eqToHom e₇) :
      (a ≫ eqToHom e₈) ≫ θ =
        eqToHom e₄ ≫ (Scheme.Modules.pullback g).map (b ≫ eqToHom eb') ≫ eqToHom e₉ := by
    subst e₁ e₂ eb eb' e₆ e₇ e₃ e₄
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
    exact h
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- In degree one, the isomorphism `g^* (Sym F) ≅ Sym (g^* F)` sends the pullback of the image of a
section `s` of `F` in `Sym¹ F` to the image of the pullback of `s` in `Sym¹ (g^* F)`. -/
theorem pullbackGradedSymmetricAlgebraIso_hom_app_pullbackSectionsLE {V : X.Opens}
    {U : Y.Opens} (hVU : V ≤ g ⁻¹ᵁ U) (s : Γ(F.obj, U)) :
    ((pullbackGradedSymmetricAlgebraIso g F).hom.hom.hom.hom 1).app V
      (Scheme.Modules.Hom.app
        (eqToHom (pullback_obj_obj_X g ((gradedSymmetricAlgebra Y).obj F) 1).symm) V
        (g.pullbackSectionsLE _ U V hVU ((gradedSymmetricAlgebraXOneIso F).inv.app U s))) =
      (gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback g).obj F)).inv.app V
        (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) V
          (g.pullbackSectionsLE F.obj U V hVU s)) := by
  -- the inverse `Sym (g^* F) ⟶ g^* (Sym F)` sends the right-hand side to the section the
  -- left-hand side is applied to
  have hm := (eqToHom_comp_iff (QuasicoherentSheaf.pullback_obj_obj g F).symm _ _).mpr
    (gradedSymmetricAlgebraXOneIso_inv_comp_symmetricAlgebraPullbackToPullback g F)
  have hs := (congr(Scheme.Modules.Hom.app $hm V (g.pullbackSectionsLE F.obj U V hVU s))).trans
    (congrArg (Scheme.Modules.Hom.app
      (eqToHom (pullback_obj_obj_X g ((gradedSymmetricAlgebra Y).obj F) 1).symm) V)
      (Scheme.Hom.pullbackSectionsLE_naturality g F.obj U V hVU _ s))
  refine (congrArg _ hs.symm).trans ?_
  -- and the composite `Sym (g^* F) ⟶ g^* (Sym F) ⟶ Sym (g^* F)` is the identity
  have hinv := congrArg (fun φ ↦ Scheme.Modules.Hom.app (φ.hom.hom.hom 1) V
    ((gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback g).obj F)).inv.app V
      (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) V
        (g.pullbackSectionsLE F.obj U V hVU s))))
    (pullbackGradedSymmetricAlgebraIso g F).inv_hom_id
  rw [pullbackGradedSymmetricAlgebraIso_inv] at hinv
  exact hinv

/-- Taking the direct sum of `pullbackGradedSymmetricAlgebraIso` recovers the isomorphism
`pullbackSymmetricAlgebraIso` of quasicoherent algebras, through the comparison
`g^* (⨁ₙ Symⁿ F) ≅ ⨁ₙ g^* Symⁿ F`. -/
theorem pullbackToQuasicoherentAlgebraIso_hom_app_comp_map_pullbackGradedSymmetricAlgebraIso_hom :
    (pullbackToQuasicoherentAlgebraIso g).hom.app ((gradedSymmetricAlgebra Y).obj F) ≫
        toQuasicoherentAlgebra.map (pullbackGradedSymmetricAlgebraIso g F).hom =
      (pullbackSymmetricAlgebraIso g F).hom := by
  rw [← cancel_epi (pullbackSymmetricAlgebraIso g F).inv, Iso.inv_hom_id,
    ← toQuasicoherentAlgebra_map_symmetricAlgebraPullbackToPullback, Category.assoc,
    Iso.inv_hom_id_app_assoc, ← Functor.map_comp, ← pullbackGradedSymmetricAlgebraIso_inv,
    Iso.inv_hom_id]
  exact CategoryTheory.Functor.map_id _ _

section Comp

variable {Z : Scheme.{u}} (h : Z ⟶ X)

/-- The identification of homogeneous components of a pullback is compatible with composition:
identifying the degree-`n` component of `(h ≫ g)^* A` with `(h ≫ g)^* Aₙ` and then with
`h^* g^* Aₙ` agrees with first passing to `h^* g^* A` and identifying its components degree by
degree. -/
theorem GradedQuasicoherentAlgebra.pullbackDegreeIso_inv_app_comp_degree_map_pullbackComp_inv_app
    (n : ℕ) (A : GradedQuasicoherentAlgebra Y) :
    (pullbackDegreeIso (h ≫ g) n).inv.app A ≫ (degree n).map ((pullbackComp h g).inv.app A) =
      (QuasicoherentSheaf.pullbackComp h g).inv.app _ ≫
        (QuasicoherentSheaf.pullback h).map ((pullbackDegreeIso g n).inv.app A) ≫
          (pullbackDegreeIso h n).inv.app _ := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackDegreeIso_inv_app_hom,
    degree_map_hom, pullbackComp_inv_app_hom_hom_hom, QuasicoherentSheaf.pullbackComp_inv_app_hom,
    QuasicoherentSheaf.pullback_map_hom]
  -- Both sides are `Scheme.Modules.pullbackComp h g` between transports along equalities of
  -- objects, stated partly in `Z.Modules` and partly in the unfolded sheaf category; they are
  -- compared with the objects generalised.
  have key {M M' : Y.Modules} (hM : M = M') {W₁ W₂ W₃ W₄ W₅ V₁ V₂ : Z.Modules}
      {U₁ U₂ : X.Modules} (a : W₁ = W₂) (b : W₂ = W₃)
      (c : W₃ = (Scheme.Modules.pullback (h ≫ g)).obj M)
      (d : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback g).obj M) = W₄)
      (e : W₄ = W₅) (f : W₁ = (Scheme.Modules.pullback (h ≫ g)).obj M')
      (i : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback g).obj M') = V₁)
      (j : V₁ = (Scheme.Modules.pullback h).obj U₁) (k : U₁ = U₂)
      (l : (Scheme.Modules.pullback h).obj U₂ = V₂) (m : V₂ = W₅) :
      eqToHom a ≫ eqToHom b ≫
          (eqToHom c ≫ (Scheme.Modules.pullbackComp h g).inv.app M ≫ eqToHom d) ≫ eqToHom e =
        (eqToHom f ≫ (Scheme.Modules.pullbackComp h g).inv.app M' ≫ eqToHom i) ≫
          (eqToHom j ≫ (Scheme.Modules.pullback h).map (eqToHom k) ≫ eqToHom l) ≫
            eqToHom m := by
    subst hM k a b e m j l
    simp
  exact key (degree_obj_obj A n).symm _ _ _ _ _ _ _ _ _ _ _

/-- The comparison `Sym (g^* F) ⟶ g^* (Sym F)` is compatible with composition: for `h : Z ⟶ X`,
the comparison along `h ≫ g`, followed by `(h ≫ g)^* ≅ h^* g^*`, is the comparison along `h` for
`g^* F`, followed by the pullback along `h` of the comparison along `g`, up to
`(h ≫ g)^* F ≅ h^* g^* F`. -/
theorem symmetricAlgebraPullbackToPullback_comp :
    symmetricAlgebraPullbackToPullback (h ≫ g) F ≫
        (GradedQuasicoherentAlgebra.pullbackComp h g).inv.app _ =
      (gradedSymmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp h g).inv.app F) ≫
        symmetricAlgebraPullbackToPullback h ((QuasicoherentSheaf.pullback g).obj F) ≫
          (GradedQuasicoherentAlgebra.pullback h).map (symmetricAlgebraPullbackToPullback g F) := by
  -- Both sides are morphisms out of a symmetric algebra, so they agree as soon as they agree in
  -- degree one, where they are pullbacks of `F ≅ Sym¹ F`.
  rw [symmetricAlgebraPullbackToPullback.eq_1 h, gradedSymmetricAlgebra_map_comp_lift_assoc,
    gradedSymmetricAlgebraLift_comp, symmetricAlgebraPullbackToPullback.eq_1 (h ≫ g),
    gradedSymmetricAlgebraLift_comp]
  congr 1
  dsimp only [pullbackDegreeOneSymmetricAlgebra]
  have nat := (pullbackDegreeIso h 1).inv.naturality (symmetricAlgebraPullbackToPullback g F)
  dsimp only [Functor.comp_map] at nat
  rw [Category.assoc, Category.assoc, Category.assoc, ← nat, ← Functor.map_comp_assoc,
    symmetricAlgebraPullbackToPullback_degreeOne,
    pullbackDegreeIso_inv_app_comp_degree_map_pullbackComp_inv_app]
  dsimp only [pullbackDegreeOneSymmetricAlgebra]
  have nat' := (QuasicoherentSheaf.pullbackComp h g).inv.naturality
    ((gradedSymmetricAlgebraDegreeOneIso Y).inv.app F)
  dsimp only [Functor.comp_map] at nat'
  rw [Functor.map_comp_assoc]
  exact (reassoc_of% nat') _

/-- The isomorphism `g^* (Sym F) ≅ Sym (g^* F)` is compatible with composition: for `h : Z ⟶ X`,
the isomorphism along `h ≫ g`, preceded by `h^* g^* ≅ (h ≫ g)^*`, is the pullback along `h` of
the isomorphism along `g`, followed by the isomorphism along `h` for `g^* F` and by
`h^* g^* F ≅ (h ≫ g)^* F`. -/
theorem pullbackComp_hom_app_comp_pullbackGradedSymmetricAlgebraIso_hom :
    (GradedQuasicoherentAlgebra.pullbackComp h g).hom.app _ ≫
        (pullbackGradedSymmetricAlgebraIso (h ≫ g) F).hom =
      (GradedQuasicoherentAlgebra.pullback h).map (pullbackGradedSymmetricAlgebraIso g F).hom ≫
        (pullbackGradedSymmetricAlgebraIso h ((QuasicoherentSheaf.pullback g).obj F)).hom ≫
          (gradedSymmetricAlgebra Z).map ((QuasicoherentSheaf.pullbackComp h g).hom.app F) := by
  rw [← cancel_mono (symmetricAlgebraPullbackToPullback (h ≫ g) F ≫
      (GradedQuasicoherentAlgebra.pullbackComp h g).inv.app _)]
  conv_rhs => rw [symmetricAlgebraPullbackToPullback_comp]
  rw [← pullbackGradedSymmetricAlgebraIso_inv, ← pullbackGradedSymmetricAlgebraIso_inv,
    ← pullbackGradedSymmetricAlgebraIso_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_app, ← Functor.map_comp_assoc]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id]
  rfl

end Comp

end

end TauCeti.AlgebraicGeometry
