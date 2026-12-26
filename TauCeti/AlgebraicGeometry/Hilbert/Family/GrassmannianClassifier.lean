/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.FiberVanishing
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sections.Surjectivity
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections

/-!
# The Grassmannian classifying map of a family of sections

Over a locally Noetherian base, when first cohomology vanishes on the indicated fibres of a
proper family with finitely presented, base-flat coefficients, the ordinary direct image is
finite locally free. A surjection from an ambient sheaf to it defines a morphism to a relative
Grassmannian. The rank is determined
by the zeroth cohomology of the fibres, and the classifying morphism recovers the original
restriction quotient.

For a closed family over an affine test scheme, when ambient sections commute with base change,
vanishing of the first cohomology of the twisted ideal gives surjectivity of the restriction
on global sections. The Grassmannian point then classifies the resulting quotient.

## References

* N. Nitsure, *Construction of Hilbert and Quot schemes* (2005), arXiv:math/0504590, §5,
  for the construction of Grassmannian points by restriction of twisted sections.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

variable {S T X : Scheme.{u}} (g : T ⟶ S) (f : X ⟶ T) [IsProper f] [IsLocallyNoetherian T]
  {E : S.Modules} [E.IsQuasicoherent] (M : X.Modules) [M.IsFinitePresentation]
  {ι : Type*} (U : ι → T.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
  (hM : ∀ x : X,
    letI : Module (T.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
      Module.compHom _ (f.stalkMap x).hom
    Module.Flat (T.presheaf.stalk (f x)) (M.presheaf.stalk x))
  (h₁ : ∀ i, f.SubsingletonCohomologyAtChartClosedPoints M (hU i) 1)

variable {q : ℕ} (hq : ∀ t, fiberCohomologyFinrank M f 0 t = q)
  (ρ : (Scheme.Modules.pullback g).obj E ⟶ (pushforward f).obj M)
  (hsurj : ∀ i, Function.Surjective (ρ.app (U i)))

include U hU hcov hM h₁ hsurj in
omit [E.IsQuasicoherent] in
private theorem epi_sectionRestriction : Epi ρ := by
  have : ((pushforward f).obj M).IsQuasicoherent :=
    f.sectionBundle_obj M U hU hcov hM h₁ ▸ inferInstanceAs
      (f.sectionBundle M U hU hcov hM h₁).obj.IsQuasicoherent
  exact ρ.epi_of_forall_surjective_app hU hcov hsurj

local notation "B" => f.sectionBundle M U hU hcov hM h₁
local notation "β" => eqToIso (f.sectionBundle_obj M U hU hcov hM h₁)

-- Retarget the restriction using the comparison with the section bundle's underlying sheaf.
private def sectionBundleRestriction : (Scheme.Modules.pullback g).obj E ⟶ (B).obj :=
  ρ ≫ (β).inv

local notation "a" => sectionBundleRestriction g f M U hU hcov hM h₁ ρ

include hsurj in
omit [E.IsQuasicoherent] in
private theorem epi_sectionBundleRestriction : Epi a := by
  have := epi_sectionRestriction g f M U hU hcov hM h₁ ρ hsurj
  unfold sectionBundleRestriction
  infer_instance

include hq in
private theorem rank_sectionBundle_eq (t : T) : (B).rank t = q :=
  (f.rank_sectionBundle M U hU hcov hM h₁ t).trans (hq t)

local notation "hr" => rank_sectionBundle_eq f M U hU hcov hM h₁ hq
local notation "ha" => epi_sectionBundleRestriction g f M U hU hcov hM h₁ ρ hsurj

/-- The morphism `T ⟶ G(q, E)` classifies `ρ : g^* E ⟶ f_* M`, which is surjective on sections
over the given affine cover. The family `f` is proper over locally Noetherian `T`, and `M` is
finitely presented and base-flat, with vanishing first cohomology on fibres above closed points
of the charts and zeroth cohomology of constant dimension `q` on all fibres. -/
def sectionClassifyingHom : T ⟶ grassmannian E q := by
  haveI : Epi a := ha
  exact (a).grassmannianClassifyingHom hr

/-- The classifying morphism is over the given base morphism. -/
@[reassoc (attr := simp)]
theorem sectionClassifyingHom_toBase :
    sectionClassifyingHom g f M U hU hcov hM h₁ hq ρ hsurj ≫ grassmannianToBase E q = g := by
  have : Epi a := ha
  exact (a).grassmannianClassifyingHom_toBase hr

/-- The quotient represented by the classifying morphism is the original section bundle. -/
def sectionClassifyingHomQuotientIso :
    (g.grassmannianClassifiedQuotient
      (sectionClassifyingHom g f M U hU hcov hM h₁ hq ρ hsurj)
      (sectionClassifyingHom_toBase g f M U hU hcov hM h₁ hq ρ hsurj)).obj ≅
        (pushforward f).obj M := by
  haveI : Epi a := ha
  exact (a).grassmannianClassifiedQuotientIso hr ≪≫ β

/-- Under the section bundle comparison, the classified quotient map is the restriction map. -/
@[reassoc (attr := simp)]
theorem grassmannianClassifiedQuotientπ_sectionClassifyingHomQuotientIso_hom :
    g.grassmannianClassifiedQuotientπ
      (sectionClassifyingHom g f M U hU hcov hM h₁ hq ρ hsurj)
      (sectionClassifyingHom_toBase g f M U hU hcov hM h₁ hq ρ hsurj) ≫
        (sectionClassifyingHomQuotientIso g f M U hU hcov hM h₁ hq ρ hsurj).hom = ρ := by
  have : Epi a := ha
  -- Unfold the classifier to apply the quotient equation for the retargeted restriction.
  change g.grassmannianClassifiedQuotientπ ((a).grassmannianClassifyingHom hr)
    ((a).grassmannianClassifyingHom_toBase hr) ≫
      ((a).grassmannianClassifiedQuotientIso hr ≪≫ β).hom = ρ
  rw [Iso.trans_hom, ← Category.assoc,
    (a).grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom]
  simp [sectionBundleRestriction, Category.assoc]

/-- A quotient of the same rank that factors through the section quotient has the same
classifying map. -/
theorem sectionClassifyingHom_eq_of_comp_eq {Q : FiniteLocallyFreeSheaf T}
    (r : (Scheme.Modules.pullback g).obj E ⟶ Q.obj) [Epi r] (hrank : ∀ t, Q.rank t = q)
    (e : (pushforward f).obj M ⟶ Q.obj) (he : ρ ≫ e = r) :
    sectionClassifyingHom g f M U hU hcov hM h₁ hq ρ hsurj =
      r.grassmannianClassifyingHom hrank := by
  have : Epi a := ha
  apply (a).grassmannianClassifyingHom_eq_of_comp_eq hr r hrank ((β).hom ≫ e)
  rw [sectionBundleRestriction, Category.assoc, Iso.inv_hom_id_assoc, he]

end

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {S T P P' : Scheme.{u}} {p : P ⟶ S} {g : T ⟶ S} {p' : P' ⟶ T} {g' : P' ⟶ P}
  (H : IsPullback g' p' p g) (I : P'.IdealSheafData)

variable (L : FiniteLocallyFreeSheaf P)

section AffineTest

open MonoidalCategory

variable [IsAffine T] [IsLocallyNoetherian T] [IsProper (I.subschemeι ≫ p')]
  [((pushforward p).obj L.obj).IsQuasicoherent]
  [IsIso ((pushforwardBaseChange H.toCommSq).app L.obj)]
  (hflat : ∀ x : I.subscheme,
    let f := I.subschemeι ≫ p'
    let M := (Scheme.Modules.pullback I.subschemeι).obj ((Scheme.Modules.pullback g').obj L.obj)
    letI : Module (T.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
      Module.compHom _ (f.stalkMap x).hom
    Module.Flat (T.presheaf.stalk (f x)) (M.presheaf.stalk x))
  (h₁ : (I.subschemeι ≫ p').SubsingletonCohomologyAtChartClosedPoints
    ((Scheme.Modules.pullback I.subschemeι).obj ((Scheme.Modules.pullback g').obj L.obj))
    (isAffineOpen_top T) 1)
  {q : ℕ} (hq : ∀ t, fiberCohomologyFinrank
    ((Scheme.Modules.pullback I.subschemeι).obj ((Scheme.Modules.pullback g').obj L.obj))
    (I.subschemeι ≫ p') 0 t = q)
  (hI : Subsingleton (Cohomology (((Scheme.Modules.pullback g').obj L.obj) ⊗ I.sheaf) 1))

/-- A proper closed family over a locally Noetherian affine test scheme defines a Grassmannian
point by restricting sections of an ambient vector bundle `L`. The restricted coefficients
must be base-flat with constant fibre section rank. The ambient direct image `p_* L` must be
quasi-coherent and commute with the given base change. First cohomology must vanish for the
twisted ideal over the ambient test scheme and for the restricted bundle on the indicated fibres. -/
def closedFamilySectionClassifyingHom : T ⟶ grassmannian ((pushforward p).obj L.obj) q :=
  Scheme.Hom.sectionClassifyingHom g (I.subschemeι ≫ p')
    ((Scheme.Modules.pullback I.subschemeι).obj ((Scheme.Modules.pullback g').obj L.obj))
    (fun _ : Unit ↦ ⊤) (fun _ ↦ isAffineOpen_top T)
    (by simp) hflat (fun _ ↦ h₁) hq (I.closedFamilySectionRestriction H L.obj)
    (fun _ ↦ I.surjective_closedFamilySectionRestriction_app_top H L hI)

/-- The Grassmannian point of a closed test family lies over its ambient base map. -/
@[reassoc (attr := simp)]
theorem closedFamilySectionClassifyingHom_toBase :
    I.closedFamilySectionClassifyingHom H L hflat h₁ hq hI ≫
      grassmannianToBase ((pushforward p).obj L.obj) q = g := by
  rw [closedFamilySectionClassifyingHom, Scheme.Hom.sectionClassifyingHom_toBase]

/-- The classified quotient is the direct image of the coefficient sheaf on the closed family. -/
def closedFamilySectionClassifyingHomQuotientIso :
    (g.grassmannianClassifiedQuotient
      (I.closedFamilySectionClassifyingHom H L hflat h₁ hq hI)
      (I.closedFamilySectionClassifyingHom_toBase H L hflat h₁ hq hI)).obj ≅
    (pushforward (I.subschemeι ≫ p')).obj
      ((Scheme.Modules.pullback I.subschemeι).obj ((Scheme.Modules.pullback g').obj L.obj)) :=
  Scheme.Hom.sectionClassifyingHomQuotientIso g (I.subschemeι ≫ p') _
    (fun _ : Unit ↦ ⊤) (fun _ ↦ isAffineOpen_top T) (by simp) hflat (fun _ ↦ h₁) hq
    (I.closedFamilySectionRestriction H L.obj)
    (fun _ ↦ I.surjective_closedFamilySectionRestriction_app_top H L hI)

/-- The classified quotient map identifies with the closed family restriction. -/
@[reassoc (attr := simp)]
theorem grassmannianClassifiedQuotientπ_closedFamilySectionClassifyingHomQuotientIso_hom :
    g.grassmannianClassifiedQuotientπ
      (I.closedFamilySectionClassifyingHom H L hflat h₁ hq hI)
      (I.closedFamilySectionClassifyingHom_toBase H L hflat h₁ hq hI) ≫
      (I.closedFamilySectionClassifyingHomQuotientIso H L hflat h₁ hq hI).hom =
    I.closedFamilySectionRestriction H L.obj :=
  Scheme.Hom.grassmannianClassifiedQuotientπ_sectionClassifyingHomQuotientIso_hom
    g (I.subschemeι ≫ p') _ (fun _ : Unit ↦ ⊤) (fun _ ↦ isAffineOpen_top T) (by simp)
    hflat (fun _ ↦ h₁) hq (I.closedFamilySectionRestriction H L.obj)
    (fun _ ↦ I.surjective_closedFamilySectionRestriction_app_top H L hI)

/-- A quotient of the same rank that factors through the restriction quotient determines the
same point. -/
theorem closedFamilySectionClassifyingHom_eq_of_comp_eq {Q : FiniteLocallyFreeSheaf T}
    (r : (Scheme.Modules.pullback g).obj ((pushforward p).obj L.obj) ⟶ Q.obj)
    [Epi r] (hrank : ∀ t, Q.rank t = q)
    (e : (pushforward (I.subschemeι ≫ p')).obj
      ((Scheme.Modules.pullback I.subschemeι).obj ((Scheme.Modules.pullback g').obj L.obj)) ⟶ Q.obj)
    (he : I.closedFamilySectionRestriction H L.obj ≫ e = r) :
    I.closedFamilySectionClassifyingHom H L hflat h₁ hq hI = r.grassmannianClassifyingHom hrank :=
  Scheme.Hom.sectionClassifyingHom_eq_of_comp_eq g (I.subschemeι ≫ p') _
    (fun _ : Unit ↦ ⊤) (fun _ ↦ isAffineOpen_top T) (by simp) hflat (fun _ ↦ h₁) hq
    (I.closedFamilySectionRestriction H L.obj)
    (fun _ ↦ I.surjective_closedFamilySectionRestriction_app_top H L hI)
    r hrank e he

end AffineTest

end

end AlgebraicGeometry.Scheme.IdealSheafData
