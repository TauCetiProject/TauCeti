/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.OfEq
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic

/-!
# Pulling back the universal quotient of a projective bundle

A map over the base pulls back the tautological invertible quotient. The construction
commutes with pullback and evaluates on pulled-back sections.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry Scheme.Modules

variable {S T : Scheme.{u}} {f : T ⟶ S} (E : QuasicoherentSheaf S)

/-- The invertible sheaf pulled back from the tautological twist along a map to `P(E)`. -/
abbrev quotientLine (a : T ⟶ projectiveBundle S E.obj) : InvertibleSheaf T :=
  (InvertibleSheaf.pullback a).obj (twistingSheaf S E.obj 1)

/-- The invertible quotient of `f^* E` associated to a morphism `a` to `P(E)` over `f`. -/
def quotientOfMap {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) :
    (pullback f).obj E.obj ⟶ (pullback a).obj (twistingSheaf S E.obj 1).obj :=
  (universalQuotient S E.obj).pullbackOfEq ha

/-- The quotient associated to `a` is the pullback along `a` of the universal quotient, in the sense
of `AlgebraicGeometry.Scheme.Modules.Hom.pullbackOfEq`. -/
theorem quotientOfMap_eq_pullbackOfEq {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) :
    quotientOfMap E ha = (universalQuotient S E.obj).pullbackOfEq ha :=
  (rfl)

/-- The quotient is the pullback of the universal quotient after comparing its source
with the pullback of `E` along the base morphism. -/
theorem quotientOfMap_def {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) :
    quotientOfMap E ha =
      (pullbackCongr ha).inv.app E.obj ≫
        (pullbackComp a (projection S E.obj)).inv.app E.obj ≫
        (pullback a).map (universalQuotient S E.obj) := by
  rw [quotientOfMap_eq_pullbackOfEq]
  exact Hom.pullbackOfEq_def ha (universalQuotient S E.obj)

instance {a : T ⟶ projectiveBundle S E.obj} (ha : a ≫ projection S E.obj = f) :
    Epi (quotientOfMap E ha) := by
  have : Epi (universalQuotient S E.obj) := epi_universalQuotient S E.obj
  rw [quotientOfMap_eq_pullbackOfEq]
  exact Hom.epi_pullbackOfEq ha (universalQuotient S E.obj)

/-- Evaluating the quotient on a pulled-back section gives the pullback of the associated
tautological section. -/
theorem quotientOfMap_app_pullbackSectionsLE {a : T ⟶ projectiveBundle S E.obj}
    (ha : a ≫ projection S E.obj = f) (U : S.Opens) {V : T.Opens} (hV : V ≤ f ⁻¹ᵁ U)
    (s : Γ(E.obj, U)) :
    (quotientOfMap E ha).app V (f.pullbackSectionsLE E.obj U V hV s) =
      a.pullbackSectionsLE _ (projection S E.obj ⁻¹ᵁ U) V
        (by simpa only [← Scheme.Hom.comp_preimage, ha] using hV)
        ((universalQuotient S E.obj).app _
          ((projection S E.obj).pullbackSections E.obj U s)) := by
  rw [quotientOfMap_eq_pullbackOfEq]
  exact ((universalQuotient S E.obj).pullbackOfEq_app_pullbackSectionsLE ha le_rfl _ s).trans
      (congrArg (fun x ↦ a.pullbackSectionsLE _ _ V _ ((universalQuotient S E.obj).app _ x))
        (Scheme.Hom.pullbackSectionsLE_self (projection S E.obj) E.obj U s))

/-- Precomposing a map to the projective bundle pulls back its invertible quotient. -/
@[reassoc]
theorem quotientOfMap_comp {V : Scheme.{u}} (g : V ⟶ T)
    {a : T ⟶ projectiveBundle S E.obj} (ha : a ≫ projection S E.obj = f) :
    quotientOfMap E ((Category.assoc g a _).trans (congrArg (g ≫ ·) ha)) ≫
        (pullbackComp g a).inv.app (twistingSheaf S E.obj 1).obj =
      (quotientOfMap E ha).pullbackOfEq (h := g) rfl := by
  subst f
  rw [quotientOfMap_eq_pullbackOfEq, quotientOfMap_eq_pullbackOfEq]
  rw [← Iso.app_inv, Iso.comp_inv_eq, Iso.app_hom]
  exact ((universalQuotient S E.obj).pullbackOfEq_pullbackOfEq (h := a) rfl rfl).symm

/-- Equal maps to a projective bundle give the same quotient after transporting along
the map equality and the induced equality of their base morphisms. -/
@[reassoc]
theorem quotientOfMap_congr {g : T ⟶ S}
    {a b : T ⟶ projectiveBundle S E.obj} (hab : a = b)
    (ha : a ≫ projection S E.obj = f) (hb : b ≫ projection S E.obj = g) :
    quotientOfMap E ha ≫ (pullbackCongr hab).hom.app (twistingSheaf S E.obj 1).obj =
      (pullbackCongr
        (hb.symm.trans ((congrArg (· ≫ projection S E.obj) hab.symm).trans ha))).inv.app E.obj ≫
        quotientOfMap E hb := by
  subst b f g
  simp only [pullbackCongr_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.comp_id]
  rw [NatTrans.id_app (pullback (a ≫ projection S E.obj)) E.obj, Category.id_comp]

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
