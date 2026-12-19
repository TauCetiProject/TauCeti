/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
public import TauCeti.Algebra.DualNumber.Units
public import TauCeti.AlgebraicGeometry.BaseChangeSection
import Mathlib.Algebra.DualNumber
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.Algebra.DualNumber.TensorProduct
import TauCeti.AlgebraicGeometry.Scheme.Opens
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Sections on a trivial first-order thickening

On a quasi-compact quasi-separated open, the sections of the structure sheaf after base
change to the dual numbers are the dual numbers of the original sections. Constants pull back
from the original scheme, and the infinitesimal parameter pulls back from the base.

Pullback along the zero section takes the constant coefficient. The section units split into
units and additive sections of the original structure sheaf, naturally under restriction
between quasi-compact quasi-separated opens. The scalar unit is the constant coefficient,
which a zero section computes by pullback. For an invertible equation `t`, its deformation
`t - ε u` factors as `t` times
the principal unit `1 - ε (u / t)`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct TrivSqZeroExt DualNumber
  TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R[ε]))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of R[ε])) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))))
  {U : X.Opens} (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X))

private def sectionsTensorDualNumberIso :
    letI := X.algebraOfOver R U
    CommRingCat.of (Γ(X, U) ⊗[R] R[ε]) ≅ Γ(Y, g ⁻¹ᵁ U) :=
  letI := X.algebraOfOver R U
  (CommRingCat.isPushout_tensorProduct R Γ(X, U) R[ε]).isoIsPushout _ _
    (isPushout_baseRingToStructurePresheaf_app_of_flat H hU hU' rfl)

/-- Sections over the preimage of a quasi-compact quasi-separated open in the trivial
first-order thickening are dual numbers over the original section ring. -/
def dualNumberSectionsEquiv : Γ(Y, g ⁻¹ᵁ U) ≃+* (Γ(X, U))[ε] :=
  letI := X.algebraOfOver R U
  (sectionsTensorDualNumberIso H hU hU').symm.commRingCatIsoToRingEquiv.trans
    (dualNumberAlgebraTensorAlgEquiv R Γ(X, U) Γ(X, U)).toRingEquiv

/-- A constant dual-number section is the pullback of the original section. -/
@[simp]
theorem dualNumberSectionsEquiv_symm_inl (a : Γ(X, U)) :
    (dualNumberSectionsEquiv H hU hU').symm (inl a) = g.appLE U (g ⁻¹ᵁ U) le_rfl a := by
  let := X.algebraOfOver R U
  have he : (dualNumberAlgebraTensorAlgEquiv R Γ(X, U) Γ(X, U)).symm (inl a) = a ⊗ₜ 1 := by
    rw [← dualNumberAlgebraTensorAlgEquiv_tmul_one (R := R) (S := Γ(X, U)) a,
      AlgEquiv.symm_apply_apply]
  rw [dualNumberSectionsEquiv, RingEquiv.symm_trans_apply]
  simp only [AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv]
  rw [he]
  exact congrArg (fun f : Γ(X, U) ⟶ Γ(Y, g ⁻¹ᵁ U) ↦ f a)
    ((CommRingCat.isPushout_tensorProduct R Γ(X, U) R[ε]).inl_isoIsPushout_hom _ _
      (isPushout_baseRingToStructurePresheaf_app_of_flat H hU hU' rfl))

/-- The infinitesimal parameter in the section ring is pulled back from the base. -/
@[simp]
theorem dualNumberSectionsEquiv_symm_eps :
    (dualNumberSectionsEquiv H hU hU').symm ε =
      (Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε := by
  let := X.algebraOfOver R U
  rw [dualNumberSectionsEquiv, RingEquiv.symm_trans_apply]
  simp only [AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv]
  rw [dualNumberAlgebraTensorAlgEquiv_symm_eps]
  exact congrArg (fun f : CommRingCat.of R[ε] ⟶ Γ(Y, g ⁻¹ᵁ U) ↦ f ε)
    ((CommRingCat.isPushout_tensorProduct R Γ(X, U) R[ε]).inr_isoIsPushout_hom _ _
      (isPushout_baseRingToStructurePresheaf_app_of_flat H hU hU' rfl))

/-- The pullback of an original section is its constant dual-number section. -/
@[simp]
theorem dualNumberSectionsEquiv_appLE (a : Γ(X, U)) :
    dualNumberSectionsEquiv H hU hU' (g.appLE U (g ⁻¹ᵁ U) le_rfl a) = inl a := by
  rw [← dualNumberSectionsEquiv_symm_inl H hU hU', RingEquiv.apply_symm_apply]

/-- The pullback of the infinitesimal parameter is the dual-number generator. -/
@[simp↓]
theorem dualNumberSectionsEquiv_eps :
    dualNumberSectionsEquiv H hU hU'
      ((Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε) = ε := by
  rw [← dualNumberSectionsEquiv_symm_eps H hU hU', RingEquiv.apply_symm_apply]

/-- The dual-number presentation commutes with restriction of both coefficients. -/
theorem dualNumberSectionsEquiv_symm_naturality
    {V : X.Opens} (i : V ⟶ U) (hV : IsCompact (V : Set X))
    (hV' : IsQuasiSeparated (V : Set X)) (a : (Γ(X, U))[ε]) :
    Y.presheaf.map ((Opens.map g.base).map i).op
        ((dualNumberSectionsEquiv H hU hU').symm a) =
      (dualNumberSectionsEquiv H hV hV').symm
        ((X.presheaf.map i.op).hom.toIntAlgHom.dualNumberMap a) := by
  let r := X.presheaf.map i.op
  let r' := Y.presheaf.map ((Opens.map g.base).map i).op
  have h : r'.hom.comp (dualNumberSectionsEquiv H hU hU').symm.toRingHom =
      (dualNumberSectionsEquiv H hV hV').symm.toRingHom.comp
        r.hom.toIntAlgHom.dualNumberMap.toRingHom := by
    apply DualNumber.ringHom_ext
    · apply RingHom.ext
      intro s
      simp only [RingHom.comp_apply, algebraMap_eq_inl, RingEquiv.coe_toRingHom,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.dualNumberMap_inl, RingHom.toIntAlgHom_apply,
        dualNumberSectionsEquiv_symm_inl, Scheme.Hom.appLE_eq_app]
      have hn : r' (g.app U s) = g.app V (r s) := by
        simpa only [r, r', Quiver.Hom.unop_op, CommRingCat.comp_apply] using
          ConcreteCategory.congr_hom (g.naturality i.op).symm s
      exact hn
    · simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.dualNumberMap_eps, dualNumberSectionsEquiv_symm_eps]
      simpa only [r', Scheme.algebraMap_eq_baseRingToStructurePresheaf_app] using
        Scheme.presheaf_map_algebraMap ((Opens.map g.base).map i) (ε : R[ε])
  exact congrArg (fun f : (Γ(X, U))[ε] →+* Γ(Y, g ⁻¹ᵁ V) ↦ f a) h

private theorem sectionRestriction_app_baseRingToStructurePresheaf_eps
    (i : X ⟶ Y) (hi : i ≫ g = 𝟙 X)
    (hi' : i ≫ Y ↘ Spec (.of R[ε]) = X ↘ Spec (.of R) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R)))
    (U : X.Opens) :
    (i.sectionRestriction hi).app (op U)
      ((Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε) = 0 := by
  rw [Scheme.Hom.sectionRestriction_app]
  have h := baseRingToStructurePresheaf_app_comp_appLE hi'
    (preimage_preimage_of_comp_eq_id g hi U).ge
  have heps : (fstHom R R R : R[ε] →+* R) ε = 0 := fst_eps
  simpa only [CommRingCat.comp_apply, CommRingCat.hom_ofHom, heps, map_zero] using
    ConcreteCategory.congr_hom h (ε : R[ε])

/-- Pullback along the zero section of the trivial thickening takes the constant
coefficient of a dual-number section. -/
theorem sectionRestriction_app_dualNumberSectionsEquiv_symm
    (i : X ⟶ Y) (hi : i ≫ g = 𝟙 X)
    (hi' : i ≫ Y ↘ Spec (.of R[ε]) = X ↘ Spec (.of R) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R)))
    (a : (Γ(X, U))[ε]) :
    (i.sectionRestriction hi).app (op U) ((dualNumberSectionsEquiv H hU hU').symm a) =
      a.fst := by
  let ρ := (i.sectionRestriction hi).app (op U)
  have hr : ρ.hom.comp (dualNumberSectionsEquiv H hU hU').symm.toRingHom =
      (fstHom Γ(X, U) Γ(X, U) Γ(X, U)).toRingHom := by
    apply DualNumber.ringHom_ext
    · apply RingHom.ext
      intro s
      simp only [RingHom.comp_apply, algebraMap_eq_inl, RingEquiv.coe_toRingHom,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, fstHom_apply,
        dualNumberSectionsEquiv_symm_inl, fst_inl]
      simpa only [ρ, Scheme.Hom.sectionRestriction_app, Scheme.Hom.app_eq_appLE] using
        app_comp_appLE_of_comp_eq_id_apply g hi U s
    · simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, fstHom_apply,
        dualNumberSectionsEquiv_symm_eps, fst_eps]
      exact sectionRestriction_app_baseRingToStructurePresheaf_eps i hi hi' U
  exact congrArg (fun g' : (Γ(X, U))[ε] →+* Γ(X, U) ↦ g' a) hr

/-- Units on the trivial thickening split into units and additive sections of the
original structure sheaf. -/
def dualNumberSectionUnitsMulEquiv :
    (Γ(Y, g ⁻¹ᵁ U))ˣ ≃* (Γ(X, U))ˣ × Multiplicative Γ(X, U) :=
  (Units.mapEquiv (dualNumberSectionsEquiv H hU hU').toMulEquiv).trans
    (dualNumberUnitsMulEquiv Γ(X, U))

/-- The scalar unit of the splitting has the constant coefficient as its underlying section. -/
@[simp]
theorem coe_dualNumberSectionUnitsMulEquiv_fst (v : (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    ((dualNumberSectionUnitsMulEquiv H hU hU' v).1 : Γ(X, U)) =
      (dualNumberSectionsEquiv H hU hU' v).fst := by
  simp [dualNumberSectionUnitsMulEquiv]

/-- The scalar component of the unit splitting is pullback by the zero section. -/
theorem dualNumberSectionUnitsMulEquiv_fst_eq_sectionRestriction
    (i : X ⟶ Y) (hi : i ≫ g = 𝟙 X)
    (hi' : i ≫ Y ↘ Spec (.of R[ε]) = X ↘ Spec (.of R) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R)))
    (v : (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    (dualNumberSectionUnitsMulEquiv H hU hU' v).1 =
      Units.map ((i.sectionRestriction hi).app (op U)).hom.toMonoidHom v := by
  apply Units.ext
  let e := dualNumberSectionsEquiv H hU hU'
  have he := sectionRestriction_app_dualNumberSectionsEquiv_symm H hU hU' i hi hi' (e v)
  rw [e.symm_apply_apply] at he
  rw [coe_dualNumberSectionUnitsMulEquiv_fst, Units.coe_map]
  exact he.symm

/-- The infinitesimal component is the infinitesimal coefficient divided by the scalar unit. -/
@[simp]
theorem dualNumberSectionUnitsMulEquiv_snd (v : (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    (dualNumberSectionUnitsMulEquiv H hU hU' v).2 = Multiplicative.ofAdd
      ((dualNumberSectionsEquiv H hU hU' v).snd *
        (dualNumberSectionsEquiv H hU hU' (↑v⁻¹ : Γ(Y, g ⁻¹ᵁ U))).fst) := by
  simp [dualNumberSectionUnitsMulEquiv, ← map_inv]

/-- The underlying section of an inverse image under the splitting is the pulled-back
scalar unit times the principal unit of the infinitesimal section. -/
@[simp]
theorem coe_dualNumberSectionUnitsMulEquiv_symm_apply (a : (Γ(X, U))ˣ)
    (b : Multiplicative Γ(X, U)) :
    ((dualNumberSectionUnitsMulEquiv H hU hU').symm (a, b) : Γ(Y, g ⁻¹ᵁ U)) =
      g.appLE U (g ⁻¹ᵁ U) le_rfl (a : Γ(X, U)) *
        (1 + g.appLE U (g ⁻¹ᵁ U) le_rfl b.toAdd *
          (Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε) := by
  calc
    _ = (dualNumberSectionsEquiv H hU hU').symm
        (inl (a : Γ(X, U)) * (dualNumberUnit b.toAdd).val) := by
      rw [dualNumberSectionUnitsMulEquiv, MulEquiv.symm_trans_apply]
      simp only [Units.mapEquiv_symm, Units.coe_mapEquiv, coe_dualNumberUnitsMulEquiv_symm_apply]
      exact congrFun (RingEquiv.coe_coe_toMulEquiv_symm (dualNumberSectionsEquiv H hU hU')) _
    _ = _ := by
      simp only [coe_dualNumberUnit, inr_eq_smul_eps, ← inl_mul_eq_smul, map_one,
        map_add, map_mul, dualNumberSectionsEquiv_symm_inl, dualNumberSectionsEquiv_symm_eps]

/-- The underlying section of the inverse splitting on the additive factor comes from
the principal unit. -/
theorem coe_dualNumberSectionUnitsMulEquiv_symm_one_ofAdd (a : Γ(X, U)) :
    ((dualNumberSectionUnitsMulEquiv H hU hU').symm
      (1, Multiplicative.ofAdd a) : Γ(Y, g ⁻¹ᵁ U)) =
      (dualNumberSectionsEquiv H hU hU').symm (dualNumberUnit a).val := by
  rw [dualNumberSectionUnitsMulEquiv, MulEquiv.symm_trans_apply,
    dualNumberUnitsMulEquiv_symm_one_ofAdd, Units.mapEquiv_symm, Units.coe_mapEquiv]
  exact congrFun (RingEquiv.coe_coe_toMulEquiv_symm (dualNumberSectionsEquiv H hU hU')) _

/-- When the scalar equation is invertible, changing it by an infinitesimal section
changes its pullback by the principal unit with coefficient `-u/t`. -/
theorem dualNumberSectionsEquiv_symm_inl_sub_inr (t : (Γ(X, U))ˣ) (u : Γ(X, U)) :
    (dualNumberSectionsEquiv H hU hU').symm (inl (t : Γ(X, U)) - inr u) =
      g.appLE U (g ⁻¹ᵁ U) le_rfl (t : Γ(X, U)) *
        ((dualNumberSectionUnitsMulEquiv H hU hU').symm
          (1, Multiplicative.ofAdd (-(u * ↑t⁻¹))) : Γ(Y, g ⁻¹ᵁ U)) := by
  let e := dualNumberSectionsEquiv H hU hU'
  have h := congrArg e.symm (inl_mul_dualNumberUnit_neg_mul_inv Γ(X, U) t u)
  rw [map_mul, dualNumberSectionsEquiv_symm_inl] at h
  rw [coe_dualNumberSectionUnitsMulEquiv_symm_one_ofAdd]
  exact h.symm

/-- The scalar unit and the additive section both restrict along an inclusion of opens. -/
theorem dualNumberSectionUnitsMulEquiv_naturality {V : X.Opens} (i : V ⟶ U)
    (hV : IsCompact (V : Set X)) (hV' : IsQuasiSeparated (V : Set X))
    (v : (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    dualNumberSectionUnitsMulEquiv H hV hV'
        (Units.map (Y.presheaf.map ((Opens.map g.base).map i).op).hom.toMonoidHom v) =
      (Units.map (X.presheaf.map i.op).hom.toMonoidHom
        (dualNumberSectionUnitsMulEquiv H hU hU' v).1,
        Multiplicative.ofAdd
          ((X.presheaf.map i.op) (dualNumberSectionUnitsMulEquiv H hU hU' v).2.toAdd)) := by
  let e := dualNumberSectionsEquiv H hU hU'
  let e' := dualNumberSectionsEquiv H hV hV'
  let r := (X.presheaf.map i.op).hom
  let r' := (Y.presheaf.map ((Opens.map g.base).map i).op).hom
  have hv : Units.mapEquiv e'.toMulEquiv (Units.map r'.toMonoidHom v) =
      Units.map r.toIntAlgHom.dualNumberMap.toRingHom.toMonoidHom
        (Units.mapEquiv e.toMulEquiv v) := by
    apply Units.ext
    simp only [Units.coe_map, Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe,
      RingEquiv.coe_toMulEquiv,
      RingHom.coe_toMonoidHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    -- Read the forward naturality square by applying the inverse equivalence on the smaller open.
    apply e'.symm.injective
    have h := dualNumberSectionsEquiv_symm_naturality H hU hU' i hV hV' (e v)
    rw [e.symm_apply_apply] at h
    rw [e'.symm_apply_apply]
    exact h
  simp only [dualNumberSectionUnitsMulEquiv, MulEquiv.trans_apply]
  rw [hv]
  exact dualNumberUnitsMulEquiv_naturality r (Units.mapEquiv e.toMulEquiv v)

end TauCeti.AlgebraicGeometry
