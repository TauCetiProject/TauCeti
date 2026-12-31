/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Sections.BaseChange
public import TauCeti.Algebra.DualNumber.Units
public import TauCeti.AlgebraicGeometry.BaseChangeSection
import Mathlib.Algebra.DualNumber
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.Algebra.DualNumber.TensorProduct
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Sections on a trivial first-order thickening

On every open, by affine base change and gluing, the sections of the structure sheaf after base
change to the dual numbers are the dual numbers of the original sections. Constants pull back
from the original scheme, and the infinitesimal parameter pulls back from the base.

Pullback along the zero section takes the constant coefficient. The section units split into
units and additive sections of the original structure sheaf, naturally under restriction
between opens. The scalar unit is the constant coefficient,
which a zero section computes by pullback. For an invertible equation `t`, its deformation
`t - ε u` factors as `t` times
the principal unit `1 - ε (u / t)`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct TrivSqZeroExt DualNumber
  TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}} [Y.Over (Spec (.of R[ε]))]

variable (R) in
/-- For a morphism `g : Y ⟶ X` from a scheme over `R[ε]`, the ring map `a + b ε ↦ g^♯ a + ε g^♯ b`
from the dual numbers over the sections on `U` to the sections on `g⁻¹ U`. -/
def ofDualNumberSections (g : Y ⟶ X) (U : X.Opens) : (Γ(X, U))[ε] →+* Γ(Y, g ⁻¹ᵁ U) :=
  (DualNumber.lift (R := ℤ) ⟨((g.app U).hom.toIntAlgHom,
    (Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε),
      by rw [← map_mul, eps_mul_eps, map_zero], fun _ ↦ Commute.all _ _⟩).toRingHom

/-- The value of `ofDualNumberSections` at `z = a + b ε` is `g^♯ a + ε g^♯ b`. -/
theorem ofDualNumberSections_apply (g : Y ⟶ X) (U : X.Opens) (z : (Γ(X, U))[ε]) :
    g.ofDualNumberSections R U z = g.app U z.fst +
      (Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε * g.app U z.snd := by
  simp [ofDualNumberSections, DualNumber.lift_apply_apply, mul_comm (g.app U z.snd)]

/-- On a constant dual number, `ofDualNumberSections` is the pullback of the section. -/
@[simp] theorem ofDualNumberSections_inl (g : Y ⟶ X) (U : X.Opens) (a : Γ(X, U)) :
    g.ofDualNumberSections R U (inl a) = g.app U a := by
  simp [ofDualNumberSections, DualNumber.lift_apply_inl]

/-- On `ε`, `ofDualNumberSections` is the pullback of `ε` from the base. -/
@[simp] theorem ofDualNumberSections_eps (g : Y ⟶ X) (U : X.Opens) :
    g.ofDualNumberSections R U ε = (Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε := by
  simp [ofDualNumberSections, DualNumber.lift_apply_eps]

/-- The map `a + b ε ↦ g^♯ a + ε g^♯ b` commutes with restriction to a smaller open. -/
theorem map_ofDualNumberSections (g : Y ⟶ X) {U V : X.Opens} (i : V ⟶ U) (z : (Γ(X, U))[ε]) :
    Y.presheaf.map ((Opens.map g.base).map i).op (g.ofDualNumberSections R U z) =
      g.ofDualNumberSections R V ((X.presheaf.map i.op).hom.toIntAlgHom.dualNumberMap z) := by
  have happ a : Y.presheaf.map ((Opens.map g.base).map i).op (g.app U a) =
      g.app V (X.presheaf.map i.op a) := (g.app_presheaf_map_apply (leOfHom i) a).symm
  have heps := Scheme.presheaf_map_algebraMap ((Opens.map g.base).map i) (ε : R[ε])
  simp only [Scheme.algebraMap_eq_baseRingToStructurePresheaf_app] at heps
  simp only [ofDualNumberSections_apply, map_add, map_mul, happ, heps,
    AlgHom.dualNumberMap_fst, AlgHom.dualNumberMap_snd, RingHom.toIntAlgHom_apply]

/-- Along a morphism over `ε ↦ 0`, the sections `g^♯ a + ε g^♯ b` and `g^♯ a` pull back equally. -/
theorem appLE_ofDualNumberSections {T : Scheme.{u}} [T.Over (Spec (.of R))] {σ : T ⟶ Y}
    (hσ : σ ≫ Y ↘ Spec (.of R[ε]) = T ↘ Spec (.of R) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R)))
    (g : Y ⟶ X) (U : X.Opens) {W : T.Opens} (hW : W ≤ σ ⁻¹ᵁ g ⁻¹ᵁ U) (z : (Γ(X, U))[ε]) :
    σ.appLE (g ⁻¹ᵁ U) W hW (g.ofDualNumberSections R U z) =
      σ.appLE (g ⁻¹ᵁ U) W hW (g.app U z.fst) := by
  simp [ofDualNumberSections_apply, Scheme.baseRingToStructurePresheaf_app_comp_appLE_apply hσ,
    -Scheme.baseRingToStructurePresheaf_app]

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R[ε]))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of R[ε])) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))))
  (U : X.Opens)
include H

private theorem ofDualNumberSections_bijective_of_isAffineOpen {U : X.Opens}
    (hU : IsAffineOpen U) : Function.Bijective (g.ofDualNumberSections R U) := by
  let := X.algebraOfOver R U
  let : Algebra Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  have h : ⇑(g.ofDualNumberSections R U) = affineSectionsTensorEquiv H hU ∘
      (dualNumberAlgebraTensorAlgEquiv R Γ(X, U) Γ(X, U)).symm := by
    ext z
    rw [← inl_fst_add_inr_snd_eq z, inr_eq_smul_eps, ← inl_mul_eq_smul]
    simp
  exact h ▸ (AlgEquiv.bijective _).comp (AlgEquiv.bijective _)

private theorem ofDualNumberSections_injective :
    Function.Injective (g.ofDualNumberSections R U) := fun z w h ↦ by
  have key (W : {W : X.affineOpens // W.val ≤ U}) :=
    (ofDualNumberSections_bijective_of_isAffineOpen H W.val.property).injective <|
      (g.map_ofDualNumberSections (homOfLE W.property) z).symm.trans <|
        (congrArg _ h).trans (g.map_ofDualNumberSections _ w)
  refine TrivSqZeroExt.ext ?_ ?_ <;> refine X.sheaf.eq_of_locally_eq' _ U
    (fun W ↦ homOfLE W.property) U.le_iSup_affineOpens _ _ fun W ↦ ?_
  · simpa [Scheme.sheaf_map_apply] using congrArg fst (key W)
  · simpa [Scheme.sheaf_map_apply] using congrArg snd (key W)

private theorem ofDualNumberSections_bijective :
    Function.Bijective (g.ofDualNumberSections R U) := by
  refine ⟨ofDualNumberSections_injective H U, fun s ↦ ?_⟩
  let u (W : {W : X.affineOpens // W.val ≤ U}) : X.Opens := W.val.val
  let i W : u W ⟶ U := homOfLE W.property
  have hu : U ≤ ⨆ W, u W := U.le_iSup_affineOpens
  choose z hz using fun W ↦ (ofDualNumberSections_bijective_of_isAffineOpen (U := u W) H
    W.val.property).surjective (Y.presheaf.map ((Opens.map g.base).map (i W)).op s)
  have hcompat V W :
      (X.presheaf.map (Opens.infLELeft (u V) (u W)).op).hom.toIntAlgHom.dualNumberMap (z V) =
        (X.presheaf.map (Opens.infLERight (u V) (u W)).op).hom.toIntAlgHom.dualNumberMap (z W) := by
    refine ofDualNumberSections_injective H _ ?_
    simp only [← g.map_ofDualNumberSections, hz, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    -- Both sides restrict `s` to `g⁻¹ (V ⊓ W)`, and morphisms between opens are unique.
    rfl
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' u U i hu (fun W ↦ (z W).fst) fun V W ↦ by
    simpa [Scheme.sheaf_map_apply] using congrArg fst (hcompat V W)
  obtain ⟨b, hb, -⟩ := X.sheaf.existsUnique_gluing' u U i hu (fun W ↦ (z W).snd) fun V W ↦ by
    simpa [Scheme.sheaf_map_apply] using congrArg snd (hcompat V W)
  -- Restriction in `Y.sheaf` is that in `Y.presheaf` by `Scheme.sheaf_map_apply`, which is `rfl`.
  refine ⟨inl a + inr b, Y.sheaf.eq_of_locally_eq' (fun W ↦ g ⁻¹ᵁ u W) (g ⁻¹ᵁ U)
    (fun W ↦ (Opens.map g.base).map (i W)) ((g.preimage_mono hu).trans_eq (g.preimage_iSup _))
    _ _ fun W ↦ (g.map_ofDualNumberSections (i W) _).trans
      ((congrArg _ (TrivSqZeroExt.ext ?_ ?_)).trans (hz W))⟩
  · simpa [Scheme.sheaf_map_apply] using ha W
  · simpa [Scheme.sheaf_map_apply] using hb W

/-- Sections over the preimage of an open in the trivial
first-order thickening are dual numbers over the original section ring. -/
def dualNumberSectionsEquiv : Γ(Y, g ⁻¹ᵁ U) ≃+* (Γ(X, U))[ε] :=
  (RingEquiv.ofBijective _ (ofDualNumberSections_bijective H U)).symm

/-- The inverse of the dual-number presentation is the ring map `a + b ε ↦ g^♯ a + ε g^♯ b`. -/
theorem toRingHom_dualNumberSectionsEquiv_symm :
    (dualNumberSectionsEquiv H U).symm.toRingHom = g.ofDualNumberSections R U := (rfl)

/-- The section with coordinates `a` and `b` is `g^♯ a + ε g^♯ b`. -/
theorem dualNumberSectionsEquiv_symm_apply (z : (Γ(X, U))[ε]) :
    (dualNumberSectionsEquiv H U).symm z = g.app U z.fst +
      (Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε * g.app U z.snd := by
  simpa [g.ofDualNumberSections_apply] using congr($(toRingHom_dualNumberSectionsEquiv_symm H U) z)

/-- The coordinates of the section `g^♯ a + ε g^♯ b` are `a` and `b`. -/
@[simp↓] theorem dualNumberSectionsEquiv_ofDualNumberSections (z : (Γ(X, U))[ε]) :
    dualNumberSectionsEquiv H U (g.ofDualNumberSections R U z) = z := by
  simp [← toRingHom_dualNumberSectionsEquiv_symm H U]

/-- The section `g^♯ a + ε g^♯ b`, for `a` and `b` the coordinates of `s`, is `s`. -/
@[simp↓] theorem ofDualNumberSections_dualNumberSectionsEquiv (s : Γ(Y, g ⁻¹ᵁ U)) :
    g.ofDualNumberSections R U (dualNumberSectionsEquiv H U s) = s := by
  simp [← toRingHom_dualNumberSectionsEquiv_symm H U]

/-- The section whose coordinates are those of `s` is `s`. -/
@[simp↓] theorem dualNumberSectionsEquiv_symm_apply_apply (s : Γ(Y, g ⁻¹ᵁ U)) :
    (dualNumberSectionsEquiv H U).symm (dualNumberSectionsEquiv H U s) = s := by simp

/-- The coordinates of the section with coordinates `z` are `z`. -/
@[simp↓] theorem dualNumberSectionsEquiv_apply_symm_apply (z : (Γ(X, U))[ε]) :
    dualNumberSectionsEquiv H U ((dualNumberSectionsEquiv H U).symm z) = z := by simp

/-- A constant dual-number section is the pullback of the original section. -/
@[simp]
theorem dualNumberSectionsEquiv_symm_inl (a : Γ(X, U)) :
    (dualNumberSectionsEquiv H U).symm (inl a) = g.appLE U (g ⁻¹ᵁ U) le_rfl a := by
  simp [dualNumberSectionsEquiv_symm_apply, Scheme.Hom.appLE_eq_app]

/-- The infinitesimal parameter in the section ring is pulled back from the base. -/
@[simp]
theorem dualNumberSectionsEquiv_symm_eps :
    (dualNumberSectionsEquiv H U).symm ε =
      (Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε := by
  simp [dualNumberSectionsEquiv_symm_apply]

/-- The pullback of an original section is its constant dual-number section. -/
@[simp]
theorem dualNumberSectionsEquiv_appLE (a : Γ(X, U)) :
    dualNumberSectionsEquiv H U (g.appLE U (g ⁻¹ᵁ U) le_rfl a) = inl a := by
  rw [← dualNumberSectionsEquiv_symm_inl H U, RingEquiv.apply_symm_apply]

/-- The coordinates of the pullback `g^♯ a` of an original section are `a` and `0`. -/
@[simp] theorem dualNumberSectionsEquiv_app (a : Γ(X, U)) :
    dualNumberSectionsEquiv H U (g.app U a) = inl a := by
  rw [Scheme.Hom.app_eq_appLE, dualNumberSectionsEquiv_appLE]

/-- The pullback of the infinitesimal parameter is the dual-number generator. -/
@[simp↓]
theorem dualNumberSectionsEquiv_eps :
    dualNumberSectionsEquiv H U
      ((Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε) = ε := by
  rw [← dualNumberSectionsEquiv_symm_eps H U, RingEquiv.apply_symm_apply]

/-- The dual-number presentation commutes with restriction of both coefficients. -/
theorem dualNumberSectionsEquiv_symm_naturality {U V : X.Opens} (i : V ⟶ U) (a : (Γ(X, U))[ε]) :
    Y.presheaf.map ((Opens.map g.base).map i).op
        ((dualNumberSectionsEquiv H U).symm a) =
      (dualNumberSectionsEquiv H V).symm
        ((X.presheaf.map i.op).hom.toIntAlgHom.dualNumberMap a) := by
  simp only [← RingEquiv.coe_toRingHom, toRingHom_dualNumberSectionsEquiv_symm,
    g.map_ofDualNumberSections]

/-- The coordinates of a section over `g⁻¹ U` commute with restriction to a smaller open. -/
theorem dualNumberSectionsEquiv_naturality {U V : X.Opens} (i : V ⟶ U) (s : Γ(Y, g ⁻¹ᵁ U)) :
    dualNumberSectionsEquiv H V (Y.presheaf.map ((Opens.map g.base).map i).op s) =
      (X.presheaf.map i.op).hom.toIntAlgHom.dualNumberMap (dualNumberSectionsEquiv H U s) := by
  simp [← RingEquiv.eq_symm_apply, ← dualNumberSectionsEquiv_symm_naturality]

/-- Pullback along the zero section of the trivial thickening takes the constant
coefficient of a dual-number section. -/
theorem sectionRestriction_app_dualNumberSectionsEquiv_symm
    (i : X ⟶ Y) (hi : i ≫ g = 𝟙 X)
    (hi' : i ≫ Y ↘ Spec (.of R[ε]) = X ↘ Spec (.of R) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R)))
    (a : (Γ(X, U))[ε]) :
    (i.sectionRestriction hi).app (op U) ((dualNumberSectionsEquiv H U).symm a) =
      a.fst := by
  rw [Scheme.Hom.sectionRestriction_app, dualNumberSectionsEquiv_symm_apply,
    ← g.ofDualNumberSections_apply, Scheme.Hom.appLE_ofDualNumberSections hi',
    app_comp_appLE_of_comp_eq_id_apply g hi]

/-- Units on the trivial thickening split into units and additive sections of the
original structure sheaf. -/
def dualNumberSectionUnitsMulEquiv :
    (Γ(Y, g ⁻¹ᵁ U))ˣ ≃* (Γ(X, U))ˣ × Multiplicative Γ(X, U) :=
  (Units.mapEquiv (dualNumberSectionsEquiv H U).toMulEquiv).trans
    (dualNumberUnitsMulEquiv Γ(X, U))

/-- The scalar unit of the splitting has the constant coefficient as its underlying section. -/
@[simp]
theorem coe_dualNumberSectionUnitsMulEquiv_fst (v : (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    ((dualNumberSectionUnitsMulEquiv H U v).1 : Γ(X, U)) = (dualNumberSectionsEquiv H U v).fst := by
  simp [dualNumberSectionUnitsMulEquiv]

/-- The scalar component of the unit splitting is pullback by the zero section. -/
theorem dualNumberSectionUnitsMulEquiv_fst_eq_sectionRestriction
    (i : X ⟶ Y) (hi : i ≫ g = 𝟙 X)
    (hi' : i ≫ Y ↘ Spec (.of R[ε]) = X ↘ Spec (.of R) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R)))
    (v : (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    (dualNumberSectionUnitsMulEquiv H U v).1 =
      Units.map ((i.sectionRestriction hi).app (op U)).hom.toMonoidHom v := by
  apply Units.ext
  let e := dualNumberSectionsEquiv H U
  have he := sectionRestriction_app_dualNumberSectionsEquiv_symm H U i hi hi' (e v)
  rw [e.symm_apply_apply] at he
  rw [coe_dualNumberSectionUnitsMulEquiv_fst, Units.coe_map]
  exact he.symm

/-- The infinitesimal component is the infinitesimal coefficient divided by the scalar unit. -/
@[simp]
theorem dualNumberSectionUnitsMulEquiv_snd (v : (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    (dualNumberSectionUnitsMulEquiv H U v).2 = Multiplicative.ofAdd
      ((dualNumberSectionsEquiv H U v).snd *
        (dualNumberSectionsEquiv H U (↑v⁻¹ : Γ(Y, g ⁻¹ᵁ U))).fst) := by
  simp [dualNumberSectionUnitsMulEquiv, ← map_inv]

/-- The underlying section of an inverse image under the splitting is the pulled-back
scalar unit times the principal unit of the infinitesimal section. -/
@[simp]
theorem coe_dualNumberSectionUnitsMulEquiv_symm_apply (a : (Γ(X, U))ˣ)
    (b : Multiplicative Γ(X, U)) :
    ((dualNumberSectionUnitsMulEquiv H U).symm (a, b) : Γ(Y, g ⁻¹ᵁ U)) =
      g.appLE U (g ⁻¹ᵁ U) le_rfl (a : Γ(X, U)) *
        (1 + g.appLE U (g ⁻¹ᵁ U) le_rfl b.toAdd *
          (Y.baseRingToStructurePresheaf R[ε]).app (op (g ⁻¹ᵁ U)) ε) := by
  calc
    _ = (dualNumberSectionsEquiv H U).symm
        (inl (a : Γ(X, U)) * (dualNumberUnit b.toAdd).val) := by
      rw [dualNumberSectionUnitsMulEquiv, MulEquiv.symm_trans_apply]
      simp only [Units.mapEquiv_symm, Units.coe_mapEquiv, coe_dualNumberUnitsMulEquiv_symm_apply]
      exact congrFun (RingEquiv.coe_coe_toMulEquiv_symm (dualNumberSectionsEquiv H U)) _
    _ = _ := by
      simp only [coe_dualNumberUnit, inr_eq_smul_eps, ← inl_mul_eq_smul, map_one,
        map_add, map_mul, dualNumberSectionsEquiv_symm_inl, dualNumberSectionsEquiv_symm_eps]

/-- The underlying section of the inverse splitting on the additive factor comes from
the principal unit. -/
theorem coe_dualNumberSectionUnitsMulEquiv_symm_one_ofAdd (a : Γ(X, U)) :
    ((dualNumberSectionUnitsMulEquiv H U).symm
      (1, Multiplicative.ofAdd a) : Γ(Y, g ⁻¹ᵁ U)) =
      (dualNumberSectionsEquiv H U).symm (dualNumberUnit a).val := by
  rw [dualNumberSectionUnitsMulEquiv, MulEquiv.symm_trans_apply,
    dualNumberUnitsMulEquiv_symm_one_ofAdd, Units.mapEquiv_symm, Units.coe_mapEquiv]
  exact congrFun (RingEquiv.coe_coe_toMulEquiv_symm (dualNumberSectionsEquiv H U)) _

/-- When the scalar equation is invertible, changing it by an infinitesimal section
changes its pullback by the principal unit with coefficient `-u/t`. -/
theorem dualNumberSectionsEquiv_symm_inl_sub_inr (t : (Γ(X, U))ˣ) (u : Γ(X, U)) :
    (dualNumberSectionsEquiv H U).symm (inl (t : Γ(X, U)) - inr u) =
      g.appLE U (g ⁻¹ᵁ U) le_rfl (t : Γ(X, U)) *
        ((dualNumberSectionUnitsMulEquiv H U).symm
          (1, Multiplicative.ofAdd (-(u * ↑t⁻¹))) : Γ(Y, g ⁻¹ᵁ U)) := by
  let e := dualNumberSectionsEquiv H U
  have h := congrArg e.symm (inl_mul_dualNumberUnit_neg_mul_inv Γ(X, U) t u)
  rw [map_mul, dualNumberSectionsEquiv_symm_inl] at h
  rw [coe_dualNumberSectionUnitsMulEquiv_symm_one_ofAdd]
  exact h.symm

/-- The scalar unit and the additive section both restrict along an inclusion of opens. -/
theorem dualNumberSectionUnitsMulEquiv_naturality {U V : X.Opens} (i : V ⟶ U)
    (v : (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    dualNumberSectionUnitsMulEquiv H V
        (Units.map (Y.presheaf.map ((Opens.map g.base).map i).op).hom.toMonoidHom v) =
      (Units.map (X.presheaf.map i.op).hom.toMonoidHom
        (dualNumberSectionUnitsMulEquiv H U v).1,
        Multiplicative.ofAdd
          ((X.presheaf.map i.op) (dualNumberSectionUnitsMulEquiv H U v).2.toAdd)) := by
  let e := dualNumberSectionsEquiv H U
  let e' := dualNumberSectionsEquiv H V
  let r := (X.presheaf.map i.op).hom
  let r' := (Y.presheaf.map ((Opens.map g.base).map i).op).hom
  have hv : Units.mapEquiv e'.toMulEquiv (Units.map r'.toMonoidHom v) =
      Units.map r.toIntAlgHom.dualNumberMap.toRingHom.toMonoidHom
        (Units.mapEquiv e.toMulEquiv v) := by
    apply Units.ext
    simp only [Units.coe_map, Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe,
      RingEquiv.coe_toMulEquiv,
      RingHom.coe_toMonoidHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact dualNumberSectionsEquiv_naturality H i v
  simp only [dualNumberSectionUnitsMulEquiv, MulEquiv.trans_apply]
  rw [hv]
  exact r.dualNumberUnitsMulEquiv_naturality (Units.mapEquiv e.toMulEquiv v)

end TauCeti.AlgebraicGeometry
