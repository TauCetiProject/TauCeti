/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Germ
public import TauCeti.AlgebraicGeometry.Modules.Stalk

/-!
# Rational sections with prescribed poles

An isomorphism from an effective Cartier ideal to a line bundle produces a rational section
of that bundle. The section is the image of the section `1` on the complement of the divisor.
A regular function clears its poles precisely where the function belongs to the ideal. On an
affine open with equation `a`, multiplying the rational section by `a` gives a frame of the
bundle, so the divisor of the rational section is the negative of the effective Cartier divisor,
with its multiplicities.

The construction follows the Cartier-denominator description of top forms in
[QPainleve, Modules/Differentials/Divisor.lean](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Modules/Differentials/Divisor.lean)
(Apache-2.0), applied here to an arbitrary invertible sheaf.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.Scheme (genericPoint_mem)

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} [IsIntegral X] {I : X.IdealSheafData} {L : X.Modules}

namespace IsEffectiveCartier

/-- The rational section of `L` given by the image of `1` away from the support of the
effective Cartier ideal `I`, under a specified isomorphism `I ≅ L`. -/
def rationalSection (hI : I.IsEffectiveCartier) (e : I.sheaf ≅ L) :
    L.presheaf.stalk (genericPoint X) :=
  L.presheaf.germ I.support.compl (genericPoint X) hI.genericPoint_notMem_support
    (e.hom.app I.support.compl
      (I.sectionMk 1 ((I.one_mem_sections_iff_le_support_compl _).2 le_rfl)))

/-- The germ of an ideal section, viewed in `L`, is its image as a rational function times
the rational section. -/
theorem germ_hom_eq_smul_rationalSection (hI : I.IsEffectiveCartier) (e : I.sheaf ≅ L)
    (U : X.Opens) [Nonempty U] (s : Γ(I.sheaf, U)) :
    L.presheaf.germ U (genericPoint X) (genericPoint_mem U) (e.hom.app U s) =
      X.germToFunctionField U (I.sheafι.app U s) • hI.rationalSection e := by
  let V := I.support.compl
  let W := U ⊓ V
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ V := homOfLE inf_le_right
  have hx : genericPoint X ∈ W := ⟨genericPoint_mem U, hI.genericPoint_notMem_support⟩
  let t : Γ(I.sheaf, V) :=
    I.sectionMk 1 ((I.one_mem_sections_iff_le_support_compl V).2 le_rfl)
  let a := X.presheaf.map i.op (I.sheafι.app U s)
  have heq : I.sheaf.presheaf.map i.op s = a • I.sheaf.presheaf.map j.op t := by
    apply I.sheafι_app_injective W
    refine (I.sheafι_app_map i s).trans ?_
    exact ((Scheme.Modules.Hom.app_smul I.sheafι a _).trans (by
      rw [I.sheafι_app_map, I.sheafι_app_sectionMk, map_one]
      exact mul_one a)).symm
  -- Compare the two germs on the intersection of their domains.
  rw [rationalSection, ← L.presheaf.germ_res_apply i (genericPoint X) hx,
    ← L.presheaf.germ_res_apply j (genericPoint X) hx]
  have hi : e.hom.app W (I.sheaf.presheaf.map i.op s) =
      L.presheaf.map i.op (e.hom.app U s) :=
    e.hom.mapPresheaf.naturality_apply i.op s
  have hj : e.hom.app W (I.sheaf.presheaf.map j.op t) =
      L.presheaf.map j.op (e.hom.app V t) :=
    e.hom.mapPresheaf.naturality_apply j.op t
  rw [← hi, ← hj, heq, Scheme.Modules.Hom.app_smul, Scheme.Modules.germ_smul]
  congr 1
  exact X.presheaf.germ_res_apply i (genericPoint X) hx _

/-- The rational section of a line bundle associated to an effective Cartier ideal is nonzero. -/
theorem rationalSection_ne_zero (hI : I.IsEffectiveCartier) (e : I.sheaf ≅ L) :
    hI.rationalSection e ≠ 0 := by
  let U := I.support.compl
  have hx : genericPoint X ∈ U := hI.genericPoint_notMem_support
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso e
      (hI.toInvertibleSheaf_obj ▸ hI.toInvertibleSheaf.property)
  intro h
  have hzero := (InvertibleSheaf.germ_injective_of_isIntegral ⟨L, inferInstance⟩
    (genericPoint X) hx) (h.trans (map_zero _).symm)
  have : IsIso (e.hom.app U) := Scheme.Modules.Hom.isIso_iff_isIso_app.mp inferInstance U
  have hzero' := (ConcreteCategory.bijective_of_isIso (e.hom.app U)).injective
    (hzero.trans (map_zero _).symm)
  have hone : (1 : Γ(X, U)) = 0 :=
    (I.sheafι_app_sectionMk _ _).symm.trans
      ((congrArg (I.sheafι.app U) hzero').trans (map_zero _))
  have hg := congrArg (X.presheaf.germ U _ hx) hone
  rw [map_one, map_zero] at hg
  exact one_ne_zero hg

/-- A regular function clears the poles of the rational section on an open if and only if
it belongs to the Cartier ideal on that open. -/
theorem mem_sections_iff_exists_germ_eq_smul_rationalSection
    (hI : I.IsEffectiveCartier) (e : I.sheaf ≅ L) (U : X.Opens) [Nonempty U] (a : Γ(X, U)) :
    a ∈ I.sections U ↔ ∃ s : Γ(L, U),
      L.presheaf.germ U (genericPoint X) (genericPoint_mem U) s =
        X.germToFunctionField U a • hI.rationalSection e := by
  constructor
  · intro ha
    exact ⟨e.hom.app U (I.sectionMk a ha),
      (hI.germ_hom_eq_smul_rationalSection e U _).trans
        (congrArg (fun b : Γ(X, U) ↦ X.germToFunctionField U b • hI.rationalSection e)
          (I.sheafι_app_sectionMk a ha))⟩
  · rintro ⟨s, hs⟩
    have : IsIso (e.hom.app U) := Scheme.Modules.Hom.isIso_iff_isIso_app.mp inferInstance U
    obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app U)).surjective s
    have ht := (hI.germ_hom_eq_smul_rationalSection e U t).symm.trans hs
    have heq : I.sheafι.app U t = a := X.germToFunctionField_injective U
      (smul_left_injective X.functionField (hI.rationalSection_ne_zero e) ht)
    exact heq ▸ I.sheafι_app_mem U t

/-- The rational section extends regularly over a nonempty open exactly when that open misses
the support of the Cartier ideal. -/
theorem rationalSection_mem_range_germ_iff
    (hI : I.IsEffectiveCartier) (e : I.sheaf ≅ L) (U : X.Opens) [Nonempty U] :
    hI.rationalSection e ∈ Set.range (L.presheaf.germ U (genericPoint X) (genericPoint_mem U)) ↔
      U ≤ I.support.compl := by
  rw [← I.one_mem_sections_iff_le_support_compl,
    hI.mem_sections_iff_exists_germ_eq_smul_rationalSection e]
  simp only [map_one, one_smul, Set.mem_range]

/-- On an affine open where the Cartier ideal is generated by a nonzero equation `a`,
the rational section is the germ of a frame divided by `a`. -/
theorem exists_generator_rationalSection_eq_inv_smul_germ
    (hI : I.IsEffectiveCartier) (e : I.sheaf ≅ L) (U : X.affineOpens) [Nonempty U.val]
    {a : Γ(X, U)} (ha : a ≠ 0) (hIa : I.ideal U = Ideal.span {a}) :
    ∃ s : Γ(L, U), (Function.Bijective fun r : Γ(X, U) ↦ r • s) ∧
      hI.rationalSection e = (X.germToFunctionField U.val a)⁻¹ •
        L.presheaf.germ U.val (genericPoint X) (genericPoint_mem U.val) s := by
  let t := I.sectionMk a (I.mem_sections_of_ideal_eq_span hIa)
  refine ⟨e.hom.app U.val t, ?_, ?_⟩
  · have : IsIso (e.hom.app U.val) :=
      Scheme.Modules.Hom.isIso_iff_isIso_app.mp inferInstance U.val
    have hi : homOfLE (le_rfl : U.val ≤ U.val) = 𝟙 U.val := homOfLE_refl le_rfl
    have hr : I.sheaf.presheaf.map (homOfLE (le_rfl : U.val ≤ U.val)).op t = t := by
      rw [hi, op_id]
      exact ConcreteCategory.congr_hom (I.sheaf.presheaf.map_id (op U.val)) t
    have ht : Function.Bijective (fun r : Γ(X, U) ↦ r • t) := by
      have h := I.bijective_smul_map_sectionMk (IsSMulRegular.of_ne_zero ha) hIa
        (V := U.val) le_rfl
      -- Name the local generator before rewriting its restriction along the identity.
      have h' : Function.Bijective
          (fun r : Γ(X, U) ↦ r • I.sheaf.presheaf.map (homOfLE le_rfl : U.val ⟶ U.val).op t) := h
      simpa only [hr] using h'
    have hc : (fun r : Γ(X, U) ↦ r • e.hom.app U.val t) =
        e.hom.app U.val ∘ (fun r : Γ(X, U) ↦ r • t) :=
      funext fun r ↦ (Scheme.Modules.Hom.app_smul e.hom r t).symm
    rw [hc]
    exact (ConcreteCategory.bijective_of_isIso (e.hom.app U.val)).comp ht
  · rw [hI.germ_hom_eq_smul_rationalSection e, I.sheafι_app_sectionMk, ← mul_smul,
      inv_mul_cancel₀ ((map_ne_zero_iff _ (X.germToFunctionField_injective U.val)).2 ha),
      one_smul]

end IsEffectiveCartier

end AlgebraicGeometry.Scheme.IdealSheafData
