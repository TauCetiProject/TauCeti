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
@[simp]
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
  have h1W : (1 : Γ(X, W)) ∈ I.sections W :=
    (I.one_mem_sections_iff_le_support_compl W).2 inf_le_right
  have ht : I.sheaf.presheaf.map j.op t = I.sectionMk 1 h1W :=
    I.sheafι_app_injective W (by
      rw [I.sheafι_app_map, I.sheafι_app_sectionMk, I.sheafι_app_sectionMk, map_one])
  have heq : I.sheaf.presheaf.map i.op s = a • I.sheaf.presheaf.map j.op t := by
    rw [ht, I.smul_sectionMk]
    apply I.sheafι_app_injective W
    rw [I.sheafι_app_map, I.sheafι_app_sectionMk, mul_one]
  -- Compare the two germs on the intersection of their domains.
  rw [rationalSection, ← L.presheaf.germ_res_apply i (genericPoint X) hx,
    ← L.presheaf.germ_res_apply j (genericPoint X) hx]
  rw [← e.hom.naturality_apply i s, ← e.hom.naturality_apply j t, heq,
    Scheme.Modules.Hom.app_smul, Scheme.Modules.germ_smul]
  congr 1
  exact X.presheaf.germ_res_apply i (genericPoint X) hx _

/-- On any open containing the generic point where `1` belongs to `I` (equivalently, any
nonempty open disjoint from the support of `I`), the germ of `e (sectionMk 1)` is the rational
section. In particular, on `I.support.compl` this is the defining equation of
`rationalSection`. -/
@[simp]
theorem germ_hom_app_sectionMk_one (hI : I.IsEffectiveCartier) (e : I.sheaf ≅ L)
    (U : X.Opens) (hx : genericPoint X ∈ U) (h1 : (1 : Γ(X, U)) ∈ I.sections U) :
    L.presheaf.germ U (genericPoint X) hx (e.hom.app U (I.sectionMk 1 h1)) =
      hI.rationalSection e := by
  have : Nonempty U := ⟨⟨genericPoint X, hx⟩⟩
  rw [hI.germ_hom_eq_smul_rationalSection e, I.sheafι_app_sectionMk, map_one, one_smul]

/-- The rational section of a line bundle associated to an effective Cartier ideal is nonzero. -/
@[simp]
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

/-- On a nonempty open where a nonzero regular function `a` belongs to the Cartier ideal,
the rational section is the germ of `e (sectionMk a)` divided by `a`. On an affine open where
`a` generates `I`, `e (sectionMk a)` is a frame of `L`
(`Scheme.IdealSheafData.bijective_smul_hom_app_sectionMk`). -/
theorem rationalSection_eq_inv_smul_germ_sectionMk
    (hI : I.IsEffectiveCartier) (e : I.sheaf ≅ L) (U : X.Opens) [Nonempty U]
    {a : Γ(X, U)} (ha : a ≠ 0) (haI : a ∈ I.sections U) :
    hI.rationalSection e = (X.germToFunctionField U a)⁻¹ •
      L.presheaf.germ U (genericPoint X) (genericPoint_mem U)
        (e.hom.app U (I.sectionMk a haI)) := by
  have ha' : X.germToFunctionField U a ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective U)).2 ha
  rw [hI.germ_hom_eq_smul_rationalSection e, I.sheafι_app_sectionMk, inv_smul_smul₀ ha']

end IsEffectiveCartier

end AlgebraicGeometry.Scheme.IdealSheafData
