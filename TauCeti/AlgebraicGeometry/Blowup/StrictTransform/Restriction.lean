/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Basic
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Colon
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange

/-!
# Restriction and flat base change of strict transforms

The strict-transform ideal of a closed subscheme is the schematic image of its total transform
restricted to the exceptional complement. This description gives the comparison with the total
transform off the exceptional divisor and the behavior under flat base change. Strict transforms
preserve scheme-theoretic unions. The strict-transform ideal `S` is saturated with respect to
the locally principal ideal `E` of the exceptional divisor, so `S ⊓ E = S * E`.

The description via restriction of the total transform and the identity `S ⊓ E = S * E` adapt
`QPainleve/AlgebraicGeometry/Blowup/StrictTransform/Basic.lean` from
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
The union formula generalizes the reduced case from
`QPainleve/AlgebraicGeometry/Blowup/StrictTransform/Reduced.lean`.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X X' : Scheme.{u}} (I : X.IdealSheafData)

/-- The blowup map on the complement of the exceptional divisor is an open immersion into the
base scheme. -/
theorem isOpenImmersion_compl_support_ι_comp_blowupToBase :
    IsOpenImmersion (Scheme.Opens.ι (I.comap I.blowupToBase).support.compl ≫ I.blowupToBase) := by
  rw [compl_support_comap, ← morphismRestrict_ι]
  infer_instance

/-- The strict transform of a closed subscheme is the schematic image of its total transform
restricted to the complement of the exceptional divisor. -/
theorem ker_blowupMap_subschemeι_eq_map_comap (J : X.IdealSheafData) :
    let W : I.blowup.Opens := (I.comap I.blowupToBase).support.compl
    (I.blowupMap J.subschemeι).ker = ((J.comap I.blowupToBase).comap W.ι).map W.ι := by
  let W : I.blowup.Opens := (I.comap I.blowupToBase).support.compl
  let f := pullback.snd J.subschemeι I.blowupToBase
  have hW : f ⁻¹ᵁ W = (pullback.fst J.subschemeι I.blowupToBase ≫ J.subschemeι) ⁻¹ᵁ
      I.support.compl := by
    dsimp only [W, f]
    rw [compl_support_comap, ← Scheme.Hom.comp_preimage, ← pullback.condition]
  have hTotal : f.ker = J.comap I.blowupToBase := by
    simpa only [ker_subschemeι] using (ker_eq_comap_of_isPullback J.subschemeι
      (IsPullback.of_hasPullback J.subschemeι I.blowupToBase).flip)
  rw [I.ker_blowupMap, ← hW, ← morphismRestrict_ι, Scheme.Hom.ker_comp]
  rw [ker_eq_comap_of_isPullback f (isPullback_morphismRestrict f W), hTotal]

/-- The strict transform of the scheme-theoretic union of two closed subschemes is the union of
their strict transforms. -/
theorem ker_blowupMap_subschemeι_inf (A B : X.IdealSheafData) :
    (I.blowupMap (A ⊓ B).subschemeι).ker =
      (I.blowupMap A.subschemeι).ker ⊓ (I.blowupMap B.subschemeι).ker := by
  have := I.isOpenImmersion_compl_support_ι_comp_blowupToBase
  simp only [ker_blowupMap_subschemeι_eq_map_comap, ← comap_comp,
    comap_inf_of_isOpenImmersion, map_inf]

/-- The meet of the strict-transform ideal and the exceptional ideal equals their product.
This product cuts out the scheme-theoretic union of the strict transform and the exceptional
divisor. The strict-transform ideal is saturated with respect to the locally principal
exceptional ideal. -/
theorem ker_blowupMap_subschemeι_inf_comap_blowupToBase (D : X.IdealSheafData) :
    (I.blowupMap D.subschemeι).ker ⊓ I.comap I.blowupToBase =
      (I.blowupMap D.subschemeι).ker * I.comap I.blowupToBase := by
  set S := (I.blowupMap D.subschemeι).ker
  set E := I.comap I.blowupToBase
  let j := Scheme.Opens.ι E.support.compl
  have hS : S = ((D.comap I.blowupToBase).comap j).map j :=
    I.ker_blowupMap_subschemeι_eq_map_comap D
  have hEj : E.comap j = ⊤ := (comap_eq_top_iff _ _).mpr (Scheme.Opens.ι_preimage_self _)
  rw [inf_eq_colon_mul _ _ I.isEffectiveCartier_comap_blowupToBase.locallyPrincipal]
  congr 1
  refine le_antisymm ?_ (le_colon _ _)
  -- Off the exceptional divisor `E` becomes the unit ideal, so `S : E` agrees with `S` there,
  -- and `S` is the schematic image of its restriction to that open.
  have hcomap : ((S.colon E) * E).comap j ≤ S.comap j := comap_mono j (colon_mul_le S E)
  rw [comap_mul, hEj, ← one_eq_top, mul_one] at hcomap
  have ht : S.comap j ≤ (D.comap I.blowupToBase).comap j := by
    rw [hS]
    exact comap_map_le _ _
  exact ((le_map_iff_comap_le).mpr (hcomap.trans ht)).trans_eq hS.symm

/-- Pulling the strict transform back along a flat morphism into the blowup computes the
schematic closure of the inverse image of the total transform off the exceptional divisor. -/
theorem comap_ker_blowupMap_subschemeι_eq_map_comap (J : X.IdealSheafData)
    [IsLocallyNoetherian X] (g : X' ⟶ I.blowup) [Flat g] :
    let V : X'.Opens := g ⁻¹ᵁ (I.comap I.blowupToBase).support.compl
    (I.blowupMap J.subschemeι).ker.comap g =
      ((J.comap (g ≫ I.blowupToBase)).comap V.ι).map V.ι := by
  let W : I.blowup.Opens := (I.comap I.blowupToBase).support.compl
  let D := (J.comap I.blowupToBase).comap W.ι
  have : IsLocallyNoetherian I.blowup :=
    LocallyOfFiniteType.isLocallyNoetherian I.blowupToBase
  rw [ker_blowupMap_subschemeι_eq_map_comap]
  simpa only [D, ← comap_comp, Category.assoc, morphismRestrict_ι_assoc]
    using D.comap_map_of_isPullback_of_flat g (isPullback_morphismRestrict g W).flip

/-- The strict and total transforms agree on the complement of the exceptional divisor. -/
theorem comap_ker_blowupMap_subschemeι_compl_support_eq_comap (J : X.IdealSheafData)
    [IsLocallyNoetherian X] :
    let W : I.blowup.Opens := (I.comap I.blowupToBase).support.compl
    (I.blowupMap J.subschemeι).ker.comap W.ι = (J.comap I.blowupToBase).comap W.ι := by
  have : IsLocallyNoetherian I.blowup :=
    LocallyOfFiniteType.isLocallyNoetherian I.blowupToBase
  dsimp only
  rw [ker_blowupMap_subschemeι_eq_map_comap, comap_map_of_isOpenImmersion]

/-- The ideal of the strict transform of a closed subscheme commutes with flat change of
the base of the blowup. -/
theorem comap_ker_blowupMap_subschemeι_blowupMap_of_flat (J : X.IdealSheafData)
    [IsLocallyNoetherian X] (f : X' ⟶ X) [Flat f] :
    (I.blowupMap J.subschemeι).ker.comap (I.blowupMap f) =
      ((I.comap f).blowupMap (J.comap f).subschemeι).ker := by
  have : Flat (I.blowupMap f) := MorphismProperty.of_isPullback
    (I.isPullback_blowupMap_of_flat f) inferInstance
  rw [comap_ker_blowupMap_subschemeι_eq_map_comap, ker_blowupMap_subschemeι_eq_map_comap,
    blowupMap_blowupToBase, comap_comp J, ← compl_support_comap, comap_comap_blowupMap]

end AlgebraicGeometry.Scheme.IdealSheafData
