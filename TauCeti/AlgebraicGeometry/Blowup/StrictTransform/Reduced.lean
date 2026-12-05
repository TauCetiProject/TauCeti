/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Multiplicity
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# Strict transforms of reduced subschemes and reduced total transforms

Let `π : X' ⟶ X` be the blowup of `X` along an ideal sheaf `I`, with exceptional divisor `E`,
and let `D` be a closed subscheme of `X` with strict transform `S`. This file describes `S` and
the reduced inverse image of `D` when `D` is reduced:

* if `D` is reduced, `S` is the reduced closure of `π⁻¹(D) ∖ E`; in particular it is reduced,
  the strict transform of the reduced closure of a point off the center is the reduced closure
  of its lift, and strict transforms of reduced subschemes take unions to unions;
* if moreover `D` contains the center and `E` is reduced, the reduced inverse image of `D` is
  cut out by `S * E`: it is the union of the strict transform and the exceptional divisor.

At a closed point `p` of an integral locally Noetherian scheme whose local ring is regular of
dimension two, the exceptional divisor of the blowup of `p` is a projective line, hence reduced.
For a reduced effective Cartier divisor `D` through `p`, the strict transform is then effective
Cartier, and so is the reduced inverse image `S + E` of `D`. This is the step of embedded
resolution of curves on regular surfaces which keeps the reduced inverse image of a curve a
Cartier divisor whose components are the strict transforms of the original components together
with the new exceptional curve ([Stacks, Lemmas 54.15.5 and 54.15.6][stacks-0BIB-0BIC]).

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.ker_blowupMap_subschemeι_eq_vanishingIdeal`: the
  strict transform of a reduced closed subscheme is the reduced closure of its inverse image off
  the exceptional divisor.
* `AlgebraicGeometry.Scheme.IdealSheafData.ker_blowupMap_subschemeι_inf`: strict transforms of
  reduced closed subschemes take unions to unions.
* `AlgebraicGeometry.Scheme.IdealSheafData.radical_comap_blowupToBase_eq_ker_blowupMap_mul`: the
  reduced inverse image of a reduced subscheme containing the center is cut out by `S * E`, when
  `E` is reduced; `radical_comap_blowupToBase_eq_ker_blowupMap_mul_of_isClosed` is the case of a
  regular closed point of local dimension two.
* `IsEffectiveCartier.isEffectiveCartier_ker_blowupMap_of_isClosed` and
  `IsEffectiveCartier.isEffectiveCartier_radical_comap_blowupToBase_of_isClosed`: on an integral
  locally Noetherian scheme, the strict transform of an effective Cartier divisor at a regular
  closed point is effective Cartier, and in local dimension two so is the reduced inverse image
  of a reduced effective Cartier divisor through the point.

These results adapt `QPainleve/AlgebraicGeometry/Blowup/StrictTransform/Reduced.lean` and
`QPainleve/AlgebraicGeometry/Blowup/StrictTransform/Cartier.lean` from
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).

[stacks-0BIB-0BIC]: https://stacks.math.columbia.edu/tag/0BIC
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The strict transform of a reduced closed subscheme `D` is the reduced closure of the
inverse image of `D` off the exceptional divisor. -/
theorem ker_blowupMap_subschemeι_eq_vanishingIdeal (D : X.IdealSheafData)
    [IsReduced D.subscheme] :
    (I.blowupMap D.subschemeι).ker = vanishingIdeal (.closure
      (((D.comap I.blowupToBase).support : Set I.blowup) \ (I.comap I.blowupToBase).support)) := by
  let j := Scheme.Opens.ι (I.comap I.blowupToBase).support.compl
  have : IsOpenImmersion (j ≫ I.blowupToBase) := by
    dsimp only [j]
    rw [compl_support_comap, ← morphismRestrict_ι]
    infer_instance
  have hD : vanishingIdeal D.support = D :=
    vanishingIdeal_support.trans (D.isReduced_subscheme_iff_radical_eq.mp inferInstance)
  have hjD : (D.comap I.blowupToBase).comap j =
      vanishingIdeal ((D.comap I.blowupToBase).support.preimage j.continuous) := by
    rw [← comap_comp, ← hD, comap_vanishingIdeal_of_isOpenImmersion]
    congr 1
    apply SetLike.coe_injective
    simp only [support_comap, Closeds.coe_preimage, ← Set.preimage_comp]
    rfl
  rw [ker_blowupMap_subschemeι_eq_map_comap, hjD, map_vanishingIdeal,
    Closeds.coe_preimage, Set.image_preimage_eq_inter_range,
    Scheme.Opens.range_ι, Closeds.coe_compl, Set.sdiff_eq]

/-- The strict transform of a reduced closed subscheme is reduced. -/
instance isReduced_subscheme_ker_blowupMap_subschemeι (D : X.IdealSheafData)
    [IsReduced D.subscheme] : IsReduced (I.blowupMap D.subschemeι).ker.subscheme := by
  rw [ker_blowupMap_subschemeι_eq_vanishingIdeal]
  infer_instance

/-- The strict transform of the reduced closure of the image of a point `x` of the blowup
lying off the exceptional divisor is the reduced closure of `x`. -/
theorem ker_blowupMap_vanishingIdeal_closure_singleton {x : I.blowup}
    (hx : x ∉ (I.comap I.blowupToBase).support) :
    (I.blowupMap (vanishingIdeal
        ⟨closure {I.blowupToBase x}, isClosed_closure⟩).subschemeι).ker =
      vanishingIdeal ⟨closure {x}, isClosed_closure⟩ := by
  let W : I.blowup.Opens := (I.comap I.blowupToBase).support.compl
  let y : W.toScheme := ⟨x, hx⟩
  have : IsOpenImmersion (W.ι ≫ I.blowupToBase) := by
    dsimp only [W]
    rw [compl_support_comap, ← morphismRestrict_ι]
    infer_instance
  have hy : (W.ι ≫ I.blowupToBase) y = I.blowupToBase x := by
    rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
  rw [ker_blowupMap_subschemeι_eq_map_comap, ← comap_comp, ← hy,
    comap_vanishingIdeal_closure_singleton_apply, map_vanishingIdeal]
  congr 1
  apply SetLike.coe_injective
  exact ((isGenericPoint_closure (x := y)).image W.ι.continuous).def.symm

/-- The strict transform of a union of two reduced closed subschemes is the union of their
strict transforms. -/
theorem ker_blowupMap_subschemeι_inf (A B : X.IdealSheafData)
    [IsReduced A.subscheme] [IsReduced B.subscheme] :
    (I.blowupMap (A ⊓ B).subschemeι).ker =
      (I.blowupMap A.subschemeι).ker ⊓ (I.blowupMap B.subschemeι).ker := by
  have hA : vanishingIdeal A.support = A :=
    vanishingIdeal_support.trans (A.isReduced_subscheme_iff_radical_eq.mp inferInstance)
  have hB : vanishingIdeal B.support = B :=
    vanishingIdeal_support.trans (B.isReduced_subscheme_iff_radical_eq.mp inferInstance)
  have hAB : A ⊓ B = vanishingIdeal (A.support ⊔ B.support) := by
    rw [vanishingIdeal_sup, hA, hB]
  have : IsReduced (A ⊓ B).subscheme := by rw [hAB]; infer_instance
  have hs : (A ⊓ B).support = A.support ⊔ B.support := by
    rw [hAB]
    exact SetLike.coe_injective (coe_support_vanishingIdeal _)
  rw [ker_blowupMap_subschemeι_eq_vanishingIdeal, ker_blowupMap_subschemeι_eq_vanishingIdeal I A,
    ker_blowupMap_subschemeι_eq_vanishingIdeal I B, ← vanishingIdeal_sup]
  congr 1
  apply SetLike.coe_injective
  simp only [Closeds.coe_closure, Closeds.coe_sup, support_comap, hs,
    Closeds.coe_preimage, Set.preimage_union, Set.union_sdiff_distrib, closure_union]

/-- If a reduced closed subscheme `D` contains the center of the blowup and the exceptional
divisor `E` is reduced, then the reduced inverse image of `D` is cut out by the product of the
strict-transform ideal and the ideal of `E`: it is the union of the strict transform and `E`. -/
theorem radical_comap_blowupToBase_eq_ker_blowupMap_mul (D : X.IdealSheafData)
    [IsReduced D.subscheme] [IsReduced (I.comap I.blowupToBase).subscheme] (hDI : D ≤ I) :
    (D.comap I.blowupToBase).radical =
      (I.blowupMap D.subschemeι).ker * I.comap I.blowupToBase := by
  let E := I.comap I.blowupToBase
  let Z := (D.comap I.blowupToBase).support
  have hS := I.ker_blowupMap_subschemeι_eq_vanishingIdeal D
  have hE : vanishingIdeal E.support = E :=
    vanishingIdeal_support.trans (E.isReduced_subscheme_iff_radical_eq.mp inferInstance)
  have hEZ : (E.support : Set I.blowup) ⊆ Z :=
    SetLike.coe_subset_coe.mpr (support_antitone (comap_mono I.blowupToBase hDI))
  -- The support of the total transform is the closure of its part off `E`, together with `E`.
  have hZ : Closeds.closure ((Z : Set I.blowup) \ E.support) ⊔ E.support = Z := by
    apply SetLike.coe_injective
    rw [Closeds.coe_sup, Closeds.coe_closure]
    refine Set.Subset.antisymm
      (Set.union_subset (closure_minimal Set.sdiff_subset Z.isClosed) hEZ) ?_
    calc (Z : Set I.blowup) = ((Z : Set I.blowup) \ E.support) ∪ (E.support : Set I.blowup) :=
          (Set.sdiff_union_of_subset hEZ).symm
      _ ⊆ _ := Set.union_subset_union_left _ subset_closure
  calc
    (D.comap I.blowupToBase).radical = vanishingIdeal Z := vanishingIdeal_support.symm
    _ = _ := by
      rw [← ker_blowupMap_subschemeι_inf_comap_blowupToBase, ← hZ, vanishingIdeal_sup, ← hS, hE]

section ClosedPoint

variable {p : X} {D : X.IdealSheafData}

/-- **Reduced total transforms at a regular closed point.** Let `p` be a closed point whose local
ring is regular of dimension two and let `D` be a reduced closed subscheme through `p`. In the
blowup of `p`, the reduced inverse image of `D` is cut out by the product of the ideal of the
strict transform of `D` and the ideal of the exceptional divisor `E`, which is reduced: the
reduced inverse image is the union of the strict transform and `E`. -/
theorem radical_comap_blowupToBase_eq_ker_blowupMap_mul_of_isClosed [IsReduced D.subscheme]
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (hpD : p ∈ D.support) :
    let I := vanishingIdeal ⟨closure {p}, isClosed_closure⟩
    (D.comap I.blowupToBase).radical =
      (I.blowupMap D.subschemeι).ker * I.comap I.blowupToBase := by
  intro I
  have hE := isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp hdim
  rw [ker_fromSpecResidueField_eq_vanishingIdeal] at hE
  have := hE.isIntegral_subscheme
  refine I.radical_comap_blowupToBase_eq_ker_blowupMap_mul D ?_
  rw [← le_support_iff_le_vanishingIdeal]
  exact closure_minimal (Set.singleton_subset_iff.mpr hpD) D.support.isClosed

variable [IsLocallyNoetherian X] [IsIntegral X]

/-- At a closed point whose local ring is regular, the strict transform of an effective Cartier
divisor on an integral scheme is an effective Cartier divisor of the blowup. -/
theorem IsEffectiveCartier.isEffectiveCartier_ker_blowupMap_of_isClosed
    (hD : D.IsEffectiveCartier) (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] :
    let I := vanishingIdeal ⟨closure {p}, isClosed_closure⟩
    (I.blowupMap D.subschemeι).ker.IsEffectiveCartier := by
  intro I
  -- The blowup is integral and dominates `X` unless the center is all of `X`.
  by_cases htop : I.support = ⊤
  · -- Then `I` is the nilradical of the reduced scheme `X`, so the exceptional divisor is the
    -- zero ideal; as it is Cartier, its local equations are zero nonzerodivisors and the blowup
    -- is empty.
    have hZ : (⟨closure {p}, isClosed_closure⟩ : Closeds X) = ⊤ :=
      htop ▸ SetLike.coe_injective (coe_support_vanishingIdeal _).symm
    have hI : I = ⊥ := (congrArg vanishingIdeal hZ).trans (by
      rw [vanishingIdeal_top, nilradical_eq_bot])
    have hbot : I.comap I.blowupToBase = ⊥ :=
      le_bot_iff.mp ((comap_mono I.blowupToBase hI.le).trans_eq (comap_bot _))
    have : IsEmpty I.blowup := ⟨fun x ↦ by
      obtain ⟨U, hxU, a, ha, hUa⟩ :=
        (isEffectiveCartier_iff _).mp I.isEffectiveCartier_comap_blowupToBase x
      rw [hbot, ideal_bot, Pi.bot_apply, eq_comm, Ideal.span_singleton_eq_bot] at hUa
      have h10 : (1 : Γ(I.blowup, U)) = 0 :=
        ha (by simp [hUa] : a • (1 : Γ(I.blowup, U)) = a • 0)
      have h := congrArg (I.blowup.presheaf.germ U x hxU).hom h10
      rw [map_one, map_zero] at h
      exact one_ne_zero h⟩
    exact (isEffectiveCartier_iff _).mpr fun x ↦ isEmptyElim x
  have : IsIntegral I.blowup := isIntegral_blowup htop
  have : IsModification I.blowupToBase := isModification_blowupToBase_of_irreducibleSpace htop
  have h := hD.comap_of_isDominant I.blowupToBase
  rw [hD.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed hp] at h
  exact h.of_mul_right

/-- **Reduced total transforms of reduced Cartier divisors.** Let `p` be a closed point of an
integral locally Noetherian scheme whose local ring is regular of dimension two, and let `D` be a
reduced effective Cartier divisor through `p`. In the blowup of `p`, the reduced inverse image of
`D` is an effective Cartier divisor: by
`radical_comap_blowupToBase_eq_ker_blowupMap_mul_of_isClosed` it is the sum of the strict
transform of `D` and the exceptional divisor. -/
theorem IsEffectiveCartier.isEffectiveCartier_radical_comap_blowupToBase_of_isClosed
    (hD : D.IsEffectiveCartier) [IsReduced D.subscheme] (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (hpD : p ∈ D.support) :
    let I := vanishingIdeal ⟨closure {p}, isClosed_closure⟩
    (D.comap I.blowupToBase).radical.IsEffectiveCartier := by
  intro I
  rw [radical_comap_blowupToBase_eq_ker_blowupMap_mul_of_isClosed hp hdim hpD]
  exact TauCeti.isEffectiveCartier_mul (hD.isEffectiveCartier_ker_blowupMap_of_isClosed hp)
    I.isEffectiveCartier_comap_blowupToBase

end ClosedPoint

end AlgebraicGeometry.Scheme.IdealSheafData
