/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Functoriality
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction

/-!
# Class sets under restriction of scalars

Let `E / F` be an extension of number fields, `G` an affine group over `E` and `Res_{E/F} G` its
Weil restriction. The isomorphism `(Res_{E/F} G)(𝔸_{F,f}) ≃ G(𝔸_{E,f})` carries the rational points
`(Res_{E/F} G)(F)` onto `G(E)`, so the class sets of the two groups agree: for a subgroup `U` of
`G(𝔸_{E,f})` with preimage `V` in `(Res_{E/F} G)(𝔸_{F,f})`,

`(Res_{E/F} G)(F)\(Res_{E/F} G)(𝔸_{F,f})/V ≃ G(E)\G(𝔸_{E,f})/U`.

This reduces questions on class sets over a number field to groups over `ℚ`.

## Main declarations

* `TauCeti.Algebra.WeilRestriction.map_range_finiteDiagonal`: the rational points correspond.
* `TauCeti.Algebra.WeilRestriction.classSetEquiv`: the bijection of class sets.
* `TauCeti.Algebra.WeilRestriction.classSetEquiv_map`: it is natural in `G`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.4, p. 7.
-/

public section

open IsDedekindDomain NumberField
open TauCeti.AdelicPoints

namespace TauCeti.Algebra.WeilRestriction

variable (F E H : Type*) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [CommRing H] [HopfAlgebra E H]

/-- Restriction of scalars on finite adelic points carries the rational points of `Res_{E/F} G` onto
those of `G`. -/
theorem map_range_finiteDiagonal :
    (finiteDiagonal (𝓞 F) F (WeilRestriction F E H)).range.map
        (finiteAdelicPointsContinuousMulEquiv F E H :
          FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H) →* FiniteAdelicPoints (𝓞 E) E H) =
      (finiteDiagonal (𝓞 E) E H).range := by
  have h : (finiteAdelicPointsContinuousMulEquiv F E H :
      FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H) →* FiniteAdelicPoints (𝓞 E) E H).comp
      (finiteDiagonal (𝓞 F) F (WeilRestriction F E H)) =
        (finiteDiagonal (𝓞 E) E H).comp (basePointsMulEquiv F E H).toMonoidHom :=
    MonoidHom.ext finiteAdelicPointsContinuousMulEquiv_finiteDiagonal
  rw [MonoidHom.map_range, h, MonoidHom.range_comp, MonoidHom.range_eq_top.2
    (basePointsMulEquiv F E H).surjective, MonoidHom.range_eq_map]

variable {H} (U : Subgroup (FiniteAdelicPoints (𝓞 E) E H))

/-- **Class sets under restriction of scalars.** For a subgroup `U` of `G(𝔸_{E,f})`, the class set
of `Res_{E/F} G` at the preimage of `U` is the class set of `G` at `U`. -/
noncomputable def classSetEquiv :
    ClassSet (U.comap (finiteAdelicPointsContinuousMulEquiv F E H :
      FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H) →* FiniteAdelicPoints (𝓞 E) E H)) ≃
        ClassSet U :=
  DoubleCoset.quotientCongr _ _ (finiteAdelicPointsContinuousMulEquiv F E H).toMulEquiv
    (map_range_finiteDiagonal F E H)
    (Subgroup.map_comap_eq_self_of_surjective
      (finiteAdelicPointsContinuousMulEquiv F E H).surjective U)

/-- The bijection of class sets sends the class of a point of `Res_{E/F} G` to the class of the
corresponding point of `G`. -/
@[simp]
theorem classSetEquiv_mk (x : FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H)) :
    classSetEquiv F E U (DoubleCoset.mk _ _ x) =
      DoubleCoset.mk _ _ (finiteAdelicPointsContinuousMulEquiv F E H x) :=
  DoubleCoset.quotientCongr_apply_mk ..

/-- The inverse of the bijection of class sets sends the class of a point of `G` to the class of the
corresponding point of `Res_{E/F} G`. -/
@[simp]
theorem classSetEquiv_symm_mk (x : FiniteAdelicPoints (𝓞 E) E H) :
    (classSetEquiv F E U).symm (DoubleCoset.mk _ _ x) =
      DoubleCoset.mk _ _ ((finiteAdelicPointsContinuousMulEquiv F E H).symm x) :=
  DoubleCoset.quotientCongr_symm_apply_mk ..

section Naturality

variable {U} {H' : Type*} [CommRing H'] [HopfAlgebra E H'] (φ : H →ₐc[E] H')
  {U' : Subgroup (FiniteAdelicPoints (𝓞 E) E H')}

/-- If a homomorphism `G' → G` of affine groups over `E` carries `U'` into `U`, then its Weil
restriction carries the preimage of `U'` into that of `U`. -/
theorem comap_le_comap_mapDomain_mapBialgHom (hU : U' ≤ U.comap (BialgHom.mapDomain φ)) :
    U'.comap (finiteAdelicPointsContinuousMulEquiv F E H' :
        FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H') →* FiniteAdelicPoints (𝓞 E) E H') ≤
      (U.comap (finiteAdelicPointsContinuousMulEquiv F E H :
        FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H) →* FiniteAdelicPoints (𝓞 E) E H)).comap
        (BialgHom.mapDomain (mapBialgHom F E φ)) := fun x hx ↦ by
  -- Membership in a comap is membership of the image, by definition.
  have h : BialgHom.mapDomain φ (finiteAdelicPointsContinuousMulEquiv F E H' x) ∈ U := hU hx
  rwa [← finiteAdelicPointsContinuousMulEquiv_mapDomain_mapBialgHom] at h

/-- **Naturality of the bijection of class sets.** A homomorphism `G' → G` of affine groups over
`E`, with coordinate map `φ`, and its Weil restriction induce the same map of class sets. -/
theorem classSetEquiv_map (hU : U' ≤ U.comap (BialgHom.mapDomain φ))
    (q : ClassSet (U'.comap (finiteAdelicPointsContinuousMulEquiv F E H' :
      FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H') →* FiniteAdelicPoints (𝓞 E) E H'))) :
    classSetEquiv F E U (ClassSet.map (mapBialgHom F E φ)
        (comap_le_comap_mapDomain_mapBialgHom F E φ hU) q) =
      ClassSet.map φ hU (classSetEquiv F E U' q) := by
  obtain ⟨x, rfl⟩ : ∃ x, DoubleCoset.mk _ _ x = q := ⟨_, DoubleCoset.out_eq' q⟩
  rw [ClassSet.map_mk, classSetEquiv_mk, classSetEquiv_mk, ClassSet.map_mk,
    finiteAdelicPointsContinuousMulEquiv_mapDomain_mapBialgHom]

end Naturality

end TauCeti.Algebra.WeilRestriction
