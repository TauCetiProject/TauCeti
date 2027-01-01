/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Reductive.WeilRestriction
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Functoriality
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Reductive

/-!
# Class sets and restriction of scalars

Let `E / F` be an extension of number fields, and let `G` be an affine group over `E`. The
isomorphism `(Res_{E/F} G)(𝔸_{F,f}) ≃ G(𝔸_{E,f})` carries `(Res_{E/F} G)(F)` onto `G(E)`, so the two
groups have the same class sets. In this way finiteness of the class number for reductive groups
over a number field follows from the case of `ℚ`.

## Main declarations

* `TauCeti.Algebra.WeilRestriction.classSetEquiv`: the class set of `Res_{E/F} G` for the level `U`
  is the class set of `G` for the image of `U`.
* `TauCeti.AdelicPoints.finite_classSet_of_reductive`: finiteness of `G(F)\G(𝔸_{F,f})/U` for a
  connected reductive group `G` over a number field `F`, if `a (Res_{F/ℚ} G)(ℝ) a⁻¹` is stable under
  transposition.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Theorem 5.1, p. 19.
-/

public section

open IsDedekindDomain Matrix NumberField
open TauCeti.PointTopology

namespace TauCeti

section ClassSetEquiv

namespace Algebra.WeilRestriction

open AdelicPoints

variable {F E H : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [CommRing H] [HopfAlgebra E H]

/-- The isomorphism `(Res_{E/F} G)(𝔸_{F,f}) ≃ G(𝔸_{E,f})` carries the rational points of
`Res_{E/F} G` onto those of `G`. -/
theorem map_range_finiteDiagonal :
    (finiteDiagonal (𝓞 F) F (WeilRestriction F E H)).range.map
        (finiteAdelicPointsContinuousMulEquiv F E H).toMonoidHom =
      (finiteDiagonal (𝓞 E) E H).range := by
  have h : (finiteAdelicPointsContinuousMulEquiv F E H).toMonoidHom.comp
      (finiteDiagonal (𝓞 F) F (WeilRestriction F E H)) =
        (finiteDiagonal (𝓞 E) E H).comp (basePointsMulEquiv F E H).toMonoidHom :=
    MonoidHom.ext finiteAdelicPointsContinuousMulEquiv_finiteDiagonal
  rw [MonoidHom.map_range, h, MonoidHom.range_comp,
    MonoidHom.range_eq_top.2 (basePointsMulEquiv F E H).surjective, ← MonoidHom.range_eq_map]

variable {U : Subgroup (FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H))}
  {U' : Subgroup (FiniteAdelicPoints (𝓞 E) E H)}

/-- **Class sets under restriction of scalars.** If the isomorphism
`(Res_{E/F} G)(𝔸_{F,f}) ≃ G(𝔸_{E,f})` carries the level `U` onto the level `U'`, then it induces a
bijection between the class set of `Res_{E/F} G` for `U` and the class set of `G` for `U'`. -/
noncomputable def classSetEquiv
    (hU : U.map (finiteAdelicPointsContinuousMulEquiv F E H).toMulEquiv = U') :
    ClassSet U ≃ ClassSet U' :=
  DoubleCoset.quotientCongr _ _ (finiteAdelicPointsContinuousMulEquiv F E H).toMulEquiv
    map_range_finiteDiagonal hU

/-- The bijection of class sets sends the class of a point of `Res_{E/F} G` to the class of the
corresponding point of `G`. -/
@[simp]
theorem classSetEquiv_mk
    (hU : U.map (finiteAdelicPointsContinuousMulEquiv F E H).toMulEquiv = U')
    (x : FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H)) :
    classSetEquiv hU (DoubleCoset.mk _ _ x) =
      DoubleCoset.mk _ _ (finiteAdelicPointsContinuousMulEquiv F E H x) :=
  DoubleCoset.quotientCongr_apply_mk _ _ _ _ _ x

/-- The inverse of the bijection of class sets sends the class of a point of `G` to the class of the
corresponding point of `Res_{E/F} G`. -/
@[simp]
theorem classSetEquiv_symm_mk
    (hU : U.map (finiteAdelicPointsContinuousMulEquiv F E H).toMulEquiv = U')
    (x : FiniteAdelicPoints (𝓞 E) E H) :
    (classSetEquiv hU).symm (DoubleCoset.mk _ _ x) =
      DoubleCoset.mk _ _ ((finiteAdelicPointsContinuousMulEquiv F E H).symm x) :=
  DoubleCoset.quotientCongr_symm_apply_mk _ _ _ _ _ x

end Algebra.WeilRestriction

end ClassSetEquiv

namespace AdelicPoints

open _root_.TauCeti.Algebra (WeilRestriction)

/-- **Finiteness of the class number of a reductive group over a number field.** Let `G` be a
connected reductive group over a number field `F`. Choose a closed immersion of the group
`Res_{F/ℚ} G` over `ℚ` into `GLₙ`, and suppose that `a (Res_{F/ℚ} G)(ℝ) a⁻¹` is stable under
transposition for some `a` in `GLₙ(ℝ)`. Then `G(F)\G(𝔸_{F,f})/U` is finite for every open subgroup
`U` of `G(𝔸_{F,f})`. -/
theorem finite_classSet_of_reductive {F : Type} [Field F] [NumberField F]
    {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (hG : reductiveCommHopfAlgProperty F G)
    (e : GeneralLinear.ClosedImmersion ℚ (WeilRestriction ℚ F G)) {a : GL (Fin e.dim) ℝ}
    (ha : ∀ g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom,
      star g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom)
    {U : Subgroup (FiniteAdelicPoints (𝓞 F) F G)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 F) F G))) : Finite (ClassSet U) := by
  have hH := (linearlyReductiveCommHopfAlgProperty_iff ℚ _).1
    ((reductiveCommHopfAlgProperty.weilRestriction_iff G).2 hG).linearlyReductive
  let f := Algebra.WeilRestriction.finiteAdelicPointsContinuousMulEquiv ℚ F G
  -- The results over `ℚ` use the finite adeles formed with `ℤ`, those on restriction of scalars
  -- use `𝓞 ℚ`.
  let i := finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ (WeilRestriction ℚ F G) (𝓞 ℚ)
  let V := U.comap f.toMulEquiv.toMonoidHom
  let W := V.comap i.toMulEquiv.toMonoidHom
  have hW : Finite (ClassSet W) := finite_classSet_of_isLinearlyReductive hH ha
    ((hU.preimage f.continuous).preimage i.continuous)
  have hV : Finite (ClassSet V) := .of_equiv _ <| DoubleCoset.quotientCongr
    (finiteDiagonal ℤ ℚ (WeilRestriction ℚ F G)).range W i.toMulEquiv
    map_range_finiteDiagonal_finiteAdelicPointsExtensionContinuousMulEquiv
    (Subgroup.map_comap_eq_self_of_surjective i.surjective V)
  exact .of_equiv (ClassSet V) (Algebra.WeilRestriction.classSetEquiv
    (Subgroup.map_comap_eq_self_of_surjective f.surjective U))

end AdelicPoints

end TauCeti
