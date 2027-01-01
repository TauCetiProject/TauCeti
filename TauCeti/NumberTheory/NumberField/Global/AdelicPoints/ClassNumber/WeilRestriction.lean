/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.WeilRestriction
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Functoriality
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Reductive
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic

/-!
# Class sets and restriction of scalars

Let `E / F` be an extension of number fields, and let `G` be an affine group over `E`. The
isomorphism `(Res_{E/F} G)(𝔸_{F,f}) ≃ G(𝔸_{E,f})` carries `(Res_{E/F} G)(F)` onto `G(E)`, so the two
groups have the same class sets. In this way finiteness of the class number for reductive groups
over a number field follows from the case of `ℚ`.

## Main declarations

* `TauCeti.Algebra.WeilRestriction.classSetEquiv`: the class set of `Res_{E/F} G` for the level `U`
  is the class set of `G` for the image of `U`.
* `TauCeti.AdelicPoints.finite_classSet_of_linearlyReductive_of_weilRestriction`: finiteness of
  `G(F)\G(𝔸_{F,f})/U` for a linearly reductive group `G` over a number field `F`, if
  `a (Res_{F/ℚ} G)(ℝ) a⁻¹` is stable under transposition.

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

variable {U : Subgroup (FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H))}
  {U' : Subgroup (FiniteAdelicPoints (𝓞 E) E H)}

/-- **Class sets under restriction of scalars.** If the isomorphism
`(Res_{E/F} G)(𝔸_{F,f}) ≃ G(𝔸_{E,f})` carries the level `U` onto the level `U'`, then it induces a
bijection between the class set of `Res_{E/F} G` for `U` and the class set of `G` for `U'`. -/
noncomputable def classSetEquiv
    (hU : U.map (finiteAdelicPointsContinuousMulEquiv F E H).toMulEquiv = U') :
    ClassSet U ≃ ClassSet U' :=
  DoubleCoset.quotientCongr _ _ (finiteAdelicPointsContinuousMulEquiv F E H).toMulEquiv
    map_range_finiteDiagonal_finiteAdelicPointsContinuousMulEquiv hU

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

variable {F : Type} [Field F] [NumberField F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {e : GeneralLinear.ClosedImmersion ℚ (WeilRestriction ℚ F G)} {a : GL (Fin e.dim) ℝ}

/-- The case `R = 𝓞 F` of `finite_classSet_of_linearlyReductive_of_weilRestriction`. -/
private theorem finite_classSet_ringOfIntegers
    (hG : linearlyReductiveCommHopfAlgProperty F G.obj)
    (ha : ∀ g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom,
      star g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom)
    {U : Subgroup (FiniteAdelicPoints (𝓞 F) F G)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 F) F G))) : Finite (ClassSet U) := by
  have hH := (linearlyReductiveCommHopfAlgProperty_iff ℚ _).1
    ((linearlyReductiveCommHopfAlgProperty.weilRestriction_iff G).2 hG)
  let f := Algebra.WeilRestriction.finiteAdelicPointsContinuousMulEquiv ℚ F G
  -- The results over `ℚ` use the finite adeles formed with `ℤ`, those on restriction of scalars
  -- use `𝓞 ℚ`.
  let i := finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ (WeilRestriction ℚ F G) (𝓞 ℚ)
  let V : Subgroup (FiniteAdelicPoints (𝓞 ℚ) ℚ (WeilRestriction ℚ F G)) := U.comap f.toMulEquiv
  let W : Subgroup (FiniteAdelicPoints ℤ ℚ (WeilRestriction ℚ F G)) := V.comap i.toMulEquiv
  have hW : Finite (ClassSet W) := finite_classSet_of_isLinearlyReductive hH ha
    ((hU.preimage f.continuous).preimage i.continuous)
  have hV : Finite (ClassSet V) := .of_equiv (ClassSet W) <| ClassSet.extensionEquiv
    (Subgroup.map_comap_eq_self_of_surjective i.surjective V)
  exact .of_equiv (ClassSet V) <| Algebra.WeilRestriction.classSetEquiv
    (Subgroup.map_comap_eq_self_of_surjective f.surjective U)

/-- **Finiteness of the class number of a reductive group over a number field.** Let `G` be a
linearly reductive group over a number field `F`, for instance a connected reductive group. Choose a
closed immersion of the group `Res_{F/ℚ} G` over `ℚ` into `GLₙ`, and suppose that
`a (Res_{F/ℚ} G)(ℝ) a⁻¹` is stable under transposition for some `a` in `GLₙ(ℝ)`. Then
`G(F)\G(𝔸_{F,f})/U` is finite for every open subgroup `U` of `G(𝔸_{F,f})`. The finite adeles are
formed with a Dedekind domain `R` that is integral over `ℤ` with fraction field `F`, such as `𝓞 F`,
or `ℤ` for `F = ℚ`. -/
theorem finite_classSet_of_linearlyReductive_of_weilRestriction
    (hG : linearlyReductiveCommHopfAlgProperty F G.obj)
    (ha : ∀ g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom,
      star g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom)
    {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra.IsIntegral ℤ R] [Algebra R F]
    [IsFractionRing R F] {U : Subgroup (FiniteAdelicPoints R F G)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R F G))) : Finite (ClassSet U) := by
  -- `R` is the ring of integers of `F`, so the finite adeles may be formed with `𝓞 F`.
  obtain ⟨_, _, _⟩ := NumberField.exists_algebra_ringOfIntegers F R
  let j := finiteAdelicPointsExtensionContinuousMulEquiv R F G (𝓞 F)
  let V : Subgroup (FiniteAdelicPoints (𝓞 F) F G) := U.map j.toMulEquiv
  have hV : Finite (ClassSet V) :=
    finite_classSet_ringOfIntegers hG ha (j.toHomeomorph.isOpenMap _ hU)
  exact .of_equiv (ClassSet V) (ClassSet.extensionEquiv (U := U) (V := V) rfl).symm

end AdelicPoints

end TauCeti
