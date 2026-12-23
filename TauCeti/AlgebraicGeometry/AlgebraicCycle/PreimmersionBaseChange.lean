/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic

/-!
# Multiplicities of the pullback of cycles under base change along preimmersions

Consider a cartesian square of schemes, with `g' : X' ⟶ X` and `f' : X' ⟶ Y'` over `f : X ⟶ Y` and
a preimmersion `g : Y' ⟶ Y`, for instance a closed immersion or the inclusion of a point. The fibre
of `f'` over a point `y'` is the fibre of `f` over `g y'`, so the multiplicities which define the
pullback of cycles agree, `m_{f'}(x') = m_f(g' x')`
(`AlgebraicGeometry.AlgebraicCycle.pullbackMultiplicity_of_isPullback`). No finiteness, flatness
or base field is needed.

## Main results

* `AlgebraicGeometry.AlgebraicCycle.pullbackMultiplicity_of_isPullback`: multiplicities under base
  change along a preimmersion.
* `AlgebraicGeometry.AlgebraicCycle.pullbackMultiplicity_eq_one_of_isIntegral_fiber`: the
  multiplicity at the generic point of an integral fibre is one, by base change to the fibre.
* `AlgebraicGeometry.AlgebraicCycle.pullback_single_of_isFiberGenericPoint`: hence the pullback of
  the cycle `[y]` is `[v]`, for `v` the generic point of an integral fibre over `y`.
-/

public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry

variable {X Y X' Y' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

namespace AlgebraicCycle

/-- **Multiplicities under base change along a preimmersion.** The fibres of the base change `f'`
of `f` along a preimmersion `g` are fibres of `f`, so `m_{f'}(x') = m_f(g' x')`. -/
theorem pullbackMultiplicity_of_isPullback [IsPreimmersion g] (H : IsPullback g' f' f g)
    (x' : X') : pullbackMultiplicity f' x' = pullbackMultiplicity f (g' x') := by
  have : IsPreimmersion g' := MorphismProperty.of_isPullback H.flip ‹_›
  by_cases hx : f'.IsFiberGenericPoint x'
  swap
  · rw [pullbackMultiplicity_of_not_isFiberGenericPoint _ hx,
      pullbackMultiplicity_of_not_isFiberGenericPoint _
        (mt (Scheme.Hom.isFiberGenericPoint_iff_of_isPullback H x').mpr hx)]
  rw [pullbackMultiplicity_of_isFiberGenericPoint _ hx,
    pullbackMultiplicity_of_isFiberGenericPoint _
      ((Scheme.Hom.isFiberGenericPoint_iff_of_isPullback H x').mp hx)]
  congr 1
  set J := (maximalIdeal (Y.presheaf.stalk (f (g' x')))).map (f.stalkMap (g' x')).hom
  set σ := (g'.stalkMap x').hom
  have hσ : Function.Surjective σ := g'.stalkMap_surjective x'
  -- The ideal of the fibre of `f'` is the image of that of `f`.
  have hmap : (maximalIdeal (Y'.presheaf.stalk (f' x'))).map (f'.stalkMap x').hom = J.map σ := by
    rw [← Scheme.Hom.map_maximalIdeal_stalkMap_comp, ← map_maximalIdeal_of_surjective _
      (g.stalkMap_surjective (f' x')), ← Scheme.Hom.map_maximalIdeal_stalkMap_comp, H.w]
  rw [hmap]
  let _ := σ.toAlgebra
  let π := (Ideal.Quotient.mk (J.map σ)).comp σ
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective.comp hσ
  have hker : RingHom.ker π = J := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_map_of_surjective' σ hσ]
    exact sup_eq_left.mpr (Scheme.Hom.ker_stalkMap_le_map_maximalIdeal_of_isPullback H x')
  -- `e` commutes with the algebra maps by definition: `quotientKerEquivOfSurjective` sends the
  -- class of `a` to `π a = mk (σ a)`, and the algebra map into the quotient is `mk` composed with
  -- the algebra map `σ` of the local `σ.toAlgebra` instance (`Ideal.Quotient.algebraMap_eq`).
  let e := AlgEquiv.ofCommutes (R := X.presheaf.stalk (g' x'))
    (e := RingHom.quotientKerEquivOfSurjective hπ) fun a ↦ rfl
  rw [← Module.length_eq_of_surjective (S := X.presheaf.stalk (g' x')) hσ,
    ← e.toLinearEquiv.length_eq, (Submodule.quotEquivOfEq _ _ hker).length_eq]

/-- The multiplicity of the pullback of cycles at the generic point of an integral fibre is one. -/
theorem pullbackMultiplicity_eq_one_of_isIntegral_fiber
    {E X : Scheme.{u}} (p : E ⟶ X) {v : E} [IsIntegral (p.fiber (p v))]
    (hv : p.IsFiberGenericPoint v) : pullbackMultiplicity p v = 1 := by
  let q := p.fiberToSpecResidueField (p v)
  have H : IsPullback (p.fiberι (p v)) q p (X.fromSpecResidueField (p v)) := .of_hasPullback _ _
  have hη : p.asFiber v = genericPoint (p.fiber (p v)) :=
    (p.fiberι (p v)).isEmbedding.injective
      ((p.fiberι_asFiber v).trans (hv.eq_fiberι_genericPoint rfl))
  have hm := pullbackMultiplicity_of_isPullback H (p.asFiber v)
  rw [p.fiberι_asFiber] at hm
  have hq : q.IsFiberGenericPoint (p.asFiber v) :=
    (Scheme.Hom.isFiberGenericPoint_iff_of_isPullback H _).mpr (by rwa [p.fiberι_asFiber])
  rw [← hm, pullbackMultiplicity_of_isFiberGenericPoint _ hq]
  -- The local ring of the fibre at its generic point is a field.
  have hF : IsField ((p.fiber (p v)).presheaf.stalk (p.asFiber v)) := by
    rw [hη]
    exact Field.toIsField (p.fiber (p v)).functionField
  let _ := hF.toField
  have hI : (maximalIdeal ((Spec (X.residueField (p v))).presheaf.stalk
      (q (p.asFiber v)))).map (q.stalkMap (p.asFiber v)).hom = ⊥ :=
    (Ideal.eq_bot_or_top _).resolve_right (map_maximalIdeal_lt_top _).ne
  rw [hI, (Submodule.quotEquivOfEqBot _ rfl).length_eq, Module.length_eq_one, ENat.toNat_one]

/-- For `v` the generic point of an integral fibre of `p`, the pullback of `c [p v]` is `c [v]`. -/
theorem pullback_single_of_isFiberGenericPoint {R : Type*} [Semiring R] {E X : Scheme.{u}}
    [IsLocallyNoetherian E] [DecidableEq E] [DecidableEq X] (p : E ⟶ X) {v : E}
    [IsIntegral (p.fiber (p v))] (hv : p.IsFiberGenericPoint v) (c : R) :
    pullback p (Function.locallyFinsuppWithin.single (p v) c) =
      Function.locallyFinsuppWithin.single v c := by
  ext w
  rw [pullback_apply, Function.locallyFinsuppWithin.single_apply,
    Function.locallyFinsuppWithin.single_apply]
  by_cases hwv : w = v
  · subst hwv
    simp [pullbackMultiplicity_eq_one_of_isIntegral_fiber p hv]
  rw [ite_eq_right hwv]
  by_cases hpw : p w = p v
  swap
  · rw [ite_eq_right hpw, zero_mul]
  rw [pullbackMultiplicity_of_not_isFiberGenericPoint, Nat.cast_zero, mul_zero]
  -- The irreducible fibre over `p v` has only one generic point.
  exact fun hw ↦ hwv <|
    (hw.eq_fiberι_genericPoint hpw).trans (hv.eq_fiberι_genericPoint rfl).symm

end AlgebraicCycle

end AlgebraicGeometry
