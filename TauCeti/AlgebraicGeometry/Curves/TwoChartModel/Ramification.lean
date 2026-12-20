/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Proper
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Restrict
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Ramification
public import TauCeti.FieldTheory.FunctionField.Different.Basic
import TauCeti.FieldTheory.FunctionField.Different.Kaehler
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# The ramification ideal sheaf of a map of two-chart models is the different

Let `F' / F` be a finite separable extension of algebraic function fields over `k`, and
`x ∈ F`, `x' ∈ F'` transcendental over `k`. The embedding `F → F'` induces the morphism
`f = homOfAlgHom … : X' ⟶ X` of two-chart models `X' = twoChartModel hF' hx'` and
`X = twoChartModel hF hx`, a dominant morphism of regular proper curves over `k` sending the point
of a place `P'` of `F'` to the point of `P = P'.restrict k F`
(`TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_equivPlace_symm`). Its ramification ideal
sheaf `TauCeti.AlgebraicGeometry.ramificationIdealSheaf k f`, the zeroth Fitting ideal sheaf of the
relative differentials of `f`, is the ideal sheaf of the Cartier ramification divisor of `f`.

This file proves that on the separable-residue branch the ramification ideal sheaf is the
trace-dual different: if the residue extension at `P'` over `P` is separable, the stalk of the
ramification ideal sheaf at the point of `P'` is `𝔪 ^ d(P' ∣ P)`, the power of the maximal ideal
of the local ring given by the different exponent `TauCeti.Place.differentExponent k F P'`. No
hypothesis is made on the constant field `k` or on the other places of `F'`, which may be wildly
ramified or have inseparable residue extensions.

The proof is local. The stalk of the ramification ideal sheaf at a point is the Kähler different
`Fitt₀(Ω[𝒪_{X',p'}⁄𝒪_{X,f p'}])` of the local rings
(`TauCeti.AlgebraicGeometry.stalkIdeal_ramificationIdealSheaf`). The local rings of the two-chart
models are the valuation rings of the corresponding places
(`TauCeti.AlgebraicGeometry.twoChartModel.stalkEquivIntegers`), compatibly with the stalk map of
`f` and the inclusion `𝒪_P ⊆ 𝒪_{P'}`, and the Kähler different of `𝒪_{P'} / 𝒪_P` is
`𝔪_{P'} ^ d(P' ∣ P)` when the residue extension is separable
(`TauCeti.Place.fittingIdeal_kaehlerDifferential_integers_eq_maximalIdeal_pow`).

## Main results

* `TauCeti.AlgebraicGeometry.twoChartModel.stalkIdeal_ramificationIdealSheaf_homOfAlgHom`: the
  stalk of the ramification ideal sheaf of `X' ⟶ X` at the point of `P'` is `𝔪 ^ d(P' ∣ P)` when
  the residue extension at `P'` is separable.
* `TauCeti.AlgebraicGeometry.twoChartModel.stalkIdeal_ramificationIdealSheaf_map`: the same for
  the morphism glued from the chart maps, when `F → F'` carries `x` to `x'`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Definition 3.4.3 and Appendix B.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition IV.2.1 and
  Theorem IV.2.3.
* [Stacks Project, Tag 0BVH](https://stacks.math.columbia.edu/tag/0BVH): the Kähler different.
-/

public section

open CategoryTheory IsLocalRing _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.twoChartModel

universe u

variable {k F F' : Type u} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
  (hF : IsFunctionField k F) (hF' : IsFunctionField k F') {x : F} (hx : x ≠ 0) {x' : F'}
  (hx' : x' ≠ 0) {hxt : Transcendental k x} {hx't : Transcendental k x'}


variable [Algebra.IsSeparable F F']

/-- **The ramification ideal sheaf is the different on the separable-residue branch.** Let `F' / F`
be a finite separable extension of function fields over `k`, and `P'` a place of `F'` whose residue
extension over `P = P'.restrict k F` is separable. Then the stalk at the point of `P'` of the
ramification ideal sheaf of the morphism of two-chart models induced by `F → F'` is `𝔪 ^ d(P' ∣ P)`,
where `𝔪` is the maximal ideal of the local ring and `d(P' ∣ P)` is the exponent of the trace-dual
different. -/
theorem stalkIdeal_ramificationIdealSheaf_homOfAlgHom (P' : Place k F')
    [Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField] :
    (ramificationIdealSheaf k
        (homOfAlgHom hF hF' hx hx' hxt hx't (IsScalarTower.toAlgHom k F F'))).stalkIdeal
        ((equivPlace hx't).symm P' : twoChartModel hF' hx') =
      maximalIdeal _ ^ Place.differentExponent k F P' := by
  set f := homOfAlgHom hF hF' hx hx' hxt hx't (IsScalarTower.toAlgHom k F F')
  have h := homOfAlgHom_equivPlace_symm hF hF' hx hx' (hxt := hxt) (hx't := hx't) P'
  let _ := f.stalkAlgebraOfApplyEq h
  have := f.essFiniteType_stalkAlgebraOfApplyEq _ h
  let eB := stalkEquivIntegers (hF := hF') (hx := hx') hx't P'
  -- Transport the local Kähler different of `𝒪_{P'} / 𝒪_P` to the local rings of the models.
  have key := (stalkEquivIntegers hxt _).fittingIdeal_kaehlerDifferential_eq_map eB
    (stalkEquivIntegers_algebraMap hF hF' hx hx' P') 0
  rw [Place.fittingIdeal_kaehlerDifferential_integers_eq_maximalIdeal_pow] at key
  rw [stalkIdeal_ramificationIdealSheaf k f h]
  refine (Ideal.map_of_equiv eB).symm.trans ?_
  rw [← key, Ideal.map_pow, IsLocalRing.map_maximalIdeal_of_surjective _ eB.symm.surjective]

/-- **The ramification ideal sheaf of the glued map is the different on the separable-residue
branch**: the same as `stalkIdeal_ramificationIdealSheaf_homOfAlgHom` for the morphism of two-chart
models glued from the chart maps, when `F → F'` carries `x` to `x'`. -/
theorem stalkIdeal_ramificationIdealSheaf_map (h : algebraMap F F' x = x') (P' : Place k F')
    [Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField] :
    (ramificationIdealSheaf k (map hF hF' hx hx' h)).stalkIdeal
        ((equivPlace hx't).symm P' : twoChartModel hF' hx') =
      maximalIdeal _ ^ Place.differentExponent k F P' := by
  have hxt : Transcendental k x :=
    (transcendental_algebraMap_iff (algebraMap F F').injective).mp (h ▸ hx't)
  simp_rw [map_eq_homOfAlgHom hF hF' hx hx' h (hxt := hxt) (hx't := hx't)]
  exact stalkIdeal_ramificationIdealSheaf_homOfAlgHom hF hF' hx hx' P'

end TauCeti.AlgebraicGeometry.twoChartModel
