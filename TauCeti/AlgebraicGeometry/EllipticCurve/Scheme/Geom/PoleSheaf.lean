/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Universal
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section.LineBundle
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.DimensionOne
import TauCeti.AlgebraicGeometry.Curves.Genus.One.SectionPowers
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.EtaleImage.Fiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.PositiveDegree
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# The pole sheaves of an elliptic curve

Let `E` be an elliptic curve over a scheme `S`, with structure morphism `π : E ⟶ S` and zero
section `0`. For `n : ℕ` the **pole sheaf** `ℒ_n = 𝒪_E(n[0])` is the line bundle of the relative
effective Cartier divisor `n[0]` (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.poleSheaf`), the
dual of the `n`-th power of the ideal sheaf of the zero section. That power is also the divisor
`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsDivisor` of the family taking the value `0`
with multiplicity `n` (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsDivisor_const`). The
formation of `ℒ_n` commutes with base change of elliptic curves
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pullbackPoleSheafIso`).

For `n > 0` this file proves, over an arbitrary base `S`,

* `R^q π_* ℒ_n = 0` for every `q > 0`
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isZero_higherDirectImage_poleSheaf`), in
  particular `R¹ π_* ℒ_n = 0`;
* `π_* ℒ_n` is locally free of rank `n`
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isVectorBundleOfRank_pushforward_poleSheaf`);
* the formation of every `R^q π_* ℒ_n` commutes with arbitrary base change `S' ⟶ S`, flat or
  not
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.higherDirectImageCommutesWithBaseChange_poleSheaf`),
  in particular so does that of `π_* ℒ_n`
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isIso_pushforwardBaseChange_app_poleSheaf`).

These are the statements of Katz–Mazur 2.1–2.2 on the sheaves `π_* 𝒪_E(n[0])`, the input of the
construction of Weierstrass equations from pole sheaves.

## Implementation notes

On a fibre of `π` over a field, `ℒ_n` restricts to a line bundle of degree `n` on a smooth proper
geometrically connected curve of genus one, so by Riemann–Roch it has no first cohomology and `n`
independent global sections
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.subsingleton_cohomology_one_pullback_poleSheaf`,
`TauCeti.AlgebraicGeometry.EllipticCurveGeom.finrank_cohomology_zero_pullback_poleSheaf`); a
curve has no cohomology above degree one. As `ℒ_n` has the same positive degree `n` on every fibre,
the three statements over an arbitrary base are the cases `M = ℒ_n` of the theorem on line bundles
of positive fibre degree in `TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.PositiveDegree`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.1–2.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Module
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (n : ℕ)

/-- The **pole sheaf** `ℒ_n = 𝒪_E(n[0])` of an elliptic curve `E`: the line bundle of the
multiple `n[0]` of the zero section, the dual of the invertible ideal sheaf of `n[0]`. -/
noncomputable def poleSheaf : InvertibleSheaf E.carrier :=
  sectionDivisorLineBundle E.zero_comp n

/-- The pole sheaf `𝒪_E(n[0])` is the line bundle of the multiple `n[0]` of the zero section. -/
theorem poleSheaf_eq_sectionDivisorLineBundle :
    E.poleSheaf n = sectionDivisorLineBundle E.zero_comp n :=
  (rfl)

variable {E} in
/-- **The pole sheaves commute with base change.** If `E'` over `S'` is the base change of `E`
along `t : S' ⟶ S`, by a pullback square whose top map `g` carries the zero section of `E'` to the
zero section of `E`, then `g^* 𝒪_E(n[0]) ≅ 𝒪_{E'}(n[0])`. -/
noncomputable def pullbackPoleSheafIso {S' : Scheme.{u}} {E' : EllipticCurveGeom S'}
    {g : E'.carrier ⟶ E.carrier} {t : S' ⟶ S}
    (H : IsPullback g E'.structureMap E.structureMap t) (hg : E'.zero ≫ g = t ≫ E.zero) :
    (InvertibleSheaf.pullback g).obj (E.poleSheaf n) ≅ E'.poleSheaf n :=
  pullbackSectionDivisorLineBundleIso E.zero_comp n H E'.zero_comp hg

variable {E} in
/-- The base change isomorphism of the pole sheaves is that of the line bundles of the multiples of
the zero sections. -/
theorem pullbackPoleSheafIso_def {S' : Scheme.{u}} {E' : EllipticCurveGeom S'}
    {g : E'.carrier ⟶ E.carrier} {t : S' ⟶ S}
    (H : IsPullback g E'.structureMap E.structureMap t) (hg : E'.zero ≫ g = t ≫ E.zero) :
    pullbackPoleSheafIso n H hg =
      eqToIso (by rw [poleSheaf_eq_sectionDivisorLineBundle]) ≪≫
        pullbackSectionDivisorLineBundleIso E.zero_comp n H E'.zero_comp hg ≪≫
          eqToIso (by rw [poleSheaf_eq_sectionDivisorLineBundle]) := by
  ext1
  -- The two casts are along the defining equality of the pole sheaf, so they are identities.
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-! ### The fibres -/

section Fiber

variable {n} (hn : 0 < n) (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  {g : Y ⟶ E.carrier} {t : Spec (.of k) ⟶ S}

include hn in
/-- On a fibre `Y` of an elliptic curve over a field-valued point, the pullback of the pole sheaf
`𝒪_E(n[0])`, `n > 0`, has vanishing first cohomology and an `n`-dimensional space of global
sections: it has degree `n` on a curve of genus one. -/
private theorem subsingleton_and_finrank_cohomology_pullback_poleSheaf
    (H : IsPullback g (Y ↘ Spec (.of k)) E.structureMap t) :
    Subsingleton (Cohomology ((InvertibleSheaf.pullback g).obj (E.poleSheaf n)).obj 1) ∧
      finrank k (Cohomology ((InvertibleSheaf.pullback g).obj (E.poleSheaf n)).obj 0) = n := by
  have : IsProper (Y ↘ Spec (.of k)) := MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected (Y ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : ConnectedSpace Y :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Y ↘ Spec (.of k))
  exact subsingleton_and_finrank_cohomology_pullback_sectionDivisorLineBundle_of_genus_eq_one
    E.zero_comp n hn k (E.finrank_cohomology_one_trivial_eq_one_of_isPullback_finite_etale_cover
      (𝟙 _) E.structureMap (Category.id_comp _) k t H) H

include hn in
/-- On a fibre of an elliptic curve over a field-valued point, the pullback of the pole sheaf
`𝒪_E(n[0])`, `n > 0`, has vanishing first cohomology. -/
theorem subsingleton_cohomology_one_pullback_poleSheaf
    (H : IsPullback g (Y ↘ Spec (.of k)) E.structureMap t) :
    Subsingleton (Cohomology ((InvertibleSheaf.pullback g).obj (E.poleSheaf n)).obj 1) :=
  (E.subsingleton_and_finrank_cohomology_pullback_poleSheaf hn k H).1

include hn in
/-- On a fibre of an elliptic curve over a field-valued point, the pullback of the pole sheaf
`𝒪_E(n[0])`, `n > 0`, has `n` linearly independent global sections. -/
theorem finrank_cohomology_zero_pullback_poleSheaf
    (H : IsPullback g (Y ↘ Spec (.of k)) E.structureMap t) :
    finrank k (Cohomology ((InvertibleSheaf.pullback g).obj (E.poleSheaf n)).obj 0) = n :=
  (E.subsingleton_and_finrank_cohomology_pullback_poleSheaf hn k H).2

/-- On a fibre of an elliptic curve over a field-valued point, the pullback of the pole sheaf
`𝒪_E(n[0])` has degree `n`. -/
theorem eulerDegree_pullback_poleSheaf (H : IsPullback g (Y ↘ Spec (.of k)) E.structureMap t) :
    ((InvertibleSheaf.pullback g).obj (E.poleSheaf n)).eulerDegree k = n := by
  have : IsProper (Y ↘ Spec (.of k)) := MorphismProperty.of_isPullback H inferInstance
  exact eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback E.zero_comp n k H

end Fiber

variable {n}

/-- On the fibre of `π` at a point `s`, the pole sheaf `𝒪_E(n[0])` has degree `n`. -/
@[simp]
theorem eulerDegree_fiber_poleSheaf (s : S) :
    letI := E.structureMap.fiberOverSpecResidueField s
    ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj (E.poleSheaf n)).eulerDegree
      (S.residueField s) = n := by
  let := E.structureMap.fiberOverSpecResidueField s
  exact E.eulerDegree_pullback_poleSheaf _
    (IsPullback.of_hasPullback E.structureMap (S.fromSpecResidueField s))

/-- For `n > 0`, the pole sheaf `𝒪_E(n[0])` has positive degree on every fibre of `π`. -/
private theorem eulerDegree_fiber_poleSheaf_pos (hn : 0 < n) (s : S) :
    letI := E.structureMap.fiberOverSpecResidueField s
    0 < ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj (E.poleSheaf n)).eulerDegree
      (S.residueField s) := by
  rw [E.eulerDegree_fiber_poleSheaf s]
  exact_mod_cast hn

/-- The dimension of the cohomology of the pole sheaf `𝒪_E(n[0])`, `n > 0`, on the fibres of
`π`: `n` in degree zero and `0` in every positive degree. -/
@[simp]
theorem fiberCohomologyFinrank_poleSheaf (hn : 0 < n) (q : ℕ) (s : S) :
    fiberCohomologyFinrank (E.poleSheaf n).obj E.structureMap q s = if q = 0 then n else 0 := by
  let := E.structureMap.fiberOverSpecResidueField s
  have H : IsPullback (E.structureMap.fiberι s)
      (E.structureMap.fiber s ↘ Spec (.of (S.residueField s))) E.structureMap
      (S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback E.structureMap (S.fromSpecResidueField s)
  rw [fiberCohomologyFinrank_def]
  split_ifs with hq
  · subst hq
    exact E.finrank_cohomology_zero_pullback_poleSheaf hn _ H
  · -- A curve has no cohomology above degree one.
    have : Subsingleton (Cohomology
        ((Scheme.Modules.pullback (E.structureMap.fiberι s)).obj (E.poleSheaf n).obj) q) := by
      rcases (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq)).eq_or_lt with hq | hq
      · rw [← hq]
        exact E.subsingleton_cohomology_one_pullback_poleSheaf hn _ H
      · exact E.structureMap.subsingleton_cohomology_fiber_of_two_le_of_relativeDimensionLE_one s
          _ q hq
    exact finrank_zero_of_subsingleton

/-! ### Cohomology and base change -/

/-- **Vanishing of the higher direct images of the pole sheaves.** For an elliptic curve
`π : E ⟶ S` over an arbitrary scheme and `n > 0`, `R^q π_* 𝒪_E(n[0]) = 0` for every `q > 0`; in
particular `R¹ π_* 𝒪_E(n[0]) = 0`. -/
theorem isZero_higherDirectImage_poleSheaf (hn : 0 < n) {q : ℕ} (hq : 0 < q) :
    IsZero ((E.structureMap.higherDirectImage q).obj (E.poleSheaf n).obj) :=
  E.isZero_higherDirectImage_of_forall_eulerDegree_fiber_pos _
    (E.eulerDegree_fiber_poleSheaf_pos hn) hq

/-- **Cohomology and base change for the pole sheaves.** For an elliptic curve `π : E ⟶ S` over
an arbitrary scheme and `n > 0`, the formation of every higher direct image `R^q π_* 𝒪_E(n[0])`
commutes with every base change `S' ⟶ S`, flat or not. -/
theorem higherDirectImageCommutesWithBaseChange_poleSheaf (hn : 0 < n) (q : ℕ) :
    E.structureMap.HigherDirectImageCommutesWithBaseChange (E.poleSheaf n).obj q :=
  E.higherDirectImageCommutesWithBaseChange_of_forall_eulerDegree_fiber_pos _
    (E.eulerDegree_fiber_poleSheaf_pos hn) q

/-- **The direct images of the pole sheaves are locally free of rank `n`.** For an elliptic
curve `π : E ⟶ S` over an arbitrary scheme and `n > 0`, the sheaf `π_* 𝒪_E(n[0])` is a vector
bundle of rank `n` on `S`. -/
theorem isVectorBundleOfRank_pushforward_poleSheaf (hn : 0 < n) :
    Scheme.Modules.isVectorBundleOfRank S n
      ((Scheme.Modules.pushforward E.structureMap).obj (E.poleSheaf n).obj) :=
  E.isVectorBundleOfRank_pushforward_of_forall_eulerDegree_fiber_eq _ hn
    E.eulerDegree_fiber_poleSheaf

/-- **The direct images of the pole sheaves commute with base change.** For an elliptic curve
`π : E ⟶ S` over an arbitrary scheme, `n > 0` and any cartesian square over `π`, the base change
map `g^* π_* 𝒪_E(n[0]) ⟶ π'_* g'^* 𝒪_E(n[0])` is an isomorphism. -/
theorem isIso_pushforwardBaseChange_app_poleSheaf (hn : 0 < n) {X' S' : Scheme.{u}}
    {g' : X' ⟶ E.carrier} {f' : X' ⟶ S'} {g : S' ⟶ S}
    (H : IsPullback g' f' E.structureMap g) :
    IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app (E.poleSheaf n).obj) :=
  E.isIso_pushforwardBaseChange_app_of_forall_eulerDegree_fiber_pos _
    (E.eulerDegree_fiber_poleSheaf_pos hn) H

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
