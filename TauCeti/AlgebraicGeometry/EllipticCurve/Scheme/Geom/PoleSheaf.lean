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
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Grauert
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Fpqc
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Disconnected.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Pushforward
import TauCeti.AlgebraicGeometry.Curves.Genus.One.SectionPowers
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.EtaleImage.Fiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Modules.BaseStalk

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
curve has no cohomology above degree one. So the dimension of the fibre cohomology of `ℒ_n` is
constant in every degree. Over a reduced locally Noetherian base, Grauert's theorem then makes each
`R^q π_* ℒ_n` locally free of the fibre dimension, with formation commuting with every base change.

An arbitrary base is reduced to this case without Noetherian approximation of `E` itself. Over the
base of a chart of a pointed Weierstrass atlas, `E` is the projective model of an elliptic
Weierstrass equation, and every elliptic Weierstrass equation is the base change of one over a
Noetherian integral domain (`WeierstrassCurve.exists_map_eq_of_isElliptic`). The three properties
pass from that domain to the chart, because the higher direct images there commute with every base
change, and from the charts to `S`, because they can be checked on the flat cover of `S` by the
chart bases
(`AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_iff_of_flat_of_jointlySurjective` and its
companions).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.1–2.2.
* D. Mumford, *Abelian Varieties*, §5, Corollary 2 (Grauert's theorem).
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

end Fiber

variable {n}

/-- On the fibre of `π` at a point `s`, the curve has genus one and the pole sheaf `𝒪_E(n[0])` has
degree `n`. -/
private theorem finrank_cohomology_one_and_eulerDegree_fiber_poleSheaf (s : S) :
    letI := E.structureMap.fiberOverSpecResidueField s
    finrank (S.residueField s)
        (Cohomology (InvertibleSheaf.trivial (E.structureMap.fiber s)).obj 1) = 1 ∧
      ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj (E.poleSheaf n)).eulerDegree
        (S.residueField s) = n := by
  let := E.structureMap.fiberOverSpecResidueField s
  have H : IsPullback (E.structureMap.fiberι s)
      (E.structureMap.fiber s ↘ Spec (.of (S.residueField s))) E.structureMap
      (S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback E.structureMap (S.fromSpecResidueField s)
  have : IsProper (E.structureMap.fiber s ↘ Spec (.of (S.residueField s))) :=
    MorphismProperty.of_isPullback H inferInstance
  exact ⟨E.finrank_cohomology_one_trivial_eq_one_of_isPullback_finite_etale_cover (𝟙 _)
      E.structureMap (Category.id_comp _) _ _ H,
    eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback E.zero_comp n _ H⟩

/-- On every fibre of `π`, the pole sheaf `𝒪_E(n[0])`, `n > 0`, has degree greater than `2g - 2`,
where `g = 1` is the genus of the fibre. -/
private theorem two_mul_genus_sub_two_lt_eulerDegree_fiber_poleSheaf (hn : 0 < n) (s : S) :
    letI := E.structureMap.fiberOverSpecResidueField s
    2 * (finrank (S.residueField s)
        (Cohomology (InvertibleSheaf.trivial (E.structureMap.fiber s)).obj 1) : ℤ) - 2 <
      ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj (E.poleSheaf n)).eulerDegree
        (S.residueField s) := by
  obtain ⟨hg, hd⟩ := E.finrank_cohomology_one_and_eulerDegree_fiber_poleSheaf (n := n) s
  rw [hg, hd]
  omega

open InvertibleSheaf in
/-- The dimension of the cohomology of the pole sheaf `𝒪_E(n[0])`, `n > 0`, on the fibres of
`π`: `n` in degree zero and `0` in every positive degree. -/
theorem fiberCohomologyFinrank_poleSheaf (hn : 0 < n) (q : ℕ) (s : S) :
    fiberCohomologyFinrank (E.poleSheaf n).obj E.structureMap q s = if q = 0 then n else 0 := by
  have h :=
    subsingleton_cohomology_one_and_fiberCohomologyFinrank_zero_of_two_mul_genus_sub_two_lt
      (E.poleSheaf n) s (E.two_mul_genus_sub_two_lt_eulerDegree_fiber_poleSheaf hn s)
  split_ifs with hq
  · subst hq
    obtain ⟨hg, hd⟩ := E.finrank_cohomology_one_and_eulerDegree_fiber_poleSheaf (n := n) s
    have h₂ := h.2
    rw [hg, hd] at h₂
    omega
  · let := E.structureMap.fiberOverSpecResidueField s
    rw [fiberCohomologyFinrank_def]
    -- A curve has no cohomology above degree one.
    have : Subsingleton (Cohomology
        ((Scheme.Modules.pullback (E.structureMap.fiberι s)).obj (E.poleSheaf n).obj) q) := by
      rcases (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq)).eq_or_lt with hq | hq
      · rw [← hq]
        exact h.1
      · have : IsProper (E.structureMap.fiber s ↘ Spec (S.residueField s)) :=
          E.structureMap.isProper_fiberToSpecResidueField s
        have : SmoothOfRelativeDimension 1 (E.structureMap.fiber s ↘ Spec (S.residueField s)) :=
          E.structureMap.smoothOfRelativeDimension_fiberToSpecResidueField 1 s
        exact subsingleton_cohomology_of_two_le_of_smooth (S.residueField s) _ q hq
    exact finrank_zero_of_subsingleton

/-! ### Cohomology and base change -/

section Transfer

variable {X : Scheme.{u}}

/-- The three conclusions about the higher direct images of a module `M` along `π`: they vanish in
positive degrees, their formation commutes with every base change, and the direct image is a vector
bundle of rank `n`. -/
private def PoleSheafCohomology (π : X ⟶ S) (M : X.Modules) (n : ℕ) : Prop :=
  (∀ q, 0 < q → IsZero ((π.higherDirectImage q).obj M)) ∧
    (∀ q, π.HigherDirectImageCommutesWithBaseChange M q) ∧
      Scheme.Modules.isVectorBundleOfRank S n ((π.higherDirectImage 0).obj M)

variable {π : X ⟶ S} {M : X.Modules}

/-- The three conclusions are carried along an isomorphism of coefficient modules. -/
private theorem PoleSheafCohomology.of_iso (h : PoleSheafCohomology π M n) {M' : X.Modules}
    (e : M ≅ M') : PoleSheafCohomology π M' n :=
  ⟨fun q hq ↦ (h.1 q hq).of_iso ((π.higherDirectImage q).mapIso e).symm,
    fun q ↦ (h.2.1 q).of_iso e,
    (Scheme.Modules.isVectorBundleOfRank S n).prop_of_iso ((π.higherDirectImage 0).mapIso e)
      h.2.2⟩

/-- The three conclusions pass to a base change: the higher direct images of the base change are
the pullbacks of the original ones, since their formation commutes with base change. -/
private theorem PoleSheafCohomology.of_isPullback (h : PoleSheafCohomology π M n)
    {S' X' : Scheme.{u}} {π' : X' ⟶ S'} {g : X' ⟶ X} {t : S' ⟶ S}
    (H : IsPullback g π' π t) :
    PoleSheafCohomology π' ((Scheme.Modules.pullback g).obj M) n :=
  ⟨fun q hq ↦ (h.2.1 q).isZero_higherDirectImage_of_isPullback H (h.1 q hq),
    fun q ↦ (h.2.1 q).of_isPullback H,
    (h.2.1 0).isVectorBundleOfRank_higherDirectImage_of_isPullback H h.2.2⟩

end Transfer

/-- The stalks of the pole sheaf are flat over the local rings of the base. -/
private theorem flat_stalk_poleSheaf (x : E.carrier) :
    letI := Module.compHom ((E.poleSheaf n).obj.presheaf.stalk x) (E.structureMap.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (E.structureMap x)) ((E.poleSheaf n).obj.presheaf.stalk x) := by
  have := SmoothOfRelativeDimension.smooth 1 E.structureMap
  exact (E.poleSheaf n).obj.flat_stalk_over_target E.structureMap x

/-- Over a reduced locally Noetherian base, Grauert's theorem applies to `𝒪_E(n[0])`, `n > 0`:
its fibre cohomology has constant dimension in every degree. -/
private theorem poleSheafCohomology_of_isReduced [IsLocallyNoetherian S] [IsReduced S]
    (hn : 0 < n) : PoleSheafCohomology E.structureMap (E.poleSheaf n).obj n := by
  have hc (q : ℕ) :
      IsLocallyConstant (fiberCohomologyFinrank (E.poleSheaf n).obj E.structureMap q) := by
    rw [show fiberCohomologyFinrank (E.poleSheaf n).obj E.structureMap q =
      fun _ ↦ if q = 0 then n else 0 from funext (E.fiberCohomologyFinrank_poleSheaf hn q)]
    exact IsLocallyConstant.const _
  let π := E.structureMap
  refine ⟨fun q hq ↦ ?_,
    fun q ↦ (π.higherDirectImageCommutesWithBaseChange_iff _ q).2 fun _ _ _ _ _ H ↦ ?_, ?_⟩
  · exact (E.poleSheaf n).isZero_higherDirectImage_of_forall_two_mul_genus_sub_two_lt_eulerDegree
      (E.two_mul_genus_sub_two_lt_eulerDegree_fiber_poleSheaf hn) q hq
  · exact π.isIso_higherDirectImageBaseChange_app_of_isLocallyConstant_fiberCohomologyFinrank
      _ (E.flat_stalk_poleSheaf) q (hc q) H
  · refine Scheme.Modules.isVectorBundleOfRank_iff.2
      ⟨π.isFiniteLocallyFree_higherDirectImage_of_isLocallyConstant_fiberCohomologyFinrank
        _ (E.flat_stalk_poleSheaf) 0 (hc 0), (FiniteLocallyFreeSheaf.isConstantRank_iff _ n).2
          fun s ↦ ?_⟩
    exact (π.rank_higherDirectImage_eq_of_isLocallyConstant_fiberCohomologyFinrank
      _ (E.flat_stalk_poleSheaf) 0 (hc 0) s).trans (E.fiberCohomologyFinrank_poleSheaf hn 0 s)

/-- The three conclusions hold for the line bundle `𝒪(n[0])` on the projective model of every
elliptic Weierstrass equation: it is the base change of the projective model of an equation over a
Noetherian integral domain. -/
private theorem poleSheafCohomology_projModelOver {R : Type u} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] (hn : 0 < n) :
    PoleSheafCohomology W.projModelOver
      (sectionDivisorLineBundle W.projModelZero_projModelOver n).obj n := by
  obtain ⟨R₀, _, _, _, W₀, _, f, hf⟩ := W.exists_map_eq_of_isElliptic
  have hf' : (1 : WeierstrassCurve.VariableChange R) • W₀.map f = W := by rw [one_smul, hf]
  let E₀ := W₀.toEllipticCurveGeom
  let i := W₀.toEllipticCurveGeomIso
  -- The projective model of `W₀` is the curve `E₀`, through `i`.
  have hF : IsPullback i.inv W₀.projModelOver E₀.structureMap (𝟙 _) :=
    .of_horiz_isIso ⟨by
      rw [Iso.inv_comp_eq, Category.comp_id,
        WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]⟩
  have H := (WeierstrassCurve.isPullback_projModelHom f 1 hf').paste_horiz hF
  rw [Category.comp_id] at H
  have hz : W.projModelZero ≫ WeierstrassCurve.projModelHom f 1 hf' ≫ i.inv =
      Spec.map (CommRingCat.ofHom f) ≫ E₀.zero := by
    rw [WeierstrassCurve.projModelZero_projModelHom_assoc]
    congr 1
    rw [Iso.comp_inv_eq, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom]
  exact ((E₀.poleSheafCohomology_of_isReduced hn).of_isPullback H).of_iso
    ((ObjectProperty.ι _).mapIso (pullbackSectionDivisorLineBundleIso E₀.zero_comp n H
      W.projModelZero_projModelOver hz))

/-- The three conclusions hold for every elliptic curve: they can be checked on the flat cover of
the base by the bases of the charts of a pointed Weierstrass atlas, over each of which the curve is
the projective model of an elliptic Weierstrass equation. -/
private theorem poleSheafCohomology (hn : 0 < n) :
    PoleSheafCohomology E.structureMap (E.poleSheaf n).obj n := by
  obtain ⟨A⟩ := E.localModel
  let c := A.chart
  -- The bases of the charts, as spectra of their coefficient rings, cover `S`.
  let g (i : A.index) : Spec (c i).ring ⟶ S := (c i).baseIso.inv ≫ (c i).baseMap
  have hg (s : S) : ∃ i, s ∈ Set.range (g i) := by
    obtain ⟨i, x, rfl⟩ := A.covers s
    refine ⟨i, (c i).baseIso.hom x, ?_⟩
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
  let 𝒰 : S.OpenCover := .mkOfCovers A.index (fun i ↦ Spec (c i).ring) g hg
  have hfpqc : Sieve.ofArrows _ g ∈ Scheme.fpqcTopology S :=
    Scheme.zariskiTopology_le_fpqcTopology _ 𝒰.mem_grothendieckTopology
  have H (i : A.index) := (c i).isPullback_modelIso_inv_toTotal
  -- On each chart the conclusions hold for the projective model of the chart's equation, and
  -- they are carried to the pullback of `𝒪_E(n[0])` along the chart.
  have hW (i : A.index) : PoleSheafCohomology (c i).equation.projModelOver
      ((Scheme.Modules.pullback ((c i).modelIso.inv ≫ (c i).toTotal)).obj
        (E.poleSheaf n).obj) n :=
    (poleSheafCohomology_projModelOver (c i).equation hn).of_iso
      ((ObjectProperty.ι _).mapIso (pullbackSectionDivisorLineBundleIso E.zero_comp n (H i)
        (c i).equation.projModelZero_projModelOver
        ((c i).projModelZero_modelIso_inv_toTotal))).symm
  let π := E.structureMap
  refine ⟨fun q hq ↦ ?_, fun q ↦ ?_, ?_⟩
  · exact (π.isZero_higherDirectImage_iff_of_flat_of_jointlySurjective _ q H hg).2
      fun i ↦ (hW i).1 q hq
  · exact (π.higherDirectImageCommutesWithBaseChange_iff_of_flat_of_jointlySurjective _ q H hg).2
      fun i ↦ (hW i).2.1 q
  · exact (π.isVectorBundleOfRank_higherDirectImage_iff_of_fpqc _ 0 H hfpqc n).2
      fun i ↦ (hW i).2.2

/-- **Vanishing of the higher direct images of the pole sheaves.** For an elliptic curve
`π : E ⟶ S` over an arbitrary scheme and `n > 0`, `R^q π_* 𝒪_E(n[0]) = 0` for every `q > 0`; in
particular `R¹ π_* 𝒪_E(n[0]) = 0`. -/
theorem isZero_higherDirectImage_poleSheaf (hn : 0 < n) {q : ℕ} (hq : 0 < q) :
    IsZero ((E.structureMap.higherDirectImage q).obj (E.poleSheaf n).obj) :=
  (E.poleSheafCohomology hn).1 q hq

/-- **Cohomology and base change for the pole sheaves.** For an elliptic curve `π : E ⟶ S` over
an arbitrary scheme and `n > 0`, the formation of every higher direct image `R^q π_* 𝒪_E(n[0])`
commutes with every base change `S' ⟶ S`, flat or not. -/
theorem higherDirectImageCommutesWithBaseChange_poleSheaf (hn : 0 < n) (q : ℕ) :
    E.structureMap.HigherDirectImageCommutesWithBaseChange (E.poleSheaf n).obj q :=
  (E.poleSheafCohomology hn).2.1 q

/-- **The direct images of the pole sheaves are locally free of rank `n`.** For an elliptic
curve `π : E ⟶ S` over an arbitrary scheme and `n > 0`, the sheaf `π_* 𝒪_E(n[0])` is a vector
bundle of rank `n` on `S`. -/
theorem isVectorBundleOfRank_pushforward_poleSheaf (hn : 0 < n) :
    Scheme.Modules.isVectorBundleOfRank S n
      ((Scheme.Modules.pushforward E.structureMap).obj (E.poleSheaf n).obj) :=
  (Scheme.Modules.isVectorBundleOfRank S n).prop_of_iso
    ((E.structureMap.higherDirectImageZeroIso).app _) (E.poleSheafCohomology hn).2.2

/-- **The direct images of the pole sheaves commute with base change.** For an elliptic curve
`π : E ⟶ S` over an arbitrary scheme, `n > 0` and any cartesian square over `π`, the base change
map `g^* π_* 𝒪_E(n[0]) ⟶ π'_* g'^* 𝒪_E(n[0])` is an isomorphism. -/
theorem isIso_pushforwardBaseChange_app_poleSheaf (hn : 0 < n) {X' S' : Scheme.{u}}
    {g' : X' ⟶ E.carrier} {f' : X' ⟶ S'} {g : S' ⟶ S}
    (H : IsPullback g' f' E.structureMap g) :
    IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app (E.poleSheaf n).obj) :=
  (E.structureMap.higherDirectImageCommutesWithBaseChange_zero_iff _).1
    (E.higherDirectImageCommutesWithBaseChange_poleSheaf hn 0) H

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
