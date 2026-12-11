/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Chart
import TauCeti.Topology.Algebra.PointTopology.Scheme.BaseChange

/-!
# The Riemann surface `Y₁(N)(ℂ)`

A complex point `z` of `Y₁(N)` is a Tate normal form `Y² + aXY + bY = X³ + bX²` over `ℂ` in which
`(0, 0)` has exact order `N`: the coefficients `a` and `b` are the images of the coordinates `A`
and `B` of `Spec ℤ[A, B][Δ⁻¹]` under the ring homomorphism of `z`
(`TauCeti.AlgebraicGeometry.UniversalTate.coe_yOnePointsEquiv_apply`). Near every complex point,
one of `a` and `b` is an analytic coordinate on the complex points of `Y₁(N)`: a chart in the point
topology whose inverse is an analytic family of points
(`TauCeti.AlgebraicGeometry.UniversalTate.exists_openPartialHomeomorph_tateCoordinate`).

The complex points of `Y₁(N)` over `Spec ℤ` are those of its base change `Spec ℂ × Y₁(N)` over
`Spec ℂ` (`TauCeti.SchemePointTopology.pointsBaseChangeHomeomorph`), which is smooth of relative
dimension one
(`TauCeti.AlgebraicGeometry.UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne`). There a
regular function with nonzero differential at a point is an analytic coordinate
(`TauCeti.SchemePointTopology.exists_openPartialHomeomorph_sectionValue`), and smoothness gives a
regular function with nonzero differential
(`TauCeti.SchemePointTopology.exists_sectionValue_snd_ne_zero`). As `Y₁(N)` is a subscheme of
`Spec ℤ[A, B][Δ⁻¹]`, a tangent vector on which `A` and `B` both vanish is zero, so `A` or `B` has
nonzero differential.

These Tate charts make the complex points of `Y₁(N)` a Riemann surface. A Tate coordinate is a
regular function, whose values along the analytic inverse of another chart are holomorphic, so
the transition maps are holomorphic. For the same reason every analytic family of complex points
of `Y₁(N)` is holomorphic for this structure.

## Main definitions

* `TauCeti.AlgebraicGeometry.UniversalTate.instChartedSpaceYOnePoints`: the atlas of Tate charts
  on the complex points of `Y₁(N)`.

## Main results

* `TauCeti.AlgebraicGeometry.UniversalTate.exists_openPartialHomeomorph_tateCoordinate`: near every
  complex point of `Y₁(N)`, one of the Tate coordinates `a`, `b` is an analytic coordinate.
* `TauCeti.AlgebraicGeometry.UniversalTate.instIsManifoldYOnePoints`: the Tate charts make the
  complex points of `Y₁(N)` a Riemann surface.
* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.mdifferentiableAt`: an analytic family of
  complex points of `Y₁(N)` is holomorphic.
-/

public section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TrivSqZeroExt

open scoped ContDiff DualNumber Manifold

namespace TauCeti.AlgebraicGeometry.UniversalTate

open SchemePointTopology WeierstrassCurve.UniversalTate

variable {N : ℕ}

-- The value at a point `z` of the pull-back of `c ∈ A` along `g : X ⟶ Spec A` is the image of `c`
-- under the ring homomorphism of `z ≫ g`.
private theorem sectionValue_app_ΓSpecIso_inv {R A : CommRingCat.{0}} {X : Scheme.{0}}
    (z : Spec R ⟶ X) (g : X ⟶ Spec A) (c : A) :
    z.sectionValue (g.app ⊤ ((Scheme.ΓSpecIso A).inv c)) = (Spec.preimage (z ≫ g)).hom c := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (z ≫ g)
  rw [← Scheme.Hom.sectionValue_comp, ← hφ, Scheme.Hom.sectionValue_specMap, Iso.inv_hom_id_apply,
    Spec.preimage_map]

-- A tangent vector `y` of `Spec ℂ × Y₁(N)` over `Spec ℂ` on which some regular function `t` has
-- nonzero differential has nonzero differential on the pull-back of `A` or of `B`: a tangent vector
-- on which both vanish is zero, since `yOneι N` is a monomorphism.
private theorem exists_tateCoordinate_snd_ne_zero
    {y : Points (R := ℂ[ε]) (prod.fst : Spec (.of ℂ) ⨯ yOne.{0} N ⟶ _)}
    {U : (Spec (.of ℂ) ⨯ yOne.{0} N).Opens} {t : Γ(Spec (.of ℂ) ⨯ yOne.{0} N, U)}
    (hyt : (y.val.sectionValue t).snd ≠ 0) :
    ∃ c ∈ ({curveULift.a₁, curveULift.a₃} : Set (ULift.{0} Ring)), (y.val.sectionValue
      ((prod.snd ≫ yOneι N).app ⊤ ((Scheme.ΓSpecIso _).inv c))).snd ≠ 0 := by
  -- `y` factors through `U`, since the value of `t` at `y` is not the junk value `0`
  have hyU : y.val ⁻¹ᵁ U = ⊤ := by
    by_contra h
    rw [Scheme.Hom.sectionValue_of_preimage_ne_top _ h] at hyt
    exact hyt (snd_zero (R := ℂ) (M := ℂ))
  by_contra! h
  -- `y` takes the values of `A` and `B` at its reduction, with zero `ε`-part, as does the zero
  -- tangent vector there
  have key (c) (hc : c ∈ ({curveULift.a₁, curveULift.a₃} : Set (ULift.{0} Ring))) :
      (Spec.preimage (y.val ≫ prod.snd ≫ yOneι N)).hom c = (Spec.preimage
        ((mapAlgHom (inlAlgHom ℂ ℂ ℂ) (mapAlgHom (fstHom ℂ ℂ ℂ) y)).val ≫ prod.snd ≫
          yOneι N)).hom c := by
    have htop {R : CommRingCat.{0}} (z : Spec R ⟶ Spec (.of ℂ) ⨯ yOne.{0} N) :
        z ⁻¹ᵁ ((prod.snd ≫ yOneι N) ⁻¹ᵁ ⊤) = ⊤ := by
      simp
    rw [← sectionValue_app_ΓSpecIso_inv, ← sectionValue_app_ΓSpecIso_inv,
      mapAlgHom_val (inlAlgHom ℂ ℂ ℂ), Scheme.Hom.sectionValue_specMap_comp _ _ (htop _),
      mapAlgHom_val, Scheme.Hom.sectionValue_specMap_comp _ _ (htop _)]
    ext
    · simp
    · simpa using h c hc
  -- so `y` is the zero tangent vector, on which every regular function has zero `ε`-part
  have hy : y = mapAlgHom (inlAlgHom ℂ ℂ ℂ) (mapAlgHom (fstHom ℂ ℂ ℂ) y) := by
    refine Subtype.ext (prod.hom_ext ?_ ?_)
    · exact y.property.trans
        (mapAlgHom (inlAlgHom ℂ ℂ ℂ) (mapAlgHom (fstHom ℂ ℂ ℂ) y)).property.symm
    · rw [← cancel_mono (yOneι N), Category.assoc, Category.assoc, ← Spec.preimage_inj,
        CommRingCat.hom_ext_iff]
      exact ringHom_ext_uLift (key _ (by simp)) (key _ (by simp))
  have hxU : (mapAlgHom (fstHom ℂ ℂ ℂ) y).val ⁻¹ᵁ U = ⊤ := by
    rw [mapAlgHom_val, Scheme.Hom.comp_preimage, hyU, Scheme.Hom.preimage_top]
  apply hyt
  rw [hy, mapAlgHom_val (inlAlgHom ℂ ℂ ℂ), Scheme.Hom.sectionValue_specMap_comp _ _ hxU]
  simp

/-- **Tate coordinates are analytic coordinates on `Y₁(N)(ℂ)`.** Every complex point `x` of
`Y₁(N)` has an open neighbourhood on which one of the Tate coordinates, `z ↦ a(z)` or
`z ↦ b(z)`, is a homeomorphism onto an open subset of `ℂ` whose inverse is an analytic family of
points. Here `a(z)` and `b(z)` are the images of `A = a₁` and `B = a₃` under the ring homomorphism
of `z`, the coefficients of the Tate normal form `Y² + aXY + bY = X³ + bX²` of `z`
(`coe_yOnePointsEquiv_apply`). -/
theorem exists_openPartialHomeomorph_tateCoordinate [NeZero N]
    (x : Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) :
    ∃ e : OpenPartialHomeomorph
        (Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) ℂ,
      x ∈ e.source ∧ ∃ c ∈ ({curveULift.a₁, curveULift.a₃} : Set (ULift.{0} Ring)),
        (∀ z ∈ e.source, e z = (Spec.preimage (z.val ≫ yOneι N)).hom c) ∧
          ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w := by
  -- `Spec ℂ × Y₁(N)` is the base change of `Y₁(N)` to `Spec ℂ`, as `Spec ℤ` is terminal
  have hP : IsPullback (prod.snd : Spec (.of ℂ) ⨯ yOne.{0} N ⟶ _) prod.fst
      (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring)) (Spec.algebraMap ℤ ℂ) := by
    rw [specZIsTerminal.hom_ext (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))
        (specZIsTerminal.from _),
      specZIsTerminal.hom_ext (Spec.algebraMap ℤ ℂ) (specZIsTerminal.from _)]
    exact (IsPullback.of_is_product (limit.isLimit _) specZIsTerminal).flip
  -- it is smooth of relative dimension one, as `N` is a unit of `ℂ`
  have : SmoothOfRelativeDimension 1 (prod.fst : Spec (.of ℂ) ⨯ yOne.{0} N ⟶ _) :=
    smoothOfRelativeDimension_one_prod_fst_yOne <|
      (Scheme.isInvertibleOn_iff_forall_residueField_ne_zero _ _).mp <|
        (Scheme.isInvertibleOn_Spec_iff _ _).mpr <|
          isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))
  obtain ⟨U, t, y, -, hy, hyt⟩ :=
    exists_sectionValue_snd_ne_zero one_ne_zero ((pointsBaseChangeHomeomorph (R := ℂ) hP).symm x)
  obtain ⟨c, hc, hyc⟩ := exists_tateCoordinate_snd_ne_zero hyt
  obtain ⟨e, hxe, he, han⟩ := exists_openPartialHomeomorph_sectionValue ⟨y, hy, hyc⟩
  refine ⟨(pointsBaseChangeHomeomorph hP).symm.transOpenPartialHomeomorph e, hxe, c, hc,
    fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · rw [Homeomorph.transOpenPartialHomeomorph_apply, Function.comp_apply,
      he ((pointsBaseChangeHomeomorph hP).symm z) hz,
      sectionValue_app_ΓSpecIso_inv, ← Category.assoc, ← pointsBaseChangeEquiv_apply_val hP,
      ← coe_pointsBaseChangeHomeomorph, Homeomorph.apply_symm_apply]
  · rw [Homeomorph.transOpenPartialHomeomorph_symm_apply, Homeomorph.symm_symm,
      coe_pointsBaseChangeHomeomorph]
    exact (han w hw).pointsBaseChangeEquiv hP

/-! ### The Riemann-surface structure -/

/-- **The Tate charts of `Y₁(N)(ℂ)`.** The atlas of the complex points of `Y₁(N)` consists of the
charts given by a Tate coordinate, `z ↦ a(z)` or `z ↦ b(z)`, whose inverse is an analytic family of
points; the chart at a point is one chosen by `exists_openPartialHomeomorph_tateCoordinate`. -/
noncomputable instance instChartedSpaceYOnePoints [NeZero N] :
    ChartedSpace ℂ (Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) where
  atlas := {e | ∃ c ∈ ({curveULift.a₁, curveULift.a₃} : Set (ULift.{0} Ring)),
    (∀ z ∈ e.source, e z = (Spec.preimage (z.val ≫ yOneι N)).hom c) ∧
      ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w}
  chartAt x := (exists_openPartialHomeomorph_tateCoordinate x).choose
  mem_chart_source x := (exists_openPartialHomeomorph_tateCoordinate x).choose_spec.left
  chart_mem_atlas x := (exists_openPartialHomeomorph_tateCoordinate x).choose_spec.right

/-- A chart of `Y₁(N)(ℂ)` belongs to the atlas exactly when it is a Tate coordinate whose inverse
is an analytic family of points. -/
theorem mem_atlas_yOnePoints_iff [NeZero N] {e : OpenPartialHomeomorph
    (Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) ℂ} :
    e ∈ atlas ℂ (Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) ↔
      ∃ c ∈ ({curveULift.a₁, curveULift.a₃} : Set (ULift.{0} Ring)),
        (∀ z ∈ e.source, e z = (Spec.preimage (z.val ≫ yOneι N)).hom c) ∧
          ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w :=
  Iff.rfl

-- On its source, a chart of the atlas is the value of a regular function on `Y₁(N)`.
private theorem exists_eq_sectionValue_of_mem_atlas [NeZero N] {e : OpenPartialHomeomorph
    (Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) ℂ}
    (he : e ∈ atlas ℂ (Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring)))) :
    ∃ s : Γ(yOne.{0} N, yOneι N ⁻¹ᵁ ⊤), ∀ z ∈ e.source, e z = z.val.sectionValue s := by
  obtain ⟨c, -, he, -⟩ := mem_atlas_yOnePoints_iff.mp he
  exact ⟨(yOneι N).app ⊤ ((Scheme.ΓSpecIso _).inv c), fun z hz ↦ by
    rw [he z hz, sectionValue_app_ΓSpecIso_inv]⟩

/-- **`Y₁(N)(ℂ)` is a Riemann surface.** The transition maps between the Tate charts are
holomorphic: a Tate coordinate is a regular function, whose values along the analytic inverse of a
chart are holomorphic. -/
instance instIsManifoldYOnePoints [NeZero N] :
    IsManifold 𝓘(ℂ) ω (Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ fun e e' he he' ↦ ?_
  obtain ⟨-, -, -, han⟩ := mem_atlas_yOnePoints_iff.mp he
  obtain ⟨s, hs⟩ := exists_eq_sectionValue_of_mem_atlas he'
  simp only [mfld_simps]
  refine DifferentiableOn.contDiffOn (fun w hw ↦ DifferentiableAt.differentiableWithinAt ?_)
    (e.symm.trans e').open_source
  refine (isAnalyticFamilyAt_iff.mp (han w hw.left) _ (by simp) s).differentiableAt
    |>.congr_of_eventuallyEq ?_
  filter_upwards [(e.symm.trans e').open_source.mem_nhds hw] with w' hw'
  exact hs _ hw'.right

/-- **Analytic families of points of `Y₁(N)(ℂ)` are holomorphic.** A family of complex points of
`Y₁(N)`, parametrised by a complex normed space and analytic at `w`, is holomorphic at `w` for the
Tate charts. -/
theorem _root_.TauCeti.SchemePointTopology.IsAnalyticFamilyAt.mdifferentiableAt [NeZero N]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {φ : P → Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))} {w : P}
    (hφ : IsAnalyticFamilyAt φ w) : MDifferentiableAt 𝓘(ℂ, P) 𝓘(ℂ) φ w := by
  obtain ⟨s, hs⟩ := exists_eq_sectionValue_of_mem_atlas (chart_mem_atlas ℂ (φ w))
  rw [mdifferentiableAt_iff_target, mdifferentiableAt_iff_differentiableAt]
  refine ⟨hφ.continuousAt, (isAnalyticFamilyAt_iff.mp hφ _ (by simp) s).differentiableAt
    |>.congr_of_eventuallyEq ?_⟩
  filter_upwards [hφ.continuousAt.preimage_mem_nhds
    ((chartAt ℂ (φ w)).open_source.mem_nhds (mem_chart_source ℂ (φ w)))] with w' hw'
  exact hs _ hw'

end TauCeti.AlgebraicGeometry.UniversalTate
