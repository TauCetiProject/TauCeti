/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Chart
import TauCeti.Topology.Algebra.PointTopology.Scheme.BaseChange

/-!
# Tate coordinates are analytic coordinates on `Y₁(N)(ℂ)`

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
-/

public section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TrivSqZeroExt

open scoped DualNumber

namespace TauCeti.AlgebraicGeometry.UniversalTate

open SchemePointTopology WeierstrassCurve.UniversalTate

variable {N : ℕ}

-- The value at a point `z` of the pull-back of `c ∈ ℤ[A, B][Δ⁻¹]` along `p ≫ yOneι N` is the image
-- of `c` under the ring homomorphism of `z ≫ p ≫ yOneι N`.
private theorem sectionValue_app_yOneι {R : CommRingCat.{0}} {X : Scheme.{0}} (z : Spec R ⟶ X)
    (p : X ⟶ yOne.{0} N) (c : ULift.{0} Ring) :
    z.sectionValue ((p ≫ yOneι N).app ⊤ ((Scheme.ΓSpecIso _).inv c)) =
      (Spec.preimage (z ≫ p ≫ yOneι N)).hom c := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (z ≫ p ≫ yOneι N)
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
    rw [← sectionValue_app_yOneι, ← sectionValue_app_yOneι, mapAlgHom_val (inlAlgHom ℂ ℂ ℂ),
      Scheme.Hom.sectionValue_specMap_comp _ _ (htop _), mapAlgHom_val,
      Scheme.Hom.sectionValue_specMap_comp _ _ (htop _)]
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
    ∃ c ∈ ({curveULift.a₁, curveULift.a₃} : Set (ULift.{0} Ring)),
      ∃ e : OpenPartialHomeomorph
          (Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) ℂ,
        x ∈ e.source ∧ (∀ z ∈ e.source, e z = (Spec.preimage (z.val ≫ yOneι N)).hom c) ∧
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
  refine ⟨c, hc, (pointsBaseChangeHomeomorph hP).symm.transOpenPartialHomeomorph e, hxe,
    fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · rw [Homeomorph.transOpenPartialHomeomorph_apply, Function.comp_apply,
      he ((pointsBaseChangeHomeomorph hP).symm z) hz,
      sectionValue_app_yOneι, ← Category.assoc, ← pointsBaseChangeEquiv_apply_val hP,
      ← coe_pointsBaseChangeHomeomorph, Homeomorph.apply_symm_apply]
  · rw [Homeomorph.transOpenPartialHomeomorph_symm_apply, Homeomorph.symm_symm,
      coe_pointsBaseChangeHomeomorph]
    exact (han w hw).pointsBaseChangeEquiv hP

end TauCeti.AlgebraicGeometry.UniversalTate
