/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Torsion points of `Pic⁰` over a field with a rational point

Let `f : X ⟶ S` be a smooth proper geometrically connected family of curves whose degree-zero
Picard component `Pic⁰_{X/S}` is represented by the group scheme `picardComponent f 0`, and let
`g : Spec k ⟶ S` be a point with values in a field `k` whose fibre `X_k = Spec k ×_S X` has a
`k`-rational point. For every nonzero integer `n`, the `n`-torsion of the group of
`k`-points of `Pic⁰_{X/S}`, the morphisms `Spec k ⟶ picardComponent f 0` over `S`, is the
`n`-torsion `Pic(X_k)[n]` of the Picard group of the curve `X_k`
(`TauCeti.AlgebraicGeometry.picardComponentZeroTorsionMulEquivOfSection`).

A `k`-point of `Pic⁰_{X/S}` is a section of the relative Picard fppf sheaf over `g` of degree zero
on the geometric fibres. With a rational point on `X_k` these sections are the line-bundle classes
on `X_k` (`TauCeti.AlgebraicGeometry.relativePicardFppfSheafObjMulEquivOfSection`), so the
`k`-points of `Pic⁰_{X/S}` form a subgroup of `Pic(X_k)`; it contains `Pic(X_k)[n]`, since a
torsion class has degree zero
(`TauCeti.AlgebraicGeometry.mem_relativePicardDegreeZeroSubfunctor_obj_of_zpow_eq_one`).

This is how the torsion points of a representing group scheme, which a Galois extension makes
rational, become torsion line bundles on the curve, as in the proof of the semistable reduction
theorem. Without the rational point the comparison fails: `k`-points of `Pic⁰_{X/S}` need not be
classes of line bundles on `X_k`.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
* The Stacks Project, [Tag 0CDN](https://stacks.math.columbia.edu/tag/0CDN).
-/

public section

open CategoryTheory Limits Opposite MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] [HasPicardComponent f 0]

/-- The points of `Pic⁰_{X/S}` over `T`, as sections of the relative Picard fppf sheaf over `T`
written multiplicatively. -/
private def picardComponentZeroToFppfSheaf (T : Over S) :
    (T ⟶ picardComponent f 0) →* Multiplicative ((relativePicardFppfSheaf f).obj.obj (op T)) where
  toFun φ := Multiplicative.ofAdd ((picardComponentRepresentableBy f 0).homEquiv φ).val
  map_one' := congrArg Multiplicative.ofAdd (picardComponentRepresentableBy_homEquiv_one_val f T)
  map_mul' _ _ :=
    congrArg Multiplicative.ofAdd (picardComponentRepresentableBy_homEquiv_mul_val f _ _)

variable {k : Type u} [Field k] (g : Spec (.of k) ⟶ S)
  (σ : Spec (.of k) ⟶ pullback g f) (hσ : σ ≫ pullback.fst g f = 𝟙 _)

omit [IsProper f] [HasPicardComponent f 0] in
/-- The fibre `X_k` is integral: `f` is smooth and geometrically connected, hence geometrically
integral. -/
private instance isIntegral_pullback : IsIntegral (pullback g f) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  exact GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst g f)

/-- The `k`-points of `Pic⁰_{X/S}` as line-bundle classes on the fibre `X_k`, which has the
rational point `σ`. -/
private def picardComponentZeroToLineBundleClass :
    (Over.mk g ⟶ picardComponent f 0) →* LineBundleClass (pullback g f) :=
  (relativePicardFppfSheafObjMulEquivOfSection f g σ hσ).toMonoidHom.comp
    (picardComponentZeroToFppfSheaf f (Over.mk g))

private lemma picardComponentZeroToLineBundleClass_injective :
    Function.Injective (picardComponentZeroToLineBundleClass f g σ hσ) := fun _ _ h ↦
  (picardComponentRepresentableBy f 0).homEquiv.injective
    (Subtype.ext (Multiplicative.ofAdd.injective
      ((relativePicardFppfSheafObjMulEquivOfSection f g σ hσ).injective h)))

/-- **Torsion points of `Pic⁰` over a field with a rational point are torsion line bundles.** Let
`f : X ⟶ S` be a smooth proper geometrically connected family of curves whose `Pic⁰_{X/S}` is
represented by `picardComponent f 0`, and `g : Spec k ⟶ S` a point with values in a field whose
fibre `X_k` is integral with a `k`-rational point `σ`. For every nonzero integer `n`, the
`n`-torsion of the group of `k`-points of `Pic⁰_{X/S}` is the `n`-torsion of `Pic(X_k)`. A point
goes to the line-bundle class of the section of the Picard sheaf that it represents
(`relativePicardToFppfSheaf_app_mk_picardComponentZeroTorsionMulEquivOfSection`). -/
def picardComponentZeroTorsionMulEquivOfSection {n : ℤ} (hn : n ≠ 0) :
    (zpowGroupHom n : (Over.mk g ⟶ picardComponent f 0) →* _).ker ≃*
      (zpowGroupHom n : LineBundleClass (pullback g f) →* _).ker :=
  MulEquiv.ofBijective
    (((picardComponentZeroToLineBundleClass f g σ hσ).comp (Subgroup.subtype _)).codRestrict _
      fun φ ↦ by
        rw [MonoidHom.mem_ker, zpowGroupHom_apply, MonoidHom.comp_apply, ← map_zpow,
          ← zpowGroupHom_apply, Subgroup.coe_subtype, MonoidHom.mem_ker.mp φ.prop, map_one])
    ⟨fun _ _ h ↦ Subtype.ext (picardComponentZeroToLineBundleClass_injective f g σ hσ
      (congrArg Subtype.val h)), fun a ↦ by
      -- A torsion class has degree zero, so its section of the Picard sheaf is a point of `Pic⁰`.
      have ha : (QuotientGroup.mk (a : LineBundleClass (pullback g f)) :
          (relativePicardPresheaf f).obj (op (Over.mk g))) ^ n = 1 := by
        rw [← QuotientGroup.mk_zpow, ← zpowGroupHom_apply, MonoidHom.mem_ker.mp a.prop,
          QuotientGroup.mk_one]
      have hmem := (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff f
        (d := 0) (T := op (Over.mk g)) (a : LineBundleClass (pullback g f))).2
        ((mem_relativePicardDegreeZeroSubfunctor_obj_iff f).1
          (mem_relativePicardDegreeZeroSubfunctor_obj_of_zpow_eq_one f hn ha))
      let φ := (picardComponentRepresentableBy f 0).homEquiv.symm ⟨_, hmem⟩
      have hφ : picardComponentZeroToLineBundleClass f g σ hσ φ = a := by
        refine ((relativePicardFppfSheafObjMulEquivOfSection f g σ hσ).eq_symm_apply).1 ?_
        rw [relativePicardFppfSheafObjMulEquivOfSection_symm_apply]
        exact congrArg (fun x ↦ Multiplicative.ofAdd (Subtype.val x))
          ((picardComponentRepresentableBy f 0).homEquiv.apply_symm_apply _)
      refine ⟨⟨φ, ?_⟩, Subtype.ext hφ⟩
      -- `φ` is torsion, since its image `a` is and the comparison is injective.
      refine MonoidHom.mem_ker.mpr (picardComponentZeroToLineBundleClass_injective f g σ hσ ?_)
      rw [zpowGroupHom_apply, map_zpow, hφ, map_one, ← zpowGroupHom_apply,
        MonoidHom.mem_ker.mp a.prop]⟩

/-- `picardComponentZeroTorsionMulEquivOfSection` sends a torsion point of `Pic⁰_{X/S}` to a
line-bundle class on `X_k` whose section of the Picard sheaf is the one the point represents. -/
@[simp]
lemma relativePicardToFppfSheaf_app_mk_picardComponentZeroTorsionMulEquivOfSection {n : ℤ}
    (hn : n ≠ 0) (φ : (zpowGroupHom n : (Over.mk g ⟶ picardComponent f 0) →* _).ker) :
    (relativePicardToFppfSheaf f).app (op (Over.mk g)) (relativePicardAddPresheafMk f
        (op (Over.mk g)) (picardComponentZeroTorsionMulEquivOfSection f g σ hσ hn φ :
          LineBundleClass (pullback g f))) =
      ((picardComponentRepresentableBy f 0).homEquiv φ).val := by
  refine Multiplicative.ofAdd.injective ?_
  rw [← relativePicardFppfSheafObjMulEquivOfSection_symm_apply f g σ hσ,
    MulEquiv.symm_apply_eq]
  -- The equivalence is defined as this composite on underlying points.
  rfl

-- Not `@[simp]`, like the other `(picardComponentRepresentableBy f d).homEquiv` lemmas in
-- `ComponentTorsor/Basic.lean`: `simp` rewrites the type of the sections of `Pic⁰_{X/S}` by
-- `Subfunctor.toFunctor_obj` and `Functor.comp_obj`, after which the left-hand side no longer
-- matches (the `simpNF` linter rejects the attribute).
/-- The torsion point of `Pic⁰_{X/S}` corresponding to an `n`-torsion line bundle on `X_k` under
`picardComponentZeroTorsionMulEquivOfSection` represents its class in the Picard sheaf. -/
lemma picardComponentRepresentableBy_homEquiv_picardComponentZeroTorsionMulEquivOfSection_symm_val
    {n : ℤ} (hn : n ≠ 0) (a : (zpowGroupHom n : LineBundleClass (pullback g f) →* _).ker) :
    ((picardComponentRepresentableBy f 0).homEquiv
        ((picardComponentZeroTorsionMulEquivOfSection f g σ hσ hn).symm a)).val =
      (relativePicardToFppfSheaf f).app (op (Over.mk g))
        (relativePicardAddPresheafMk f (op (Over.mk g)) (a : LineBundleClass (pullback g f))) := by
  rw [← relativePicardToFppfSheaf_app_mk_picardComponentZeroTorsionMulEquivOfSection f g σ hσ hn,
    MulEquiv.apply_symm_apply]

end

end TauCeti.AlgebraicGeometry
