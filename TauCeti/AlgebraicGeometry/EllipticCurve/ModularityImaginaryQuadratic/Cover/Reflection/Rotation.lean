/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Morphisms

/-!
# The rotations of the reflection twist as descended automorphisms

Let `W` be an elliptic curve over a perfect field `F`, let `R` be a rational point and `n` an
integer, and put `S = n • R`, assumed distinct from `-S`, `R` and `-R`. Let `C_m : Y ^ m = f` be
the cyclic cover of `WeierstrassCurve.Affine.coverCurve`, for `m` invertible in `F`. Let `M / F` be
a finite Galois extension and `ξ` a primitive `N`-th root of unity of `M` with `N > 2`, `m ∣ N` and
`ξ + ξ⁻¹ ∈ F`, and let `C_m^δ` be the reflection twist of `C_m`
(`WeierstrassCurve.Affine.coverReflectionTwistCurve`), with its reflection `w'`.

Over `M`, the cover `C_m` carries the rotations `u_ζ(P, Y) = (P, ζ Y)` for the `m`-th roots of
unity `ζ` of `M` (`WeierstrassCurve.Affine.coverCurveBaseChangeRotation`). They are not defined
over `F` in general, but the twist `C_m^δ` has rotations `u'_ζ` over `F`
(`WeierstrassCurve.Affine.coverReflectionTwistCurveRotation`). This file shows that `u'_ζ` is the
descent of `u_ζ`: under the comparison `φ : C_m^δ ⊗ M ≅ C_m ⊗ M`, the base change of `u'_ζ` is
`φ⁻¹ ∘ u_ζ ∘ φ`. It also gives the dihedral relation in the form `w' ∘ u'_ζ = u'_ζ⁻¹ ∘ w'`. The
induced automorphisms of the Jacobian of `C_m^δ` are in
`TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Jacobian`.

## Main results

* `WeierstrassCurve.Affine.baseChangeMap_coverReflectionTwistCurveRotation`: over `M`, the rotation
  `u'_ζ` is `φ⁻¹ ∘ u_ζ ∘ φ`.
* `WeierstrassCurve.Affine.coverReflectionTwistCurveRotation_comp_coverReflectionTwistCurveReflection`:
  the dihedral relation between `u'_ζ` and `w'`.

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, Lemma 3.2.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry RegularProperCurveCat
open _root_.AlgebraicGeometry
open scoped IntermediateField TensorProduct

universe u

namespace WeierstrassCurve.Affine

variable {F : Type u} [Field F] {W : Affine F} [W.IsElliptic] [DecidableEq F]
  {L : Type u} [Field L] [Algebra W.FunctionField L] [Algebra F L]
  [IsScalarTower F W.FunctionField L] {n : ℤ} {R : W.Point} {m : ℕ} {y : L}
  (hgen : W.FunctionField⟮y⟯ = ⊤)
  (hy : y ^ m = algebraMap W.FunctionField L (W.coverFunction n R))
  (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R)
  [PerfectField F] [NeZero (m : F)] {M : Type u} [Field M] [Algebra F M] [FiniteDimensional F M]
  {N : ℕ} {ξ : M} (hξ : IsPrimitiveRoot ξ N) (hN : 2 < N)
  (htrace : ξ + ξ⁻¹ ∈ Set.range (algebraMap F M)) (hmN : m ∣ N)
  [IsGalois F M]

/-- **The rotation `u'_ζ` descends the rotation `u_ζ` of `C_m` over `M`**: the comparison
`φ : C_m^δ ⊗ M ≅ C_m ⊗ M` carries the base change of `u'_ζ` to `u_ζ`, that is,
`u'_ζ ⊗ M = φ⁻¹ ∘ u_ζ ∘ φ`. -/
theorem baseChangeMap_coverReflectionTwistCurveRotation (ζ : rootsOfUnity m M) :
    baseChangeMap M (coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ) =
      (coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN htrace).hom ≫
        coverCurveBaseChangeRotation hgen hy hS hR hnegR ζ ≫
          (coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN htrace).inv := by
  have : NeZero m := .of_neZero_natCast F
  rw [← Iso.inv_comp_eq]
  refine hom_ext (baseChange_hom_ext_of_functionFieldMap (by simp only [comp_over]) fun z ↦ ?_)
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul a c =>
    -- `coverTwistRotation` is by definition the restriction of the rotation of `L ⊗[F] M`.
    have hrot (x : coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace) :
        (coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ x : L ⊗[F] M) =
          kummerRotationBaseChange F hy hgen
            (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR) ζ x :=
      coe_kummerTwistRotation_apply ..
    have hu :=
      coverReflectionTwistCurveFunctionFieldEquiv_functionFieldMap_coverReflectionTwistCurveRotation
        hgen hy hS hR hnegR hξ hN htrace hmN ζ a
    simp only [comp_hom, Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply,
      functionFieldMap_baseChangeMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Scheme.Hom.functionFieldAlgHom_apply,
      functionFieldMap_coverReflectionTwistCurveBaseChangeIso_inv,
      functionFieldMap_coverCurveBaseChangeRotation, AlgEquiv.apply_symm_apply, map_mul, hu, hrot,
      kummerRotationBaseChange_one_tmul]

/-- **The dihedral relation**: the reflection `w'` of `C_m^δ` conjugates the rotation `u'_ζ` to
`u'_ζ⁻¹`. -/
@[reassoc]
theorem coverReflectionTwistCurveRotation_comp_coverReflectionTwistCurveReflection
    (ζ : rootsOfUnity m M) :
    coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ ≫
        coverReflectionTwistCurveReflection hgen hy hS hR hnegR hξ hN htrace =
      coverReflectionTwistCurveReflection hgen hy hS hR hnegR hξ hN htrace ≫
        coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ⁻¹ := by
  rw [← coverReflectionTwistCurveReflection_comp_rotation_comp_reflection (ζ := ζ),
    quadraticTwistInvolution_comp_self_assoc]

end WeierstrassCurve.Affine
