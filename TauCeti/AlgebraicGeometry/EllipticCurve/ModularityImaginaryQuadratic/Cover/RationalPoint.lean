/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.ReflectionTwist
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import TauCeti.FieldTheory.FunctionField.ConstantExtension.QuadraticTwist
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equivariance
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.RingTheory.Valuation.Basic

/-!
# The rational point `(O, 1)` of an elliptic cyclic cover and of its reflection twist

Let `W` be an elliptic curve over a field `F`, let `R` be a rational point and `n` an integer, and
put `S = n • R`, assumed distinct from `-S`, `R` and `-R`. Let `f` be the normalized cover
function, so that `f (O) = 1` at the origin `O`, and let `L = F(W)(y)`, `y ^ m = f`, be the
function field of the cyclic cover `C_m`. Suppose that `m` is invertible in `F`.

Over the origin, `y` reduces to a root of `X ^ m - 1`, which is separable. By Kummer's theorem
(`TauCeti.Place.existsUnique_restrict_eq_and_valuation_sub_one_lt_one_of_pow_eq`) there is
exactly one place of `L` over `O` at which `y = 1`
(`WeierstrassCurve.Affine.coverOriginPlace`): the point `(O, 1)` of the cover. It is rational over
`F`, and the reflection `w(P, Y) = (-P, Y⁻¹)` fixes it, since `w` fixes `O` and `1⁻¹ = 1`.

A twist of `C_m` by the cocycle with values in `{1, w}` therefore keeps a rational point. In
particular the reflection twist `C_m^δ` of `WeierstrassCurve.Affine.coverReflectionTwist` has a
place of degree one over `F`
(`WeierstrassCurve.Affine.exists_degree_eq_one_of_algEquiv_coverReflectionTwist`).

## Main definitions

* `WeierstrassCurve.Affine.coverOriginPlace`: the point `(O, 1)` of the cover.

## Main results

* `WeierstrassCurve.Affine.eq_coverOriginPlace_iff`: the point `(O, 1)` is the only place over the
  origin at which `y = 1`.
* `WeierstrassCurve.Affine.degree_coverOriginPlace`: it is rational over `F`.
* `WeierstrassCurve.Affine.coverReflection_smul_coverOriginPlace`: the reflection fixes it.
* `WeierstrassCurve.Affine.exists_degree_eq_one_of_algEquiv_coverReflectionTwist`: the reflection
  twist has a rational point over `(O, 1)`.

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, Lemma 3.2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 3.3.7.
-/

public section

open TauCeti

open scoped IntermediateField TensorProduct

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F} [W.IsElliptic] [DecidableEq F]
  {L : Type*} [Field L] [Algebra W.FunctionField L] [Algebra F L]
  [IsScalarTower F W.FunctionField L] {n : ℤ} {R : W.Point} {m : ℕ} {y : L}
  (hgen : W.FunctionField⟮y⟯ = ⊤)
  (hy : y ^ m = algebraMap W.FunctionField L (W.coverFunction n R))
  (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R)

section OriginPlace

variable (hm : (m : F) ≠ 0)

include hgen hy hS hR hnegR hm in
/-- There is exactly one place of `L` over the origin at which `y = 1`. -/
private theorem existsUnique_coverOriginPlace [Algebra.IsIntegral W.FunctionField L] :
    ∃! P : Place F L, P.restrict F W.FunctionField = Place.infinity W ∧ P.valuation (y - 1) < 1 :=
  Place.existsUnique_restrict_eq_and_valuation_sub_one_lt_one_of_pow_eq W.isFunctionField _ hgen
    hy (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR) hm
    (W.valuation_coverFunction_sub_one_lt n R)

/-- **The point `(O, 1)` of the cyclic cover** `y ^ m = f`, for `m` invertible in `F`: the unique
place of `L` over the origin `O` of the curve at which `y = 1`
(`WeierstrassCurve.Affine.eq_coverOriginPlace_iff`). -/
noncomputable def coverOriginPlace : Place F L :=
  haveI := finiteDimensional_of_pow_eq_of_adjoin_eq_top
    (ne_zero_of_pow_eq_coverFunction hy hS hR hnegR) hy hgen
  (existsUnique_coverOriginPlace hgen hy hS hR hnegR hm).exists.choose

/-- The point `(O, 1)` lies over the origin of the curve. -/
@[simp]
theorem restrict_coverOriginPlace [Algebra.IsIntegral W.FunctionField L] :
    (coverOriginPlace hgen hy hS hR hnegR hm).restrict F W.FunctionField = Place.infinity W :=
  haveI := finiteDimensional_of_pow_eq_of_adjoin_eq_top
    (ne_zero_of_pow_eq_coverFunction hy hS hR hnegR) hy hgen
  (existsUnique_coverOriginPlace hgen hy hS hR hnegR hm).exists.choose_spec.1

/-- The generator takes the value `1` at the point `(O, 1)`. -/
theorem valuation_coverOriginPlace_sub_one_lt :
    (coverOriginPlace hgen hy hS hR hnegR hm).valuation (y - 1) < 1 :=
  haveI := finiteDimensional_of_pow_eq_of_adjoin_eq_top
    (ne_zero_of_pow_eq_coverFunction hy hS hR hnegR) hy hgen
  (existsUnique_coverOriginPlace hgen hy hS hR hnegR hm).exists.choose_spec.2

/-- **The point `(O, 1)` is the only place over the origin at which `y = 1`.** -/
theorem eq_coverOriginPlace_iff [Algebra.IsIntegral W.FunctionField L] (P : Place F L) :
    P = coverOriginPlace hgen hy hS hR hnegR hm ↔
      P.restrict F W.FunctionField = Place.infinity W ∧ P.valuation (y - 1) < 1 := by
  have hP := And.intro (restrict_coverOriginPlace hgen hy hS hR hnegR hm)
    (valuation_coverOriginPlace_sub_one_lt hgen hy hS hR hnegR hm)
  refine ⟨fun h ↦ h ▸ hP, fun h ↦ ?_⟩
  exact (existsUnique_coverOriginPlace hgen hy hS hR hnegR hm).unique h hP

/-- **The point `(O, 1)` is rational over `F`.** -/
@[simp]
theorem degree_coverOriginPlace : (coverOriginPlace hgen hy hS hR hnegR hm).degree = 1 := by
  have := finiteDimensional_of_pow_eq_of_adjoin_eq_top
    (ne_zero_of_pow_eq_coverFunction hy hS hR hnegR) hy hgen
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree F W.FunctionField,
    restrict_coverOriginPlace, Place.degree_infinity,
    Place.relativeDegree_eq_one_of_pow_eq_of_valuation_sub_one_lt_one W.isFunctionField hgen hy
      (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR) hm
      (W.valuation_coverFunction_sub_one_lt n R) (restrict_coverOriginPlace ..)
      (valuation_coverOriginPlace_sub_one_lt ..), one_mul]

/-- **The reflection fixes the point `(O, 1)`.** -/
@[simp]
theorem coverReflection_smul_coverOriginPlace :
    coverReflection hgen hy hS hR hnegR • coverOriginPlace hgen hy hS hR hnegR hm =
      coverOriginPlace hgen hy hS hR hnegR hm := by
  have := finiteDimensional_of_pow_eq_of_adjoin_eq_top
    (ne_zero_of_pow_eq_coverFunction hy hS hR hnegR) hy hgen
  have hw (z : L) : (coverReflection hgen hy hS hR hnegR).symm z =
      coverReflection hgen hy hS hR hnegR z := by
    rw [AlgEquiv.symm_apply_eq, ← AlgEquiv.mul_apply, coverReflection_mul_self, AlgEquiv.one_apply]
  -- The reflection acts on `F(W)` as negation, which fixes the origin, and inverts `y`.
  rw [eq_coverOriginPlace_iff, Place.restrict_smul_of_algebraMap_eq _ W.negFunctionFieldEquiv _
      (coverReflection_algebraMap hgen hy hS hR hnegR), restrict_coverOriginPlace,
    negFunctionFieldEquiv_smul_infinity, Place.valuation_smul, hw, map_sub, map_one,
    coverReflection_apply_gen]
  exact ⟨rfl, Valuation.map_inv_sub_one_lt_one _ (valuation_coverOriginPlace_sub_one_lt ..)⟩

end OriginPlace

section Twist

variable [NeZero m] {M : Type*} [Field M] [Algebra F M] {N : ℕ} {ξ : M}
  (hξ : IsPrimitiveRoot ξ N) (hN : 2 < N) (htrace : ξ + ξ⁻¹ ∈ Set.range (algebraMap F M))
  {E : Type*} [Field E] [Algebra F E]
  (e : E ≃ₐ[F] coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace)

include e in
/-- **The reflection twist has a rational point** (Le Hung, §3.2): for `m` invertible in `F`, every
model of the reflection twist has a place of degree one lying over the point `(O, 1)` of the
cover. A function `x` of the cover fixed by the reflection, viewed in the twist as `x ⊗ 1`, is
regular there exactly when it is regular at `(O, 1)`. -/
theorem exists_degree_eq_one_of_algEquiv_coverReflectionTwist [IsGalois F M]
    [FiniteDimensional F M] (hm : (m : F) ≠ 0) :
    ∃ P : Place F E, P.degree = 1 ∧
      ∀ (z : coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace) (x : L),
        (z : L ⊗[F] M) = x ⊗ₜ[F] 1 → (P.valuation (e.symm z) ≤ 1 ↔
          (coverOriginPlace hgen hy hS hR hnegR hm).valuation x ≤ 1) :=
  Place.exists_degree_eq_one_of_algEquiv_quadraticTwist _ _ _ e
    (isFunctionField_of_pow_eq_coverFunction hgen hy hS hR hnegR)
    (degree_coverOriginPlace hgen hy hS hR hnegR hm)
    (coverReflection_eq_kummerReflection hgen hy hS hR hnegR ▸
      coverReflection_smul_coverOriginPlace hgen hy hS hR hnegR hm)

end Twist

end WeierstrassCurve.Affine
