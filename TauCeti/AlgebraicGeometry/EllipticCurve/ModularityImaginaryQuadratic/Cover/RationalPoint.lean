/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Quotient
public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.ReflectionTwist
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import TauCeti.FieldTheory.FunctionField.ConstantExtension.QuadraticTwist
import TauCeti.FieldTheory.FunctionField.Different.Radical
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equivariance
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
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

A twist of `C_m` by a cocycle of a finite Galois extension with values in `{1, w}` therefore keeps
a rational point. In particular, when the extension `M / F` defining it is finite Galois, the
reflection twist `C_m^δ` of `WeierstrassCurve.Affine.coverReflectionTwist` has exactly one place
over the point `(O, 1)` of the cover (`WeierstrassCurve.Affine.coverReflectionTwistOriginPlace`),
and it has degree one over `F`.

These points are compatible with the maps between the curves. For `d ∣ m` the quotient map
`(P, Y) ↦ (P, Y ^ (m / d))` sends the point `(O, 1)` of `C_m` to that of `C_d`, and likewise for
the twists. The projection `(P, Y) ↦ P` sends the point `(O, 1)` of `C_m^δ` to the origin of the
twisted curve `B^δ`, and is unramified there. A map of curves is expressed by an algebra structure
on the function fields, and the image of a place by its restriction.

## Main definitions

* `WeierstrassCurve.Affine.coverOriginPlace`: the point `(O, 1)` of the cover.
* `WeierstrassCurve.Affine.coverReflectionTwistOriginPlace`: the point `(O, 1)` of the reflection
  twist.

## Main results

* `WeierstrassCurve.Affine.eq_coverOriginPlace_iff`: the point `(O, 1)` is the only place over the
  origin at which `y = 1`.
* `WeierstrassCurve.Affine.degree_coverOriginPlace`: it is rational over `F`.
* `WeierstrassCurve.Affine.coverReflection_smul_coverOriginPlace`: the reflection fixes it.
* `WeierstrassCurve.Affine.degree_coverReflectionTwistOriginPlace`: the reflection twist has a
  rational point, namely `(O, 1)`.
* `WeierstrassCurve.Affine.eq_coverReflectionTwistOriginPlace_iff`: it is the only place of the
  twist lying over the point `(O, 1)` of the cover.
* `WeierstrassCurve.Affine.restrict_coverOriginPlace_of_algebraMap_eq_coverQuotient` and
  `WeierstrassCurve.Affine.restrict_coverReflectionTwistOriginPlace_of_algebraMap_eq_coverTwistQuotient`:
  the quotient maps between the covers, and between their reflection twists, send `(O, 1)` to
  `(O, 1)`.
* `WeierstrassCurve.Affine.restrict_coverReflectionTwistOriginPlace_of_algebraMap_eq_coverTwistBase`:
  the projection to the twisted curve sends `(O, 1)` to the origin.
* `WeierstrassCurve.Affine.ramificationIdx_coverOriginPlace` and
  `WeierstrassCurve.Affine.ramificationIdx_coverReflectionTwistOriginPlace`: the cover and its
  twist are unramified there over the curve and the twisted curve.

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
  haveI := finiteDimensional_of_pow_eq_coverFunction hgen hy hS hR hnegR
  (existsUnique_coverOriginPlace hgen hy hS hR hnegR hm).choose

/-- The point `(O, 1)` lies over the origin of the curve. -/
@[simp]
theorem restrict_coverOriginPlace [Algebra.IsIntegral W.FunctionField L] :
    (coverOriginPlace hgen hy hS hR hnegR hm).restrict F W.FunctionField = Place.infinity W :=
  (existsUnique_coverOriginPlace hgen hy hS hR hnegR hm).choose_spec.1.1

/-- The generator takes the value `1` at the point `(O, 1)`. -/
theorem valuation_coverOriginPlace_sub_one_lt :
    (coverOriginPlace hgen hy hS hR hnegR hm).valuation (y - 1) < 1 :=
  haveI := finiteDimensional_of_pow_eq_coverFunction hgen hy hS hR hnegR
  (existsUnique_coverOriginPlace hgen hy hS hR hnegR hm).choose_spec.1.2

/-- **The point `(O, 1)` is the only place over the origin at which `y = 1`.** -/
theorem eq_coverOriginPlace_iff [Algebra.IsIntegral W.FunctionField L] (P : Place F L) :
    P = coverOriginPlace hgen hy hS hR hnegR hm ↔
      P.restrict F W.FunctionField = Place.infinity W ∧ P.valuation (y - 1) < 1 :=
  eq_comm.trans (existsUnique_coverOriginPlace hgen hy hS hR hnegR hm).choose_eq_iff

/-- **The point `(O, 1)` is rational over `F`.** -/
@[simp]
theorem degree_coverOriginPlace : (coverOriginPlace hgen hy hS hR hnegR hm).degree = 1 := by
  have := finiteDimensional_of_pow_eq_coverFunction hgen hy hS hR hnegR
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree F W.FunctionField,
    restrict_coverOriginPlace, Place.degree_infinity,
    Place.relativeDegree_eq_one_of_pow_eq_of_valuation_sub_one_lt_one W.isFunctionField hgen hy hm
      (valuation_coverOriginPlace_sub_one_lt ..), one_mul]

/-- **The reflection fixes the point `(O, 1)`.** -/
@[simp]
theorem coverReflection_smul_coverOriginPlace :
    coverReflection hgen hy hS hR hnegR • coverOriginPlace hgen hy hS hR hnegR hm =
      coverOriginPlace hgen hy hS hR hnegR hm := by
  have := finiteDimensional_of_pow_eq_coverFunction hgen hy hS hR hnegR
  have hw (z : L) : (coverReflection hgen hy hS hR hnegR).symm z =
      coverReflection hgen hy hS hR hnegR z := by
    rw [AlgEquiv.symm_apply_eq, ← AlgEquiv.mul_apply, coverReflection_mul_self, AlgEquiv.one_apply]
  -- The reflection acts on `F(W)` as negation, which fixes the origin, and inverts `y`.
  rw [eq_coverOriginPlace_iff, Place.restrict_smul_of_algebraMap_eq _ W.negFunctionFieldEquiv _
      (coverReflection_algebraMap hgen hy hS hR hnegR), restrict_coverOriginPlace,
    negFunctionFieldEquiv_smul_infinity, Place.valuation_smul, hw, map_sub, map_one,
    coverReflection_apply_gen]
  exact ⟨rfl, Valuation.map_inv_sub_one_lt_one _ (valuation_coverOriginPlace_sub_one_lt ..)⟩

/-- **The cover is unramified over the curve at the point `(O, 1)`.** -/
@[simp]
theorem ramificationIdx_coverOriginPlace :
    (coverOriginPlace hgen hy hS hR hnegR hm).ramificationIdx W.FunctionField = 1 := by
  have := finiteDimensional_of_pow_eq_coverFunction hgen hy hS hR hnegR
  have hmF : (m : W.FunctionField) ≠ 0 := by
    rwa [← map_natCast (algebraMap F W.FunctionField), ne_eq, map_eq_zero]
  have := isSeparable_of_pow_eq_of_adjoin_eq_top hmF hy hgen
  refine Place.ramificationIdx_eq_one_of_pow_eq_of_dvd_ord F W.FunctionField hgen hy hm ?_
  -- The cover function takes the value `1` at the origin, so it has order `0` there.
  rw [restrict_coverOriginPlace, Place.ord_eq_zero_of_valuation_sub_algebraMap_lt_one _ 1
    (by simpa using W.valuation_coverFunction_sub_one_lt n R)]
  exact dvd_zero _

/-- **The quotient maps between the covers send `(O, 1)` to `(O, 1)`.** Let `d ∣ m`, and view the
function field `L` of the cover `Y ^ m = f` as an extension of the function field `L'` of the cover
`Y ^ d = f` through the quotient map `(P, Y) ↦ (P, Y ^ (m / d))`. Then the point `(O, 1)` of the
first cover lies over the point `(O, 1)` of the second. -/
theorem restrict_coverOriginPlace_of_algebraMap_eq_coverQuotient {L' : Type*} [Field L']
    [Algebra W.FunctionField L'] [Algebra F L'] [IsScalarTower F W.FunctionField L'] {d : ℕ}
    {z : L'} (hgen' : W.FunctionField⟮z⟯ = ⊤)
    (hz : z ^ d = algebraMap W.FunctionField L' (W.coverFunction n R))
    (hdm : d ∣ m) [Algebra L' L] [IsScalarTower F L' L] [Algebra.IsIntegral L' L]
    (hq : ∀ x, algebraMap L' L x = coverQuotient hgen' hz hy hS hR hnegR hdm x) :
    (coverOriginPlace hgen hy hS hR hnegR hm).restrict F L' =
      coverOriginPlace hgen' hz hS hR hnegR
        (ne_zero_of_dvd_ne_zero hm (Nat.cast_dvd_cast hdm)) := by
  have := finiteDimensional_of_pow_eq_coverFunction hgen hy hS hR hnegR
  have := finiteDimensional_of_pow_eq_coverFunction hgen' hz hS hR hnegR
  have : IsScalarTower W.FunctionField L' L := .of_algebraMap_eq fun x ↦ by
    rw [hq, AlgHom.commutes]
  rw [eq_coverOriginPlace_iff, Place.restrict_restrict, restrict_coverOriginPlace]
  refine ⟨rfl, ?_⟩
  rw [← Valuation.HasExtension.val_map_lt_one_iff _
      (coverOriginPlace hgen hy hS hR hnegR hm).valuation, map_sub, map_one, hq,
    coverQuotient_apply_gen]
  exact Valuation.map_pow_sub_one_lt_one _ (valuation_coverOriginPlace_sub_one_lt ..) _

end OriginPlace

section Twist

variable [NeZero m] {M : Type*} [Field M] [Algebra F M] {N : ℕ} {ξ : M}
  (hξ : IsPrimitiveRoot ξ N) (hN : 2 < N) (htrace : ξ + ξ⁻¹ ∈ Set.range (algebraMap F M))
  {E : Type*} [Field E] [Algebra F E]
  (e : E ≃ₐ[F] coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace)

section OriginPlace

variable [IsGalois F M] [FiniteDimensional F M] (hm : (m : F) ≠ 0)

/-- The descent of the point `(O, 1)` of the cover to the reflection twist. -/
private theorem exists_coverReflectionTwistOriginPlace :
    ∃ Q : Place F E, Q.degree = 1 ∧ ∀ P : Place F E, P = Q ↔
      ∀ (z : coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace) (x : L),
        (z : L ⊗[F] M) = x ⊗ₜ[F] 1 → (P.valuation (e.symm z) ≤ 1 ↔
          (coverOriginPlace hgen hy hS hR hnegR hm).valuation x ≤ 1) :=
  AlgEquiv.exists_degree_eq_one_of_algEquiv_quadraticTwist _ _ _ e
    (isFunctionField_of_pow_eq_coverFunction hgen hy hS hR hnegR)
    (degree_coverOriginPlace hgen hy hS hR hnegR hm)
    (coverReflection_eq_kummerReflection hgen hy hS hR hnegR ▸
      coverReflection_smul_coverOriginPlace hgen hy hS hR hnegR hm)

/-- **The point `(O, 1)` of the reflection twist**, for `m` invertible in `F` and `M / F` finite
Galois: the unique place of a model `E` of the twist over the point `(O, 1)` of the cover
(`WeierstrassCurve.Affine.eq_coverReflectionTwistOriginPlace_iff`). -/
noncomputable def coverReflectionTwistOriginPlace : Place F E :=
  (exists_coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm).choose

/-- **The reflection twist has a rational point** (Le Hung, §3.2): for `m` invertible in `F` and
`M / F` finite Galois, the point `(O, 1)` of the twist is rational over `F`. -/
@[simp]
theorem degree_coverReflectionTwistOriginPlace :
    (coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm).degree = 1 :=
  (exists_coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm).choose_spec.1

/-- **The point `(O, 1)` of the reflection twist lies over the point `(O, 1)` of the cover**, and
is the only place that does: a function `x` of the cover fixed by the reflection, viewed in the
twist as `x ⊗ 1`, is regular there exactly when it is regular at `(O, 1)`. -/
theorem eq_coverReflectionTwistOriginPlace_iff (P : Place F E) :
    P = coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm ↔
      ∀ (z : coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace) (x : L),
        (z : L ⊗[F] M) = x ⊗ₜ[F] 1 → (P.valuation (e.symm z) ≤ 1 ↔
          (coverOriginPlace hgen hy hS hR hnegR hm).valuation x ≤ 1) :=
  (exists_coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm).choose_spec.2 P

/-- **Orders at the point `(O, 1)` of the twist.** A function `x` of the cover fixed by the
reflection, viewed in the twist as `x ⊗ 1`, has the same order at the point `(O, 1)` of the twist
as at the point `(O, 1)` of the cover. -/
theorem ord_coverReflectionTwistOriginPlace_symm_apply
    {z : coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace} {x : L}
    (hz : (z : L ⊗[F] M) = x ⊗ₜ[F] 1) :
    (coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm).ord (e.symm z) =
      (coverOriginPlace hgen hy hS hR hnegR hm).ord x :=
  AlgEquiv.ord_symm_eq_ord_of_algEquiv_quadraticTwist _ _ _ e
    (isFunctionField_of_pow_eq_coverFunction hgen hy hS hR hnegR)
    (isIntegrallyClosedIn_of_pow_eq_coverFunction hgen hy hm hS hR hnegR)
    ((eq_coverReflectionTwistOriginPlace_iff hgen hy hS hR hnegR hξ hN htrace e hm _).1 rfl) hz

/-- **The quotient maps between the reflection twists send `(O, 1)` to `(O, 1)`** (Le Hung, §3.2).
Let `d ∣ m`, and view a model `E` of the twist `C_m^δ` as an extension of a model `E'` of the twist
`C_d^δ` through the quotient map `C_m^δ → C_d^δ`. Then the rational point `(O, 1)` of `C_m^δ` lies
over the rational point `(O, 1)` of `C_d^δ`. -/
theorem restrict_coverReflectionTwistOriginPlace_of_algebraMap_eq_coverTwistQuotient
    {L' : Type*} [Field L'] [Algebra W.FunctionField L'] [Algebra F L']
    [IsScalarTower F W.FunctionField L'] {d : ℕ} [NeZero d] {y' : L'}
    (hgen' : W.FunctionField⟮y'⟯ = ⊤)
    (hy' : y' ^ d = algebraMap W.FunctionField L' (W.coverFunction n R))
    (hdm : d ∣ m) {E' : Type*} [Field E'] [Algebra F E']
    (e' : E' ≃ₐ[F] coverReflectionTwist hgen' hy' hS hR hnegR hξ hN htrace)
    [Algebra E' E] [IsScalarTower F E' E] [Algebra.IsIntegral E' E]
    (hq : ∀ x, e (algebraMap E' E x) =
      coverTwistQuotient hgen hy hS hR hnegR hξ hN htrace hgen' hy' hdm (e' x)) :
    (coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm).restrict F E' =
      coverReflectionTwistOriginPlace hgen' hy' hS hR hnegR hξ hN htrace e'
        (ne_zero_of_dvd_ne_zero hm (Nat.cast_dvd_cast hdm)) := by
  -- View `L` as an extension of `L'` through the quotient map of the covers.
  let q : L' →ₐ[W.FunctionField] L := coverQuotient hgen' hy' hy hS hR hnegR hdm
  let _ : Algebra L' L := q.toRingHom.toAlgebra
  have hqL (x : L') : algebraMap L' L x = q x := rfl
  have : IsScalarTower W.FunctionField L' L := .of_algebraMap_eq fun x ↦ (q.commutes x).symm
  have : IsScalarTower F L' L := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply F W.FunctionField L',
      ← IsScalarTower.algebraMap_apply W.FunctionField L' L, ← IsScalarTower.algebraMap_apply]
  have := finiteDimensional_of_pow_eq_coverFunction hgen hy hS hR hnegR
  have : FiniteDimensional L' L := .of_restrictScalars_finite W.FunctionField L' L
  rw [eq_coverReflectionTwistOriginPlace_iff]
  intro z x hz
  -- The quotient map sends `x ⊗ 1` to `q x ⊗ 1`, and `q` sends `(O, 1)` to `(O, 1)`.
  have hz' : (e (algebraMap E' E (e'.symm z)) : L ⊗[F] M) = q x ⊗ₜ[F] 1 := by
    rw [hq, e'.apply_symm_apply]
    refine (coe_kummerTwistQuotient_apply ..).trans ?_
    rw [hz, Algebra.TensorProduct.map_tmul, map_one, AlgHom.restrictScalars_apply,
      (eq_coverQuotient_iff hgen' hy' hy hS hR hnegR hdm _).2 (kummerQuotient_apply_gen ..)]
  rw [← restrict_coverOriginPlace_of_algebraMap_eq_coverQuotient hgen hy hS hR hnegR hm hgen' hy'
      hdm hqL,
    ← Valuation.HasExtension.val_map_le_one_iff (Place.valuation (Place.restrict F E' _))
      (coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm).valuation,
    ← Valuation.HasExtension.val_map_le_one_iff (Place.valuation (Place.restrict F L' _))
      (coverOriginPlace hgen hy hS hR hnegR hm).valuation, hqL,
    ← (eq_coverReflectionTwistOriginPlace_iff hgen hy hS hR hnegR hξ hN htrace e hm _).1 rfl _ _
      hz', e.symm_apply_apply]

section Base

variable {t : F} (ht : algebraMap F M t = ξ + ξ⁻¹)
  [Algebra (W.quadraticTwistOf t 1).toAffine.FunctionField E]
  (hB : ∀ f, e (algebraMap _ E f) = coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht f)

include hB in
/-- The `x`-coordinate of the twisted curve has a pole of order two at the point `(O, 1)` of the
reflection twist. -/
theorem ord_coverReflectionTwistOriginPlace_genericX :
    (coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm).ord
      (algebraMap _ E (genericX (W.quadraticTwistOf t 1))) = -2 := by
  have := finiteDimensional_of_pow_eq_coverFunction hgen hy hS hR hnegR
  -- It is the function `D x` of the cover, for the constant `D = t ^ 2 - 4`.
  have hz : (e (algebraMap _ E (genericX (W.quadraticTwistOf t 1))) : L ⊗[F] M) =
      algebraMap W.FunctionField L (algebraMap F _ (t ^ 2 - 4) * W.genericX) ⊗ₜ[F] 1 := by
    rw [hB, coe_coverTwistBase_genericX, map_mul, ← IsScalarTower.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hx : genericX (W.quadraticTwistOf t 1) ≠ 0 := by
    simpa using genericX_ne_algebraMap (W.quadraticTwistOf t 1).toAffine 0
  have hDx : algebraMap F W.FunctionField (t ^ 2 - 4) * W.genericX ≠ 0 := fun h ↦ hx <| by
    rwa [h, map_zero, TensorProduct.zero_tmul, ZeroMemClass.coe_eq_zero, map_eq_zero,
      map_eq_zero] at hz
  rw [← e.symm_apply_apply (algebraMap _ E _),
    ord_coverReflectionTwistOriginPlace_symm_apply hgen hy hS hR hnegR hξ hN htrace e hm hz,
    Place.ord_algebraMap_restrict F W.FunctionField, ramificationIdx_coverOriginPlace,
    restrict_coverOriginPlace, Place.ord_mul _ (left_ne_zero_of_mul hDx)
      (right_ne_zero_of_mul hDx), Place.ord_algebraMap]
  simpa using Place.ord_infinity_genericX_sub_algebraMap W 0

variable [IsScalarTower F (W.quadraticTwistOf t 1).toAffine.FunctionField E]
  [Algebra.IsIntegral (W.quadraticTwistOf t 1).toAffine.FunctionField E]

include hB in
/-- **The point `(O, 1)` of the reflection twist lies over the origin of the twisted curve**
(Le Hung, §3.2): the projection `C_m^δ → B^δ` sends the rational point `(O, 1)` to the origin. Here
a model `E` of the twist is viewed as an extension of the function field of `B^δ`, the curve
`W.quadraticTwistOf t 1`, through the projection. -/
theorem restrict_coverReflectionTwistOriginPlace_of_algebraMap_eq_coverTwistBase :
    (coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm).restrict F
      (W.quadraticTwistOf t 1).toAffine.FunctionField =
        Place.infinity (W.quadraticTwistOf t 1).toAffine := by
  by_contra h
  -- Away from the origin the `x`-coordinate is regular, but it has a pole at `(O, 1)`.
  have hX := Place.valuation_algebraMap_le_one_of_ne_infinity h
    (CoordinateRing.mk _ (Polynomial.C Polynomial.X))
  rw [← genericX_def, ← Valuation.HasExtension.val_map_le_one_iff _
      (coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm).valuation,
    ← Place.mem_integers_iff, Place.mem_integers_iff_ord_nonneg,
    ord_coverReflectionTwistOriginPlace_genericX hgen hy hS hR hnegR hξ hN htrace e hm ht hB] at hX
  omega

omit [IsScalarTower F (W.quadraticTwistOf t 1).toAffine.FunctionField E]
  [Algebra.IsIntegral (W.quadraticTwistOf t 1).toAffine.FunctionField E] in
include hB in
/-- **The reflection twist is unramified over the twisted curve at the point `(O, 1)`.** -/
theorem ramificationIdx_coverReflectionTwistOriginPlace :
    (coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm).ramificationIdx
      (W.quadraticTwistOf t 1).toAffine.FunctionField = 1 := by
  have : IsScalarTower F (W.quadraticTwistOf t 1).toAffine.FunctionField E :=
    .of_algebraMap_eq fun c ↦ e.injective (by rw [hB, AlgHom.commutes, AlgEquiv.commutes])
  -- Both are function fields over `F`, so the extension is algebraic.
  have := (W.quadraticTwistOf t 1).toAffine.isFunctionField.isAlgebraic_of_isFunctionField
    (isFunctionField_of_algEquiv_coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace e)
  -- The `x`-coordinate has order `-2` both at the origin and at `(O, 1)`.
  have h := Place.ord_algebraMap_restrict F (W.quadraticTwistOf t 1).toAffine.FunctionField
    (coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm)
    (genericX (W.quadraticTwistOf t 1))
  have hX := Place.ord_infinity_genericX_sub_algebraMap (W.quadraticTwistOf t 1).toAffine 0
  rw [map_zero, sub_zero] at hX
  rw [ord_coverReflectionTwistOriginPlace_genericX hgen hy hS hR hnegR hξ hN htrace e hm ht hB,
    restrict_coverReflectionTwistOriginPlace_of_algebraMap_eq_coverTwistBase hgen hy hS hR hnegR hξ
      hN htrace e hm ht hB, hX] at h
  omega

end Base

end OriginPlace

end Twist

end WeierstrassCurve.Affine
