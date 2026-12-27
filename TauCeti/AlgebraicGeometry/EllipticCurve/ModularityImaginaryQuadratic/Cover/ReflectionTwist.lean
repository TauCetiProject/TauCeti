/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Symmetry
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.FunctionField
public import TauCeti.FieldTheory.Kummer.ReflectionTwist
import TauCeti.Algebra.Field.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.QuadraticTwist
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The reflection twist of an elliptic cyclic cover

Let `W` be an elliptic curve over a field `F`, let `R` be a rational point and `n` an integer, and
put `S = n • R`, assumed distinct from `-S`, `R` and `-R`. Let `f` be the normalized cover
function and `L = F(W)(y)`, `y ^ m = f`, the function field of the cyclic cover `C_m`. The
reflection `w(P, Y) = (-P, Y⁻¹)` of `C_m` is defined over `F`, but its rotations
`u_ζ(P, Y) = (P, ζ Y)` are defined only over a field containing the `m`-th roots of unity.

Suppose `F` contains `ξ + ξ⁻¹` for a primitive `N`-th root of unity `ξ` of a finite Galois
extension `M / F`, with `N > 2` and `m ∣ N`: for instance `F = k(ξ + ξ⁻¹)` and `M = k(ξ)`. Each
automorphism `g` of `M / F` then fixes or inverts `ξ`; let `δ` be the corresponding sign. The
*reflection twist* `C_m^δ` is the twist of `C_m` by the cocycle with value `1` or `w` at `g`,
according as `g` fixes or inverts `ξ`. This file constructs its function field
`WeierstrassCurve.Affine.coverReflectionTwist`, as the invariants of the twisted action on
`L ⊗[F] M`, and proves that it is a function field over `F` with exact constant field `F`, of genus
`m` when `m ∣ n`. This is the function-field form of the statement that `C_m^δ` is a geometrically
connected curve of genus `m` over `F`.

The rotations and the reflection of `C_m ⊗ M` descend to `C_m^δ` and the quotient maps
`C_m → C_d`, for `d ∣ m`, descend to `C_m^δ → C_d^δ`. These are
`WeierstrassCurve.Affine.coverTwistRotation`, `AlgEquiv.quadraticTwistInvolution` and
`WeierstrassCurve.Affine.coverTwistQuotient`. They are the constructions of
`TauCeti.FieldTheory.Kummer.ReflectionTwist` for the Kummer extension `L / F(W)`, so the
dihedral relation, the compatibilities of the quotient maps with rotations and reflections, and
the description of `C_d^δ` as the quotient of `C_m^δ` by a rotation are the theorems proved there.

Let `t = ξ + ξ⁻¹`, so that `ξ` and `ξ⁻¹` are the roots of `X ^ 2 - t X + 1`. The twist of `W` by
`δ` is then the curve `B^δ = W.quadraticTwistOf t 1`, and the projection `C_m → W` descends to a
map `C_m^δ → B^δ`. The quotient of `C_m^δ` by its rotations is `B^δ`, the reflection of `C_m^δ`
induces `[-1]` on `B^δ`, and the quotient of `C_m^δ` by its reflection is the quotient of `C_m` by
`w`. For `m = 1` the reflection twist is `B^δ` itself.

The rotations by the `m`-th roots of unity of `M` are defined over `F` on `C_m^δ`, although they
need not be on `C_m`. So `C_m^δ → B^δ` is a cyclic Galois cover of degree `m` over `F`, with the
group of rotations as Galois group. This is stated for a field `E` with an isomorphism `e` to the
twist: the rotations act on `E` through `e`, and `E` is an extension of the function field of `B^δ`
through the projection.

## Main definitions

* `WeierstrassCurve.Affine.coverReflectionTwist`: the function field of the reflection twist.
* `WeierstrassCurve.Affine.coverTwistRotation`: its rotations, over `F`.
* `WeierstrassCurve.Affine.coverTwistQuotient`: the quotient maps between the twists.
* `WeierstrassCurve.Affine.coverTwistBase`: the projection to the twisted curve.
* `WeierstrassCurve.Affine.coverTwistBaseEquiv`: for `m = 1`, the reflection twist is the twisted
  curve.
* `WeierstrassCurve.Affine.coverTwistRotationEquiv`: the rotations, as an isomorphism from the
  group of `m`-th roots of unity of `M` onto the automorphism group of the reflection twist over
  the twisted curve.

## Main results

* `WeierstrassCurve.Affine.mem_coverReflectionTwist_iff`: the twist in terms of the reflection
  of the cover.
* `WeierstrassCurve.Affine.isField_coverReflectionTwist`: the twist is a field.
* `WeierstrassCurve.Affine.isFunctionField_of_algEquiv_coverReflectionTwist` and
  `WeierstrassCurve.Affine.isIntegrallyClosedIn_of_algEquiv_coverReflectionTwist`: it is a
  function field over `F` with exact constant field `F`.
* `WeierstrassCurve.Affine.genus_eq_of_algEquiv_coverReflectionTwist`: its genus is `m` when
  `m ∣ n`.
* `WeierstrassCurve.Affine.mem_range_coverTwistBase_iff`: the quotient by the rotations is the
  twisted curve.
* `WeierstrassCurve.Affine.coverTwistRotation_coverTwistBase`: the rotations are automorphisms over
  the twisted curve.
* `WeierstrassCurve.Affine.coverTwistRotation_injective`: different roots of unity give different
  rotations.
* `WeierstrassCurve.Affine.coverTwistRotation_coverTwistQuotient`: the quotient maps intertwine the
  rotations.
* `WeierstrassCurve.Affine.coe_coverTwistBase_genericX` and
  `WeierstrassCurve.Affine.coe_coverTwistBase_genericY`: the coordinates of the twisted curve as
  functions on the cover over `M`.
* `WeierstrassCurve.Affine.quadraticTwistInvolution_coverTwistBase`: the reflection induces `[-1]`
  on the twisted curve.
* `WeierstrassCurve.Affine.quadraticTwistInvolution_coverReflectionTwist_eq_self_iff`: the quotient
  by the reflection is the quotient of the cover by `w`.
* `WeierstrassCurve.Affine.isGalois_of_algebraMap_eq_coverTwistBase` and
  `WeierstrassCurve.Affine.finrank_eq_of_algebraMap_eq_coverTwistBase`: the reflection twist is
  Galois of degree `m` over the twisted curve.

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, equation (9) and Lemma 3.2.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.§2
-/

public section

open TauCeti

open scoped IntermediateField TensorProduct

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F} [W.IsElliptic] [DecidableEq F]
  {L : Type*} [Field L] [Algebra W.FunctionField L] [Algebra F L]
  [IsScalarTower F W.FunctionField L] {n : ℤ} {R : W.Point} {m : ℕ} [NeZero m] {y : L}
  (hgen : W.FunctionField⟮y⟯ = ⊤)
  (hy : y ^ m = algebraMap W.FunctionField L (W.coverFunction n R))
  (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R)
  {M : Type*} [Field M] [Algebra F M] {N : ℕ} {ξ : M} (hξ : IsPrimitiveRoot ξ N) (hN : 2 < N)
  (htrace : ξ + ξ⁻¹ ∈ Set.range (algebraMap F M))

/-- **The reflection twist of the cyclic cover** `Y ^ m = f`: the function field over `F` of the
twist of the cover by the cocycle with value the reflection at the automorphisms of `M / F`
inverting `ξ`, and `1` at those fixing `ξ`. -/
noncomputable abbrev coverReflectionTwist : Subalgebra F (L ⊗[F] M) :=
  kummerReflectionTwist hy hgen (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR)
    W.negFunctionFieldEquiv (W.negFunctionFieldEquiv_coverFunction n R)
    W.negFunctionFieldEquiv_apply_apply (hξ.cyclotomicQuadraticCharacter hN htrace).toMonoidHom

/-- An element of `L ⊗[F] M` lies in the reflection twist exactly when it is fixed by the
coefficient action of every automorphism of `M / F` fixing `ξ`, and by the coefficient action
composed with the reflection of the cover for every automorphism inverting `ξ`. -/
theorem mem_coverReflectionTwist_iff {z : L ⊗[F] M} :
    z ∈ coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace ↔ ∀ g : M ≃ₐ[F] M,
      (g ξ = ξ → Algebra.TensorProduct.congr (1 : L ≃ₐ[F] L) g z = z) ∧
      (g ξ = ξ⁻¹ → Algebra.TensorProduct.congr (coverReflection hgen hy hS hR hnegR) g z = z) := by
  rw [AlgEquiv.mem_quadraticTwist_iff]
  refine forall_congr' fun g ↦ ?_
  rw [AlgEquiv.quadraticTwistAction_apply, ContinuousMonoidHom.coe_toMonoidHom,
    ← coverReflection_eq_kummerReflection hgen hy hS hR hnegR,
    ← hξ.cyclotomicQuadraticCharacter_eq_one_iff hN htrace,
    ← hξ.cyclotomicQuadraticCharacter_eq_neg_one_iff hN htrace]
  rcases Int.units_eq_one_or (hξ.cyclotomicQuadraticCharacter hN htrace g) with h | h <;>
    simp [h]

/-- **The rotations of the reflection twist.** For every `m`-th root of unity `ζ` of `M`, even if
it is not in `F`, the rotation `y ↦ ζ y` over `M` descends to an `F`-automorphism of the reflection
twist. -/
noncomputable abbrev coverTwistRotation (hmN : m ∣ N) :
    rootsOfUnity m M →* (coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace ≃ₐ[F]
      coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace) :=
  kummerTwistRotation hy hgen _ _ _ _ _
    fun g ζ ↦ hξ.restrictRootsOfUnity_eq_zpow_cyclotomicQuadraticCharacter hN htrace g hmN ζ

/-- **Different roots of unity give different rotations of the reflection twist.** -/
theorem coverTwistRotation_injective (hmN : m ∣ N) :
    Function.Injective (coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN) :=
  kummerTwistRotation_injective _ _ _ _ _ _ _ _ fun h ↦ by
    -- The cover function is not the constant `-1`, since it has a zero at `n • R`.
    have h1 := W.ord_coverFunction_zsmul_eq_one n R hS hR hnegR
    rw [h, Place.ord_neg, Place.ord_one] at h1
    exact zero_ne_one h1

/-- **The quotient maps between reflection twists.** For `d ∣ m`, the quotient map
`(P, Y) ↦ (P, Y ^ (m / d))` from the cover `Y ^ m = f` to the cover `Y ^ d = f` descends to the
reflection twists. -/
noncomputable abbrev coverTwistQuotient {L' : Type*} [Field L'] [Algebra W.FunctionField L']
    [Algebra F L'] [IsScalarTower F W.FunctionField L'] {d : ℕ} [NeZero d] {z : L'}
    (hgen' : W.FunctionField⟮z⟯ = ⊤)
    (hz : z ^ d = algebraMap W.FunctionField L' (W.coverFunction n R)) (hdm : d ∣ m) :
    coverReflectionTwist hgen' hz hS hR hnegR hξ hN htrace →ₐ[F]
      coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace :=
  kummerTwistQuotient hy hgen _ _ _ hz hgen' _ hdm _ _

/-- **The quotient maps between reflection twists intertwine the rotations**: the quotient map from
`C_m^δ` to `C_d^δ` takes the rotation by `ζ` to the rotation by `η = ζ ^ (m / d)`. -/
theorem coverTwistRotation_coverTwistQuotient {L' : Type*} [Field L'] [Algebra W.FunctionField L']
    [Algebra F L'] [IsScalarTower F W.FunctionField L'] {d : ℕ} [NeZero d] {z : L'}
    (hgen' : W.FunctionField⟮z⟯ = ⊤)
    (hz : z ^ d = algebraMap W.FunctionField L' (W.coverFunction n R)) (hdm : d ∣ m) (hmN : m ∣ N)
    (ζ : rootsOfUnity m M) (η : rootsOfUnity d M)
    (hη : ((η : Mˣ) : M) = ((ζ : Mˣ) : M) ^ (m / d))
    (x : coverReflectionTwist hgen' hz hS hR hnegR hξ hN htrace) :
    coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ
        (coverTwistQuotient hgen hy hS hR hnegR hξ hN htrace hgen' hz hdm x) =
      coverTwistQuotient hgen hy hS hR hnegR hξ hN htrace hgen' hz hdm
        (coverTwistRotation hgen' hz hS hR hnegR hξ hN htrace (hdm.trans hmN) η x) := by
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] using
    DFunLike.congr_fun (kummerTwistRotation_comp_kummerTwistQuotient hy hgen _ _ _ hz hgen' _ hdm
      _ _ _ _ ζ η hη) x

/-- **The reflection twist is a field.** When `M / F` is finite, it is the function field of a curve
over `F`, by `isFunctionField_of_algEquiv_coverReflectionTwist`. -/
theorem isField_coverReflectionTwist [Algebra.IsSeparable F M] (hmN : m ∣ N) :
    IsField (coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace) :=
  AlgEquiv.isField_quadraticTwist_of_isIntegrallyClosedIn _ _ _
    (isIntegrallyClosedIn_of_pow_eq_coverFunction hgen hy
      (hξ.neZero_natCast_of_dvd F (by omega) hmN).ne hS hR hnegR)

section Invariants

variable {E : Type*} [Field E] [Algebra F E]
  (e : E ≃ₐ[F] coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace)

include e

/-- The reflection twist is an algebraic function field of one variable over `F`. -/
theorem isFunctionField_of_algEquiv_coverReflectionTwist [FiniteDimensional F M] :
    IsFunctionField F E :=
  .of_algEquiv_quadraticTwist _ _ _ e
    (isFunctionField_of_pow_eq_coverFunction hgen hy hS hR hnegR)

/-- **The reflection twist has exact constant field `F`**: the twisted cover is geometrically
connected. -/
theorem isIntegrallyClosedIn_of_algEquiv_coverReflectionTwist [IsGalois F M] (hmN : m ∣ N) :
    IsIntegrallyClosedIn F E :=
  .of_algEquiv_quadraticTwist _ _ _ e
    (isIntegrallyClosedIn_of_pow_eq_coverFunction hgen hy
      (hξ.neZero_natCast_of_dvd F (by omega) hmN).ne hS hR hnegR)

/-- **The genus of the reflection twist** of the cover `Y ^ m = f` is `m`, for `m ∣ n`. -/
theorem genus_eq_of_algEquiv_coverReflectionTwist [IsGalois F M] [FiniteDimensional F M]
    (hmN : m ∣ N) (hmn : (m : ℤ) ∣ n) : genus F E = m := by
  have hm : (m : F) ≠ 0 := (hξ.neZero_natCast_of_dvd F (by omega) hmN).ne
  rw [genus_eq_of_algEquiv_quadraticTwist _ _ _ e
    (isFunctionField_of_pow_eq_coverFunction hgen hy hS hR hnegR)
    (isIntegrallyClosedIn_of_pow_eq_coverFunction hgen hy hm hS hR hnegR)]
  exact genus_eq_of_pow_eq_coverFunction hgen hy hm hmn hS hR hnegR

end Invariants

section Quotients

/-! ### The two quotients of the reflection twist -/

/-- **The quotient of the reflection twist by the reflection** is the quotient `C_m / ⟨w⟩` of the
original cover: the functions on the twist invariant under the descended reflection are the
functions on `C_m` invariant under `w`. The isomorphism of the two algebras of invariants is
`AlgEquiv.quadraticTwistInvariantsEquiv`. -/
theorem quadraticTwistInvolution_coverReflectionTwist_eq_self_iff [IsGalois F M]
    (x : coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace) :
    AlgEquiv.quadraticTwistInvolution _ _ _ x = x ↔
      ∃ a : L, coverReflection hgen hy hS hR hnegR a = a ∧ a ⊗ₜ[F] (1 : M) = x :=
  (AlgEquiv.quadraticTwistInvolution_eq_self_iff _ _ _ x).trans <| by
    rw [(eq_kummerReflection_iff hy hgen
      (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR) W.negFunctionFieldEquiv
      (W.negFunctionFieldEquiv_coverFunction n R) (coverReflection hgen hy hS hR hnegR)).2
        ⟨coverReflection_algebraMap hgen hy hS hR hnegR, coverReflection_apply_gen ..⟩]

variable {t : F} (ht : algebraMap F M t = ξ + ξ⁻¹)

omit [DecidableEq F] in
include hξ hN ht in
/-- `ξ` is a root of the polynomial `X ^ 2 - t X + 1`. -/
private theorem sq_sub_mul_add_eq_zero :
    ξ ^ 2 - algebraMap F M t * ξ + algebraMap F M 1 = 0 := by
  rw [map_one]
  exact sq_sub_mul_add_one_eq_zero_iff.2 ⟨hξ.ne_zero (by omega), ht⟩

omit [DecidableEq F] in
include hξ hN ht in
/-- The polynomial `X ^ 2 - t X + 1` with roots `ξ` and `ξ⁻¹` is separable. -/
private theorem sq_sub_four_mul_one_ne_zero : t ^ 2 - 4 * 1 ≠ 0 := fun h ↦
  hξ.add_inv_sq_sub_four_ne_zero hN (by simpa [ht, map_ofNat] using congr(algebraMap F M $h))

variable [IsGalois F M]

/-- **The projection of the reflection twist to the twisted curve.** Let `t = ξ + ξ⁻¹`. The twist
of `W` by the character `δ` is the curve `W.quadraticTwistOf t 1`, since `ξ` and `ξ⁻¹` are the roots
of `X ^ 2 - t X + 1`. This is the map from its function field to that of the reflection twist
induced by the projection `(P, Y) ↦ P`. -/
noncomputable def coverTwistBase : (W.quadraticTwistOf t 1).toAffine.FunctionField →ₐ[F]
    coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace :=
  (kummerTwistBase hy hgen _ _ _ W.negFunctionFieldEquiv_apply_apply _).comp
    (W.quadraticTwistFunctionFieldEquiv (θ := ξ)
      (hξ.cyclotomicQuadraticCharacter hN htrace).toMonoidHom
      (sq_sub_four_mul_one_ne_zero hξ hN ht)
      (sq_sub_mul_add_eq_zero hξ hN ht)
      fun g ↦ by
        rw [ht, add_sub_cancel_left, ContinuousMonoidHom.coe_toMonoidHom]
        split_ifs with h
        · exact (hξ.cyclotomicQuadraticCharacter_eq_one_iff hN _ g).1 h
        · exact (hξ.cyclotomicQuadraticCharacter_eq_neg_one_iff hN _ g).1
            ((Int.units_eq_one_or _).resolve_left h)).toAlgHom

/-- The projection to the twisted curve pulls its `x`-coordinate back to the function `D x`, for
`D = t ^ 2 - 4`. -/
@[simp]
theorem coe_coverTwistBase_genericX :
    (coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht (genericX (W.quadraticTwistOf t 1)) :
        L ⊗[F] M) =
      algebraMap F _ (t ^ 2 - 4) * algebraMap W.FunctionField L W.genericX ⊗ₜ[F] 1 := by
  rw [coverTwistBase, AlgHom.comp_apply]
  refine (coe_kummerTwistBase_apply ..).trans ?_
  rw [AlgEquiv.toAlgHom_apply, coe_quadraticTwistFunctionFieldEquiv_genericX, mul_one (4 : F)]
  simp only [map_mul, AlgHom.commutes, Algebra.TensorProduct.map_tmul,
    IsScalarTower.coe_toAlgHom', map_one]

/-- The projection to the twisted curve pulls its `y`-coordinate back to the function
`D ((t - 2 ξ) y - ξ (a₁ x + a₃))`, for `D = t ^ 2 - 4`. -/
@[simp]
theorem coe_coverTwistBase_genericY :
    (coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht (genericY (W.quadraticTwistOf t 1)) :
        L ⊗[F] M) =
      algebraMap F _ (t ^ 2 - 4) *
        ((algebraMap F _ t - 2 * 1 ⊗ₜ[F] ξ) * algebraMap W.FunctionField L W.genericY ⊗ₜ[F] 1 -
          1 ⊗ₜ[F] ξ * (algebraMap F _ W.a₁ * algebraMap W.FunctionField L W.genericX ⊗ₜ[F] 1 +
            algebraMap F _ W.a₃)) := by
  rw [coverTwistBase, AlgHom.comp_apply]
  refine (coe_kummerTwistBase_apply ..).trans ?_
  rw [AlgEquiv.toAlgHom_apply, coe_quadraticTwistFunctionFieldEquiv_genericY, mul_one (4 : F)]
  simp only [map_mul, map_sub, map_add, map_ofNat, AlgHom.commutes, Algebra.TensorProduct.map_tmul,
    IsScalarTower.coe_toAlgHom', map_one, AlgHom.id_apply]

/-- **The quotient of the reflection twist by its rotations is the quadratic twist of the curve.**
If `ζ` is a primitive `m`-th root of unity in `M`, the functions on `C_m^δ` invariant under the
rotation by `ζ` are those coming from the twisted curve `W.quadraticTwistOf t 1`. -/
theorem mem_range_coverTwistBase_iff (hmN : m ∣ N) {ζ : rootsOfUnity m M}
    (hζ : IsPrimitiveRoot ((ζ : Mˣ) : M) m)
    (x : coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace) :
    x ∈ (coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht).range ↔
      coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ x = x := by
  refine Iff.trans ?_ (mem_range_kummerTwistBase_iff hy hgen _ _ _ _ _ _ hζ x)
  simp only [coverTwistBase, AlgHom.mem_range, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨_, hf⟩,
    fun ⟨a, ha⟩ ↦ ⟨_, (congrArg _ (AlgEquiv.apply_symm_apply _ a)).trans ha⟩⟩

/-- **The rotations of the reflection twist are automorphisms over the twisted curve.** -/
@[simp]
theorem coverTwistRotation_coverTwistBase (hmN : m ∣ N) (ζ : rootsOfUnity m M)
    (f : (W.quadraticTwistOf t 1).toAffine.FunctionField) :
    coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ
        (coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht f) =
      coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht f := by
  rw [coverTwistBase, AlgHom.comp_apply]
  exact kummerTwistRotation_kummerTwistBase ..

/-- **The reflection of the twist induces `[-1]` on the twisted curve.** -/
theorem quadraticTwistInvolution_coverTwistBase
    (f : (W.quadraticTwistOf t 1).toAffine.FunctionField) :
    AlgEquiv.quadraticTwistInvolution _ _ _ (coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht f) =
      coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht
        (negFunctionFieldEquiv (W.quadraticTwistOf t 1) f) := by
  simp only [coverTwistBase, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    quadraticTwistFunctionFieldEquiv_negFunctionFieldEquiv]
  exact DFunLike.congr_fun (quadraticTwistInvolution_comp_kummerTwistBase hy hgen _ _ _
    W.negFunctionFieldEquiv_apply_apply _) _

/-- The quotient maps between reflection twists are maps over the twisted curve. -/
theorem coverTwistQuotient_comp_coverTwistBase {L' : Type*} [Field L'] [Algebra W.FunctionField L']
    [Algebra F L'] [IsScalarTower F W.FunctionField L'] {d : ℕ} [NeZero d] {z : L'}
    (hgen' : W.FunctionField⟮z⟯ = ⊤)
    (hz : z ^ d = algebraMap W.FunctionField L' (W.coverFunction n R)) (hdm : d ∣ m) :
    (coverTwistQuotient hgen hy hS hR hnegR hξ hN htrace hgen' hz hdm).comp
        (coverTwistBase hgen' hz hS hR hnegR hξ hN htrace ht) =
      coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht := by
  rw [coverTwistBase, coverTwistBase, ← AlgHom.comp_assoc]
  exact congrArg (AlgHom.comp · _)
    (kummerTwistQuotient_comp_kummerTwistBase hy hgen (hz := hz) (hgen' := hgen') (hdm := hdm) ..)

/-- **The reflection twist of the trivial cover is the twisted curve**: for `m = 1`, the projection
of the reflection twist to the twisted curve is an isomorphism. -/
theorem coverTwistBase_bijective (hm : m = 1) :
    Function.Bijective (coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht) := by
  subst hm
  have := (isField_coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace
    (one_dvd N)).nontrivial
  refine ⟨(coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht).toRingHom.injective, fun x ↦ ?_⟩
  refine (mem_range_coverTwistBase_iff hgen hy hS hR hnegR hξ hN htrace ht (one_dvd N)
    (ζ := 1) (by simp) x).2 ?_
  rw [map_one, AlgEquiv.one_apply]

/-- **The reflection twist of the trivial cover is the twisted curve.** For `m = 1` the cover is
`W` itself, its reflection is `[-1]`, and the reflection twist is the quadratic twist
`W.quadraticTwistOf t 1` of `W` by `δ`. -/
noncomputable def coverTwistBaseEquiv (hm : m = 1) : (W.quadraticTwistOf t 1).toAffine.FunctionField
    ≃ₐ[F] coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace :=
  .ofBijective _ (coverTwistBase_bijective hgen hy hS hR hnegR hξ hN htrace ht hm)

@[simp]
theorem coverTwistBaseEquiv_apply (hm : m = 1)
    (f : (W.quadraticTwistOf t 1).toAffine.FunctionField) :
    coverTwistBaseEquiv hgen hy hS hR hnegR hξ hN htrace ht hm f =
      coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht f := by
  simp [coverTwistBaseEquiv]

end Quotients

section Galois

/-! ### The rotations as a Galois group -/

variable [IsGalois F M] {E : Type*} [Field E] [Algebra F E]
  (e : E ≃ₐ[F] coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace)
  {t : F} (ht : algebraMap F M t = ξ + ξ⁻¹)
  [Algebra (W.quadraticTwistOf t 1).toAffine.FunctionField E]
  (hB : ∀ f, e (algebraMap _ E f) = coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht f)
  (hmN : m ∣ N)

/-- The action of the `m`-th roots of unity of `M` on a model `E` of the reflection twist, by the
rotations. -/
private noncomputable abbrev rotationAction : MulSemiringAction (rootsOfUnity m M) E :=
  .compHom E (e.symm.autCongr.toMonoidHom.comp
    (coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN))

omit [IsGalois F M] in
/-- The action is the rotation of the twist, carried to `E`. -/
private theorem rotationAction_smul (ζ : rootsOfUnity m M) (x : E) :
    letI := rotationAction hgen hy hS hR hnegR hξ hN htrace e hmN
    ζ • x = e.symm (coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ (e x)) :=
  -- `MulSemiringAction.compHom` acts through the given homomorphism by definition.
  rfl

include hB in
/-- The rotations form a Galois group of the reflection twist over the twisted curve. -/
private theorem isGaloisGroup_rotationAction :
    letI := rotationAction hgen hy hS hR hnegR hξ hN htrace e hmN
    IsGaloisGroup (rootsOfUnity m M) (W.quadraticTwistOf t 1).toAffine.FunctionField E := by
  let _ := rotationAction hgen hy hS hR hnegR hξ hN htrace e hmN
  have hsmul := rotationAction_smul hgen hy hS hR hnegR hξ hN htrace e hmN
  refine ⟨⟨fun {ζ η} h ↦ ?_⟩, ⟨fun ζ f x ↦ ?_⟩, ⟨fun x hx ↦ ?_⟩⟩
  · exact coverTwistRotation_injective hgen hy hS hR hnegR hξ hN htrace hmN
      (AlgEquiv.ext fun x ↦ by simpa [hsmul] using h (e.symm x))
  · have hf : coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ (e (algebraMap _ E f)) =
        e (algebraMap _ E f) := by
      rw [hB, coverTwistRotation_coverTwistBase]
    simp only [Algebra.smul_def, hsmul, map_mul, hf, e.symm_apply_apply]
  · -- A function fixed by a rotation of order `m` comes from the twisted curve.
    have hζ := hξ.pow (by omega) (Nat.div_mul_cancel hmN).symm
    obtain ⟨f, hf⟩ := (mem_range_coverTwistBase_iff hgen hy hS hR hnegR hξ hN htrace ht hmN
      (ζ := hζ.toRootsOfUnity) (by simpa using hζ) (e x)).2
        (e.symm_apply_eq.1 ((hsmul _ x).symm.trans (hx _)))
    exact ⟨f, e.injective ((hB f).trans hf)⟩

/-- **The Galois group of the reflection twist over the twisted curve** is the group of `m`-th
roots of unity of `M`, acting on `C_m^δ` by the rotations. -/
noncomputable def coverTwistRotationEquiv :
    rootsOfUnity m M ≃* (E ≃ₐ[(W.quadraticTwistOf t 1).toAffine.FunctionField] E) :=
  letI := rotationAction hgen hy hS hR hnegR hξ hN htrace e hmN
  haveI := isGaloisGroup_rotationAction hgen hy hS hR hnegR hξ hN htrace e ht hB hmN
  IsGaloisGroup.mulEquivAlgEquiv _ _ _

/-- A root of unity acts on the reflection twist as the rotation. -/
@[simp]
theorem coverTwistRotationEquiv_apply (ζ : rootsOfUnity m M) (x : E) :
    coverTwistRotationEquiv hgen hy hS hR hnegR hξ hN htrace e ht hB hmN ζ x =
      e.symm (coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ (e x)) := by
  let _ := rotationAction hgen hy hS hR hnegR hξ hN htrace e hmN
  have := isGaloisGroup_rotationAction hgen hy hS hR hnegR hξ hN htrace e ht hB hmN
  rw [← rotationAction_smul]
  exact IsGaloisGroup.mulEquivAlgEquiv_apply_apply _ _ _ ζ x

include hB hmN in
/-- **The reflection twist is a Galois cover of the twisted curve.** Its Galois group is the group
of rotations (`WeierstrassCurve.Affine.coverTwistRotationEquiv`). -/
theorem isGalois_of_algebraMap_eq_coverTwistBase :
    IsGalois (W.quadraticTwistOf t 1).toAffine.FunctionField E :=
  letI := rotationAction hgen hy hS hR hnegR hξ hN htrace e hmN
  haveI := isGaloisGroup_rotationAction hgen hy hS hR hnegR hξ hN htrace e ht hB hmN
  IsGaloisGroup.isGalois (rootsOfUnity m M) _ _

include hB hmN in
/-- **The reflection twist has degree `m` over the twisted curve.** -/
theorem finrank_eq_of_algebraMap_eq_coverTwistBase :
    Module.finrank (W.quadraticTwistOf t 1).toAffine.FunctionField E = m := by
  let _ := rotationAction hgen hy hS hR hnegR hξ hN htrace e hmN
  have := isGaloisGroup_rotationAction hgen hy hS hR hnegR hξ hN htrace e ht hB hmN
  rw [← IsGaloisGroup.card_eq_finrank (rootsOfUnity m M),
    (hξ.pow (by omega) (Nat.div_mul_cancel hmN).symm).card_rootsOfUnity]

include hB hmN in
/-- The reflection twist is a finite extension of the function field of the twisted curve. -/
theorem finiteDimensional_of_algebraMap_eq_coverTwistBase :
    FiniteDimensional (W.quadraticTwistOf t 1).toAffine.FunctionField E :=
  .of_finrank_pos <| (finrank_eq_of_algebraMap_eq_coverTwistBase hgen hy hS hR hnegR hξ hN htrace e
    ht hB hmN).symm ▸ NeZero.pos m

end Galois

end WeierstrassCurve.Affine
