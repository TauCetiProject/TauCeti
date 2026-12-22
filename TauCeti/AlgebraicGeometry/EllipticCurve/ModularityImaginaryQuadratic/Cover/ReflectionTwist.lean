/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Symmetry
public import TauCeti.FieldTheory.Kummer.ReflectionTwist
import TauCeti.FieldTheory.FunctionField.ConstantExtension.QuadraticTwist
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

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

## Main definitions

* `WeierstrassCurve.Affine.coverReflectionTwist`: the function field of the reflection twist.
* `WeierstrassCurve.Affine.coverTwistRotation`: its rotations, over `F`.
* `WeierstrassCurve.Affine.coverTwistQuotient`: the quotient maps between the twists.

## Main results

* `WeierstrassCurve.Affine.mem_coverReflectionTwist_iff`: the twist in terms of the reflection
  of the cover.
* `WeierstrassCurve.Affine.isField_coverReflectionTwist`: the twist is a field.
* `WeierstrassCurve.Affine.isFunctionField_of_algEquiv_coverReflectionTwist` and
  `WeierstrassCurve.Affine.isIntegrallyClosedIn_of_algEquiv_coverReflectionTwist`: it is a
  function field over `F` with exact constant field `F`.
* `WeierstrassCurve.Affine.genus_eq_of_algEquiv_coverReflectionTwist`: its genus is `m` when
  `m ∣ n`.

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, equation (9) and Lemma 3.2.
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
  have hw := (eq_kummerReflection_iff hy hgen
    (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR) W.negFunctionFieldEquiv
    (W.negFunctionFieldEquiv_coverFunction n R) (coverReflection hgen hy hS hR hnegR)).2
      ⟨coverReflection_algebraMap hgen hy hS hR hnegR, coverReflection_apply_gen ..⟩
  rw [AlgEquiv.mem_quadraticTwist_iff]
  refine forall_congr' fun g ↦ ?_
  rw [AlgEquiv.quadraticTwistAction_apply, ContinuousMonoidHom.coe_toMonoidHom, hw,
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

include hξ hN in
omit [DecidableEq F] in
private theorem natCast_ne_zero_of_dvd (hmN : m ∣ N) : (m : F) ≠ 0 := by
  obtain ⟨c, hc⟩ := hmN
  exact ((hξ.pow (by omega) (hc.trans (mul_comm m c))).neZero_natCast_of_algebra F).ne

/-- **The reflection twist is a field**, so it is the function field of an irreducible curve. -/
theorem isField_coverReflectionTwist [Algebra.IsSeparable F M] (hmN : m ∣ N) :
    IsField (coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace) :=
  AlgEquiv.isField_quadraticTwist_of_isIntegrallyClosedIn _ _ _
    (isIntegrallyClosedIn_of_pow_eq_coverFunction hgen hy (natCast_ne_zero_of_dvd hξ hN hmN)
      hS hR hnegR)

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
    (isIntegrallyClosedIn_of_pow_eq_coverFunction hgen hy (natCast_ne_zero_of_dvd hξ hN hmN)
      hS hR hnegR)

/-- **The genus of the reflection twist** of the cover `Y ^ m = f` is `m`, for `m ∣ n`. -/
theorem genus_eq_of_algEquiv_coverReflectionTwist [IsGalois F M] [FiniteDimensional F M]
    (hmN : m ∣ N) (hmn : (m : ℤ) ∣ n) : genus F E = m := by
  have hm : (m : F) ≠ 0 := natCast_ne_zero_of_dvd hξ hN hmN
  rw [genus_eq_of_algEquiv_quadraticTwist _ _ _ e
    (isFunctionField_of_pow_eq_coverFunction hgen hy hS hR hnegR)
    (isIntegrallyClosedIn_of_pow_eq_coverFunction hgen hy hm hS hR hnegR)]
  exact genus_eq_of_pow_eq_coverFunction hgen hy hm hmn hS hR hnegR

end Invariants

end WeierstrassCurve.Affine
