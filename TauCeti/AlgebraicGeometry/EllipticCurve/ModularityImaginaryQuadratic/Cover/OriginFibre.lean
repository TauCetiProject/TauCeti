/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.RationalPoint
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Splitting.Basic
public import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equivariance

/-!
# The fibre of the reflection twist over the origin of the twisted curve

Let `C_m`, given by `Y ^ m = f`, be the cyclic cover of an elliptic curve `W` over `F` attached to
the normalized cover function `f`, and let `C_m^δ` be its reflection twist along the sign character
`δ` of a finite Galois extension `M / F` containing a primitive `N`-th root of unity `ξ` with
`ξ + ξ⁻¹ ∈ F`, where `N > 2` and `m ∣ N` (`WeierstrassCurve.Affine.coverReflectionTwist`). It is a
cover of the twisted curve `B^δ = W.quadraticTwistOf t 1`, for `t = ξ + ξ⁻¹`.

The cover `C_m^δ → B^δ` is Galois of degree `m`, and its Galois group is the group of rotations by
the `m`-th roots of unity of `M` (`WeierstrassCurve.Affine.coverTwistRotationEquiv`). The rational
point `(O, 1)` of `C_m^δ` lies over the origin of `B^δ` and is unramified there. Hence the origin
splits completely in `C_m^δ`: the points over it are the `m` images of `(O, 1)` under the rotations,
that is the points `(O, ζ)`, and they are all rational over `F`. On `C_m` itself the point `(O, ζ)`
is rational only when `ζ` lies in `F`.

The quotient map `C_m^δ → C_d^δ`, for `d ∣ m`, sends the point `(O, ζ)` to `(O, ζ ^ (m / d))`.

As in `WeierstrassCurve.Affine.coverReflectionTwistOriginPlace`, the results are stated for a field
`E` with an isomorphism `e` to the twist. The rotations act on `E` through `e`, and `E` is an
extension of the function field of `B^δ` through the projection
`WeierstrassCurve.Affine.coverTwistBase`.

## Main results

* `WeierstrassCurve.Affine.isSplitCompletely_infinity_of_algebraMap_eq_coverTwistBase`: the origin
  of the twisted curve splits completely in the reflection twist.
* `WeierstrassCurve.Affine.restrict_eq_infinity_iff_existsUnique_coverTwistRotationEquiv_smul_eq`:
  the places over the origin are the images of `(O, 1)` under the rotations, each for exactly one
  rotation.
* `WeierstrassCurve.Affine.restrict_coverTwistRotationEquiv_smul_coverReflectionTwistOriginPlace`:
  the quotient map from `C_m^δ` to `C_d^δ` sends the image of `(O, 1)` under the rotation by `ζ` to
  the image of `(O, 1)` under the rotation by `ζ ^ (m / d)`.

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, Lemma 3.2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.7.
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
  (htrace : ξ + ξ⁻¹ ∈ Set.range (algebraMap F M)) [IsGalois F M]
  {E : Type*} [Field E] [Algebra F E]
  (e : E ≃ₐ[F] coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace)
  {t : F} (ht : algebraMap F M t = ξ + ξ⁻¹)
  [Algebra (W.quadraticTwistOf t 1).toAffine.FunctionField E]
  (hB : ∀ f, e (algebraMap _ E f) = coverTwistBase hgen hy hS hR hnegR hξ hN htrace ht f)
  (hmN : m ∣ N)

variable [FiniteDimensional F M] [IsScalarTower F (W.quadraticTwistOf t 1).toAffine.FunctionField E]
  [Algebra.IsIntegral (W.quadraticTwistOf t 1).toAffine.FunctionField E]

include hB hmN in
/-- **The origin of the twisted curve splits completely in the reflection twist**: there are `m`
places of `C_m^δ` over it. They are all rational over `F`, by
`TauCeti.Place.IsSplitCompletely.degree_eq_one`. -/
theorem isSplitCompletely_infinity_of_algebraMap_eq_coverTwistBase :
    (Place.infinity (W.quadraticTwistOf t 1).toAffine).IsSplitCompletely (k' := F) (F' := E) := by
  have hm : (m : F) ≠ 0 := (hξ.neZero_natCast_of_dvd F (by omega) hmN).ne
  obtain ⟨_, hdeg⟩ :=
    isGalois_and_finrank_eq_of_algebraMap_eq_coverTwistBase hgen hy hS hR hnegR hξ hN htrace e ht
      hB hmN
  have : FiniteDimensional (W.quadraticTwistOf t 1).toAffine.FunctionField E :=
    .of_finrank_pos (hdeg ▸ NeZero.pos m)
  have hQ := restrict_coverReflectionTwistOriginPlace_of_algebraMap_eq_coverTwistBase hgen hy hS hR
    hnegR hξ hN htrace e hm ht hB
  rw [← hQ, Place.isSplitCompletely_iff_ramificationIdx_eq_one_and_relativeDegree_eq_one]
  refine ⟨ramificationIdx_coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm ht
    hB, ?_⟩
  -- The point `(O, 1)` is rational, so it has relative degree one.
  have h := Place.degree_eq_degree_restrict_mul_relativeDegree F
    (W.quadraticTwistOf t 1).toAffine.FunctionField
    (coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm)
  rw [degree_coverReflectionTwistOriginPlace] at h
  exact Nat.eq_one_of_mul_eq_one_left h.symm

/-- **The points of the reflection twist over the origin of the twisted curve** are the images of
the point `(O, 1)` under the rotations, each for exactly one root of unity. An automorphism
`g` acts on places so that a function `x` has at `g • P` the value of `g⁻¹ x` at `P`. So the
rotation `y ↦ ζ y` sends the point `(O, 1)` to the point `(O, ζ⁻¹)`. -/
theorem restrict_eq_infinity_iff_existsUnique_coverTwistRotationEquiv_smul_eq (P : Place F E) :
    P.restrict F (W.quadraticTwistOf t 1).toAffine.FunctionField =
        Place.infinity (W.quadraticTwistOf t 1).toAffine ↔
      ∃! ζ : rootsOfUnity m M,
        coverTwistRotationEquiv hgen hy hS hR hnegR hξ hN htrace e ht hB hmN ζ •
          coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e
            (hξ.neZero_natCast_of_dvd F (Nat.zero_lt_of_lt hN) hmN).ne = P := by
  have hm : (m : F) ≠ 0 := (hξ.neZero_natCast_of_dvd F (by omega) hmN).ne
  obtain ⟨_, hdeg⟩ :=
    isGalois_and_finrank_eq_of_algebraMap_eq_coverTwistBase hgen hy hS hR hnegR hξ hN htrace e ht
      hB hmN
  have : FiniteDimensional (W.quadraticTwistOf t 1).toAffine.FunctionField E :=
    .of_finrank_pos (hdeg ▸ NeZero.pos m)
  have hQ := restrict_coverReflectionTwistOriginPlace_of_algebraMap_eq_coverTwistBase hgen hy hS hR
    hnegR hξ hN htrace e hm ht hB
  have hsplit := isSplitCompletely_infinity_of_algebraMap_eq_coverTwistBase hgen hy hS hR hnegR hξ
    hN htrace e ht hB hmN
  rw [← hQ, Place.isSplitCompletely_iff_stabilizer_eq_bot] at hsplit
  rw [← hQ, eq_comm, Place.restrict_eq_iff_exists_smul_eq,
    (coverTwistRotationEquiv hgen hy hS hR hnegR hξ hN htrace e ht hB hmN).surjective.exists]
  refine ⟨fun ⟨ζ, hζ⟩ ↦ ⟨ζ, hζ, fun η hη ↦ ?_⟩, fun h ↦ h.exists⟩
  -- The stabilizer of `(O, 1)` is trivial, since the origin splits completely.
  refine (inv_mul_eq_one.1 ((map_eq_one_iff _ (coverTwistRotationEquiv hgen hy hS hR hnegR hξ hN
    htrace e ht hB hmN).injective).1 ?_)).symm
  rw [← Subgroup.mem_bot, ← hsplit, MulAction.mem_stabilizer_iff, map_mul, mul_smul, hη, ← hζ,
    ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

omit [Algebra.IsIntegral (W.quadraticTwistOf t 1).toAffine.FunctionField E] in
/-- **The quotient maps on the fibres over the origin.** Let `d ∣ m`, and view a model `E` of the
twist `C_m^δ` as an extension of a model `E'` of the twist `C_d^δ` through the quotient map
`C_m^δ → C_d^δ`. The image of the point `(O, 1)` of `C_m^δ` under the rotation by `ζ` lies over
the image of the point `(O, 1)` of `C_d^δ` under the rotation by `ζ ^ (m / d)`. -/
theorem restrict_coverTwistRotationEquiv_smul_coverReflectionTwistOriginPlace
    {L' : Type*} [Field L'] [Algebra W.FunctionField L'] [Algebra F L']
    [IsScalarTower F W.FunctionField L'] {d : ℕ} [NeZero d] {y' : L'}
    (hgen' : W.FunctionField⟮y'⟯ = ⊤)
    (hy' : y' ^ d = algebraMap W.FunctionField L' (W.coverFunction n R))
    (hdm : d ∣ m) {E' : Type*} [Field E'] [Algebra F E']
    (e' : E' ≃ₐ[F] coverReflectionTwist hgen' hy' hS hR hnegR hξ hN htrace)
    [Algebra (W.quadraticTwistOf t 1).toAffine.FunctionField E']
    [IsScalarTower F (W.quadraticTwistOf t 1).toAffine.FunctionField E']
    (hB' : ∀ f, e' (algebraMap _ E' f) =
      coverTwistBase hgen' hy' hS hR hnegR hξ hN htrace ht f)
    [Algebra E' E] [IsScalarTower F E' E] [Algebra.IsIntegral E' E]
    (hq : ∀ x, e (algebraMap E' E x) =
      coverTwistQuotient hgen hy hS hR hnegR hξ hN htrace hgen' hy' hdm (e' x))
    (ζ : rootsOfUnity m M) (η : rootsOfUnity d M)
    (hη : ((η : Mˣ) : M) = ((ζ : Mˣ) : M) ^ (m / d)) :
    (coverTwistRotationEquiv hgen hy hS hR hnegR hξ hN htrace e ht hB hmN ζ •
        coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e
          (hξ.neZero_natCast_of_dvd F (Nat.zero_lt_of_lt hN) hmN).ne).restrict F E' =
      coverTwistRotationEquiv hgen' hy' hS hR hnegR hξ hN htrace e' ht hB' (hdm.trans hmN)
          η •
        coverReflectionTwistOriginPlace hgen' hy' hS hR hnegR hξ hN htrace e'
          (hξ.neZero_natCast_of_dvd F (Nat.zero_lt_of_lt hN) (hdm.trans hmN)).ne := by
  have hm : (m : F) ≠ 0 := (hξ.neZero_natCast_of_dvd F (by omega) hmN).ne
  -- Regard both rotations as automorphisms over `F`.
  rw [(Place.smul_eq_map _ (coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e
      hm)).trans (Place.smul_eq_map_self _ _).symm,
    (Place.smul_eq_map _ (coverReflectionTwistOriginPlace hgen' hy' hS hR hnegR hξ hN htrace e'
      _)).trans (Place.smul_eq_map_self _ _).symm,
    ← restrict_coverReflectionTwistOriginPlace_of_algebraMap_eq_coverTwistQuotient hgen hy hS hR
      hnegR hξ hN htrace e hm hgen' hy' hdm e' hq]
  refine Place.restrict_smul_of_algebraMap_eq (k := F) (K := F) (F := E') (E := E) _ _ _
    fun x ↦ e.injective ?_
  -- The quotient map intertwines the rotation by `ζ` with the rotation by `η`.
  have h := DFunLike.congr_fun (kummerTwistRotation_comp_kummerTwistQuotient hy hgen
    (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR) W.negFunctionFieldEquiv
    (W.negFunctionFieldEquiv_coverFunction n R) hy' hgen'
    (finrank_eq_of_pow_eq_coverFunction hgen' hy' hS hR hnegR) hdm
    W.negFunctionFieldEquiv_apply_apply (hξ.cyclotomicQuadraticCharacter hN htrace).toMonoidHom
    (fun g ζ ↦ hξ.restrictRootsOfUnity_eq_zpow_cyclotomicQuadraticCharacter hN htrace g hmN ζ)
    (fun g ζ ↦ hξ.restrictRootsOfUnity_eq_zpow_cyclotomicQuadraticCharacter hN htrace g
      (hdm.trans hmN) ζ)
    ζ η hη) (e' x)
  rw [AlgEquiv.restrictScalars_apply, AlgEquiv.restrictScalars_apply,
    coverTwistRotationEquiv_apply, coverTwistRotationEquiv_apply, e.apply_symm_apply,
    hq, hq, e'.apply_symm_apply]
  exact h

end WeierstrassCurve.Affine
