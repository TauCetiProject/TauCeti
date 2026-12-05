/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Multiplicity
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-!
# Branch divisors of double covers under blowups

A double cover of a scheme `X` is described by a line bundle `𝒪(A)` and a branch divisor `B`
with `𝒪(B) ≅ 𝒪(A)^{⊗ 2}`: locally the cover is `w² = f` for a local equation `f` of `B`. Let
`σ : Bl_I X ⟶ X` be a blowup with exceptional divisor `E = σ⁻¹ V(I)`, and suppose that the total
transform of `B` splits as `σ⁻¹ B = m E + S`. For the blowup of a regular closed point, `m` is
the multiplicity of `B` at the point and `S` is the strict transform of `B`, by
`Scheme.IdealSheafData.IsEffectiveCartier.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed`.

Pulling the cover back along `σ` gives `w² = e^m g` near `E`, with `e` a local equation of `E` and
`g` one of `S`. Writing `m = 2 ⌊m/2⌋ + (m mod 2)` and substituting `w = e^{⌊m/2⌋} w'` removes the
square factor, so the substituted cover is `w'² = e^{m mod 2} g`. This describes the double cover
with *transformed branch divisor* and *transformed line bundle*

`B' = S + (m mod 2) E`,  `A' = σ^* A - ⌊m/2⌋ E`.

Only the Picard identity is formalized here: the main result of this file is `2 A' = B'` in the
Picard group of the blowup
(`Scheme.IdealSheafData.IsEffectiveCartier.inv_mk_toInvertibleSheaf_branchTransform`); the double
cover itself and its normalization are not constructed. The local
substitution `w = e^k w'` itself is Mathlib's `QuadraticAlgebra.changeGenerator`, which is
injective when `e` is a nonzerodivisor and an isomorphism where `e` is a unit, that is, off `E`.

For a branch point of multiplicity `m = 1` the new branch divisor is `S + E` and `A' = σ^* A`; for
`m = 2` it is `S` and `A' = σ^* A - E`; for `m = 3` it is `S + E` and `A' = σ^* A - E`.

Ideal sheaves are written multiplicatively: the ideal sheaf of `D + D'` is the product of the ideal
sheaves of `D` and `D'`, and the Picard class of the invertible ideal sheaf of an effective Cartier
divisor `D` is the class of `𝒪(-D)`.

## Main declarations

* `Scheme.IdealSheafData.branchTransform I S m`: the ideal sheaf `S · E^{m mod 2}` of the
  transformed branch divisor `S + (m mod 2) E`.
* `Scheme.IdealSheafData.lineTransform I a m`: the Picard class of the transformed line bundle
  `A' = σ^* A - ⌊m/2⌋ E`.
* `Scheme.IdealSheafData.comap_blowupToBase_eq_pow_mul_branchTransform`: the total transform of
  `B` is the transformed branch divisor plus the even multiple `2 ⌊m/2⌋ E`.
* `Scheme.IdealSheafData.IsEffectiveCartier.mk_toInvertibleSheaf_branchTransform`: the Picard
  class of `𝒪(-B')` is `𝒪(-S) ⊗ 𝒪(-E)^{⊗ (m mod 2)}`.
* `Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf_eq_pow_mul`: the Picard
  class form of `σ⁻¹ B = m E + S`.
* `Scheme.IdealSheafData.IsEffectiveCartier.inv_mk_toInvertibleSheaf_branchTransform`: the identity
  `𝒪(B') ≅ 𝒪(A')^{⊗ 2}` in the Picard group of the blowup.
* `Scheme.IdealSheafData.IsEffectiveCartier.inv_mk_toInvertibleSheaf_branchTransform_of_isClosed`:
  the same identity for the blowup of a regular closed point, with `m` the multiplicity of `B` and
  `S` its strict transform.

## References

* I. Dolgachev, *A brief introduction to Enriques surfaces*, §4: the degree-two plane model of an
  Enriques surface and its branch curve.
* W. Barth, K. Hulek, C. Peters and A. Van de Ven, *Compact complex surfaces*, §III.7: double
  coverings and their canonical resolution, where the branch divisor and the line bundle are
  transformed as above.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The **transformed branch divisor** of a double cover under the blowup `σ : Bl_I X ⟶ X`. If the
total transform of the branch divisor `B` splits as `σ⁻¹ B = m E + S`, with `E` the exceptional
divisor, the transformed branch divisor is `S + (m mod 2) E`; its ideal sheaf is `S · E^{m mod 2}`.
-/
noncomputable def branchTransform (S : I.blowup.IdealSheafData) (m : ℕ) : I.blowup.IdealSheafData :=
  S * I.comap I.blowupToBase ^ (m % 2)

/-- The **transformed line bundle** of a double cover under the blowup `σ : Bl_I X ⟶ X`. For a
Picard class `a = [𝒪(A)]` and a branch point of multiplicity `m`, it is the class of
`𝒪(A') = σ^* 𝒪(A) ⊗ 𝒪(-E)^{⊗ ⌊m/2⌋}`, that is `A' = σ^* A - ⌊m/2⌋ E`; the Picard class of `𝒪(-E)`
is that of the exceptional ideal sheaf. -/
noncomputable def lineTransform (a : LineBundleClass X) (m : ℕ) : LineBundleClass I.blowup :=
  LineBundleClass.pullback I.blowupToBase a *
    LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf ^ (m / 2)

variable {I}

/-- The ideal sheaf of the transformed branch divisor is `S · E^{m mod 2}`. -/
theorem branchTransform_def (S : I.blowup.IdealSheafData) (m : ℕ) :
    I.branchTransform S m = S * I.comap I.blowupToBase ^ (m % 2) :=
  (rfl)

/-- At a point of even multiplicity, the transformed branch divisor is `S`. -/
@[simp]
theorem branchTransform_of_even (S : I.blowup.IdealSheafData) {m : ℕ} (hm : Even m) :
    I.branchTransform S m = S := by
  rw [branchTransform_def, Nat.even_iff.mp hm, pow_zero, mul_one]

/-- At a point of odd multiplicity, the transformed branch divisor is `S + E`. -/
@[simp]
theorem branchTransform_of_odd (S : I.blowup.IdealSheafData) {m : ℕ} (hm : Odd m) :
    I.branchTransform S m = S * I.comap I.blowupToBase := by
  rw [branchTransform_def, Nat.odd_iff.mp hm, pow_one]

/-- The transformed line bundle is `σ^* 𝒪(A) ⊗ 𝒪(-E)^{⊗ ⌊m/2⌋}`. -/
theorem lineTransform_def (a : LineBundleClass X) (m : ℕ) :
    I.lineTransform a m = LineBundleClass.pullback I.blowupToBase a *
      LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf ^ (m / 2) :=
  (rfl)

/-- At a point of even multiplicity `2 k`, the transformed line bundle is `σ^* A - k E`. -/
theorem lineTransform_two_mul (a : LineBundleClass X) (k : ℕ) :
    I.lineTransform a (2 * k) = LineBundleClass.pullback I.blowupToBase a *
      LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf ^ k := by
  rw [lineTransform_def, Nat.mul_div_cancel_left k two_pos]

/-- At a point of odd multiplicity `2 k + 1`, the transformed line bundle is `σ^* A - k E`. -/
theorem lineTransform_two_mul_add_one (a : LineBundleClass X) (k : ℕ) :
    I.lineTransform a (2 * k + 1) = LineBundleClass.pullback I.blowupToBase a *
      LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf ^ k := by
  rw [lineTransform_def, Nat.mul_add_div two_pos, Nat.div_eq_of_lt one_lt_two, add_zero]

/-- If the total transform of `B` is `m E + S`, it is also the transformed branch divisor
`S + (m mod 2) E` plus the even multiple `2 ⌊m/2⌋ E` of the exceptional divisor. -/
theorem comap_blowupToBase_eq_pow_mul_branchTransform {B : X.IdealSheafData}
    {S : I.blowup.IdealSheafData} {m : ℕ}
    (h : B.comap I.blowupToBase = I.comap I.blowupToBase ^ m * S) :
    B.comap I.blowupToBase = I.comap I.blowupToBase ^ (2 * (m / 2)) * I.branchTransform S m := by
  rw [h, branchTransform_def, mul_left_comm, ← pow_add, Nat.div_add_mod, mul_comm]

variable {B : X.IdealSheafData} {S : I.blowup.IdealSheafData} {m : ℕ}

/-- If `S` is an effective Cartier divisor on the blowup, so is the transformed branch divisor
`S + (m mod 2) E`. -/
theorem IsEffectiveCartier.isEffectiveCartier_branchTransform (hS : S.IsEffectiveCartier)
    (m : ℕ) : (I.branchTransform S m).IsEffectiveCartier :=
  TauCeti.isEffectiveCartier_mul hS
    (TauCeti.isEffectiveCartier_pow I.isEffectiveCartier_comap_blowupToBase _)

/-- **Picard class of the transformed branch divisor.** The class of `𝒪(-B')` for
`B' = S + (m mod 2) E` is `𝒪(-S) ⊗ 𝒪(-E)^{⊗ (m mod 2)}`. -/
theorem IsEffectiveCartier.mk_toInvertibleSheaf_branchTransform (hS : S.IsEffectiveCartier)
    (m : ℕ) :
    LineBundleClass.mk (hS.isEffectiveCartier_branchTransform m).toInvertibleSheaf =
      LineBundleClass.mk hS.toInvertibleSheaf *
        LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf ^ (m % 2) := by
  have hE := I.isEffectiveCartier_comap_blowupToBase
  rw [LineBundleClass.mk_toInvertibleSheaf_congr _ (TauCeti.isEffectiveCartier_mul hS
      (TauCeti.isEffectiveCartier_pow hE _)) (branchTransform_def S m),
    LineBundleClass.mk_toInvertibleSheaf_mul hS (TauCeti.isEffectiveCartier_pow hE _),
    LineBundleClass.mk_toInvertibleSheaf_pow hE]

/-- **Picard classes of a total transform.** If an effective Cartier divisor `B` has total
transform `m E + S` under a blowup `σ`, then `σ^* 𝒪(-B) ≅ 𝒪(-E)^{⊗ m} ⊗ 𝒪(-S)`. -/
theorem IsEffectiveCartier.pullback_mk_toInvertibleSheaf_eq_pow_mul (hB : B.IsEffectiveCartier)
    (h : B.comap I.blowupToBase = I.comap I.blowupToBase ^ m * S) :
    LineBundleClass.pullback I.blowupToBase (LineBundleClass.mk hB.toInvertibleSheaf) =
      LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf ^ m *
        LineBundleClass.mk (hB.of_comap_blowupToBase_eq_pow_mul h).toInvertibleSheaf := by
  have hE := I.isEffectiveCartier_comap_blowupToBase
  have hS := hB.of_comap_blowupToBase_eq_pow_mul h
  rw [hB.pullback_mk_toInvertibleSheaf (hB.comap_blowupToBase I),
    LineBundleClass.mk_toInvertibleSheaf_congr _ (TauCeti.isEffectiveCartier_mul
      (TauCeti.isEffectiveCartier_pow hE m) hS) h,
    LineBundleClass.mk_toInvertibleSheaf_mul (TauCeti.isEffectiveCartier_pow hE m) hS,
    LineBundleClass.mk_toInvertibleSheaf_pow hE]

/-- **The branch transform of a double cover under a blowup.** Let `B` be an effective Cartier
divisor on `X` and `a = [𝒪(A)]` a Picard class with `𝒪(B) ≅ 𝒪(A)^{⊗ 2}`, and suppose that the
total transform of `B` under the blowup `σ : Bl_I X ⟶ X` is `m E + S`. Then the transformed branch
divisor `B' = S + (m mod 2) E` and the transformed line bundle `A' = σ^* A - ⌊m/2⌋ E` satisfy
`𝒪(B') ≅ 𝒪(A')^{⊗ 2}`, that is `2 A' = B'` in the Picard group of the blowup. -/
theorem IsEffectiveCartier.inv_mk_toInvertibleSheaf_branchTransform (hB : B.IsEffectiveCartier)
    (h : B.comap I.blowupToBase = I.comap I.blowupToBase ^ m * S) (a : LineBundleClass X)
    (ha : (LineBundleClass.mk hB.toInvertibleSheaf)⁻¹ = a ^ 2) :
    (LineBundleClass.mk ((hB.of_comap_blowupToBase_eq_pow_mul h).isEffectiveCartier_branchTransform
        m).toInvertibleSheaf)⁻¹ = I.lineTransform a m ^ 2 := by
  have hE := I.isEffectiveCartier_comap_blowupToBase
  have hS := hB.of_comap_blowupToBase_eq_pow_mul h
  -- `σ^* 𝒪(A)^{⊗ 2} ≅ σ^* 𝒪(B) ≅ 𝒪(E)^{⊗ m} ⊗ 𝒪(S)`.
  have hsq : LineBundleClass.pullback I.blowupToBase a ^ 2 =
      (LineBundleClass.mk hE.toInvertibleSheaf ^ m *
        LineBundleClass.mk hS.toInvertibleSheaf)⁻¹ := by
    rw [← LineBundleClass.pullback_pow, ← ha, LineBundleClass.pullback_inv,
      hB.pullback_mk_toInvertibleSheaf_eq_pow_mul h]
  have hm : LineBundleClass.mk hE.toInvertibleSheaf ^ m =
      (LineBundleClass.mk hE.toInvertibleSheaf ^ (m / 2)) ^ 2 *
        LineBundleClass.mk hE.toInvertibleSheaf ^ (m % 2) := by
    rw [← pow_mul, mul_comm (m / 2), ← pow_add, Nat.div_add_mod]
  rw [hS.mk_toInvertibleSheaf_branchTransform, lineTransform_def, mul_pow, hsq, hm,
    mul_comm (LineBundleClass.mk hS.toInvertibleSheaf)]
  group

/-- **The branch transform of a double cover under the blowup of a regular closed point.** Let `B`
be an effective Cartier divisor on `X`, of multiplicity `m` at a closed point `p` with regular
local ring, and let `a = [𝒪(A)]` be a Picard class with `𝒪(B) ≅ 𝒪(A)^{⊗ 2}`. In the blowup
`σ : Bl_p X ⟶ X` with exceptional divisor `E`, the transformed branch divisor
`B' = S + (m mod 2) E`, for `S` the strict transform of `B`, and the transformed line bundle
`A' = σ^* A - ⌊m/2⌋ E` satisfy `𝒪(B') ≅ 𝒪(A')^{⊗ 2}`. -/
theorem IsEffectiveCartier.inv_mk_toInvertibleSheaf_branchTransform_of_isClosed
    [IsLocallyNoetherian X] (hB : B.IsEffectiveCartier) {p : X} (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] (a : LineBundleClass X)
    (ha : (LineBundleClass.mk hB.toInvertibleSheaf)⁻¹ = a ^ 2) :
    let I := vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)
    (LineBundleClass.mk (IsEffectiveCartier.isEffectiveCartier_branchTransform
        (hB.of_comap_blowupToBase_eq_pow_mul
          (hB.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed hp))
        (B.stalkOrder p).toNat).toInvertibleSheaf)⁻¹ =
      I.lineTransform a (B.stalkOrder p).toNat ^ 2 :=
  hB.inv_mk_toInvertibleSheaf_branchTransform
    (hB.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed hp) a ha

end AlgebraicGeometry.Scheme.IdealSheafData
