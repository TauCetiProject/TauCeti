/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Symmetry
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.FixedField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.ConstantExtension
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# Extending the base field of an elliptic cyclic cover

Let `W` be an elliptic curve over a field `F`, let `R` be a rational point and `n` an integer, and
let `L = F(W)(y)` with `y ^ m = f` be the function field of the cyclic cover `Y ^ m = f` of `W`
defined by the normalized cover function `f` (`WeierstrassCurve.Affine.coverFunction`). Let `K / F`
be a field extension. The cover function of the curve over `K`, for the image of `R`, is the image
of `f` (`WeierstrassCurve.Affine.map_coverFunction`), so the function field of the cover over `K`
is generated over `K(W)` by the image of `y`.

This file takes an extension `E` of both `K(W)` and `L`, compatible with the embedding
`F(W) → K(W)` and generated over `K(W)` by the image of `y`. Then `E` is the function field of the
cover over `K`, and it is obtained from `L` by extending constants: `E = L · K`. Suppose that `m` is
invertible in `F`. For `K / F` algebraic, the reflection of `E` is the `K`-linear extension of the
reflection of `L`. So for `K / F` separable the quotient of the cover by its reflection has the same
genus over `K` as over `F`.

## Main results

* `WeierstrassCurve.Affine.algebraMap_pow_eq_coverFunction`: the image of `y` is an `m`-th root of
  the cover function over `K`.
* `WeierstrassCurve.Affine.constantCompositum_eq_top_of_adjoin_algebraMap_eq_top`: `E = L · K`.
* `WeierstrassCurve.Affine.constantExtension_coverReflection`: the reflection is compatible with
  extension of the base field.
* `WeierstrassCurve.Affine.genus_fixedField_zpowers_coverReflection_baseChange`: so is the genus of
  its field of invariants.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  Lemma 3.1 and Proposition 5.2.
-/

public section

open TauCeti IntermediateField

open scoped IntermediateField

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F} [W.IsElliptic] [DecidableEq F]
  {L : Type*} [Field L] [Algebra W.FunctionField L] {n : ℤ} {R : W.Point} {m : ℕ} {y : L}

section Point

omit [W.IsElliptic]

variable {K : Type*} [Field K] [DecidableEq K] (σ : F →+* K)

/-- The condition `n • R ≠ -(n • R)` is preserved by extension of the base field. -/
theorem zsmul_mapAlong_ne_neg_self (hS : n • R ≠ -(n • R)) :
    n • R.mapAlong σ σ.injective ≠ -(n • R.mapAlong σ σ.injective) := by
  rw [← Point.mapAlong_zsmul, ← Point.mapAlong_neg]
  exact (Point.mapAlong_injective σ σ.injective).ne hS

/-- The condition `n • R ≠ R` is preserved by extension of the base field. -/
theorem zsmul_mapAlong_ne_self (hR : n • R ≠ R) :
    n • R.mapAlong σ σ.injective ≠ R.mapAlong σ σ.injective := by
  rw [← Point.mapAlong_zsmul]
  exact (Point.mapAlong_injective σ σ.injective).ne hR

/-- The condition `n • R ≠ -R` is preserved by extension of the base field. -/
theorem zsmul_mapAlong_ne_neg_mapAlong (hnegR : n • R ≠ -R) :
    n • R.mapAlong σ σ.injective ≠ -R.mapAlong σ σ.injective := by
  rw [← Point.mapAlong_zsmul, ← Point.mapAlong_neg]
  exact (Point.mapAlong_injective σ σ.injective).ne hnegR

end Point

variable {K : Type*} [Field K] [DecidableEq K] [Algebra F K]
  {E : Type*} [Field E] [Algebra (W.map (algebraMap F K)).FunctionField E] [Algebra L E]
  (hLE : ∀ g, algebraMap L E (algebraMap W.FunctionField L g) =
    algebraMap (W.map (algebraMap F K)).FunctionField E (FunctionField.map W (algebraMap F K) g))

include hLE in
/-- **The equation of the cover over an extension `K` of the base field**: the image in `E` of an
`m`-th root of the cover function of `R` is an `m`-th root of the cover function of the image of `R`
over `K`. -/
theorem algebraMap_pow_eq_coverFunction
    (hy : y ^ m = algebraMap W.FunctionField L (W.coverFunction n R)) :
    algebraMap L E y ^ m = algebraMap (W.map (algebraMap F K)).FunctionField E
      ((W.map (algebraMap F K)).coverFunction n
        (R.mapAlong (algebraMap F K) (algebraMap F K).injective)) := by
  rw [← map_pow, hy, hLE, map_coe_coverFunction]

variable [Algebra K E] [IsScalarTower K (W.map (algebraMap F K)).FunctionField E]

omit [W.IsElliptic] [DecidableEq F] [DecidableEq K] in
include hLE in
/-- **The function field of the cover over `K` is obtained from `L` by extending constants**: if `E`
is generated over `K(W)` by the image of the generator `y` of `L`, then `E = L · K`. -/
theorem constantCompositum_eq_top_of_adjoin_algebraMap_eq_top
    (hgen' : (W.map (algebraMap F K)).FunctionField⟮algebraMap L E y⟯ = ⊤) :
    constantCompositum L K E = ⊤ := by
  rw [constantCompositum_eq_top_iff_adjoin_range_eq_top]
  set M := IntermediateField.adjoin K (Set.range (algebraMap L E))
  have hLM (x : L) : algebraMap L E x ∈ M := subset_adjoin _ _ ⟨x, rfl⟩
  -- `M` contains `K(W)`, which is generated over `K` by `F(W)`.
  have hW : IntermediateField.adjoin K (Set.range (FunctionField.map W (algebraMap F K))) = ⊤ := by
    let := functionFieldBaseChangeAlgebra K W
    have h := constantCompositum_functionField_eq_top K W
    rwa [constantCompositum_eq_top_iff_adjoin_range_eq_top,
      algebraMap_functionFieldBaseChangeAlgebra] at h
  have hK : (⊤ : IntermediateField K (W.map (algebraMap F K)).FunctionField) ≤
      M.comap (IsScalarTower.toAlgHom K (W.map (algebraMap F K)).FunctionField E) := by
    refine hW.ge.trans (adjoin_le_iff.2 ?_)
    rintro _ ⟨g, rfl⟩
    simpa [hLE] using hLM (algebraMap W.FunctionField L g)
  rw [eq_top_iff]
  rintro z -
  have hz : z ∈ (W.map (algebraMap F K)).FunctionField⟮algebraMap L E y⟯ := hgen' ▸ mem_top
  induction hz using adjoin_induction with
  | mem x hx => exact Set.mem_singleton_iff.1 hx ▸ hLM y
  | algebraMap x => exact hK mem_top
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | inv _ _ hx => exact inv_mem hx
  | mul _ _ _ _ hx hy => exact mul_mem hx hy

variable [Algebra F L] [IsScalarTower F W.FunctionField L] [Algebra F E] [IsScalarTower F L E]
  [IsScalarTower F K E]
  (hgen : W.FunctionField⟮y⟯ = ⊤)
  (hy : y ^ m = algebraMap W.FunctionField L (W.coverFunction n R))
  (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R)
  (hgen' : (W.map (algebraMap F K)).FunctionField⟮algebraMap L E y⟯ = ⊤)

/-- **The reflection is compatible with extension of the base field**: the reflection of the cover
over `K` is the `K`-linear extension of the reflection of the cover over `F`, for `K / F` algebraic
and `m` invertible in `F`. -/
theorem constantExtension_coverReflection [Algebra.IsAlgebraic F K] (hm : (m : F) ≠ 0) :
    (coverReflection hgen hy hS hR hnegR).constantExtension
        (isIntegrallyClosedIn_of_pow_eq_coverFunction hgen hy hm hS hR hnegR)
        (constantCompositum_eq_top_of_adjoin_algebraMap_eq_top hLE hgen') =
      coverReflection hgen' (algebraMap_pow_eq_coverFunction hLE hy)
        (zsmul_mapAlong_ne_neg_self (algebraMap F K) hS)
        (zsmul_mapAlong_ne_self (algebraMap F K) hR)
        (zsmul_mapAlong_ne_neg_mapAlong (algebraMap F K) hnegR) := by
  set w' := coverReflection hgen' (algebraMap_pow_eq_coverFunction hLE hy)
    (zsmul_mapAlong_ne_neg_self (algebraMap F K) hS) (zsmul_mapAlong_ne_self (algebraMap F K) hR)
    (zsmul_mapAlong_ne_neg_mapAlong (algebraMap F K) hnegR)
  have hw'K (g : (W.map (algebraMap F K)).FunctionField) : w' (algebraMap _ E g) =
      algebraMap _ E (Affine.negFunctionFieldEquiv (W.map (algebraMap F K)) g) :=
    coverReflection_algebraMap ..
  have hw'y : w' (algebraMap L E y) = (algebraMap L E y)⁻¹ := coverReflection_apply_gen ..
  refine (AlgEquiv.eq_constantExtension _ _ _ w' fun x ↦ ?_).symm
  -- Both sides are ring homomorphisms in `x`, so it suffices to check `F(W)` and `y`.
  suffices h : (w' : E →+* E).comp (algebraMap L E) =
      (algebraMap L E).comp (coverReflection hgen hy hS hR hnegR : L →+* L) from congr($h x)
  refine TauCeti.IntermediateField.ringHom_ext_of_adjoin_eq_top hgen (RingHom.ext fun g ↦ ?_) ?_
  · simp [hLE, hw'K]
  · simp [hw'y]

/-- **The genus of the quotient by the reflection is unchanged by a separable extension of the base
field**, if `m` is invertible in `F`. -/
theorem genus_fixedField_zpowers_coverReflection_baseChange [Algebra.IsSeparable F K]
    (hm : (m : F) ≠ 0) :
    genus K (fixedField (Subgroup.zpowers (coverReflection hgen'
        (algebraMap_pow_eq_coverFunction hLE hy)
        (zsmul_mapAlong_ne_neg_self (algebraMap F K) hS)
        (zsmul_mapAlong_ne_self (algebraMap F K) hR)
        (zsmul_mapAlong_ne_neg_mapAlong (algebraMap F K) hnegR)))) =
      genus F (fixedField (Subgroup.zpowers (coverReflection hgen hy hS hR hnegR))) := by
  rw [← constantExtension_coverReflection hLE hgen hy hS hR hnegR hgen' hm,
    ← AlgEquiv.constantExtensionHom_apply, ← MonoidHom.map_zpowers,
    genus_fixedField_map_constantExtensionHom _ _ _
      (isFunctionField_of_pow_eq_coverFunction hgen hy hS hR hnegR)]

end WeierstrassCurve.Affine
