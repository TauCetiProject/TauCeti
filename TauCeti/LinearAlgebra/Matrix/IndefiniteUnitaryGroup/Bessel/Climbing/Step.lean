/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Climbing.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SiegelTransvection
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# The flags of a Bessel translate climb when the characters agree

Let `J` be the split form of `ϱ` hyperbolic planes and a middle block `T` over a field `K` with an
involution, `h(v, v') = star v ⬝ᵥ J *ᵥ v'`, with frame `f = (e₀, …, e_{ϱ-1}, z)`. Let `T` be
invertible, let `J` be Hermitian, let some `τ` satisfy `τ + star τ = 1`, and let `γ` preserve `J`.
Let `ψ` be a nontrivial additive character of `K` such that `ψ(σ(u)) = ψ(σ(u'))` whenever `u, u'`
in the unipotent Bessel group `U` satisfy `u γ = γ u'`, where `σ` is the sum of the entries just
above the diagonal on the frame (`TauCeti.besselSimpleRootSum`). Then the flags of `f` and `γ f`
climb (`TauCeti.besselPairsClimb_of_addChar`): a pair of leading coefficients of a common vector at
an index occurs at the next index.

The proof pairs a common vector `X = f x = γ f y`, with `x`, `y` vanishing above `j`, with the
Siegel transformations `u = S(X, W, c)` and `u' = S(f y, γ⁻¹ W, c)`, for `W` representing the
multiple `-t ℓ` of a linear form `ℓ` that vanishes on the first `j + 1` vectors of both frames.
Both lie in `U` (`TauCeti.exists_mem_besselU_siegelTransvection_besselFrameMatrix`), `u γ = γ u'`,
and their values of `σ` are `t` times the two sides of the shifted pairing of
`TauCeti.PairOccursInColumnsAt.succ_of_forall_dual_apply_shift_eq`. As `ψ` is nontrivial, these
sides are equal.

## References

Adapted from `New.Filling.pairOccursAt_succ` and `New.Filling.CharsAgree.pairOccursAt_mono`
(`src/New/Spanning/Unfolding/Climbing.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, Copyright
2026 Anthropic, PBC), which descends from lsernau/grh-lean. There `ψ` is the finite adelic character
of a CM field and `γ` a rational element; here they are any nontrivial additive character and any
isometry of the split form.
-/

public section

open Matrix

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

section Field

variable {K : Type*} [Field K] [StarRing K] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K}

/-- **The shifted pairings agree when the characters agree.** Let `γ` preserve the Hermitian split
form `J` of an invertible `T`, let `τ + star τ = 1`, let `ψ` be a nontrivial additive character
with `ψ(σ(u)) = ψ(σ(u'))` for `u, u'` in `U` with `u γ = γ u'`, and let `f x = γ f y` with `x`, `y`
vanishing above `j < ϱ`. For a linear form `m` vanishing on the first `j + 1` vectors of the frame
`f` and of `γ f`, the shifted pairings `Σ_a x_a m(f_{a+1})` and `Σ_a y_a m(γ f_{a+1})` agree. -/
theorem sum_mul_besselFrame_succ_eq_of_addChar (hT : IsUnit T)
    (hJ : (splitGram ϱ T).IsHermitian) {τ : K} (hτ : τ + star τ = 1) {M : Type*} [CommMonoid M]
    {ψ : AddChar K M} (hψ : ψ ≠ 1)
    {γ : unitaryGroupOf (splitGram ϱ T)}
    (hagree : ∀ u ∈ besselU ϱ T, ∀ u' ∈ besselU ϱ T, u * γ = γ * u' →
      ψ (besselSimpleRootSum u) = ψ (besselSimpleRootSum u'))
    {j : Fin ϱ} {x y : Fin (ϱ + 1) → K}
    (hxy : besselFrameMatrix *ᵥ x =
      ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ
        (besselFrameMatrix *ᵥ y))
    (hx : ∀ i, j.castSucc < i → x i = 0) (hy : ∀ i, j.castSucc < i → y i = 0)
    {m : BesselIndex ϱ κ → K} (hm : ∀ i < j.succ, m (besselFrame i) = 0)
    (hmγ : ∀ i < j.succ,
      (m ᵥ* ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K))
        (besselFrame i) = 0) :
    ∑ a : Fin ϱ, x a.castSucc * m (besselFrame a.succ) =
      ∑ a : Fin ϱ, y a.castSucc *
        (m ᵥ* ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K))
          (besselFrame a.succ) := by
  refine AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ) ?_
  ext t
  simp only [AddChar.mulShift_apply]
  -- `W` represents `-t m`, and `W' = γ⁻¹ W` represents `-t m γ`.
  obtain ⟨W₀, hW₀⟩ := vecMul_surjective_iff_isUnit.2 (isUnit_splitGram ϱ hT) (-(t • m))
  set W := star W₀
  have hW : star W ᵥ* splitGram ϱ T = -(t • m) := by rw [star_star]; exact hW₀
  set G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K :=
    ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
  have hG : star G * splitGram ϱ T * G = splitGram ϱ T := mem_unitaryGroupOf_iff.1 γ.property
  -- `W' = γ⁻¹ W` has `γ W' = W` and represents `-t m γ`.
  set W' := (((γ : GL (BesselIndex ϱ κ) K)⁻¹ : GL (BesselIndex ϱ κ) K) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ W
  have hGW' : G *ᵥ W' = W := GeneralLinearGroup.mulVec_inv_mulVec _ W
  have hW' : star W' ᵥ* splitGram ϱ T = -(t • (m ᵥ* G)) := by
    rw [star_val_inv_mulVec_vecMul_of_mem_unitaryGroupOf γ.property, hW, neg_vecMul, smul_vecMul]
  set c := -(τ * (star W ⬝ᵥ splitGram ϱ T *ᵥ W))
  have hself : star (star W ⬝ᵥ splitGram ϱ T *ᵥ W) = star W ⬝ᵥ splitGram ϱ T *ᵥ W :=
    hJ.star_dotProduct_mulVec_comm W W
  have hc : c + star c + star W ⬝ᵥ splitGram ϱ T *ᵥ W = 0 := by
    simp only [c, star_neg, star_mul', hself]
    linear_combination (-(star W ⬝ᵥ splitGram ϱ T *ᵥ W)) * hτ
  have hc' : c + star c + star W' ⬝ᵥ splitGram ϱ T *ᵥ W' = 0 := by
    have h := mem_unitaryGroupOf_iff_forall_dotProduct.1 γ.property W' W'
    rw [hGW'] at h
    rwa [← h]
  have hmW : ∀ i < j.succ, (star W ᵥ* splitGram ϱ T) (besselFrame i) = 0 := fun i hi ↦ by
    simp [hW, hm i hi]
  have hmW' : ∀ i < j.succ, (star W' ᵥ* splitGram ϱ T) (besselFrame i) = 0 := fun i hi ↦ by
    simp [hW', hmγ i hi]
  obtain ⟨u, hu, hσu, hu'⟩ := exists_mem_besselU_siegelTransvection_besselFrameMatrix hJ hx hmW hc
  obtain ⟨w, hw, hσw, hw'⟩ :=
    exists_mem_besselU_siegelTransvection_besselFrameMatrix hJ hy hmW' hc'
  have hGσ : (G.map (starRingEnd K))ᵀ * splitGram ϱ T * G = splitGram ϱ T := by
    rw [transpose_map_starRingEnd, ← star_eq_conjTranspose]
    exact hG
  have hcomm : u * γ = γ * w := by
    refine unitaryGroupOf.ext ?_
    simp only [Subgroup.coe_mul, Units.val_mul, hu', hw']
    rw [mul_siegelTransvection hGσ, ← hxy, hGW']
  have h := hagree u hu w hw hcomm
  rw [hσu, hσw, hW, hW'] at h
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]
    at h
  simpa only [Finset.mul_sum, mul_left_comm t, mul_comm _ t] using h

/-- **The flags climb when the characters agree.** Let `γ` preserve the Hermitian split form `J` of
an invertible `T`, let `τ + star τ = 1` for some `τ`, and let `ψ` be a nontrivial additive
character with `ψ(σ(u)) = ψ(σ(u'))` whenever `u, u'` in `U` satisfy `u γ = γ u'`. Then every pair
of leading coefficients of a common vector of the flags of `f` and `γ f` at an index also occurs at
the next index. -/
theorem besselPairsClimb_of_addChar (hT : IsUnit T) (hJ : (splitGram ϱ T).IsHermitian) {τ : K}
    (hτ : τ + star τ = 1) {M : Type*} [CommMonoid M] {ψ : AddChar K M} (hψ : ψ ≠ 1)
    {γ : unitaryGroupOf (splitGram ϱ T)}
    (hagree : ∀ u ∈ besselU ϱ T, ∀ u' ∈ besselU ϱ T, u * γ = γ * u' →
      ψ (besselSimpleRootSum u) = ψ (besselSimpleRootSum u')) :
    BesselPairsClimb
      ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) := by
  refine besselPairsClimb_of_forall_sum_mul_eq fun j x y m hxy hx hy hm hmγ ↦ ?_
  exact sum_mul_besselFrame_succ_eq_of_addChar hT hJ hτ hψ hagree hxy hx hy hm hmγ

end Field

end TauCeti
