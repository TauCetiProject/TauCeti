/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Climbing.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SiegelTransvection
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The flags of a Bessel translate climb when the characters agree

Let `J` be the split form of `ϱ` hyperbolic planes and an invertible middle block `T` over a field
`K` with an involution, `h(v, v') = star v ⬝ᵥ J *ᵥ v'`, with frame `f = (e₀, …, e_{ϱ-1}, z)`, and
let `γ` preserve `J`. Let `ψ` be a nontrivial additive character of `K` such that
`ψ(σ(u)) = ψ(σ(u'))` whenever `u, u'` in the unipotent Bessel group `U` satisfy `u γ = γ u'`, where
`σ` is the sum of the entries just above the diagonal on the frame (`TauCeti.besselSimpleRootSum`).
Then the flags of `f` and `γ f` climb (`TauCeti.besselPairsClimb_of_addChar`): a pair of leading
coefficients of a common vector at an index occurs at the next index.

The proof pairs a common vector `X = f x = γ f y`, with `x`, `y` vanishing above `j`, with the
Siegel transformations `u = S(X, W, c)` and `u' = S(f y, γ⁻¹ W, c)`, for `W` representing a multiple
`t ℓ` of a linear form `ℓ` that vanishes on the first `j + 1` vectors of both frames. Both lie in
`U`, `u γ = γ u'`, and their values of `σ` are `t` times the two sides of the shifted pairing of
`TauCeti.PairOccursInColumnsAt.succ_of_forall_dual_apply_shift_eq`. As `ψ` is nontrivial, these
sides are equal. The Siegel transformations along frame combinations, and their values of `σ`, are
built over any commutative ring with an involution
(`TauCeti.exists_mem_besselU_siegelTransvection_besselFrameMatrix`).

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

section Ring

variable {K : Type*} [CommRing K] [StarRing K] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K}

omit [StarRing K] in
/-- The row vector `m F` of a frame combination: its entry `i` is `m (f_i)`. -/
theorem vecMul_besselFrameMatrix_apply (m : BesselIndex ϱ κ → K) (i : Fin (ϱ + 1)) :
    (m ᵥ* besselFrameMatrix) i = m (besselFrame i) := by
  simp [vecMul, dotProduct]

omit [StarRing K] in
/-- A form vanishing on the first `j + 1` frame vectors kills a frame combination whose coefficients
vanish above `j`. -/
theorem dotProduct_besselFrameMatrix_mulVec_eq_zero {j : Fin ϱ} {x : Fin (ϱ + 1) → K}
    (hx : ∀ i, j.castSucc < i → x i = 0) {m : BesselIndex ϱ κ → K}
    (hm : ∀ i < j.succ, m (besselFrame i) = 0) : m ⬝ᵥ (besselFrameMatrix *ᵥ x) = 0 := by
  rw [dotProduct_mulVec]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [vecMul_besselFrameMatrix_apply]
  rcases le_or_gt i j.castSucc with h | h
  · rw [hm i (h.trans_lt (Fin.castSucc_lt_succ)), zero_mul]
  · rw [hx i h, mul_zero]

/-- **A Siegel transformation along a frame combination.** Let `x` vanish above `j < ϱ` and let
`W` represent a linear form `m = h(W, ·)` that vanishes on the first `j + 1` frame vectors. Then for
`c + star c + h(W, W) = 0` the Siegel transformation `S(f x, W, c)` lies in `U`, and its value of
`σ` is `-Σ_a x_a m(f_{a+1})`. -/
theorem exists_mem_besselU_siegelTransvection_besselFrameMatrix
    (hJ : (splitGram ϱ T).IsHermitian) {j : Fin ϱ} {x : Fin (ϱ + 1) → K}
    (hx : ∀ i, j.castSucc < i → x i = 0) {W : BesselIndex ϱ κ → K}
    (hm : ∀ i < j.succ, (star W ᵥ* splitGram ϱ T) (besselFrame i) = 0) {c : K}
    (hc : c + star c + star W ⬝ᵥ splitGram ϱ T *ᵥ W = 0) :
    ∃ u ∈ besselU ϱ T,
      besselSimpleRootSum u =
        -∑ a : Fin ϱ, x a.castSucc * (star W ᵥ* splitGram ϱ T) (besselFrame a.succ) ∧
      ((u : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) =
        (splitGram ϱ T).siegelTransvection (starRingEnd K) 1 (besselFrameMatrix *ᵥ x) W c := by
  have hlast : x (Fin.last ϱ) = 0 := hx _ (Fin.castSucc_lt_last j)
  have hxe : ∀ i, (besselFrameMatrix (κ := κ) *ᵥ x) (.inr i) = 0 := by
    rintro ((i | ⟨⟩) | i) <;> simp [hlast]
  have hxx : star (besselFrameMatrix *ᵥ x) ⬝ᵥ splitGram ϱ T *ᵥ (besselFrameMatrix *ᵥ x) = 0 := by
    rw [dotProduct_mulVec]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with a | k
    · rw [vecMul_splitGram_apply_inl, Pi.star_apply, hxe, star_zero, zero_mul]
    · rw [hxe, mul_zero]
  have hxw : star (besselFrameMatrix *ᵥ x) ⬝ᵥ splitGram ϱ T *ᵥ W = 0 := by
    rw [← hJ.star_dotProduct_mulVec_comm, dotProduct_mulVec,
      dotProduct_besselFrameMatrix_mulVec_eq_zero hx hm, star_zero]
  refine ⟨unitaryGroupOf.siegelTransvection hJ hxx hxw hc,
    siegelTransvection_mem_besselU_of_lt hJ hxx hxw hc hxe (a := j + 1) (fun b hb ↦ ?_)
      fun b hb ↦ ?_, ?_, unitaryGroupOf.val_siegelTransvection hJ hxx hxw hc⟩
  · rw [← besselFrame_castSucc, besselFrameMatrix_mulVec_apply_besselFrame]
    exact hx _ (Fin.lt_def.2 (by simp only [Fin.val_castSucc]; omega))
  · have h := hm b.castSucc (Fin.lt_def.2 (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
    rwa [besselFrame_castSucc, vecMul_splitGram_apply_inl, Pi.star_apply, star_eq_zero] at h
  · rw [besselSimpleRootSum_siegelTransvection hJ hxx hxw hc hxe]
    simp_rw [← besselFrame_castSucc, besselFrameMatrix_mulVec_apply_besselFrame]

end Ring

/-- For an isometry `γ` of `J`, the vector `W' = γ⁻¹ W` has `γ W' = W` and represents the form
`h(W, γ ·)`: `star W' J = (star W J) γ`. -/
theorem _root_.Matrix.unitaryGroupOf.exists_mulVec_eq_and_star_vecMul_eq {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [StarRing R] {J : Matrix n n R} (γ : unitaryGroupOf J)
    (W : n → R) :
    ∃ W' : n → R, ((γ : GL n R) : Matrix n n R) *ᵥ W' = W ∧
      star W' ᵥ* J = star W ᵥ* J ᵥ* ((γ : GL n R) : Matrix n n R) := by
  set G : Matrix n n R := ((γ : GL n R) : Matrix n n R)
  set Gi : Matrix n n R := (((γ⁻¹ : unitaryGroupOf J) : GL n R) : Matrix n n R)
  have hGiG : Gi * G = 1 := by simp only [Gi, G, InvMemClass.coe_inv, Units.inv_mul]
  have hGGi : G * Gi = 1 := by simp only [Gi, G, InvMemClass.coe_inv, Units.mul_inv]
  have h : star Gi * J * Gi = J := mem_unitaryGroupOf_iff.1 (γ⁻¹).property
  refine ⟨Gi *ᵥ W, by rw [mulVec_mulVec, hGGi, one_mulVec], ?_⟩
  rw [star_mulVec, vecMul_vecMul, vecMul_vecMul, ← star_eq_conjTranspose]
  congr 1
  rw [← h, Matrix.mul_assoc _ Gi, hGiG, Matrix.mul_one, h]

section Field

variable {K : Type*} [Field K] [StarRing K] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K}

/-- **Agreeing characters separate the shifted pairings.** Let `γ` preserve the split form of an
invertible `T`, let `ψ` be a nontrivial additive character with `ψ(σ(u)) = ψ(σ(u'))` for `u, u'` in
`U` with `u γ = γ u'`, and let `f x = γ f y` with `x`, `y` vanishing above `j < ϱ`. For a linear
form `m` vanishing on the first `j + 1` vectors of the frame `f` and of `γ f`, the shifted pairings
`Σ_a x_a m(f_{a+1})` and `Σ_a y_a m(γ f_{a+1})` agree. -/
theorem sum_mul_eq_of_addChar (hT : IsUnit T) (hJ : (splitGram ϱ T).IsHermitian) {τ : K}
    (hτ : τ + star τ = 1) {M : Type*} [CommMonoid M] {ψ : AddChar K M} (hψ : ψ ≠ 1)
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
  obtain ⟨W', hGW', hW'⟩ := unitaryGroupOf.exists_mulVec_eq_and_star_vecMul_eq γ W
  rw [hW, neg_vecMul, smul_vecMul] at hW'
  set G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K :=
    ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
  have hG : star G * splitGram ϱ T * G = splitGram ϱ T := mem_unitaryGroupOf_iff.1 γ.property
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
    rw [← hG]
    congr 2
  have hcomm : u * γ = γ * w := by
    refine unitaryGroupOf.ext ?_
    simp only [Subgroup.coe_mul, Units.val_mul, hu', hw']
    rw [mul_siegelTransvection hGσ, ← hxy, hGW']
  have h := hagree u hu w hw hcomm
  rw [hσu, hσw, hW, hW'] at h
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]
    at h
  simpa only [Finset.mul_sum, mul_left_comm t, mul_comm _ t] using h

/-- **The flags climb when the characters agree.** Let `γ` preserve the split form of an invertible
`T` with `τ + star τ = 1` for some `τ`, and let `ψ` be a nontrivial additive character with
`ψ(σ(u)) = ψ(σ(u'))` whenever `u, u'` in `U` satisfy `u γ = γ u'`. Then every pair of leading
coefficients of a common vector of the flags of `f` and `γ f` at an index also occurs at the next
index. -/
theorem besselPairsClimb_of_addChar (hT : IsUnit T) (hJ : (splitGram ϱ T).IsHermitian) {τ : K}
    (hτ : τ + star τ = 1) {M : Type*} [CommMonoid M] {ψ : AddChar K M} (hψ : ψ ≠ 1)
    {γ : unitaryGroupOf (splitGram ϱ T)}
    (hagree : ∀ u ∈ besselU ϱ T, ∀ u' ∈ besselU ϱ T, u * γ = γ * u' →
      ψ (besselSimpleRootSum u) = ψ (besselSimpleRootSum u')) :
    BesselPairsClimb
      ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) := by
  refine besselPairsClimb_of_forall_sum_mul_eq fun j x y m hxy hx hy hm hmγ ↦ ?_
  exact sum_mul_eq_of_addChar hT hJ hτ hψ hagree hxy hx hy hm hmγ

end Field

end TauCeti
