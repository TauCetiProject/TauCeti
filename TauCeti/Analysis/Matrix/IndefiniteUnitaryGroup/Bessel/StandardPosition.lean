/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Norm
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.StandardPosition
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Bessel length bounds for unitary positions

Let `𝕜` be an `RCLike` field and `J₁ = splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))` the split form
of signature `(card κ + ϱ, ϱ + 1)`. Every unitary position `(v, i₀)` of `U(κ)` in `U(J₁)`
automatically has last-vector norm `-1` by signature counting
(`TauCeti.IsUnitaryPosition.gram_last_eq_neg_one`).

For any `x ∈ U(J₁)` carrying `v` to `besselFrameMatrix`, if the columns of `v` extend to a family
`w 0, …, w (2 * ϱ)` of Euclidean norm at most `M` with triangular antidiagonal `J₁`-pairings, then
`x` has graded Bessel length at most `(4 * ϱ + 4) * M`
(`TauCeti.besselLength_splitGramGrading_le_of_mul_eq_besselFrameMatrix`). When the involution on `𝕜`
is nontrivial (`∃ z : 𝕜, star z ≠ z`), combining this with Witt's theorem
(`TauCeti.IsUnitaryPosition.exists_mul_eq_besselFrameMatrix`) yields such an `x` for every unitary
position `(v, i₀)` in `U(J₁)`
(`TauCeti.IsUnitaryPosition.exists_mul_eq_besselFrameMatrix_and_besselLength_le`), and transporting
along a unitary frame `p` with `pᴴ J₁ p = J` gives the entrywise bound
`(4 * ϱ + 4) * (√r * M)` where `r = Fintype.card (BesselIndex ϱ κ)`
(`TauCeti.IsUnitaryPosition.exists_mul_mul_eq_besselFrameMatrix_and_besselLength_le`).

## Provenance

Adapted from `New.DiscreteSeries.IsPosition.exists_mul_eq_frameCols_and_besselLength_le` and
`New.DiscreteSeries.norm_frame_mulVec_le` in `grh/src/New/Spanning/Bessel/LargeFunction.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from `ℂ` to `[RCLike 𝕜]` (with `∃ z, star z ≠ z` for the
Witt existence results), deriving the last-vector sign `-1` over `RCLike` fields, and using the
linear constant `4 * ϱ + 4` from `TauCeti.besselLength_le_of_antidiagonal_pairing`.
-/

public section

open Matrix Module
open scoped InnerProductSpace

namespace TauCeti

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (𝕜 ϱ κ) in
/-- The split form `splitGram ϱ (middleGram 1)` is negative definite on a subspace of dimension
`ϱ + 1`, spanned by `e_a - e*_a` (`a : Fin ϱ`) and `z`. -/
private theorem exists_finrank_neg_splitGram :
    ∃ W : Submodule 𝕜 (BesselIndex ϱ κ → 𝕜),
      finrank 𝕜 W = ϱ + 1 ∧
        ∀ u ∈ W, u ≠ 0 →
          RCLike.re (star u ⬝ᵥ splitGram ϱ (middleGram (κ := κ) (1 : 𝕜)) *ᵥ u) < 0 := by
  let f : (Fin ϱ ⊕ Unit → 𝕜) →ₗ[𝕜] (BesselIndex ϱ κ → 𝕜) :=
    { toFun d
        | .inl a => d (.inl a)
        | .inr (.inl (.inl _)) => 0
        | .inr (.inl (.inr ())) => d (.inr ())
        | .inr (.inr a) => -d (.inl a)
      map_add' _ _ := by ext (_ | ((_ | _) | _)) <;> simp [add_comm]
      map_smul' _ _ := by ext (_ | ((_ | _) | _)) <;> simp }
  have hf_inj : Function.Injective f := fun d d' h ↦ by
    ext (a | _)
    · exact congrFun h (.inl a)
    · exact congrFun h (BesselIndex.z ϱ κ)
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hf_inj, finrank_fintype_fun_eq_card]
    simp
  · rintro _ ⟨d, rfl⟩ hd
    have hz : (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜)) *ᵥ f d) (BesselIndex.z ϱ κ) =
        -d (.inr ()) := by
      simp [mulVec, dotProduct, Fintype.sum_sum_type, f]
    have hneg : RCLike.re (star (f d) ⬝ᵥ splitGram ϱ (middleGram (κ := κ) (1 : 𝕜)) *ᵥ f d) =
        -(2 * ∑ a : Fin ϱ, ‖d (.inl a)‖ ^ 2 + ‖d (.inr ())‖ ^ 2) := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit,
        Pi.star_apply, RCLike.star_def, f, LinearMap.coe_mk, AddHom.coe_mk,
        splitGram_mulVec_apply_inl, splitGram_mulVec_apply_eStar, map_zero, zero_mul,
        Finset.sum_const_zero, zero_add, map_add, map_sum, map_neg, mul_neg, neg_mul,
        RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk, BesselIndex.z] at hz
      rw [hz, Finset.sum_neg_distrib, mul_neg, map_neg, RCLike.conj_mul, ← RCLike.ofReal_pow,
        RCLike.ofReal_re]
      ring
    rw [hneg, neg_lt_zero]
    by_contra hle
    push Not at hle
    apply hd
    suffices d = 0 by simp [this]
    ext (a | _)
    · have hsum : ∑ b : Fin ϱ, ‖d (.inl b)‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖d (.inr ())‖]
      have ha : ‖d (.inl a)‖ ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖d (.inl b)‖) (Finset.mem_univ a)).trans hsum
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ha (sq_nonneg _)))
    · have hu : ‖d (.inr ())‖ ^ 2 ≤ 0 := by
        linarith [Finset.sum_nonneg (s := Finset.univ) fun b _ ↦ sq_nonneg ‖d (.inl b)‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hu (sq_nonneg _)))

/-- Over an `RCLike` field, every unitary position `(v, i₀)` of `U(κ)` in
`U(splitGram ϱ (middleGram 1))` has last-vector norm `-1`: a positive last-vector norm would give a
positive semidefinite subspace of dimension `card κ + ϱ + 1` meeting a negative definite subspace
of dimension `ϱ + 1` only at `0`, exceeding `card (BesselIndex ϱ κ) = card κ + 2 * ϱ + 1`. -/
theorem IsUnitaryPosition.gram_last_eq_neg_one
    {v : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) 𝕜} {i₀ : Matrix (BesselIndex ϱ κ) κ 𝕜}
    (hP : IsUnitaryPosition (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))) 1 ϱ v i₀) :
    (vᴴ * splitGram ϱ (middleGram (κ := κ) (1 : 𝕜)) * v) (Fin.last ϱ) (Fin.last ϱ) = -1 := by
  refine hP.gram_last.resolve_left fun h1 ↦ ?_
  let J₁ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜 :=
    splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))
  have hJ₁ : J₁.IsHermitian := isHermitian_splitGram (isHermitian_middleGram (by simp))
  have hnonneg : ∀ c : κ ⊕ Fin (ϱ + 1) → 𝕜,
      0 ≤ RCLike.re (star (fromCols i₀ v *ᵥ c) ⬝ᵥ J₁ *ᵥ (fromCols i₀ v *ᵥ c)) := by
    intro c
    rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, hP.gram_fromCols hJ₁, hP.gram_eq_single, h1,
      fromBlocks_mulVec]
    have hsing : ∑ a : Fin (ϱ + 1), star (c (.inr a)) *
        (single (Fin.last ϱ) (Fin.last ϱ) (1 : 𝕜) *ᵥ (c ∘ Sum.inr)) a =
        star (c (.inr (Fin.last ϱ))) * c (.inr (Fin.last ϱ)) := by
      simp [mulVec, dotProduct, single_apply, ite_and]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mulVec,
      zero_mulVec, add_zero, zero_add, Function.comp_apply, Pi.star_apply]
    rw [hsing]
    simp only [RCLike.star_def, map_add, map_sum, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
    positivity
  obtain ⟨W, hWdim, hWneg⟩ := exists_finrank_neg_splitGram 𝕜 ϱ κ
  obtain ⟨L, hL⟩ := hP.exists_mul_fromCols_eq_one (by simp)
  have hfc_inj : Function.Injective (fromCols i₀ v).mulVecLin := fun c c' h ↦ by
    simpa only [mulVecLin_apply, mulVec_mulVec, hL, one_mulVec] using congrArg (L *ᵥ ·) h
  have hdisj : LinearMap.range (fromCols i₀ v).mulVecLin ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro u ⟨⟨c, rfl⟩, huW⟩
    by_contra hu0
    exact not_lt_of_ge (hnonneg c) (hWneg _ huW hu0)
  have hle := Submodule.finrank_le (LinearMap.range (fromCols i₀ v).mulVecLin ⊔ W)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (fromCols i₀ v).mulVecLin) W
  rw [hdisj, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hfc_inj,
    finrank_fintype_fun_eq_card, hWdim] at hsum
  rw [hsum, finrank_fintype_fun_eq_card] at hle
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hle
  omega

/-- **Graded Bessel length bound for an isometry carrying a frame to `besselFrameMatrix`.** If
`x ∈ U(splitGram ϱ (middleGram 1))` satisfies `x * v = besselFrameMatrix` and the columns of `v`
extend to `w 0, …, w (2 * ϱ)` of Euclidean norm at most `M` with triangular antidiagonal pairings,
then `x` has graded Bessel length at most `(4 * ϱ + 4) * M`. -/
theorem besselLength_splitGramGrading_le_of_mul_eq_besselFrameMatrix
    (x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))))
    {v : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) 𝕜}
    (hxv : ((x : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) * v =
      besselFrameMatrix)
    {M : ℝ} {w : ℕ → EuclideanSpace 𝕜 (BesselIndex ϱ κ)}
    (hw : ∀ a : Fin (ϱ + 1), w a = WithLp.toLp 2 (v.col a))
    (hM : ∀ a ≤ 2 * ϱ, ‖w a‖ ≤ M)
    (hzero : ∀ (a : ℕ) (b : Fin (ϱ + 1)), ϱ < a → a + b < 2 * ϱ →
      ⟪w a, (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))).toEuclideanLin (w b)⟫_𝕜 = 0)
    (hdiag : ∀ (a : ℕ) (b : Fin (ϱ + 1)), ϱ < a → a + b = 2 * ϱ →
      1 ≤ ‖⟪w a, (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))).toEuclideanLin (w b)⟫_𝕜‖) :
    besselLength ((splitGramGrading κ ϱ (1 : 𝕜)).unitaryGroupEquiv x) ≤
      (4 * (ϱ : ℝ) + 4) * M := by
  let e := gradedSplitEquiv κ ϱ
  let V : ℕ → EuclideanSpace 𝕜 (κ ⊕ Fin (2 * ϱ + 1)) :=
    fun a ↦ WithLp.toLp 2 ((w a).ofLp ∘ e)
  have hnorm (a : ℕ) : ‖V a‖ = ‖w a‖ := PiLp.norm_toLp_comp_equiv e (w a).ofLp
  have hpair (a b : ℕ) :
      ⟪V a, (gradedGram κ (2 * ϱ + 1) (1 : 𝕜)).toEuclideanLin (V b)⟫_𝕜 =
        ⟪w a, (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))).toEuclideanLin (w b)⟫_𝕜 := by
    simp only [V, e, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      gradedGram_eq_submatrix_splitGram, Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id]
    exact comp_equiv_dotProduct_comp_equiv
      (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜)) *ᵥ (w b).ofLp) (star (w a).ofLp) e
  have hV (i : Fin ((2 * ϱ + 1 + 1) / 2)) :
      gradedBesselFrameVector ((splitGramGrading κ ϱ (1 : 𝕜)).unitaryGroupEquiv x) i = V i := by
    have hinv : ((x⁻¹ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜)))) :
        GL (BesselIndex ϱ κ) 𝕜).val * besselFrameMatrix = v := by
      rw [← hxv, ← Matrix.mul_assoc, Subgroup.coe_inv, Units.inv_mul, Matrix.one_mul]
    ext j
    have hinv_eq : (((((splitGramGrading κ ϱ (1 : 𝕜)).unitaryGroupEquiv x) :
        GL (κ ⊕ Fin (2 * ϱ + 1)) 𝕜)⁻¹ : GL _ 𝕜) : Matrix _ _ 𝕜) =
        (((splitGramGrading κ ϱ (1 : 𝕜)).unitaryGroupEquiv x⁻¹ :
          GL (κ ⊕ Fin (2 * ϱ + 1)) 𝕜).val : Matrix _ _ 𝕜) := by
      rw [map_inv, Subgroup.coe_inv]
    rw [gradedBesselFrameVector_apply, hinv_eq, Matrix.Grading.coe_unitaryGroupEquiv,
      splitGramGrading_indexEquiv, Equiv.symm_symm, Matrix.submatrix_apply]
    have hidx : e (gradedBesselFrameIndex κ (2 * ϱ + 1) i) = besselFrame ⟨i.val, by omega⟩ := by
      simpa [gradedBesselFrameIndex_apply] using
        gradedSplitEquiv_gradedBesselFrameIndex (X := κ) (ϱ := ϱ) ⟨i.val, by omega⟩
    rw [hidx]
    simpa [V, hw ⟨i.val, by omega⟩, Matrix.mul_apply] using congrFun₂ hinv (e j) ⟨i.val, by omega⟩
  exact besselLength_le_of_antidiagonal_pairing ((splitGramGrading κ ϱ (1 : 𝕜)).unitaryGroupEquiv x)
    hV (fun a ha ↦ (hnorm a).le.trans (hM a ha))
    (fun a b ha hab ↦ by rw [hpair]; exact hzero a b ha hab)
    (fun a b ha hab ↦ by rw [hpair]; exact hdiag a b ha hab)

/-- **Witt's theorem with a Bessel length bound.** Over an `RCLike` field whose involution is not
the identity (`∃ z : 𝕜, star z ≠ z`), if `(v, i₀)` is a unitary position of `U(κ)` in
`U(splitGram ϱ (middleGram 1))` whose columns extend to `w 0, …, w (2 * ϱ)` of Euclidean norm at
most `M` with triangular antidiagonal pairings, then some `x` carries `(v, i₀)` to
`(besselFrameMatrix, besselInclusionMatrix)` with graded Bessel length at most
`(4 * ϱ + 4) * M`. -/
theorem IsUnitaryPosition.exists_mul_eq_besselFrameMatrix_and_besselLength_le
    (hσ : ∃ z : 𝕜, star z ≠ z)
    {v : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) 𝕜} {i₀ : Matrix (BesselIndex ϱ κ) κ 𝕜}
    (hP : IsUnitaryPosition (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))) 1 ϱ v i₀)
    {M : ℝ} {w : ℕ → EuclideanSpace 𝕜 (BesselIndex ϱ κ)}
    (hw : ∀ a : Fin (ϱ + 1), w a = WithLp.toLp 2 (v.col a))
    (hM : ∀ a ≤ 2 * ϱ, ‖w a‖ ≤ M)
    (hzero : ∀ (a : ℕ) (b : Fin (ϱ + 1)), ϱ < a → a + b < 2 * ϱ →
      ⟪w a, (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))).toEuclideanLin (w b)⟫_𝕜 = 0)
    (hdiag : ∀ (a : ℕ) (b : Fin (ϱ + 1)), ϱ < a → a + b = 2 * ϱ →
      1 ≤ ‖⟪w a, (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))).toEuclideanLin (w b)⟫_𝕜‖) :
    ∃ x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))),
      ((x : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) * i₀ =
          besselInclusionMatrix ∧
        ((x : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) * v =
          besselFrameMatrix ∧
        besselLength ((splitGramGrading κ ϱ (1 : 𝕜)).unitaryGroupEquiv x) ≤
          (4 * (ϱ : ℝ) + 4) * M := by
  obtain ⟨x, hxi, hxv⟩ := hP.exists_mul_eq_besselFrameMatrix hσ hP.gram_last_eq_neg_one
  exact ⟨x, hxi, hxv,
    besselLength_splitGramGrading_le_of_mul_eq_besselFrameMatrix x hxv hw hM hzero hdiag⟩

/-- **Unitary change-of-frame version with entrywise vector bounds.** Over an `RCLike` field whose
involution is not the identity (`∃ z : 𝕜, star z ≠ z`), if `p ∈ U(BesselIndex ϱ κ)` satisfies
`pᴴ * splitGram ϱ (middleGram 1) * p = J` and `(v, i₀)` is a unitary position in `U(J)` extending to
`w 0, …, w (2 * ϱ)` with entrywise bound `M` and antidiagonal `J`-pairings, then some
`x ∈ U(splitGram ϱ (middleGram 1))` carries `(p * v, p * i₀)` to
`(besselFrameMatrix, besselInclusionMatrix)` with graded Bessel length at most
`(4 * ϱ + 4) * (√(Fintype.card (BesselIndex ϱ κ)) * M)`. -/
theorem IsUnitaryPosition.exists_mul_mul_eq_besselFrameMatrix_and_besselLength_le
    (hσ : ∃ z : 𝕜, star z ≠ z) {J : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜}
    (p : unitaryGroup (BesselIndex ϱ κ) 𝕜)
    (hp : (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜)ᴴ *
      splitGram ϱ (middleGram (κ := κ) (1 : 𝕜)) * p = J)
    {v : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) 𝕜} {i₀ : Matrix (BesselIndex ϱ κ) κ 𝕜}
    (hP : IsUnitaryPosition J 1 ϱ v i₀)
    {M : ℝ} {w : ℕ → BesselIndex ϱ κ → 𝕜}
    (hw : ∀ a : Fin (ϱ + 1), w a = v.col a)
    (hw_le : ∀ a ≤ 2 * ϱ, ∀ i : BesselIndex ϱ κ, ‖w a i‖ ≤ M)
    (hzero : ∀ (a : ℕ) (b : Fin (ϱ + 1)), ϱ < a → a + b < 2 * ϱ →
      star (w a) ⬝ᵥ J *ᵥ w b = 0)
    (hdiag : ∀ (a : ℕ) (b : Fin (ϱ + 1)), ϱ < a → a + b = 2 * ϱ →
      1 ≤ ‖star (w a) ⬝ᵥ J *ᵥ w b‖) :
    ∃ x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))),
      ((x : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) *
          (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) * i₀ = besselInclusionMatrix ∧
        ((x : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) *
          (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) * v = besselFrameMatrix ∧
        besselLength ((splitGramGrading κ ϱ (1 : 𝕜)).unitaryGroupEquiv x) ≤
          (4 * (ϱ : ℝ) + 4) * (Real.sqrt (Fintype.card (BesselIndex ϱ κ)) * M) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hw_le 0 (Nat.zero_le _) (BesselIndex.z ϱ κ))
  let P : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜 := p
  have hp_mul : Pᴴ * P = 1 := mem_unitaryGroup_iff'.mp p.property
  have hp_inj : Function.Injective P.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Unitary.isUnit_coe (U := p))
  let W : ℕ → EuclideanSpace 𝕜 (BesselIndex ϱ κ) := fun a ↦ WithLp.toLp 2 (P *ᵥ w a)
  have hW_norm (a : ℕ) (ha : a ≤ 2 * ϱ) :
      ‖W a‖ ≤ Real.sqrt (Fintype.card (BesselIndex ϱ κ)) * M := by
    dsimp only [W]
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hp_mul]
    exact (PiLp.norm_le_sqrt_card_mul_norm_ofLp (WithLp.toLp 2 (w a))).trans
      (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hM).mpr (hw_le a ha))
        (Real.sqrt_nonneg _))
  have hW_pair (a b : ℕ) :
      ⟪W a, (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))).toEuclideanLin (W b)⟫_𝕜 =
        star (w a) ⬝ᵥ J *ᵥ w b := by
    simp only [W, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, P]
    rw [dotProduct_comm, ← hp, ← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec]
  obtain ⟨x, hxi, hxv, hlen⟩ :=
    (hP.mul_left hp_inj hp).exists_mul_eq_besselFrameMatrix_and_besselLength_le hσ (w := W)
      (fun a ↦ by simp [W, hw a, Matrix.col_mul_eq_mulVec_col]) hW_norm
      (fun a b ha hab ↦ by rw [hW_pair]; exact hzero a b ha hab)
      (fun a b ha hab ↦ by rw [hW_pair]; exact hdiag a b ha hab)
  exact ⟨x, by rwa [← Matrix.mul_assoc] at hxi, by rwa [← Matrix.mul_assoc] at hxv, hlen⟩

end RCLike

end TauCeti
