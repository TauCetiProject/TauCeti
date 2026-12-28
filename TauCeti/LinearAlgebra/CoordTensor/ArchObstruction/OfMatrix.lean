/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.ArchObstruction.Basic
public import TauCeti.LinearAlgebra.CoordTensor.ForcedValue
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.NumberTheory.NumberField.Global.Places.Determinant
import TauCeti.NumberTheory.NumberField.Global.Places.Height

/-!
# The archimedean obstruction and the height inequality at a matrix

Let `H` be a local price for the trivial absolute value of a number field `K` at a width function
`W` (`TauCeti.IsLocalPrice`), and let `M` be a nonzero `m × n` matrix of rank `r` with entries in
the ring of integers, read as a tensor `T` at two sites `a ≠ b` (`TauCeti.CoordTensor.ofMatrix`).
Then `H` has the archimedean obstruction at `T` at all rates `α, γ > 0`
(`TauCeti.IsLocalPrice.hasArchObstruction_ofMatrix`), and satisfies the height inequality at `T`
with the bound `(1/2) log₂ r` (`TauCeti.IsLocalPrice.heightInequality_ofMatrix`): for every finite
set `s` of finite places, all reals `β_v` and every `δ > 0`, if for infinitely many `k` and every
`v ∈ s` the power `T^⊗k` is within `2^(k β_v)` at `v`, entrywise, of some tensor `Z_v` with
`H(Z_v) ≤ k (H(T) - δ)`, then `∑_(v ∈ s) β_v + arch T ≥ (1/2) log₂ r`.

The obstruction holds in a stronger form: at given rates `α, γ > 0`, all large powers `T^⊗k`, and
not only one, have no decomposition `E + Z` with `‖E‖_w ≤ 2^(-α k)` at every infinite place `w` and
`H(Z) ≤ k (H(T) - γ)`
(`TauCeti.IsLocalPrice.eventually_not_exists_coeff_npowRec_ofMatrix_eq_add`).

The proofs go through the minors of the flattening of `T^⊗k` across `a`.

* *Cheaper tensors have small minors.* With `g = W {a, b}`, `H(T) = g log₂ r`
  (`TauCeti.IsLocalPrice.apply_ofMatrix_of_trivial`). The square submatrices of the flattening
  across `a` of a tensor `Z` at the two sites are integral restrictions of `Z`
  (`TauCeti.CoordTensor.isIntegralRestriction_ofMatrix_submatrix_flattening`), of value `g` times
  `log₂` of their rank. So if `H(Z) ≤ k (H(T) - δ)`, these submatrices have rank at most
  `θ^k r^k`, with `θ = 2^(-δ/g)` for `g > 0` and `θ = 0` for `g = 0`.
* *A nonzero minor of the power.* The flattening of `T^⊗k` across `a` has rank `N = r^k`
  (`TauCeti.CoordTensor.flatRank_npowRec`, `TauCeti.CoordTensor.flatRank_ofMatrix`), so it has a
  square submatrix `B` of size `N` with determinant `μ ≠ 0`. The determinant `μ` is an algebraic
  integer, and at every infinite place `w` the Euclidean norm of the entries of `B` is at most
  `‖T‖_w^k` (`TauCeti.CoordTensor.archNorm_coeff_npowRec`).
* *The product formula* bounds the sum of `log₂ |μ|_w` over the infinite places from below by
  minus the sum of `log₂ |μ|_v` over the places `v ∈ s`, and in particular by `0`.
* *Obstruction.* If `T^⊗k = E + Z` with `‖E‖_w ≤ 2^(-α k)` and `Z` cheaper, the submatrix `Z'` of
  `Z` matching `B` has rank `q ≤ θ^k N`, and at every infinite place
  `w (μ) ≤ ‖B‖_w^q ‖B - Z'‖_w^(N - q)`
  (`NumberField.InfinitePlace.apply_det_le_archNorm_pow_mul_archNorm_sub_pow`). Averaging over `w`
  gives `0 ≤ q k arch T - (N - q) α k`, so `α ≤ θ^k (α + arch T)`, which fails for large `k`.
* *Height inequality.* At `v ∈ s` with `β_v < 0`, the submatrix `B` is entrywise within `2^(k β_v)`
  of the matching submatrix `Z'` of `Z_v`, of rank `q ≤ θ^k N`, so `|μ|_v ≤ 2^(k β_v (N - q))`
  (`TauCeti.GlobalNumberFields.normAbs_inl_det_le_pow_of_rank_le`). At the infinite places,
  Hadamard's inequality gives `w (μ) ≤ (‖T‖_w^k / √N)^N`
  (`NumberField.InfinitePlace.apply_det_le_archNorm_div_sqrt_pow`). The product formula then gives
  `-(arch T - (1/2) log₂ r) ≤ (1 - θ^k) ∑_(v ∈ s) min(β_v, 0)` for infinitely many `k`, and
  letting `θ^k → 0` gives the bound.

## Main results

* `TauCeti.IsLocalPrice.eventually_not_exists_coeff_npowRec_ofMatrix_eq_add`: at a nonzero integral
  matrix at two sites, no large power has a decomposition as in the archimedean obstruction.
* `TauCeti.IsLocalPrice.hasArchObstruction_ofMatrix`: the archimedean obstruction at a nonzero
  integral matrix at two sites.
* `TauCeti.IsLocalPrice.heightInequality_ofMatrix`: the height inequality at a nonzero integral
  matrix of rank `r` at two sites, with the bound `(1/2) log₂ r`.
-/

public section

namespace TauCeti

open CoordTensor Matrix NumberField Filter Real
open IsDedekindDomain (HeightOneSpectrum)
open GlobalNumberFields (normAbs normAbs_pos normAbs_inl_le_one_of_isIntegral
  normAbs_inl_det_le_pow_of_rank_le neg_sum_logb_normAbs_inr_le_sum_logb_normAbs_inl)

variable {K X : Type*} [Field K] [DecidableEq X] {W : Finset X → ℝ}
  {H : (S : Finset X) → CoordTensor K S → WithBot ℝ} {a b : X}

/-- **A nonzero minor of the power.** For a matrix `M` of rank `r` with entries in the ring of
integers, as a tensor `T` at two sites `a ≠ b`, and every `N ≤ r ^ k`, the flattening of `T^⊗k`
across `a` has an `N × N` submatrix with nonzero determinant and entries in the ring of
integers. -/
private theorem exists_det_submatrix_flattening_npowRec_ne_zero (hab : a ≠ b) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (hMi : ∀ i j, IsIntegral ℤ (M i j)) {k N : ℕ}
    (hN : N ≤ M.rank ^ k) :
    ∃ (ρ : Fin N ↪ ∀ p : {p // p ∈ ({⟨a, by simp⟩} : Finset ({a, b} : Finset X))},
        Fin ((npowRec k (ofMatrix hab M)).dim p))
      (γ : Fin N ↪ ∀ p : {p // p ∉ ({⟨a, by simp⟩} : Finset ({a, b} : Finset X))},
        Fin ((npowRec k (ofMatrix hab M)).dim p)),
      (((npowRec k (ofMatrix hab M)).flattening {⟨a, by simp⟩}).submatrix ρ γ).det ≠ 0 ∧
        ∀ i j, IsIntegral ℤ (((npowRec k (ofMatrix hab M)).flattening {⟨a, by simp⟩}).submatrix
          ρ γ i j) := by
  have hTi (x : ∀ s, Fin ((ofMatrix hab M).dim s)) :
      (ofMatrix hab M).coeff x ∈ integralClosure ℤ K :=
    (mem_integralClosure_iff ℤ K).2 (by rw [coeff_ofMatrix]; exact hMi _ _)
  obtain ⟨ρ, γ, hdet⟩ := (le_rank_iff_exists_det_submatrix_ne_zero
    (A := (npowRec k (ofMatrix hab M)).flattening {⟨a, by simp⟩}) (p := N)).1
    (by rwa [← flatRank_def, flatRank_npowRec, flatRank_ofMatrix])
  refine ⟨ρ, γ, hdet, fun i j => ?_⟩
  simp only [submatrix_apply, flattening_apply]
  exact (mem_integralClosure_iff ℤ K).1 (coeff_npowRec_mem hTi k _)

section InfinitePlaces

variable {S : Finset X} {T : CoordTensor K S} (A : Finset S) (k : ℕ) {N : ℕ}
  {ρ : Fin N ↪ ∀ p : {p // p ∈ A}, Fin ((npowRec k T).dim p)}
  {γ : Fin N ↪ ∀ p : {p // p ∉ A}, Fin ((npowRec k T).dim p)}

/-- **Hadamard's inequality for a minor of a power.** If `B` is an `N × N` submatrix, with nonzero
determinant, of a flattening of the power `T^⊗k` of a nonzero tensor `T`, then the logarithms
`log₂ |det B|_w` at the infinite places sum to at most `N (k arch T - (1/2) log₂ N)`. -/
private theorem sum_logb_normAbs_inr_det_submatrix_le [NumberField K] (hT0 : T.coeff ≠ 0)
    (hdet : (((npowRec k T).flattening A).submatrix ρ γ).det ≠ 0) :
    ∑ w : InfinitePlace K,
        logb 2 (normAbs (.inr w) (((npowRec k T).flattening A).submatrix ρ γ).det) ≤
      N * k * arch T.coeff + -(N * (1 / 2 * logb 2 N)) := by
  obtain rfl | hN := N.eq_zero_or_pos
  · simp
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine sum_logb_normAbs_inr_le_mul_arch_add T.coeff (N * k) _ fun w => ?_
  have hbound := InfinitePlace.apply_det_le_archNorm_div_sqrt_pow w
    (((npowRec k T).flattening A).submatrix ρ γ)
  rw [Fintype.card_fin] at hbound
  have hBw := (archNorm_submatrix_flattening_le w _ _ ρ.injective γ.injective).trans_eq
    (archNorm_coeff_npowRec w T k)
  have hT0w : 0 < w.archNorm T.coeff := InfinitePlace.archNorm_pos_iff.2 hT0
  refine (logb_le_logb_of_le one_lt_two (InfinitePlace.pos_iff.2 hdet :
    0 < w (((npowRec k T).flattening A).submatrix ρ γ).det)
    (hbound.trans (pow_le_pow_left₀
      (div_nonneg (InfinitePlace.archNorm_nonneg _ _) (sqrt_nonneg _))
      (div_le_div_of_nonneg_right hBw (sqrt_nonneg _)) _))).trans_eq ?_
  rw [logb_pow, logb_div (pow_pos hT0w _).ne' (sqrt_pos.2 hN0).ne', logb_pow,
    sqrt_eq_rpow, logb_rpow_eq_mul_logb_of_pos hN0]
  ring

/-- **A minor of a power near a low-rank matrix at an infinite place.** If `B` is an `N × N`
submatrix, with nonzero determinant, of a flattening of the power `T^⊗k` of a nonzero tensor `T`,
and `Z` is a matrix of rank `q` with `‖B - Z‖_w ≤ e` at an infinite place `w`, then
`log₂ w (det B) ≤ q k log₂ ‖T‖_w + (N - q) log₂ e`. -/
private theorem logb_apply_det_submatrix_le (hT0 : T.coeff ≠ 0)
    (hdet : (((npowRec k T).flattening A).submatrix ρ γ).det ≠ 0) (w : InfinitePlace K)
    {Z : Matrix (Fin N) (Fin N) K} {e : ℝ} (he : 0 < e)
    (hBZ : w.archNorm (fun p : Fin N × Fin N =>
      (((npowRec k T).flattening A).submatrix ρ γ - Z) p.1 p.2) ≤ e) :
    logb 2 (w (((npowRec k T).flattening A).submatrix ρ γ).det) ≤
      Z.rank * k * logb 2 (w.archNorm T.coeff) + (N - Z.rank) * logb 2 e := by
  have hqN : Z.rank ≤ N := (rank_le_card_width Z).trans_eq (Fintype.card_fin N)
  have hbound := InfinitePlace.apply_det_le_archNorm_pow_mul_archNorm_sub_pow w
    (((npowRec k T).flattening A).submatrix ρ γ) Z le_rfl (by rw [Fintype.card_fin]; exact hqN)
  rw [Fintype.card_fin] at hbound
  have hBw := (archNorm_submatrix_flattening_le w _ _ ρ.injective γ.injective).trans_eq
    (archNorm_coeff_npowRec w T k)
  have hT0w : 0 < w.archNorm T.coeff := InfinitePlace.archNorm_pos_iff.2 hT0
  refine (logb_le_logb_of_le one_lt_two (InfinitePlace.pos_iff.2 hdet :
    0 < w (((npowRec k T).flattening A).submatrix ρ γ).det) (hbound.trans
    (mul_le_mul (pow_le_pow_left₀ (InfinitePlace.archNorm_nonneg _ _) hBw _)
      (pow_le_pow_left₀ (InfinitePlace.archNorm_nonneg _ _) hBZ _)
      (pow_nonneg (InfinitePlace.archNorm_nonneg _ _) _)
      (pow_nonneg (pow_nonneg (InfinitePlace.archNorm_nonneg _ _) _) _)))).trans_eq ?_
  rw [logb_mul (pow_pos (pow_pos hT0w _) _).ne' (pow_pos he _).ne', logb_pow, logb_pow, logb_pow,
    Nat.cast_sub hqN]
  ring

end InfinitePlaces

/-- **One power of the height inequality.** Let `M` be a nonzero matrix of rank `r` with entries
in the ring of integers, as a tensor `T` at two sites `a ≠ b`, let `s` be a finite set of finite
places and `θ` a real number. If every `v ∈ s` has a tensor `Z_v` in the format of `T^⊗k` whose
square submatrices of the flattening across `a` have rank at most `θ^k r^k`, with
`|(T^⊗k - Z_v)_x|_v ≤ 2^(k β_v)` at every entry `x`, then
`k (-(arch T - (1/2) log₂ r)) ≤ k (1 - θ^k) ∑_(v ∈ s) min(β_v, 0)`. -/
private theorem mul_neg_arch_sub_le_of_rank_submatrix_flattening_le [NumberField K] (hab : a ≠ b)
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (hMi : ∀ i j, IsIntegral ℤ (M i j)) (hM : M ≠ 0)
    {s : Finset (HeightOneSpectrum (𝓞 K))} {β : HeightOneSpectrum (𝓞 K) → ℝ} {θ : ℝ} {k : ℕ}
    (hk : ∀ v ∈ s, ∃ Z : (∀ s, Fin ((npowRec k (ofMatrix hab M)).dim s)) → K,
      (∀ {N : ℕ}
          (ρ : Fin N → ∀ p : {p // p ∈ ({⟨a, by simp⟩} : Finset ({a, b} : Finset X))},
            Fin ((npowRec k (ofMatrix hab M)).dim p))
          (γ : Fin N → ∀ p : {p // p ∉ ({⟨a, by simp⟩} : Finset ({a, b} : Finset X))},
            Fin ((npowRec k (ofMatrix hab M)).dim p)),
          ((((⟨_, Z⟩ : CoordTensor K ({a, b} : Finset X)).flattening
            {⟨a, by simp⟩}).submatrix ρ γ).rank : ℝ) ≤ θ ^ k * (M.rank : ℝ) ^ k) ∧
        ∀ x, normAbs (.inl v) ((npowRec k (ofMatrix hab M)).coeff x - Z x) ≤ (2 : ℝ) ^ (k * β v)) :
    k * -(arch (ofMatrix hab M).coeff - 1 / 2 * logb 2 M.rank) ≤
      k * ((1 - θ ^ k) * ∑ v ∈ s, min (β v) 0) := by
  have hT0 : (ofMatrix hab M).coeff ≠ 0 := by simpa using hM
  have hr : 0 < M.rank := Nat.pos_of_ne_zero fun h => hM (Matrix.rank_eq_zero_iff.1 h)
  set T := ofMatrix hab M
  -- A nonzero minor `μ` of size `N = r ^ k` of the flattening of `T^⊗k` across `a`.
  obtain ⟨N, hN⟩ : ∃ N, N = M.rank ^ k := ⟨_, rfl⟩
  obtain ⟨ρ, γ, hdet, hBi⟩ :=
    exists_det_submatrix_flattening_npowRec_ne_zero hab M hMi (k := k) hN.le
  set Bk := ((npowRec k T).flattening {⟨a, by simp⟩}).submatrix ρ γ
  have hμi : IsIntegral ℤ Bk.det := IsIntegral.det hBi
  have hN0 : (0 : ℝ) < N := by
    rw [hN]
    positivity
  -- The infinite places: `∑_w log₂ |μ|_w ≤ N k (arch T - (1/2) log₂ r)` by Hadamard.
  have hinf := sum_logb_normAbs_inr_det_submatrix_le _ k hT0 hdet
  have hlogN : logb 2 (N : ℝ) = k * logb 2 M.rank := by rw [hN, Nat.cast_pow, logb_pow]
  rw [hlogN] at hinf
  -- The places `v ∈ s`: `log₂ |μ|_v ≤ N k (1 - θ ^ k) min(β_v, 0)`.
  have hfin (v) (hv : v ∈ s) :
      logb 2 (normAbs (.inl v) Bk.det) ≤ N * k * ((1 - θ ^ k) * min (β v) 0) := by
    rcases le_or_gt 0 (β v) with hβ | hβ
    · rw [min_eq_right hβ, mul_zero, mul_zero]
      exact logb_nonpos one_lt_two (GlobalNumberFields.normAbs_nonneg _ _)
        (normAbs_inl_le_one_of_isIntegral v hμi)
    rw [min_eq_left hβ.le]
    -- The matching minor `Z'` of `Z_v` has rank `q ≤ θ ^ k N`, and `Bk - Z'` has entries at most
    -- `2 ^ (k β_v)` at `v`.
    obtain ⟨Z, hZ, hZx⟩ := hk v hv
    set Z' := ((⟨_, Z⟩ : CoordTensor K ({a, b} : Finset X)).flattening
      {⟨a, by simp⟩}).submatrix ρ γ
    have hq : (Z'.rank : ℝ) ≤ θ ^ k * N := by
      simpa [hN] using hZ ρ γ
    have hkβ : k * β v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg hβ.le
    have hqN : Z'.rank ≤ N := (rank_le_card_width Z').trans_eq (Fintype.card_fin N)
    have hBZ (i j) : normAbs (.inl v) ((Bk - Z') i j) ≤ 2 ^ (k * β v) := by
      simpa [Bk, Z', flattening_apply] using hZx _
    refine (logb_le_logb_of_le one_lt_two (normAbs_pos _ hdet) (normAbs_inl_det_le_pow_of_rank_le v
      (fun i j => normAbs_inl_le_one_of_isIntegral v (hBi i j)) le_rfl hBZ)).trans ?_
    rw [Fintype.card_fin, logb_pow, logb_rpow two_pos (by norm_num), Nat.cast_sub hqN]
    linarith [mul_le_mul_of_nonpos_left hq hkβ]
  -- The product formula: `-∑_w log₂ |μ|_w ≤ ∑_(v ∈ s) log₂ |μ|_v`.
  have h := (neg_le_neg hinf).trans
    ((neg_sum_logb_normAbs_inr_le_sum_logb_normAbs_inl one_le_two
      fun v _ => normAbs_inl_le_one_of_isIntegral v hμi).trans (Finset.sum_le_sum hfin))
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  refine le_of_mul_le_mul_left ?_ hN0
  linarith

variable [DecidableEq K]

namespace IsLocalPrice

/-- **Cheaper tensors have small minors.** Let `H` be a local price for the trivial absolute value
and `M` a nonzero matrix of rank `r` at two sites `a ≠ b`, and let `δ > 0`. There is `θ ∈ [0, 1)`
such that, for every `k ≥ 1` and every tensor `Z` in the format of `M^⊗k` with
`H(Z) ≤ k (H(M) - δ)`, every square submatrix of the flattening of `Z` across `a` has rank at most
`θ^k r^k`. -/
private theorem exists_rank_submatrix_flattening_le
    (hH : IsLocalPrice AbsoluteValue.trivial W H) (hab : a ≠ b) {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) K} (hM : M ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ k : ℕ, 1 ≤ k →
      ∀ Z : (∀ s, Fin ((npowRec k (ofMatrix hab M)).dim s)) → K,
        H {a, b} ⟨_, Z⟩ + ((k * δ : ℝ) : WithBot ℝ) ≤ k • H {a, b} (ofMatrix hab M) →
        ∀ {N : ℕ}
          (ρ : Fin N → ∀ p : {p // p ∈ ({⟨a, by simp⟩} : Finset ({a, b} : Finset X))},
            Fin ((npowRec k (ofMatrix hab M)).dim p))
          (γ : Fin N → ∀ p : {p // p ∉ ({⟨a, by simp⟩} : Finset ({a, b} : Finset X))},
            Fin ((npowRec k (ofMatrix hab M)).dim p)),
          ((((⟨_, Z⟩ : CoordTensor K ({a, b} : Finset X)).flattening
            {⟨a, by simp⟩}).submatrix ρ γ).rank : ℝ) ≤ θ ^ k * (M.rank : ℝ) ^ k := by
  set g := W {a, b}
  have hg : 0 ≤ g := hH.width_nonneg _ (Finset.insert_nonempty _ _)
  have hr : 0 < M.rank := Nat.pos_of_ne_zero fun h => hM (Matrix.rank_eq_zero_iff.1 h)
  refine ⟨if g = 0 then 0 else (2 : ℝ) ^ (-δ / g), by split_ifs <;> positivity, ?_, ?_⟩
  · split_ifs with hg0
    · exact zero_lt_one
    · exact rpow_lt_one_of_one_lt_of_neg one_lt_two
        (div_neg_of_neg_of_pos (neg_neg_of_pos hδ) (lt_of_le_of_ne hg (Ne.symm hg0)))
  intro k hk Z hZ N ρ γ
  set Zm := ((⟨_, Z⟩ : CoordTensor K ({a, b} : Finset X)).flattening
    {⟨a, by simp⟩}).submatrix ρ γ
  by_cases hZm : Zm = 0
  · rw [hZm, rank_zero, Nat.cast_zero]
    split_ifs <;> positivity
  -- `H(Zm) = g log₂ rank Zm`, and `H(Zm) ≤ H(Z)`.
  have hle := hH.toIsFlexiblePrice.mono _ _ _
    (isIntegralRestriction_ofMatrix_submatrix_flattening hab AbsoluteValue.trivial ⟨_, Z⟩ ρ γ)
  rw [hH.apply_ofMatrix_of_trivial hab hZm] at hle
  have hreal : g * logb 2 Zm.rank + k * δ ≤ k * (g * logb 2 M.rank) := by
    have h := (add_le_add_left hle _).trans hZ
    rw [hH.apply_ofMatrix_of_trivial hab hM, ← WithBot.coe_nsmul, ← WithBot.coe_add,
      WithBot.coe_le_coe, nsmul_eq_mul] at h
    exact h
  have hq : 0 < Zm.rank := Nat.pos_of_ne_zero fun h => hZm (Matrix.rank_eq_zero_iff.1 h)
  split_ifs with hg0
  · rw [hg0] at hreal
    nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  -- For `g > 0`: `log₂ rank Zm ≤ k log₂ r - k δ / g`.
  have hgpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
  have hlog : logb 2 Zm.rank ≤ k * logb 2 M.rank + -δ / g * k := by
    have e : g * (k * logb 2 M.rank + -δ / g * k) = k * (g * logb 2 M.rank) - k * δ := by
      field_simp
      ring
    exact le_of_mul_le_mul_left (by rw [e]; linarith) hgpos
  calc (Zm.rank : ℝ) = 2 ^ logb 2 Zm.rank := (rpow_logb two_pos (by norm_num)
        (by exact_mod_cast hq)).symm
    _ ≤ 2 ^ (k * logb 2 M.rank + -δ / g * k) := rpow_le_rpow_of_exponent_le one_le_two hlog
    _ = ((2 : ℝ) ^ (-δ / g)) ^ k * (M.rank : ℝ) ^ k := by
      rw [add_comm (k * logb 2 (M.rank : ℝ)), rpow_add two_pos, mul_comm (k : ℝ),
        rpow_mul_natCast zero_le_two, rpow_mul_natCast zero_le_two,
        rpow_logb two_pos (by norm_num) (by exact_mod_cast hr)]

end IsLocalPrice

section NumberField

variable [NumberField K]

namespace IsLocalPrice

/-- **No large power of a matrix has a cheap approximation.** Let `H` be a local price for the
trivial absolute value of a number field, and `M` a nonzero matrix with entries in the ring of
integers, as a tensor at two sites `a ≠ b`. For all rates `α, γ > 0` and all large `k`, the power
`M^⊗k` is not `E + Z` with `‖E‖_w ≤ 2^(-α k)` at every infinite place `w` and
`H(Z) ≤ k (H(M) - γ)`. -/
theorem eventually_not_exists_coeff_npowRec_ofMatrix_eq_add
    (hH : IsLocalPrice AbsoluteValue.trivial W H) (hab : a ≠ b) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (hMi : ∀ i j, IsIntegral ℤ (M i j)) (hM : M ≠ 0) {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) :
    ∀ᶠ k : ℕ in atTop, ¬ ∃ E Z : (∀ s, Fin ((npowRec k (ofMatrix hab M)).dim s)) → K,
      (npowRec k (ofMatrix hab M)).coeff = E + Z ∧
        (∀ w : InfinitePlace K, w.archNorm E ≤ (2 : ℝ) ^ (-(α * k))) ∧
        H {a, b} ⟨_, Z⟩ + ((k * γ : ℝ) : WithBot ℝ) ≤ k • H {a, b} (ofMatrix hab M) := by
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_rank_submatrix_flattening_le hH hab hM hγ
  have hT0 : (ofMatrix hab M).coeff ≠ 0 := by simpa using hM
  have harch : 0 ≤ arch (ofMatrix hab M).coeff :=
    arch_nonneg fun x => (mem_integralClosure_iff ℤ K).2 (by rw [coeff_ofMatrix]; exact hMi _ _)
  set T := ofMatrix hab M
  -- For large `k`, `k ≥ 1` and `θ ^ k (α + arch T) < α`.
  filter_upwards [eventually_ge_atTop 1, ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const
    (α + arch T.coeff)).eventually_lt_const (by simpa using hα)] with k hk1 hkθ
  rintro ⟨E, Z, hEZ, hE, hZ⟩
  -- A nonzero minor `μ` of size `N = r ^ k` of the flattening of `T^⊗k` across `a`.
  obtain ⟨N, hN⟩ : ∃ N, N = M.rank ^ k := ⟨_, rfl⟩
  obtain ⟨ρ, γ', hdet, hBi⟩ :=
    exists_det_submatrix_flattening_npowRec_ne_zero hab M hMi (k := k) hN.le
  set B := ((npowRec k T).flattening {⟨a, by simp⟩}).submatrix ρ γ'
  have hμi : IsIntegral ℤ B.det := IsIntegral.det hBi
  -- The matching minor `Z'` of `Z` has rank `q ≤ θ ^ k N`, and `B - Z'` is the minor of `E`.
  set Z' := ((⟨_, Z⟩ : CoordTensor K ({a, b} : Finset X)).flattening
    {⟨a, by simp⟩}).submatrix ρ γ'
  have hq : (Z'.rank : ℝ) ≤ θ ^ k * N := by
    simpa [hN] using hθ k hk1 Z hZ ρ γ'
  have hBZ : B - Z' = ((⟨_, E⟩ : CoordTensor K ({a, b} : Finset X)).flattening
      {⟨a, by simp⟩}).submatrix ρ γ' := by
    ext i j
    simp [B, Z', flattening_apply, hEZ]
  -- At every infinite place, `log₂ w (μ) ≤ q k log₂ ‖T‖_w + (N - q) log₂ 2 ^ (-α k)`.
  have hw (w : InfinitePlace K) := logb_apply_det_submatrix_le _ k hT0 hdet w (Z := Z')
    (rpow_pos_of_pos two_pos _) (by
      rw [hBZ]
      exact (archNorm_submatrix_flattening_le w ⟨_, E⟩ _ ρ.injective γ'.injective).trans (hE w))
  have hsum := sum_logb_normAbs_inr_le_mul_arch_add T.coeff _ _ hw
  have hpf := neg_sum_logb_normAbs_inr_le_sum_logb_normAbs_inl one_le_two (S := ∅)
    fun v _ => normAbs_inl_le_one_of_isIntegral v hμi
  rw [Finset.sum_empty, neg_nonpos] at hpf
  have hN0 : (0 : ℝ) < N := by
    have : 0 < M.rank := Nat.pos_of_ne_zero fun h => hM (Matrix.rank_eq_zero_iff.1 h)
    rw [hN]
    positivity
  have hk : (0 : ℝ) < k := by exact_mod_cast hk1
  rw [logb_rpow two_pos (by norm_num)] at hsum
  -- `(N - q) α ≤ q arch T`, so `N α ≤ q (α + arch T) ≤ θ ^ k N (α + arch T)`.
  have h1 : (N - Z'.rank : ℝ) * α ≤ Z'.rank * arch T.coeff := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ α + arch T.coeff)]

/-- **The archimedean obstruction at a matrix.** A local price `H` for the trivial absolute value
of a number field has the archimedean obstruction, at all rates `α, γ > 0`, at every nonzero matrix
`M` with entries in the ring of integers, as a tensor at two sites `a ≠ b`: some power `M^⊗k` is not
`E + Z` with `‖E‖_w ≤ 2^(-α k)` at every infinite place `w` and `H(Z) ≤ k (H(M) - γ)`. -/
theorem hasArchObstruction_ofMatrix (hH : IsLocalPrice AbsoluteValue.trivial W H) (hab : a ≠ b)
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (hMi : ∀ i j, IsIntegral ℤ (M i j)) (hM : M ≠ 0)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    HasArchObstruction H {a, b} (ofMatrix hab M) α γ :=
  hasArchObstruction_iff.2
    (hH.eventually_not_exists_coeff_npowRec_ofMatrix_eq_add hab M hMi hM hα hγ).exists

/-- **The height inequality at a matrix.** A local price `H` for the trivial absolute value of a
number field satisfies the height inequality with the bound `(1/2) log₂ r` at every nonzero matrix
`M` of rank `r` with entries in the ring of integers, as a tensor at two sites `a ≠ b`: for every
finite set `s` of finite places, all reals `β_v` and every `δ > 0`, if for infinitely many `k` and
every `v ∈ s` some `Z_v` has `H(Z_v) ≤ k (H(M) - δ)` and `|(M^⊗k - Z_v)_x|_v ≤ 2^(k β_v)` at every
entry `x`, then `∑_(v ∈ s) β_v + arch M ≥ (1/2) log₂ r`. -/
theorem heightInequality_ofMatrix (hH : IsLocalPrice AbsoluteValue.trivial W H) (hab : a ≠ b)
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (hMi : ∀ i j, IsIntegral ℤ (M i j)) (hM : M ≠ 0) :
    HeightInequality H {a, b} (ofMatrix hab M) (1 / 2 * logb 2 M.rank) := by
  rw [heightInequality_iff]
  intro s β δ hδ hfreq
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_rank_submatrix_flattening_le hH hab hM hδ
  set A := arch (ofMatrix hab M).coeff - 1 / 2 * logb 2 M.rank with hA
  set B := ∑ v ∈ s, min (β v) 0
  -- Letting `θ ^ k → 0` along the powers of the hypothesis gives `0 ≤ B + A`.
  suffices h : 0 ≤ B + A by
    have : B ≤ ∑ v ∈ s, β v := Finset.sum_le_sum fun v _ => min_le_left _ _
    rw [hA] at h
    linarith
  by_contra! hneg
  have hev : ∀ᶠ k : ℕ in atTop, θ ^ k * -B < -(B + A) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const _).eventually_lt_const
      (by rw [zero_mul]; linarith)
  obtain ⟨k, hk, hkev, hk1⟩ := (hfreq.and_eventually (hev.and (eventually_ge_atTop 1))).exists
  -- At such a power `k ≥ 1`, `-A ≤ (1 - θ ^ k) B`.
  have key := le_of_mul_le_mul_left
    (mul_neg_arch_sub_le_of_rank_submatrix_flattening_le hab M hMi hM fun v hv =>
      (hk v hv).imp fun Z hZ => ⟨hθ k hk1 Z hZ.1, hZ.2⟩) (by exact_mod_cast hk1 : (0 : ℝ) < k)
  linarith

end IsLocalPrice

end NumberField

end TauCeti
