/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.ForcedValue
public import TauCeti.LinearAlgebra.CoordTensor.Sample.Basic
public import TauCeti.NumberTheory.Height.Arakelov.Arch
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.NumberTheory.NumberField.Global.Places.Height

/-!
# A lower bound for every choice of samples at a matrix

Let `K` be a number field, `A` a field with a ring homomorphism `ι : K →+* A`, `X` a set of sites
and `H` a local price for the trivial absolute value of `A` at a width function `W`
(`TauCeti.IsLocalPrice`). Let `s` be a finite set of finite places of `K` and, for each `v ∈ s`,
`P_v` a sample of `H` at `v` and an exponent `e_v > 0` (`TauCeti.IsSample`): a local price for an
absolute value `u_v` on `A` with `u_v (ι x) = |x|_v ^ e_v`, lying below `H` on `u_v`-integral
tensors. Here `|·|_v` is the degree-normalised absolute value
`TauCeti.GlobalNumberFields.normAbs`.

For a nonzero matrix `M` of rank `r` with entries in the ring of integers of `K`, as a tensor at two
sites `a ≠ b` (`TauCeti.CoordTensor.ofMatrix`), whatever the samples,

`∑_(v ∈ s) (P_v(ι M) - H(ι M)) / e_v + arch M ≥ (1/2) log₂ r`

(`TauCeti.sum_div_add_arch_ge_of_isSample`), where `arch` is the archimedean size `TauCeti.arch`.
The identity matrix `I_r` attains the bound with `s` empty.

The proof compares a nonzero `r × r` minor `μ` of `M` at all places.

* *The sampled places.* With `g = W {a, b}`, `H(ι M) = g log₂ r`
  (`TauCeti.IsLocalPrice.apply_ofMatrix_of_trivial`), while `P_v(ι M)` is the soft maximum
  `soft_g(log₂ u_v(d_i))` over the elementary divisors `d_i` of `ι M` over the valuation ring of
  `u_v` (`TauCeti.IsLocalPrice.apply_ofMatrix_eq_divisorPrice`). By the mean bound for the soft
  maximum and the minors of `ι M`, it is at least `g log₂ r + log₂ u_v(ι μ) / r`
  (`Matrix.mul_logb_add_logb_abv_det_submatrix_div_le_divisorPrice`), so
  `(P_v(ι M) - H(ι M)) / e_v ≥ log₂ |μ|_v / r`.
* *The infinite places.* Hadamard's inequality bounds `∑_w log₂ |μ|_w` by
  `r arch M - r (1/2) log₂ r` (`TauCeti.sum_logb_normAbs_inr_det_le`).
* *The product formula.* Since `μ` is a nonzero algebraic integer,
  `-∑_w log₂ |μ|_w ≤ ∑_(v ∈ s) log₂ |μ|_v`
  (`TauCeti.GlobalNumberFields.neg_sum_logb_normAbs_inr_le_sum_logb_normAbs_inl`).

## Main results

* `TauCeti.sum_div_add_arch_ge_of_isSample`: the lower bound at a nonzero integral matrix at two
  sites, for every choice of samples.

## References

No published source is cited for this bound; the statement and its proof follow the roadmap
`ArithmeticTensorPrices`, Section 12.2.

* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, in the
  repository [openai/math](https://github.com/openai/math); not peer reviewed. Theorem A.1 (3),
  p. 6, states an averaged analogue for the functionals constructed there, which is not used here.
-/

public section

namespace TauCeti

open CoordTensor Matrix NumberField Real
open IsDedekindDomain (HeightOneSpectrum)
open GlobalNumberFields (normAbs normAbs_pos normAbs_inl_le_one_of_isIntegral
  neg_sum_logb_normAbs_inr_le_sum_logb_normAbs_inl)

variable {K : Type*} [Field K] [NumberField K] {X : Type*} [DecidableEq X]
  {A : Type*} [Field A] [DecidableEq A]

/-- **The lower bound for every choice of samples at a matrix.** Let `H` be a local price for the
trivial absolute value of a field `A` containing `K` through `ι`, `s` a finite set of finite places
of `K`, and `P_v`, for `v ∈ s`, a sample of `H` at `v` and an exponent `e_v > 0`. For a nonzero
matrix `M` of rank `r` with entries in the ring of integers of `K`, as a tensor at two sites
`a ≠ b`, `∑_(v ∈ s) (P_v(ι M) - H(ι M)) / e_v + arch M ≥ (1/2) log₂ r`. The values of `P_v` and
`H` at `ι M` lie in `WithBot ℝ`; they are read as the reals `p v` and `h` through the hypotheses
`hp` and `hh`. Both are finite exactly at nonzero tensors, so `hh` asks in particular that `M` be
nonzero. -/
theorem sum_div_add_arch_ge_of_isSample (ι : K →+* A) {W : Finset X → ℝ}
    {H : (S : Finset X) → CoordTensor A S → WithBot ℝ}
    (hH : IsLocalPrice AbsoluteValue.trivial W H) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (e : HeightOneSpectrum (𝓞 K) → ℝ) (he : ∀ v ∈ s, 0 < e v)
    (u : HeightOneSpectrum (𝓞 K) → AbsoluteValue A ℝ)
    (P : HeightOneSpectrum (𝓞 K) → (S : Finset X) → CoordTensor A S → WithBot ℝ)
    (hP : ∀ v ∈ s, IsSample ι H W v (e v) (u v) (P v)) {a b : X} (hab : a ≠ b) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (hMi : ∀ i j, IsIntegral ℤ (M i j))
    (p : HeightOneSpectrum (𝓞 K) → ℝ) (h : ℝ)
    (hp : ∀ v ∈ s, P v {a, b} (ofMatrix hab (M.map ι)) = p v)
    (hh : H {a, b} (ofMatrix hab (M.map ι)) = h) :
    1 / 2 * logb 2 M.rank ≤ ∑ v ∈ s, (p v - h) / e v + arch (ofMatrix hab M).coeff := by
  -- `H(ι M)` is finite, so `M ≠ 0`.
  have hM : M ≠ 0 := by
    rintro rfl
    have h0 : (ofMatrix hab ((0 : Matrix (Fin m) (Fin n) K).map ι)).coeff = 0 := by simp
    rw [(hH.eq_bot_iff _ _).2 h0] at hh
    exact WithBot.bot_ne_coe hh
  set r := M.rank
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => hM (rank_eq_zero_iff.1 h0)
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  -- A nonzero `r × r` minor `μ` of `M`, an algebraic integer.
  obtain ⟨f, f', hdet⟩ := le_rank_iff_exists_det_submatrix_ne_zero.1 (le_refl r)
  have hμi : IsIntegral ℤ (M.submatrix f f').det := IsIntegral.det fun i j => hMi _ _
  have hMι : M.map ι ≠ 0 := by
    simpa using (Matrix.map_injective ι.injective).ne hM
  -- `H(ι M) = g log₂ r` with `g = W {a, b}`.
  have hh' : h = W {a, b} * logb 2 r := by
    rw [hH.apply_ofMatrix_of_trivial hab hMι, rank_map] at hh
    exact (WithBot.coe_inj.1 hh).symm
  -- The sampled places: `(P_v(ι M) - H(ι M)) / e_v ≥ log₂ |μ|_v / r`.
  have hfin (v) (hv : v ∈ s) :
      logb 2 (normAbs (.inl v) (M.submatrix f f').det) / r ≤ (p v - h) / e v := by
    have hPv := (hP v hv).isLocalPrice
    have hdetι : ((M.map ι).submatrix f f').det = ι (M.submatrix f f').det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, submatrix_map]
    have h1 := mul_logb_add_logb_abv_det_submatrix_div_le_divisorPrice hPv.nonarchimedean (W {a, b})
      hr.ne' f f' (hdetι ▸ (map_ne_zero ι).2 hdet)
    rw [← hPv.apply_ofMatrix_eq_divisorPrice hab, hp v hv, WithBot.coe_le_coe, hdetι,
      (hP v hv).map_apply, logb_rpow_eq_mul_logb_of_pos (normAbs_pos _ hdet)] at h1
    rw [le_div_iff₀ (he v hv), hh', div_mul_eq_mul_div, mul_comm _ (e v)]
    linarith
  -- The infinite places: `∑_w log₂ |μ|_w ≤ r arch M - r (1/2) log₂ r`, by Hadamard.
  have hinf := sum_logb_normAbs_inr_det_le hdet (ofMatrix hab M).coeff fun w => by
    rw [← InfinitePlace.archNorm_comp_equiv w (ofMatrixIndexEquiv hab M).symm]
    refine InfinitePlace.archNorm_comp_le w (e := Prod.map f f') (fun x y hxy => Prod.ext
      (f.injective (congrArg Prod.fst hxy)) (f'.injective (congrArg Prod.snd hxy))) _
      |>.trans_eq' ?_
    congr 1
    funext q
    simp
  rw [Fintype.card_fin] at hinf
  -- The product formula: `-∑_w log₂ |μ|_w ≤ ∑_(v ∈ s) log₂ |μ|_v`.
  have hpf := neg_sum_logb_normAbs_inr_le_sum_logb_normAbs_inl one_le_two (S := s)
    fun v _ => normAbs_inl_le_one_of_isIntegral v hμi
  have hsum := Finset.sum_le_sum hfin
  rw [← Finset.sum_div, div_le_iff₀ hr0] at hsum
  nlinarith

end TauCeti
