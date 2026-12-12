/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Equiangular

/-!
# The absolute bound for equiangular lines

An equiangular family of `n` unit vectors with angle `α < 1` in a real inner product space of
dimension `d` has `2 n ≤ d (d + 1)`; in a complex inner product space of dimension `d` it has
`n ≤ d ^ 2`.

The classical proof shows that the rank-one operators `x i ⊗ x i` are linearly independent in the
real space of self-adjoint operators, of dimension `d (d + 1) / 2` over `ℝ` and `d ^ 2` over `ℂ`.
We use the coordinates of these operators directly. For an orthonormal basis `b` of a real space,
the vector `v i` with entry `⟪b a, x i⟫ * ⟪b c, x i⟫` at the unordered pair `{a, c}` lies in a
space of dimension `d (d + 1) / 2`; over `ℂ`, the real and imaginary parts of the entries
`⟪b a, x i⟫ * ⟪x i, b c⟫` on and above the diagonal give `d ^ 2` real coordinates. If
`∑ i, g i • v i = 0`, then by Parseval `∑ i, g i * ‖⟪x i, x j⟫‖ ^ 2 = 0` for every `j`. For an
equiangular family this reads `(1 - α ^ 2) * g j + α ^ 2 * ∑ i, g i = 0`, which forces `g = 0`
since `α ^ 2 < 1`.

## Main results

* `TauCeti.IsEquiangular.linearIndependent_norm_inner_sq`: for an equiangular family with angle
  `α < 1`, the real matrix `(‖⟪x i, x j⟫‖ ^ 2)` is nonsingular.
* `TauCeti.two_mul_card_le_of_linearIndependent_norm_inner_sq`,
  `TauCeti.card_le_sq_of_linearIndependent_norm_inner_sq`: if this matrix is nonsingular, then
  `2 n ≤ d (d + 1)` over `ℝ` and `n ≤ d ^ 2` over `ℂ`.
* `TauCeti.two_mul_card_le_of_isEquiangular`: the absolute bound.
* `TauCeti.card_le_sq_of_isEquiangular`: the absolute bound over `ℂ`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, Theorem 10.6.1 and
  Proposition 10.6.2.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512.
-/

public section

open Module

open scoped InnerProductSpace

namespace TauCeti

variable {E ι : Type*}

section Seminormed

variable {𝕜 : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {x : ι → E}

/-- For an equiangular family with angle `α < 1`, the rows of the real matrix of squared norms of
inner products `(‖⟪x i, x j⟫‖ ^ 2) = (1 - α ^ 2) I + α ^ 2 J` are linearly independent. -/
theorem IsEquiangular.linearIndependent_norm_inner_sq {α : ℝ} (hx : IsEquiangular 𝕜 x α)
    (hα : α < 1) : LinearIndependent ℝ fun i j => ‖⟪x i, x j⟫_𝕜‖ ^ 2 := by
  classical
  rw [linearIndependent_iff']
  intro s g hg' j hjs
  have hg (j : ι) : ∑ i ∈ s, g i * ‖⟪x i, x j⟫_𝕜‖ ^ 2 = 0 := by
    simpa using congr_fun hg' j
  by_cases hι : Subsingleton ι
  · have := hg j
    rwa [Finset.sum_eq_single_of_mem j hjs fun i _ hij => (hij (Subsingleton.elim i j)).elim,
      hx.inner_self_eq_one, norm_one, one_pow, mul_one] at this
  obtain ⟨i₀, j₀, hij⟩ := not_subsingleton_iff_nontrivial.1 hι |>.exists_pair_ne
  have hα0 := hx.nonneg hij
  have hsq (i j : ι) : ‖⟪x i, x j⟫_𝕜‖ ^ 2 = if i = j then 1 else α ^ 2 := by
    split_ifs with h
    · rw [h, hx.inner_self_eq_one, norm_one, one_pow]
    · rw [hx.norm_inner_eq h]
  have hj {j : ι} (hj : j ∈ s) : (1 - α ^ 2) * g j + α ^ 2 * ∑ i ∈ s, g i = 0 := by
    have hterm (i : ι) : g i * ‖⟪x i, x j⟫_𝕜‖ ^ 2 =
        α ^ 2 * g i + Pi.single (M := fun _ => ℝ) j ((1 - α ^ 2) * g j) i := by
      by_cases h : i = j
      · subst h
        rw [hsq, ite_eq_left rfl, Pi.single_eq_same]
        ring
      · rw [hsq, ite_eq_right h, Pi.single_eq_of_ne h]
        ring
    rw [← hg j, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      Finset.sum_pi_single', ite_eq_left hj, ← Finset.mul_sum]
    ring
  have hS : ∑ i ∈ s, g i = 0 := by
    have hsum := Finset.sum_eq_zero (s := s) fun j hj' => hj hj'
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
    have hpos : 0 < 1 - α ^ 2 + s.card * α ^ 2 := by nlinarith
    have : (1 - α ^ 2 + s.card * α ^ 2) * ∑ i ∈ s, g i = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hpos.ne'
  have h1 : 0 < 1 - α ^ 2 := by nlinarith
  have := hj hjs
  rw [hS, mul_zero, add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left h1.ne'

end Seminormed

variable [Fintype ι]

/-- A real combination of complex matrices `M i` that are Hermitian vanishes as soon as the real
parts of its entries on and above the diagonal and the imaginary parts of its entries above the
diagonal vanish. -/
private theorem sum_ofReal_mul_eq_zero_of_re_im {n : Type*} [LinearOrder n]
    {M : ι → n → n → ℂ} (hM : ∀ i a c, (starRingEnd ℂ) (M i a c) = M i c a)
    (g : ι → ℝ)
    (hre : ∀ a c, a ≤ c → ∑ i, g i * (M i a c).re = 0)
    (him : ∀ a c, a < c → ∑ i, g i * (M i a c).im = 0) (a c : n) :
    ∑ i, (g i : ℂ) * M i a c = 0 := by
  have hle {a c : n} (h : a ≤ c) : ∑ i, (g i : ℂ) * M i a c = 0 := by
    apply Complex.ext
    · simpa [Complex.re_sum] using hre a c h
    · rcases h.lt_or_eq with h | rfl
      · simpa [Complex.im_sum] using him a c h
      · simp [Complex.im_sum, Complex.conj_eq_iff_im.1 (hM _ a a)]
  rcases le_total a c with h | h
  · exact hle h
  · simpa [map_sum, hM] using congr_arg (starRingEnd ℂ) (hle h)

section Real

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : ι → E}

/-- If the rows of the matrix `(‖⟪x i, x j⟫‖ ^ 2)` of a family of `n` vectors in a real inner
product space of dimension `d` are linearly independent, then `2 n ≤ d (d + 1)`. -/
theorem two_mul_card_le_of_linearIndependent_norm_inner_sq
    (hx : LinearIndependent ℝ fun i j => ‖⟪x i, x j⟫_ℝ‖ ^ 2) :
    2 * Fintype.card ι ≤ finrank ℝ E * (finrank ℝ E + 1) := by
  set b := stdOrthonormalBasis ℝ E
  let v : ι → Sym2 (Fin (finrank ℝ E)) → ℝ := fun i =>
    Sym2.lift ⟨fun a c => ⟪b a, x i⟫_ℝ * ⟪b c, x i⟫_ℝ, fun _ _ => mul_comm _ _⟩
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hac (a c : Fin (finrank ℝ E)) : ∑ i, g i * (⟪b a, x i⟫_ℝ * ⟪b c, x i⟫_ℝ) = 0 := by
      simpa [v] using congr_fun hg s(a, c)
    refine Fintype.linearIndependent_iff.1 hx g (funext fun j => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hsq (i : ι) : ‖⟪x i, x j⟫_ℝ‖ ^ 2 =
        ∑ a, ∑ c, ⟪b a, x i⟫_ℝ * ⟪b c, x i⟫_ℝ * (⟪b a, x j⟫_ℝ * ⟪b c, x j⟫_ℝ) := by
      rw [Real.norm_eq_abs, sq_abs, sq, ← b.sum_inner_mul_inner (x i) (x j), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [real_inner_comm (x i) (b a), real_inner_comm (x i) (b c)]
      ring
    calc ∑ i, g i * ‖⟪x i, x j⟫_ℝ‖ ^ 2
        = ∑ a, ∑ c, (∑ i, g i * (⟪b a, x i⟫_ℝ * ⟪b c, x i⟫_ℝ)) *
            (⟪b a, x j⟫_ℝ * ⟪b c, x j⟫_ℝ) := by
          simp_rw [hsq, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [hac]
  have h := hv.fintype_card_le_finrank
  rw [finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin] at h
  calc 2 * Fintype.card ι ≤ 2 * (finrank ℝ E + 1).choose 2 := Nat.mul_le_mul_left 2 h
    _ = finrank ℝ E * (finrank ℝ E + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (finrank ℝ E + 1)]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd

/-- The absolute bound: an equiangular family of unit vectors with angle `α < 1` in a real inner
product space of dimension `d` has at most `d (d + 1) / 2` members. -/
theorem two_mul_card_le_of_isEquiangular {α : ℝ} (hx : IsEquiangular ℝ x α) (hα : α < 1) :
    2 * Fintype.card ι ≤ finrank ℝ E * (finrank ℝ E + 1) :=
  two_mul_card_le_of_linearIndependent_norm_inner_sq (hx.linearIndependent_norm_inner_sq hα)

end Real

section Complex

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {x : ι → E}

/-- If the rows of the real matrix `(‖⟪x i, x j⟫‖ ^ 2)` of a family of `n` vectors in a complex
inner product space of dimension `d` are linearly independent, then `n ≤ d ^ 2`. -/
theorem card_le_sq_of_linearIndependent_norm_inner_sq
    (hx : LinearIndependent ℝ fun i j => ‖⟪x i, x j⟫_ℂ‖ ^ 2) :
    Fintype.card ι ≤ finrank ℂ E ^ 2 := by
  set b := stdOrthonormalBasis ℂ E
  let M : ι → Fin (finrank ℂ E) → Fin (finrank ℂ E) → ℂ := fun i a c =>
    ⟪b a, x i⟫_ℂ * ⟪x i, b c⟫_ℂ
  let v : ι → Fin (finrank ℂ E) × Fin (finrank ℂ E) → ℝ := fun i p =>
    if p.1 ≤ p.2 then (M i p.1 p.2).re else (M i p.2 p.1).im
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hM := sum_ofReal_mul_eq_zero_of_re_im (M := M) (fun i a c => by
      simp only [M, map_mul, inner_conj_symm, mul_comm]) g
      (fun a c h => by simpa [v, h] using congr_fun hg (a, c))
      (fun a c h => by simpa [v, h.not_ge] using congr_fun hg (c, a))
    refine Fintype.linearIndependent_iff.1 hx g (funext fun j => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hsq (i : ι) : ((‖⟪x i, x j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
        ∑ a, ∑ c, ⟪x j, b a⟫_ℂ * M i a c * ⟪b c, x j⟫_ℂ := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', inner_conj_symm,
        ← b.sum_inner_mul_inner (x j) (x i), ← b.sum_inner_mul_inner (x i) (x j),
        Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    apply Complex.ofReal_injective
    calc ((∑ i, g i * ‖⟪x i, x j⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
        = ∑ a, ∑ c, ⟪x j, b a⟫_ℂ * (∑ i, (g i : ℂ) * M i a c) * ⟪b c, x j⟫_ℂ := by
          push_cast
          simp_rw [← Complex.ofReal_pow, hsq, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [hM]
  have h := hv.fintype_card_le_finrank
  rwa [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, ← sq] at h

/-- The absolute bound over `ℂ`: an equiangular family of unit vectors with angle `α < 1` in a
complex inner product space of dimension `d` has at most `d ^ 2` members. -/
theorem card_le_sq_of_isEquiangular {α : ℝ} (hx : IsEquiangular ℂ x α) (hα : α < 1) :
    Fintype.card ι ≤ finrank ℂ E ^ 2 :=
  card_le_sq_of_linearIndependent_norm_inner_sq (hx.linearIndependent_norm_inner_sq hα)

end Complex

end TauCeti
