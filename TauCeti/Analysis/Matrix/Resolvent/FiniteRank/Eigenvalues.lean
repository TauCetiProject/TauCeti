/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Resolvent.Secular
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Pi.Coordinates

/-!
# Outlier eigenvalues of finite-rank perturbations

Let `H k` be Hermitian matrices of any sizes whose eigenvalues eventually lie below every `y > b`,
and let `B k = H k + U k diag(θ) (U k)ᴴ` with a fixed number of columns in `U k`. Suppose that the
compressed resolvents `(U k)ᴴ (H k - x)⁻¹ U k` tend to `s x • 1` for `x > b`, and that the secular
function `1 + θ i * s x` is negative for `b < x < ρ i` and positive for `x > max b (ρ i)`. Then the
outliers of `B k`, its eigenvalues that stay above some `y > b`, tend to the points `ρ i > b`,
counted with multiplicity, and all other eigenvalues of `B k` eventually lie below every `y > b`.
Suppose in addition that for every `y < b` the number of eigenvalues of `H k` greater than `y` tends
to infinity. Then each eigenvalue of `B k` of fixed index beyond the outliers tends to the edge `b`.

The proof counts eigenvalues by inertia: test vectors `(H - x)⁻¹ U a` show that `B k` has at least
as many eigenvalues above `x` as there are `ρ i > x`, and completing a square shows that it has at
most as many. The lower bound at the edge comes from the additional hypothesis by rank interlacing.

## Main results

* `TauCeti.eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent`: if `x > b` is none of the
  points `ρ i`, then the number of eigenvalues above `x` is eventually the number of `i` with
  `ρ i > x`.
* `TauCeti.eventually_forall_eigenvalues_notMem_of_tendsto_resolvent`: a compact set above `b`
  without points `ρ i` eventually contains no eigenvalue.
* `TauCeti.tendsto_eigenvalues₀_of_rank_sub_le`: under the additional hypothesis, the eigenvalue
  with index `r` of any perturbation of rank at most `r` tends to the edge.
* `TauCeti.tendsto_eigenvalues₀_of_tendsto_resolvent`: the limits of the ordered eigenvalues, at the
  outliers and, under the additional hypothesis, at the edge, with the form `_of_antitone` for
  outliers listed in decreasing order.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
-/

public section

noncomputable section

open Filter Finset Matrix
open scoped Topology ComplexOrder

namespace Matrix.IsHermitian

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
  {A : Matrix n n 𝕜}

/-- **Many eigenvalues beyond a point.** Let `x` exceed every eigenvalue of the Hermitian matrix
`A`, and let `M = Uᴴ (A - x)⁻¹ U`. If the Hermitian form of `M + M Θ M` is positive at every nonzero
vector supported on `I`, then `A + U Θ Uᴴ` has at least `#I` eigenvalues greater than `x`. -/
private theorem card_le_card_lt_eigenvalues₀ (hA : A.IsHermitian) {x : ℝ}
    (hx : ∀ j, hA.eigenvalues j < x) (U : Matrix n m 𝕜) (Θ : Matrix m m 𝕜) (I : Finset m)
    (h : ∀ a : m → 𝕜, (∀ i ∉ I, a i = 0) → a ≠ 0 →
      0 < RCLike.re (star a ⬝ᵥ (Uᴴ * (A - (x : 𝕜) • 1)⁻¹ * U + Uᴴ * (A - (x : 𝕜) • 1)⁻¹ * U *
        Θ * (Uᴴ * (A - (x : 𝕜) • 1)⁻¹ * U)) *ᵥ a))
    (hB : (A + U * Θ * Uᴴ).IsHermitian) :
    #I ≤ #{j | x < hB.eigenvalues₀ j} := by
  classical
  set R := (A - (x : 𝕜) • 1)⁻¹
  have hunit := (isUnit_iff_isUnit_det _).1
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.ofReal_notMem_spectrum_of_forall_eigenvalues_lt hx))
  have hRR : Rᴴ = R := by rw [hA.conjTranspose_inv_sub_smul_one, RCLike.conj_ofReal]
  -- On the vectors `R U a` the form of `A + U Θ Uᴴ - x` is that of `M + M Θ M`.
  have hform : (R * U)ᴴ * (A + U * Θ * Uᴴ - (x : 𝕜) • 1) * (R * U) =
      Uᴴ * R * U + Uᴴ * R * U * Θ * (Uᴴ * R * U) := by
    have h1 : R * (A - (x : 𝕜) • 1) = 1 := nonsing_inv_mul _ hunit
    rw [conjTranspose_mul, hRR, add_sub_right_comm, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc Uᴴ R (A - _), h1]
    simp only [Matrix.mul_assoc, Matrix.one_mul]
  have hform' (a : m → 𝕜) : star (((R * U) *ᵥ a)) ⬝ᵥ (A + U * Θ * Uᴴ) *ᵥ ((R * U) *ᵥ a) -
      x * (star ((R * U) *ᵥ a) ⬝ᵥ (R * U) *ᵥ a) =
      star a ⬝ᵥ (Uᴴ * R * U + Uᴴ * R * U * Θ * (Uᴴ * R * U)) *ᵥ a := by
    rw [← hform, star_dotProduct_conjTranspose_mul_mul_mulVec]
    simp only [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  -- The coordinate subspace of `I` has dimension at least `#I`, and `R U` is injective on it.
  obtain ⟨S, hdim, hS⟩ :=
    (LinearMap.id : (m → 𝕜) →ₗ[𝕜] m → 𝕜).exists_submodule_finrank_le_card_add_finrank Iᶜ
  replace hS (a : m → 𝕜) (ha : a ∈ S) (i : m) (hi : i ∉ I) : a i = 0 := hS a ha i (mem_compl.2 hi)
  replace hdim : #I ≤ Module.finrank 𝕜 S := by
    have := card_compl_add_card I
    rw [Module.finrank_fintype_fun_eq_card] at hdim
    omega
  have hinj : Function.Injective ((R * U).mulVecLin.domRestrict S) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    by_contra ha₀
    refine (h a (hS a a.property) (by simpa using ha₀)).ne' ?_
    rw [LinearMap.domRestrict_apply, mulVecLin_apply] at ha
    rw [← hform', ha]
    simp
  rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_domRestrict] at hdim
  refine hdim.trans (hB.finrank_le_card_lt_eigenvalues₀ ?_)
  rintro _ ⟨a, ha, rfl⟩ hv
  have hpos := h a (hS a ha) (by rintro rfl; simp at hv)
  rw [← hform', map_sub, RCLike.re_ofReal_mul] at hpos
  exact sub_pos.1 hpos

/-- Completing the square: if `R` is Hermitian and inverse to `D`, then `Tᴴ D T`, where
`T = 1 + t R U Uᴴ`, differs from `D + U Θ Uᴴ` by `U (2 t + t ^ 2 Uᴴ R U - Θ) Uᴴ`. -/
private theorem conjTranspose_mul_mul_one_add_smul [DecidableEq m] {D R : Matrix n n 𝕜}
    (h1 : D * R = 1) (h2 : R * D = 1) (hR : Rᴴ = R) (U : Matrix n m 𝕜) (Θ : Matrix m m 𝕜) (t : ℝ) :
    (1 + (t : 𝕜) • (R * U * Uᴴ))ᴴ * D * (1 + (t : 𝕜) • (R * U * Uᴴ)) = D + U * Θ * Uᴴ +
      U * (((2 * t : ℝ) : 𝕜) • 1 + ((t ^ 2 : ℝ) : 𝕜) • (Uᴴ * R * U) - Θ) * Uᴴ := by
  have hT : (1 + (t : 𝕜) • (R * U * Uᴴ))ᴴ * D = D + (t : 𝕜) • (U * Uᴴ) := by
    simp only [conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul,
      conjTranspose_conjTranspose, hR, RCLike.star_def, RCLike.conj_ofReal, Matrix.add_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [hT]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  push_cast
  module

/-- **Few eigenvalues beyond a point.** Let `x` exceed every eigenvalue of the Hermitian matrix `A`,
and let `M = Uᴴ (A - x)⁻¹ U`. If for some real `t` the Hermitian form of `2 t + t ^ 2 M - Θ` is
positive at every nonzero vector that vanishes on `I`, then `A + U Θ Uᴴ` has at most `#I`
eigenvalues that are at least `x`. -/
private theorem card_le_eigenvalues₀_le [DecidableEq m] (hA : A.IsHermitian) {x : ℝ}
    (hx : ∀ j, hA.eigenvalues j < x) (U : Matrix n m 𝕜) (Θ : Matrix m m 𝕜) (I : Finset m) (t : ℝ)
    (h : ∀ c : m → 𝕜, (∀ i ∈ I, c i = 0) → c ≠ 0 →
      0 < RCLike.re (star c ⬝ᵥ (((2 * t : ℝ) : 𝕜) • 1 + ((t ^ 2 : ℝ) : 𝕜) •
        (Uᴴ * (A - (x : 𝕜) • 1)⁻¹ * U) - Θ) *ᵥ c))
    (hB : (A + U * Θ * Uᴴ).IsHermitian) :
    #{j | x ≤ hB.eigenvalues₀ j} ≤ #I := by
  set R := (A - (x : 𝕜) • 1)⁻¹
  have hunit := (isUnit_iff_isUnit_det _).1
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.ofReal_notMem_spectrum_of_forall_eigenvalues_lt hx))
  have hRR : Rᴴ = R := by rw [hA.conjTranspose_inv_sub_smul_one, RCLike.conj_ofReal]
  have h1 : (A - (x : 𝕜) • 1) * R = 1 := mul_nonsing_inv _ hunit
  have h2 : R * (A - (x : 𝕜) • 1) = 1 := nonsing_inv_mul _ hunit
  -- The form of `A - x` is negative at every nonzero vector.
  have hneg (v : n → 𝕜) (hv : v ≠ 0) : RCLike.re (star v ⬝ᵥ (A - (x : 𝕜) • 1) *ᵥ v) < 0 := by
    have hpd := (hA.posDef_smul_one_sub_iff x).2 fun i ↦ by
      rw [← hA.eigenvalues_apply_equivOfCardEq]
      exact hx _
    have := (RCLike.pos_iff.1 (hpd.dotProduct_mulVec_pos hv)).1
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ← neg_sub, neg_mulVec, dotProduct_neg,
      map_neg] at this
    linarith
  -- Complete the square: compare `v` with `T v`, where `T = 1 + t R U Uᴴ`.
  set T : Matrix n n 𝕜 := 1 + (t : 𝕜) • (R * U * Uᴴ)
  have hT : Tᴴ * (A - (x : 𝕜) • 1) * T = A + U * Θ * Uᴴ - (x : 𝕜) • 1 +
      U * (((2 * t : ℝ) : 𝕜) • 1 + ((t ^ 2 : ℝ) : 𝕜) • (Uᴴ * R * U) - Θ) * Uᴴ := by
    rw [add_sub_right_comm, conjTranspose_mul_mul_one_add_smul h1 h2 hRR U Θ t]
  have hsq (v : n → 𝕜) : RCLike.re (star (T *ᵥ v) ⬝ᵥ (A - (x : 𝕜) • 1) *ᵥ (T *ᵥ v)) =
      RCLike.re (star v ⬝ᵥ (A + U * Θ * Uᴴ) *ᵥ v) - x * RCLike.re (star v ⬝ᵥ v) +
        RCLike.re (star (Uᴴ *ᵥ v) ⬝ᵥ (((2 * t : ℝ) : 𝕜) • 1 + ((t ^ 2 : ℝ) : 𝕜) •
          (Uᴴ * R * U) - Θ) *ᵥ (Uᴴ *ᵥ v)) := by
    rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, hT,
      ← star_dotProduct_conjTranspose_mul_mul_mulVec, conjTranspose_conjTranspose]
    simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, map_add, map_sub, RCLike.re_ofReal_mul]
  obtain ⟨W, hdim, hWI⟩ :=
    Uᴴ.mulVecLin.exists_submodule_finrank_le_card_add_finrank I
  have hW := hB.finrank_le_card_eigenvalues₀_lt (θ := x) (W := W) fun v hv hv₀ ↦ by
    by_cases hc₀ : Uᴴ *ᵥ v = 0
    · have h0 : (U * Θ * Uᴴ) *ᵥ v = 0 := by rw [← mulVec_mulVec, hc₀, mulVec_zero]
      have := hneg v hv₀
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        map_sub, RCLike.re_ofReal_mul] at this
      rw [add_mulVec, h0, add_zero]
      linarith
    · have hpos := h _ (hWI v hv) hc₀
      have hle : RCLike.re (star (T *ᵥ v) ⬝ᵥ (A - (x : 𝕜) • 1) *ᵥ (T *ᵥ v)) ≤ 0 := by
        rcases eq_or_ne (T *ᵥ v) 0 with h0 | h0
        · rw [h0, mulVec_zero, dotProduct_zero, map_zero]
        · exact (hneg _ h0).le
      rw [mulVecLin_apply] at hpos
      linarith [hsq v]
  have hsplit := card_filter_add_card_filter_not (s := univ) fun j ↦ hB.eigenvalues₀ j < x
  simp only [not_lt, card_univ, Fintype.card_fin] at hsplit
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  omega

end Matrix.IsHermitian

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {κ : Type*} {l : Filter κ} {m : Type*} [Fintype m]
  [DecidableEq m]

/-! ### Counting the eigenvalues beyond a point -/

variable {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
  {H : ∀ k, Matrix (ι k) (ι k) 𝕜} (hH : ∀ k, (H k).IsHermitian) {U : ∀ k, Matrix (ι k) m 𝕜}
  {θ : m → ℝ} {b x σ : ℝ} {s : ℝ → ℝ}
  (hB : ∀ k, (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ).IsHermitian)

include hH in
/-- **Lower bound for the number of eigenvalues beyond a point.** Let the eigenvalues of the
Hermitian matrices `H k` eventually lie below `x`, and let `Uᴴ (H k - x)⁻¹ U` tend to `σ • 1`. Then
eventually `H k + U Θ Uᴴ`, `Θ = diagonal θ`, has at least as many eigenvalues greater than `x` as
there are indices `i` with `1 + θ i * σ < 0`. -/
theorem eventually_card_le_card_lt_eigenvalues₀_of_tendsto_resolvent
    (hx : ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < x)
    (hiso : Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((σ : 𝕜) • 1))) :
    ∀ᶠ k in l, #{i | 1 + θ i * σ < 0} ≤ #{j | x < (hB k).eigenvalues₀ j} := by
  rcases ({i | 1 + θ i * σ < 0} : Finset m).eq_empty_or_nonempty with hI | ⟨i, hi⟩
  · rw [hI]
    exact .of_forall fun k ↦ Nat.zero_le _
  rw [mem_filter_univ] at hi
  rcases lt_or_ge σ 0 with hσ | hσ
  · have hlim : Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k +
        (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k * diagonal (fun i ↦ (θ i : 𝕜)) *
          ((U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k)) l
        (𝓝 (diagonal fun i ↦ ((σ * (1 + θ i * σ) : ℝ) : 𝕜))) := by
      convert hiso.add ((hiso.mul_const (diagonal fun i ↦ (θ i : 𝕜))).mul hiso) using 2
      rw [smul_one_eq_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add]
      congr 1
      ext i
      push_cast
      ring
    filter_upwards [hx, hlim.eventually_forall_re_dotProduct_pos_of_diagonal
      (S := {i | 1 + θ i * σ < 0}) fun i hi ↦ mul_pos_of_neg_of_neg hσ hi] with k hk hpos
    exact (hH k).card_le_card_lt_eigenvalues₀ hk (U k) _ _
      (fun a ha ↦ hpos a fun i hi ↦ ha i (by simpa using hi)) (hB k)
  · -- The diagonal entries of the isotropic resolvent are nonpositive, so `σ > 0` is impossible.
    have hσ' : 0 < σ := hσ.lt_of_ne (by rintro rfl; norm_num at hi)
    have hii := (RCLike.continuous_re.tendsto _).comp ((hiso.apply_nhds i).apply_nhds i)
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, RCLike.ofReal_re] at hii
    filter_upwards [hx, hii.eventually_const_lt hσ'] with k hk hk'
    refine absurd hk' (not_lt.2 ?_)
    rw [Function.comp_apply, conjTranspose_mul_mul_apply,
      (hH k).star_dotProduct_inv_sub_smul_one_mulVec
        ((hH k).ofReal_notMem_spectrum_of_forall_eigenvalues_lt hk), map_sum]
    refine sum_nonpos fun j _ ↦ ?_
    rw [← RCLike.ofReal_sub, ← RCLike.ofReal_div, RCLike.ofReal_re]
    exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.2 (hk j).le)

include hH in
/-- **Upper bound for the number of eigenvalues beyond a point.** Let the eigenvalues of the
Hermitian matrices `H k` eventually lie below `x`, and let `Uᴴ (H k - x)⁻¹ U` tend to `σ • 1`. Then
eventually `H k + U Θ Uᴴ`, `Θ = diagonal θ`, has at most as many eigenvalues that are at least `x`
as there are indices `i` with `1 + θ i * σ ≤ 0`. -/
theorem eventually_card_le_eigenvalues₀_le_of_tendsto_resolvent
    (hx : ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < x)
    (hiso : Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((σ : 𝕜) • 1))) :
    ∀ᶠ k in l, #{j | x ≤ (hB k).eigenvalues₀ j} ≤ #{i | 1 + θ i * σ ≤ 0} := by
  -- A real `t` with `θ i < 2 t + t ^ 2 σ` whenever `1 + θ i * σ > 0`.
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ i, 0 < 1 + θ i * σ → θ i < 2 * t + t ^ 2 * σ := by
    rcases lt_or_ge σ 0 with hσ | hσ
    · refine ⟨-σ⁻¹, fun i hi ↦ ?_⟩
      have h1 : 2 * -σ⁻¹ + (-σ⁻¹) ^ 2 * σ = -σ⁻¹ := by
        field_simp
        ring
      have h2 : 0 < (1 + θ i * σ) * -σ⁻¹ := mul_pos hi (neg_pos.2 (inv_lt_zero.2 hσ))
      rw [mul_neg, add_mul, one_mul, mul_inv_cancel_right₀ hσ.ne] at h2
      linarith
    · refine ⟨∑ i, |θ i| + 1, fun i _ ↦ ?_⟩
      have h1 := single_le_sum (f := fun i ↦ |θ i|) (fun i _ ↦ abs_nonneg _) (mem_univ i)
      have h2 := le_abs_self (θ i)
      have h3 : 0 ≤ ∑ i, |θ i| := sum_nonneg fun i _ ↦ abs_nonneg _
      nlinarith [mul_nonneg (sq_nonneg (∑ i, |θ i| + 1)) hσ]
  have hlim : Tendsto (fun k ↦ ((2 * t : ℝ) : 𝕜) • (1 : Matrix m m 𝕜) + ((t ^ 2 : ℝ) : 𝕜) •
      ((U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) - diagonal (fun i ↦ (θ i : 𝕜))) l
      (𝓝 (diagonal fun i ↦ ((2 * t + t ^ 2 * σ - θ i : ℝ) : 𝕜))) := by
    convert ((hiso.const_smul ((t ^ 2 : ℝ) : 𝕜)).const_add
      (((2 * t : ℝ) : 𝕜) • (1 : Matrix m m 𝕜))).sub_const (diagonal fun i ↦ (θ i : 𝕜)) using 2
    rw [smul_smul, ← add_smul, smul_one_eq_diagonal, diagonal_sub]
    congr 1
    ext i
    push_cast
    ring
  filter_upwards [hx, hlim.eventually_forall_re_dotProduct_pos_of_diagonal
    (S := {i | 0 < 1 + θ i * σ}) fun i hi ↦ sub_pos.2 (ht i hi)] with k hk hpos
  exact (hH k).card_le_eigenvalues₀_le hk (U k) _ _ t
    (fun c hc ↦ hpos c fun i hi ↦ hc i (by simpa using hi)) (hB k)

/-! ### Perturbations of bounded rank -/

section Rank

variable {B : ∀ k, Matrix (ι k) (ι k) 𝕜} (hB : ∀ k, (B k).IsHermitian) {r : ℕ} {μ : κ → ℝ}
  (hμ : ∀ᶠ k in l, ∃ h : r < Fintype.card (ι k), (hB k).eigenvalues₀ ⟨r, h⟩ = μ k)

include hH hμ

/-- If the number of eigenvalues of `H k` above `a` tends to infinity, then every eigenvalue of
fixed index of a perturbation of bounded rank eventually lies above `a`. -/
private theorem eventually_lt_of_rank_sub_le {d : ℕ} (hrank : ∀ᶠ k in l, (B k - H k).rank ≤ d)
    {a : ℝ} (hbulk : Tendsto (fun k ↦ #{j | a < (hH k).eigenvalues₀ j}) l atTop) :
    ∀ᶠ k in l, a < μ k := by
  filter_upwards [hμ, hrank, hbulk.eventually_gt_atTop (r + d)] with k ⟨hr, hμk⟩ hd hk
  have hrd := hk.trans_le ((card_le_univ _).trans_eq (Fintype.card_fin _))
  rw [← neg_sub, rank_neg] at hd
  exact ((Tuple.lt_card_gt_iff_apply_gt_of_antitone (j := ⟨r + d, hrd⟩)
    (hH k).eigenvalues₀_antitone).1 hk).trans_le
      (((hH k).eigenvalues₀_le_of_rank_sub_le (hB k) hd le_rfl).trans_eq hμk)

/-- **The eigenvalues beyond the rank of a perturbation.** Let the eigenvalues of the Hermitian
matrices `H k` eventually lie below every `y > b`, and for every `y < b` let the number of those
greater than `y` tend to infinity. If the Hermitian matrices `B k` eventually differ from `H k` by a
matrix of rank at most `r`, then the eigenvalue `μ k` with index `r` of `B k`, in decreasing order,
tends to `b`. Here `μ k` need only be this eigenvalue eventually. -/
theorem tendsto_eigenvalues₀_of_rank_sub_le
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
    (hbulk : ∀ y, y < b → Tendsto (fun k ↦ #{j | y < (hH k).eigenvalues₀ j}) l atTop)
    (hrank : ∀ᶠ k in l, (B k - H k).rank ≤ r) : Tendsto μ l (𝓝 b) := by
  refine tendsto_order.2 ⟨fun a ha ↦ eventually_lt_of_rank_sub_le hH hB hμ hrank (hbulk a ha),
    fun a ha ↦ ?_⟩
  filter_upwards [hμ, hrank, hb a ha] with k ⟨hr, hμk⟩ hd hk
  refine hμk.symm.trans_lt (((hB k).eigenvalues₀_le_of_rank_sub_le (hH k) hd
    (i := ⟨0, r.zero_le.trans_lt hr⟩) (Nat.zero_add r).le).trans_lt ?_)
  rw [← (hH k).eigenvalues_apply_equivOfCardEq]
  exact hk _

end Rank

/-! ### Locating the outliers

From here on the limits `s x` of the isotropic resolvents are known at every real `x > b`, and the
secular functions `1 + θ i * s x` are negative for `b < x < ρ i` and positive for
`x > max b (ρ i)`. -/

section Outliers

variable {ρ : m → ℝ}
  (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
  (hiso : ∀ x : ℝ, b < x →
    Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
  (hneg : ∀ i x, b < x → x < ρ i → 1 + θ i * s x < 0)
  (hpos : ∀ i x, b < x → ρ i < x → 0 < 1 + θ i * s x)

include hH hb hiso hneg hpos

/-- **The number of outliers beyond a point.** Let the eigenvalues of the Hermitian matrices `H k`
eventually lie below every `y > b`, let `Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at every real `x > b`,
and let `1 + θ i * s x` be negative for `b < x < ρ i` and positive for `x > ρ i`, `x > b`. If
`x > b` is none of the points `ρ i`, then eventually `H k + U Θ Uᴴ`, `Θ = diagonal θ`, has exactly
as many eigenvalues greater than `x` as there are indices `i` with `ρ i > x`. -/
theorem eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent (hx : b < x) (hρ : ∀ i, ρ i ≠ x) :
    ∀ᶠ k in l, #{j | x < (hB k).eigenvalues₀ j} = #{i | x < ρ i} := by
  have h₁ : ({i | 1 + θ i * s x < 0} : Finset m) = ({i | x < ρ i} : Finset m) :=
    filter_congr fun i _ ↦
    ⟨fun h ↦ lt_of_not_ge fun hle ↦ (hpos i x hx (hle.lt_of_ne (hρ i))).not_gt h, hneg i x hx⟩
  have h₂ : ({i | 1 + θ i * s x ≤ 0} : Finset m) = ({i | x < ρ i} : Finset m) :=
    filter_congr fun i _ ↦
    ⟨fun h ↦ lt_of_not_ge fun hle ↦ (hpos i x hx (hle.lt_of_ne (hρ i))).not_ge h,
      fun h ↦ (hneg i x hx h).le⟩
  filter_upwards [
    eventually_card_le_card_lt_eigenvalues₀_of_tendsto_resolvent hH hB (hb x hx) (hiso x hx),
    eventually_card_le_eigenvalues₀_le_of_tendsto_resolvent hH hB (hb x hx) (hiso x hx)]
    with k hk₁ hk₂
  rw [h₁] at hk₁
  rw [h₂] at hk₂
  exact le_antisymm ((card_le_card (monotone_filter_right _ fun _ _ h ↦ le_of_lt h)).trans hk₂) hk₁

/-- **No eigenvalues between the outliers.** Under the hypotheses of
`TauCeti.eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent`, a compact subset of `(b, ∞)` that
contains none of the points `ρ i` eventually contains no eigenvalue of `H k + U Θ Uᴴ`. -/
theorem eventually_forall_eigenvalues_notMem_of_tendsto_resolvent {K : Set ℝ} (hK : IsCompact K)
    (hKb : ∀ x ∈ K, b < x) (hKρ : ∀ i, ρ i ∉ K) :
    ∀ᶠ k in l, ∀ j, (hB k).eigenvalues j ∉ K := by
  suffices h : ∀ᶠ k in l, ∀ j, (hB k).eigenvalues₀ j ∉ K by
    filter_upwards [h] with k hk j
    rw [← (hB k).eigenvalues₀_equivOfCardEq_symm]
    exact hk _
  refine hK.induction_on (p := fun K ↦ ∀ᶠ k in l, ∀ j, (hB k).eigenvalues₀ j ∉ K)
    (.of_forall fun _ _ ↦ Set.notMem_empty _)
    (fun K K' hKK' h ↦ h.mono fun k hk j hj ↦ hk j (hKK' hj))
    (fun K K' h h' ↦ (h.and h').mono fun k hk j hj ↦ hj.elim (hk.1 j) (hk.2 j)) fun x hx ↦ ?_
  -- Around `x` there are `y₁ < x < y₂` with equally many outliers beyond `y₁` and `y₂`.
  have hnhds : {y | b < y ∧ ∀ i, ρ i ≠ y} ∈ 𝓝 x :=
    (eventually_gt_nhds (hKb x hx)).and
      (eventually_all.2 fun i ↦
        (eventually_ne_nhds (ne_of_mem_of_not_mem hx (hKρ i))).mono fun _ ↦ Ne.symm)
  obtain ⟨u, v, ⟨hux, hxv⟩, huv⟩ := mem_nhds_iff_exists_Ioo_subset.1 hnhds
  obtain ⟨y₁, huy₁, hy₁x⟩ := exists_between hux
  obtain ⟨y₂, hxy₂, hy₂v⟩ := exists_between hxv
  obtain ⟨hby₁, hρy₁⟩ := huv ⟨huy₁, hy₁x.trans hxv⟩
  obtain ⟨hby₂, hρy₂⟩ := huv ⟨hux.trans hxy₂, hy₂v⟩
  refine ⟨Set.Ioo y₁ y₂, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hy₁x hxy₂), ?_⟩
  have hρ : ({i | y₂ < ρ i} : Finset m) = ({i | y₁ < ρ i} : Finset m) :=
    filter_congr fun i _ ↦
    ⟨(hy₁x.trans hxy₂).trans, fun h ↦ lt_of_not_ge fun hle ↦
      (huv ⟨huy₁.trans h, hle.trans_lt hy₂v⟩).2 i rfl⟩
  filter_upwards [
    eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent hH hB hb hiso hneg hpos hby₁ hρy₁,
    eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent hH hB hb hiso hneg hpos hby₂ hρy₂]
    with k hk₁ hk₂ j hj
  have heq := eq_of_subset_of_card_le (monotone_filter_right univ
    fun j _ (h : y₂ < (hB k).eigenvalues₀ j) ↦ (hy₁x.trans hxy₂).trans h) (by rw [hk₁, hk₂, hρ])
  exact hj.2.not_gt (by simpa using heq.ge ((mem_filter_univ j).2 hj.1))

/-- **The ordered eigenvalues of a finite-rank perturbation** (Benaych-Georges–Nadakuditi,
Theorem 2.1). Under the hypotheses of
`TauCeti.eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent`, let `c ≥ b` and let `r` be an
index such that at most `r` of the points `ρ i` exceed `c` and, if `c > b`, more than `r` of them
are at least `c`. In other words, `c` has index `r` in the decreasing sequence of the points
`ρ i > b`, continued by `b, b, …`. In the case `c = b` suppose also that for every `y < b` the
number of eigenvalues of `H k` greater than `y` tends to infinity. Then the eigenvalue `μ k` with
index `r` of `H k + U Θ Uᴴ`, in decreasing order, tends to `c`. Here `μ k` need only be this
eigenvalue eventually, so some of the matrices may have size at most `r`. -/
theorem tendsto_eigenvalues₀_of_tendsto_resolvent {c : ℝ} (hc : b ≤ c)
    (hbulk : c = b → ∀ y, y < b → Tendsto (fun k ↦ #{j | y < (hH k).eigenvalues₀ j}) l atTop)
    {r : ℕ} (hr : #{i | c < ρ i} ≤ r) (hr' : b < c → r < #{i | c ≤ ρ i}) {μ : κ → ℝ}
    (hμ : ∀ᶠ k in l, ∃ h : r < Fintype.card (ι k), (hB k).eigenvalues₀ ⟨r, h⟩ = μ k) :
    Tendsto μ l (𝓝 c) := by
  -- Compare with the number of eigenvalues beyond points `x` that are none of the `ρ i`.
  have hcount {a a' : ℝ} (h : a < a') (hba : b ≤ a) : ∃ x, a < x ∧ x < a' ∧
      ∀ᶠ k in l, #{j | x < (hB k).eigenvalues₀ j} = #{i | x < ρ i} := by
    obtain ⟨x, ⟨hax, hxa⟩, hxρ⟩ := ((Set.Ioo_infinite h).sdiff (Set.finite_range ρ)).nonempty
    exact ⟨x, hax, hxa, eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent hH hB hb hiso hneg
      hpos (hba.trans_lt hax) fun i hi ↦ hxρ ⟨i, hi⟩⟩
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rcases hc.eq_or_lt' with rfl | hbc
    · refine eventually_lt_of_rank_sub_le hH hB hμ (d := Fintype.card m) (.of_forall fun k ↦ ?_)
        (hbulk rfl a ha)
      rw [add_sub_cancel_left]
      exact (rank_mul_le_left _ _).trans (rank_le_card_width _)
    · obtain ⟨x, hax, hxc, hx⟩ := hcount (max_lt hbc ha) (le_max_left b a)
      filter_upwards [hμ, hx] with k ⟨hrk, hμk⟩ hk
      refine (((le_max_right b a).trans_lt hax).trans ((Tuple.lt_card_gt_iff_apply_gt_of_antitone
        (j := ⟨r, hrk⟩) (hB k).eigenvalues₀_antitone).1 ?_)).trans_eq hμk
      rw [Fin.val_mk, hk]
      exact (hr' hbc).trans_le
        (card_le_card (monotone_filter_right _ fun _ _ h ↦ hxc.trans_le h))
  · obtain ⟨x, hcx, hxa, hx⟩ := hcount ha hc
    filter_upwards [hμ, hx] with k ⟨hrk, hμk⟩ hk
    refine hμk.symm.trans_lt ((not_lt.1 fun h ↦ ?_).trans_lt hxa)
    have h1 := (Tuple.lt_card_gt_iff_apply_gt_of_antitone (hB k).eigenvalues₀_antitone).2 h
    rw [Fin.val_mk, hk] at h1
    exact h1.not_ge ((card_le_card (monotone_filter_right _ fun _ _ h ↦ hcx.trans h)).trans hr)

end Outliers

/-- **The ordered eigenvalues for ordered outliers.** Under the hypotheses of
`TauCeti.tendsto_eigenvalues₀_of_tendsto_resolvent`, let `U k` have `r` columns and let
`ρ₀ ≥ ⋯ ≥ ρ_{r - 1}`. If `ρ i ≥ b`, then the eigenvalue with index `i` of `H k + U Θ Uᴴ`, in
decreasing order, tends to `ρ i`. -/
theorem tendsto_eigenvalues₀_of_tendsto_resolvent_of_antitone {r : ℕ}
    {U : ∀ k, Matrix (ι k) (Fin r) 𝕜} {θ ρ : Fin r → ℝ}
    (hB : ∀ k, (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ).IsHermitian)
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
    (hiso : ∀ x : ℝ, b < x →
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hneg : ∀ i x, b < x → x < ρ i → 1 + θ i * s x < 0)
    (hpos : ∀ i x, b < x → ρ i < x → 0 < 1 + θ i * s x)
    (hρ : Antitone ρ) {i : Fin r} (hi : b ≤ ρ i)
    (hbulk : ρ i = b → ∀ y, y < b → Tendsto (fun k ↦ #{j | y < (hH k).eigenvalues₀ j}) l atTop)
    {μ : κ → ℝ}
    (hμ : ∀ᶠ k in l, ∃ h : i < Fintype.card (ι k), (hB k).eigenvalues₀ ⟨i, h⟩ = μ k) :
    Tendsto μ l (𝓝 (ρ i)) :=
  tendsto_eigenvalues₀_of_tendsto_resolvent hH hB hb hiso hneg hpos hi hbulk
    (not_lt.1 (mt (Tuple.lt_card_gt_iff_apply_gt_of_antitone hρ).1 (lt_irrefl _)))
    (fun _ ↦ (Tuple.lt_card_ge_iff_apply_ge_of_antitone hρ).2 le_rfl) hμ

end TauCeti
