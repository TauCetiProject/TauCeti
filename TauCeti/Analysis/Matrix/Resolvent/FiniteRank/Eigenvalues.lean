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
import TauCeti.LinearAlgebra.Pi.Coordinates
import TauCeti.Topology.Instances.Matrix

/-!
# Outlier eigenvalues of finite-rank perturbations

Let `H k` be Hermitian matrices of any sizes whose eigenvalues eventually lie below every `y > b`,
and let `B k = H k + U k diag(θ) (U k)ᴴ` with a fixed number of columns in `U k`. Suppose that the
compressed resolvents `(U k)ᴴ (H k - x)⁻¹ U k` tend to `s x • 1` for `x > b`, and that the secular
function `1 + θ i * s x` is negative for `b < x < ρ i` and positive for `x > max b (ρ i)`. Then the
outliers of `B k`, its eigenvalues that stay above some `y > b`, tend to the points `ρ i > b`,
counted with multiplicity, and all other eigenvalues of `B k` eventually lie below every `y > b`.
Let `r` be an index beyond the outliers, and suppose in addition that for every `y < b` eventually
more than `r + d` eigenvalues of `H k` are greater than `y`, where `d` is the number of negative
`θ i`. Then the eigenvalue of `B k` with index `r`, in decreasing order, tends to the edge `b`.

The proof counts eigenvalues by inertia. Fix `x > b` different from every `ρ i`. Test vectors
`(H k - x)⁻¹ U a` show that `B k` eventually has at least as many eigenvalues above `x` as there are
`ρ i > x`, and completing a square shows that it eventually has at most as many. The lower bound at
the edge is one-sided interlacing,
`Matrix.IsHermitian.eigenvalues₀_le_of_card_pos_eigenvalues₀_sub_le`: only the columns with
`θ i < 0` can lower an eigenvalue.

## Main results

* `Matrix.IsHermitian.card_le_card_lt_eigenvalues₀_add_mul_mul_conjTranspose` and
  `Matrix.IsHermitian.card_le_eigenvalues₀_add_mul_mul_conjTranspose_le`: bounds for the number of
  eigenvalues of a Hermitian matrix `A + U Θ Uᴴ` beyond a point `x` that is no eigenvalue of `A`
  (lower bound) or exceeds them all (upper bound), if the real part of a quadratic form is positive.
* `TauCeti.eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent`: eventually as many eigenvalues
  as points `ρ i` exceed `x`, under hypotheses at the single point `x`, which is none of the `ρ i`.
* `TauCeti.eventually_forall_eigenvalues_ne_of_tendsto_resolvent`: eventually no number near a point
  `x > b` with `1 + θ i * s x ≠ 0` for all `i` is an eigenvalue, if `s` is continuous at `x`.
* `TauCeti.eventually_forall_eigenvalues_notMem_of_tendsto_resolvent`: a closed set above `b`
  without points `ρ i` eventually contains no eigenvalue.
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

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] {A : Matrix n n 𝕜}

/-- **Many eigenvalues beyond a point.** Let `A` and `A + U Θ Uᴴ` be Hermitian, let the real `x` be
no eigenvalue of `A`, and let `M = Uᴴ (A - x)⁻¹ U`. If `aᴴ (M + M Θ M) a` has positive real part for
every nonzero `a` supported on `I`, then at least `#I` eigenvalues of `A + U Θ Uᴴ` exceed `x`. -/
theorem card_le_card_lt_eigenvalues₀_add_mul_mul_conjTranspose (hA : A.IsHermitian) {x : ℝ}
    (hx : (x : 𝕜) ∉ spectrum 𝕜 A) (U : Matrix n m 𝕜) (Θ : Matrix m m 𝕜) (I : Finset m)
    (h : ∀ a : m → 𝕜, (∀ i ∉ I, a i = 0) → a ≠ 0 →
      0 < RCLike.re (star a ⬝ᵥ (Uᴴ * (A - (x : 𝕜) • 1)⁻¹ * U + Uᴴ * (A - (x : 𝕜) • 1)⁻¹ * U *
        Θ * (Uᴴ * (A - (x : 𝕜) • 1)⁻¹ * U)) *ᵥ a))
    (hB : (A + U * Θ * Uᴴ).IsHermitian) : #I ≤ #{j | x < hB.eigenvalues₀ j} := by
  classical
  set R := (A - (x : 𝕜) • 1)⁻¹
  have hunit := (isUnit_iff_isUnit_det _).1 (isUnit_sub_smul_one_of_notMem_spectrum hx)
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
  rw [mulVecLin_apply] at hv ⊢
  have hpos := h a (hS a (SetLike.mem_coe.1 ha)) (by rintro rfl; simp at hv)
  rw [← hform', map_sub, RCLike.re_ofReal_mul] at hpos
  exact sub_pos.1 hpos

/-- Completing the square: if `R` is Hermitian and inverse to `D`, then `Tᴴ D T`, where
`T = 1 + t R U Uᴴ`, differs from `D + U Θ Uᴴ` by `U (2 t + t ^ 2 Uᴴ R U - Θ) Uᴴ`. -/
private theorem conjTranspose_mul_mul_one_add_smul [DecidableEq m] {D R : Matrix n n 𝕜}
    (h1 : D * R = 1) (hR : Rᴴ = R) (U : Matrix n m 𝕜) (Θ : Matrix m m 𝕜) (t : ℝ) :
    (1 + (t : 𝕜) • (R * U * Uᴴ))ᴴ * D * (1 + (t : 𝕜) • (R * U * Uᴴ)) = D + U * Θ * Uᴴ +
      U * (((2 * t : ℝ) : 𝕜) • 1 + ((t ^ 2 : ℝ) : 𝕜) • (Uᴴ * R * U) - Θ) * Uᴴ := by
  have h2 : R * D = 1 := mul_eq_one_comm.mp h1
  have hT : (1 + (t : 𝕜) • (R * U * Uᴴ))ᴴ * D = D + (t : 𝕜) • (U * Uᴴ) := by
    simp only [conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul,
      conjTranspose_conjTranspose, hR, RCLike.star_def, RCLike.conj_ofReal, Matrix.add_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [hT]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  push_cast
  module

/-- **Few eigenvalues beyond a point.** Let `A` and `A + U Θ Uᴴ` be Hermitian, let `x` exceed every
eigenvalue of `A`, and let `M = Uᴴ (A - x)⁻¹ U`. If for some real `t` the number
`cᴴ (2 t + t ^ 2 M - Θ) c` has positive real part for every nonzero vector `c` that vanishes on `I`,
then `A + U Θ Uᴴ` has at most `#I` eigenvalues that are at least `x`. -/
theorem card_le_eigenvalues₀_add_mul_mul_conjTranspose_le [DecidableEq m] (hA : A.IsHermitian)
    {x : ℝ} (hx : ∀ j, hA.eigenvalues j < x) (U : Matrix n m 𝕜) (Θ : Matrix m m 𝕜) (I : Finset m)
    (t : ℝ) (h : ∀ c : m → 𝕜, (∀ i ∈ I, c i = 0) → c ≠ 0 →
      0 < RCLike.re (star c ⬝ᵥ (((2 * t : ℝ) : 𝕜) • 1 + ((t ^ 2 : ℝ) : 𝕜) •
        (Uᴴ * (A - (x : 𝕜) • 1)⁻¹ * U) - Θ) *ᵥ c))
    (hB : (A + U * Θ * Uᴴ).IsHermitian) : #{j | x ≤ hB.eigenvalues₀ j} ≤ #I := by
  set R := (A - (x : 𝕜) • 1)⁻¹
  have hunit := (isUnit_iff_isUnit_det _).1
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.ofReal_notMem_spectrum_of_forall_eigenvalues_lt hx))
  have hRR : Rᴴ = R := by rw [hA.conjTranspose_inv_sub_smul_one, RCLike.conj_ofReal]
  have h1 : (A - (x : 𝕜) • 1) * R = 1 := mul_nonsing_inv _ hunit
  -- The form of `A - x` is negative at every nonzero vector.
  have hneg (v : n → 𝕜) (hv : v ≠ 0) : RCLike.re (star v ⬝ᵥ (A - (x : 𝕜) • 1) *ᵥ v) < 0 := by
    have hpd := (hA.posDef_smul_one_sub_iff x).2 fun i ↦ by
      rw [← hA.eigenvalues_apply_equivOfCardEq]
      exact hx _
    have := hpd.re_dotProduct_pos hv
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ← neg_sub, neg_mulVec, dotProduct_neg,
      map_neg] at this
    linarith
  -- Complete the square: compare `v` with `T v`, where `T = 1 + t R U Uᴴ`.
  set T : Matrix n n 𝕜 := 1 + (t : 𝕜) • (R * U * Uᴴ)
  have hT : Tᴴ * (A - (x : 𝕜) • 1) * T = A + U * Θ * Uᴴ - (x : 𝕜) • 1 +
      U * (((2 * t : ℝ) : 𝕜) • 1 + ((t ^ 2 : ℝ) : 𝕜) • (Uᴴ * R * U) - Θ) * Uᴴ := by
    rw [add_sub_right_comm, conjTranspose_mul_mul_one_add_smul h1 hRR U Θ t]
  have hsq (v : n → 𝕜) : RCLike.re (star (T *ᵥ v) ⬝ᵥ (A - (x : 𝕜) • 1) *ᵥ (T *ᵥ v)) =
      RCLike.re (star v ⬝ᵥ (A + U * Θ * Uᴴ) *ᵥ v) - x * RCLike.re (star v ⬝ᵥ v) +
        RCLike.re (star (Uᴴ *ᵥ v) ⬝ᵥ (((2 * t : ℝ) : 𝕜) • 1 + ((t ^ 2 : ℝ) : 𝕜) •
          (Uᴴ * R * U) - Θ) *ᵥ (Uᴴ *ᵥ v)) := by
    rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, hT,
      ← star_dotProduct_conjTranspose_mul_mul_mulVec, conjTranspose_conjTranspose]
    simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, map_add, map_sub, RCLike.re_ofReal_mul]
  obtain ⟨W, hdim, hWI⟩ := Uᴴ.mulVecLin.exists_submodule_finrank_le_card_add_finrank I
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

/-- The columns of `U` with `θ i < 0` bound the number of positive eigenvalues of
`A - (A + U diag(θ) Uᴴ)`. -/
private theorem card_pos_eigenvalues₀_sub_add_mul_diagonal_mul_conjTranspose_le [DecidableEq m]
    (hA : A.IsHermitian) {U : Matrix n m 𝕜} {θ : m → ℝ}
    (hB : (A + U * diagonal (fun i ↦ (θ i : 𝕜)) * Uᴴ).IsHermitian) :
    #{j | 0 < (hA.sub hB).eigenvalues₀ j} ≤ #{i | θ i < 0} := by
  have hsub : A - (A + U * diagonal (fun i ↦ (θ i : 𝕜)) * Uᴴ) =
      U * diagonal (fun i ↦ ((-θ i : ℝ) : 𝕜)) * Uᴴ := by
    simp only [RCLike.ofReal_neg, ← diagonal_neg, sub_add_cancel_left, Matrix.mul_neg,
      Matrix.neg_mul]
  have hC := hA.sub hB
  rw [hsub] at hC
  rw [eigenvalues₀_congr hsub (hA.sub hB) hC]
  simpa only [Left.neg_pos_iff] using hC.card_pos_eigenvalues₀_mul_diagonal_mul_conjTranspose_le

end Matrix.IsHermitian

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {κ : Type*} {l : Filter κ} {m : Type*} [Fintype m] [DecidableEq m]

/-! ### Counting the eigenvalues beyond a point -/

/-- If at least as many values of `f` exceed `b` as exceed `a ≤ b`, then none lies in `(a, b]`. -/
private theorem notMem_Ioc_of_card_le_card {α : Type*} [Fintype α] {f : α → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h : #{j | a < f j} ≤ #{j | b < f j}) (j : α) : f j ∉ Set.Ioc a b := fun hj ↦ by
  have heq := eq_of_subset_of_card_le
    (monotone_filter_right univ fun j _ (h : b < f j) ↦ hab.trans_lt h) h
  exact hj.2.not_gt (by simpa using heq.ge ((mem_filter_univ j).2 hj.1))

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
    exact (hH k).card_le_card_lt_eigenvalues₀_add_mul_mul_conjTranspose
      ((hH k).ofReal_notMem_spectrum_of_forall_eigenvalues_lt hk) (U k) _ _
      (fun a ha ↦ hpos a fun i hi ↦ ha i (by simpa using hi)) (hB k)
  · -- The diagonal entries of the isotropic resolvent are nonpositive, so `σ > 0` is impossible.
    have hσ' : 0 < σ := hσ.lt_of_ne (by rintro rfl; norm_num at hi)
    have hii := (RCLike.continuous_re.tendsto _).comp (tendsto_iff_tendsto_apply.1 hiso i i)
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
  exact (hH k).card_le_eigenvalues₀_add_mul_mul_conjTranspose_le hk (U k) _ _ t
    (fun c hc ↦ hpos c fun i hi ↦ hc i (by simpa using hi)) (hB k)

include hH in
/-- **The number of outliers beyond a point.** Let the eigenvalues of the Hermitian matrices `H k`
eventually lie below `x`, let `Uᴴ (H k - x)⁻¹ U` tend to `σ • 1`, and let `1 + θ i * σ` be negative
if `ρ i > x` and positive if `ρ i < x`. If `x` is none of the points `ρ i`, then eventually
`H k + U Θ Uᴴ`, `Θ = diagonal θ`, has exactly `#{i | x < ρ i}` eigenvalues greater than `x`. -/
theorem eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent {ρ : m → ℝ}
    (hx : ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < x)
    (hiso : Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((σ : 𝕜) • 1)))
    (hneg : ∀ i, x < ρ i → 1 + θ i * σ < 0) (hpos : ∀ i, ρ i < x → 0 < 1 + θ i * σ)
    (hρ : ∀ i, ρ i ≠ x) : ∀ᶠ k in l, #{j | x < (hB k).eigenvalues₀ j} = #{i | x < ρ i} := by
  have hle (i : m) (h : 1 + θ i * σ ≤ 0) : x < ρ i :=
    lt_of_not_ge fun hle ↦ (hpos i (hle.lt_of_ne (hρ i))).not_ge h
  filter_upwards [eventually_card_le_card_lt_eigenvalues₀_of_tendsto_resolvent hH hB hx hiso,
    eventually_card_le_eigenvalues₀_le_of_tendsto_resolvent hH hB hx hiso] with k hk₁ hk₂
  exact le_antisymm ((card_le_card (monotone_filter_right _ fun _ _ h ↦ le_of_lt h)).trans
      (hk₂.trans (card_le_card (monotone_filter_right _ fun i _ ↦ hle i))))
    ((card_le_card (monotone_filter_right _ fun i _ ↦ hneg i)).trans hk₁)

include hH in
/-- **No eigenvalues near a point that solves no secular equation.** Let the eigenvalues of the
Hermitian matrices `H k` eventually lie below some `y < x`, let `Uᴴ (H k - t)⁻¹ U` tend to `s t • 1`
at every real `t` in a neighbourhood of `x`, and let `s` be continuous at `x`. If `1 + θ i * s x` is
not `0` for any `i`, then eventually no real number near `x` is an eigenvalue of `H k + U Θ Uᴴ`,
`Θ = diagonal θ`. -/
theorem eventually_forall_eigenvalues_ne_of_tendsto_resolvent {y : ℝ} (hyx : y < x)
    (hy : ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y) (hiso : ∀ᶠ t : ℝ in 𝓝 x,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (t : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s t : 𝕜) • 1)))
    (hs : ContinuousAt s x) (hne : ∀ i, 1 + θ i * s x ≠ 0) :
    ∀ᶠ p : κ × ℝ in l ×ˢ 𝓝 x, ∀ j, (hB p.1).eigenvalues j ≠ p.2 := by
  -- Choose `t₁ < x < t₂` so close to `x` that the secular functions have the same signs there.
  have hnhds : ∀ᶠ t in 𝓝 x, (y < t ∧ Tendsto (fun k ↦ (U k)ᴴ * (H k - (t : 𝕜) • 1)⁻¹ * U k) l
      (𝓝 ((s t : 𝕜) • 1))) ∧ ∀ i, 0 < (1 + θ i * s x) * (1 + θ i * s t) :=
    ((eventually_gt_nhds hyx).and hiso).and (eventually_all.2 fun i ↦
      (((hs.const_mul (θ i)).const_add 1).const_mul _).eventually_const_lt
        (mul_self_pos.2 (hne i)))
  obtain ⟨t₁, ⟨⟨hyt₁, ht₁⟩, hsgn₁⟩, hlt₁⟩ :=
    ((hnhds.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio x))).exists
  obtain ⟨t₂, ⟨⟨hyt₂, ht₂⟩, hsgn₂⟩, hlt₂⟩ :=
    ((hnhds.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi x))).exists
  have hle : #{i | 1 + θ i * s t₁ ≤ 0} ≤ #{i | 1 + θ i * s t₂ < 0} :=
    card_le_card (monotone_filter_right _ fun i _ h ↦ (neg_iff_neg_of_mul_pos (hsgn₂ i)).1
      ((neg_iff_neg_of_mul_pos (hsgn₁ i)).2 (h.lt_of_ne (right_ne_zero_of_mul (hsgn₁ i).ne'))))
  -- So eventually as many eigenvalues are greater than `t₂` as are at least `t₁`.
  refine (((eventually_card_le_eigenvalues₀_le_of_tendsto_resolvent hH hB
    (hy.mono fun k hk j ↦ (hk j).trans hyt₁) ht₁).and
      (eventually_card_le_card_lt_eigenvalues₀_of_tendsto_resolvent hH hB
        (hy.mono fun k hk j ↦ (hk j).trans hyt₂) ht₂)).prod_mk (Ioo_mem_nhds hlt₁ hlt₂)).mono ?_
  rintro ⟨k, t⟩ ⟨⟨hk₁, hk₂⟩, hlt, hgt⟩ j hj
  rw [← hj, ← (hB k).eigenvalues₀_equivOfCardEq_symm] at hlt hgt
  exact notMem_Ioc_of_card_le_card (hlt₁.trans hlt₂).le ((card_le_card (monotone_filter_right _
    fun _ _ h ↦ le_of_lt h)).trans (hk₁.trans (hle.trans hk₂))) _ ⟨hlt, hgt.le⟩

/-! ### Locating the outliers

Now the limits `s x` of the isotropic resolvents are known at all real `x > b`, and the secular
functions `1 + θ i * s x` are negative for `b < x < ρ i` and positive for `x > max b (ρ i)`. -/

section Outliers

variable {ρ : m → ℝ} (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
  (hiso : ∀ x : ℝ, b < x →
    Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
  (hneg : ∀ i x, b < x → x < ρ i → 1 + θ i * s x < 0)
  (hpos : ∀ i x, b < x → ρ i < x → 0 < 1 + θ i * s x)

include hH hb hiso hneg hpos

/-- **No eigenvalues between the outliers.** Let the eigenvalues of the Hermitian matrices `H k`
eventually lie below every `y > b`, let `Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at every real `x > b`,
and let `1 + θ i * s x` be negative for `b < x < ρ i` and positive for `x > ρ i`, `x > b`. Then a
closed set `K` of real numbers greater than `b` that contains none of the points `ρ i` eventually
contains no eigenvalue of `H k + U Θ Uᴴ`, `Θ = diagonal θ`. -/
theorem eventually_forall_eigenvalues_notMem_of_tendsto_resolvent {K : Set ℝ} (hK : IsClosed K)
    (hKb : ∀ x ∈ K, b < x) (hKρ : ∀ i, ρ i ∉ K) : ∀ᶠ k in l, ∀ j, (hB k).eigenvalues j ∉ K := by
  -- Eventually no eigenvalue exceeds a point `c > b` above all `ρ i`, so `K ∩ (-∞, c]` suffices.
  obtain ⟨c, hbc, hρc⟩ := ((eventually_gt_atTop b).and
    (eventually_all.2 fun i ↦ eventually_gt_atTop (ρ i))).exists
  have hc := eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent hH hB (hb c hbc) (hiso c hbc)
    (hneg · c hbc) (hpos · c hbc) fun i ↦ (hρc i).ne
  suffices h : ∀ᶠ k in l, ∀ j, (hB k).eigenvalues₀ j ∉ K ∩ Set.Iic c by
    filter_upwards [h, hc] with k hk hck j hj
    rw [filter_false_of_mem fun i _ ↦ (hρc i).not_gt, card_empty, card_eq_zero,
      filter_eq_empty_iff] at hck
    rw [← (hB k).eigenvalues₀_equivOfCardEq_symm] at hj
    exact hk _ ⟨hj, not_lt.1 (hck (mem_univ _))⟩
  have hKc : IsCompact (K ∩ Set.Iic c) := isCompact_Icc.of_isClosed_subset
    (hK.inter isClosed_Iic) fun x hx ↦ ⟨(hKb x hx.1).le, hx.2⟩
  refine hKc.induction_on (p := fun K ↦ ∀ᶠ k in l, ∀ j, (hB k).eigenvalues₀ j ∉ K)
    (.of_forall fun _ _ ↦ Set.notMem_empty _)
    (fun K K' hKK' h ↦ h.mono fun k hk j hj ↦ hk j (hKK' hj))
    (fun K K' h h' ↦ (h.and h').mono fun k hk j hj ↦ hj.elim (hk.1 j) (hk.2 j)) fun x ⟨hx, _⟩ ↦ ?_
  -- For small `ε` there are equally many outliers beyond `x - ε` and `x + ε`.
  have hnhds : {y | b < y ∧ ∀ i, ρ i ≠ y} ∈ 𝓝 x := (eventually_gt_nhds (hKb x hx)).and
      (eventually_all.2 fun i ↦
        (eventually_ne_nhds (ne_of_mem_of_not_mem hx (hKρ i))).mono fun _ ↦ Ne.symm)
  obtain ⟨ε, hε, hsub⟩ := (nhds_basis_Icc_pos x).mem_iff.1 hnhds
  have hlt : x - ε < x + ε := by linarith
  obtain ⟨hby₁, hρy₁⟩ := hsub (Set.left_mem_Icc.2 hlt.le)
  obtain ⟨hby₂, hρy₂⟩ := hsub (Set.right_mem_Icc.2 hlt.le)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((nhds_basis_Ioo_pos x).mem_of_mem hε), ?_⟩
  have hρ : ({i | x + ε < ρ i} : Finset m) = ({i | x - ε < ρ i} : Finset m) :=
    filter_congr fun i _ ↦ ⟨hlt.trans, fun h ↦ lt_of_not_ge fun hle ↦ (hsub ⟨h.le, hle⟩).2 i rfl⟩
  filter_upwards [
    eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent hH hB (hb _ hby₁) (hiso _ hby₁)
      (hneg · _ hby₁) (hpos · _ hby₁) hρy₁,
    eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent hH hB (hb _ hby₂) (hiso _ hby₂)
      (hneg · _ hby₂) (hpos · _ hby₂) hρy₂] with k hk₁ hk₂ j hj
  exact notMem_Ioc_of_card_le_card hlt.le (by rw [hk₁, hk₂, hρ]) j ⟨hj.1, hj.2.le⟩

/-- **The ordered eigenvalues of a finite-rank perturbation** (Benaych-Georges–Nadakuditi,
Theorem 2.1). Under the hypotheses on `H k`, `U k` and `ρ` of
`TauCeti.eventually_forall_eigenvalues_notMem_of_tendsto_resolvent`, let `c ≥ b` and `r` be such
that at most `r` of the points `ρ i` exceed `c` and, if `c > b`, more than `r` of them are at least
`c`. That is, `c` has index `r` in the decreasing sequence of the `ρ i > b`, continued by `b, b, …`.
If `c = b`, suppose also that for every `y < b` eventually more than `r + d` eigenvalues of `H k`
are greater than `y`, where `d` is the number of negative `θ i`. Then the eigenvalue `μ k` with
index `r` of `H k + U Θ Uᴴ`, in decreasing order, tends to `c`. Here `μ k` need only be this
eigenvalue eventually, so some matrices may have size at most `r`. -/
theorem tendsto_eigenvalues₀_of_tendsto_resolvent {c : ℝ} (hc : b ≤ c) {r : ℕ}
    (hbulk : c = b → ∀ y, y < b → ∀ᶠ k in l, r + #{i | θ i < 0} < #{j | y < (hH k).eigenvalues₀ j})
    (hr : #{i | c < ρ i} ≤ r) (hr' : b < c → r < #{i | c ≤ ρ i}) {μ : κ → ℝ}
    (hμ : ∀ᶠ k in l, ∃ h : r < Fintype.card (ι k), (hB k).eigenvalues₀ ⟨r, h⟩ = μ k) :
    Tendsto μ l (𝓝 c) := by
  -- Compare with the number of eigenvalues beyond points `x` that are none of the `ρ i`.
  have hcount {a a' : ℝ} (h : a < a') (hba : b ≤ a) : ∃ x, a < x ∧ x < a' ∧
      ∀ᶠ k in l, #{j | x < (hB k).eigenvalues₀ j} = #{i | x < ρ i} := by
    obtain ⟨x, ⟨hax, hxa⟩, hxρ⟩ := ((Set.Ioo_infinite h).sdiff (Set.finite_range ρ)).nonempty
    have hbx := hba.trans_lt hax
    exact ⟨x, hax, hxa, eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent hH hB (hb x hbx)
      (hiso x hbx) (hneg · x hbx) (hpos · x hbx) fun i hi ↦ hxρ ⟨i, hi⟩⟩
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rcases hc.eq_or_lt' with rfl | hbc
    · exact eventually_lt_eigenvalues₀_of_card_pos_eigenvalues₀_sub_le hH hB hμ
        (.of_forall fun k ↦ (hH k).card_pos_eigenvalues₀_sub_add_mul_diagonal_mul_conjTranspose_le
          (hB k)) (hbulk rfl a ha)
    · obtain ⟨x, hax, hxc, hx⟩ := hcount (max_lt hbc ha) (le_max_left b a)
      filter_upwards [hμ, hx] with k ⟨hrk, hμk⟩ hk
      refine (((le_max_right b a).trans_lt hax).trans ((Tuple.lt_card_gt_iff_apply_gt_of_antitone
        (j := ⟨r, hrk⟩) (hB k).eigenvalues₀_antitone).1 ?_)).trans_eq hμk
      rw [Fin.val_mk, hk]
      exact (hr' hbc).trans_le (card_le_card (monotone_filter_right _ fun _ _ h ↦ hxc.trans_le h))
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
decreasing order, tends to `ρ i`. In the case `ρ i = b` this assumes that for every `y < b`
eventually more than `i + d` eigenvalues of `H k` are greater than `y`, where `d` is the number of
negative `θ j`. -/
theorem tendsto_eigenvalues₀_of_tendsto_resolvent_of_antitone {r : ℕ}
    {U : ∀ k, Matrix (ι k) (Fin r) 𝕜} {θ ρ : Fin r → ℝ}
    (hB : ∀ k, (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ).IsHermitian)
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y) (hiso : ∀ x : ℝ, b < x →
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hneg : ∀ i x, b < x → x < ρ i → 1 + θ i * s x < 0)
    (hpos : ∀ i x, b < x → ρ i < x → 0 < 1 + θ i * s x) (hρ : Antitone ρ) {i : Fin r} (hi : b ≤ ρ i)
    (hbulk : ρ i = b → ∀ y, y < b → ∀ᶠ k in l,
      i + #{j | θ j < 0} < #{j | y < (hH k).eigenvalues₀ j})
    {μ : κ → ℝ} (hμ : ∀ᶠ k in l, ∃ h : i < Fintype.card (ι k), (hB k).eigenvalues₀ ⟨i, h⟩ = μ k) :
    Tendsto μ l (𝓝 (ρ i)) :=
  tendsto_eigenvalues₀_of_tendsto_resolvent hH hB hb hiso hneg hpos hi hbulk
    (not_lt.1 (mt (Tuple.lt_card_gt_iff_apply_gt_of_antitone hρ).1 (lt_irrefl _)))
    (fun _ ↦ (Tuple.lt_card_ge_iff_apply_ge_of_antitone hρ).2 le_rfl) hμ

end TauCeti
