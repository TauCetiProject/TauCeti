/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Resolvent.Secular
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.SecularEquation

/-!
# Outlier eigenvalues of finite-rank perturbations

Let `H k` be Hermitian matrices of any sizes whose eigenvalues eventually lie below every `y > b`,
and let `B k = H k + U k diag(θ) (U k)ᴴ` with a fixed number of columns in `U k`. Suppose that the
compressed resolvents `(U k)ᴴ (H k - x)⁻¹ U k` tend to `s x • 1` for `x > b`, and that the secular
function `1 + θ i * s x` changes sign from negative to positive at `ρ i`. Then the outliers of
`B k`, its eigenvalues above the edge `b`, tend to the points `ρ i > b`, counted with multiplicity.

The proof counts eigenvalues by inertia: test vectors `(H - x)⁻¹ U a` show that `B k` has at least
as many eigenvalues above `x` as there are `ρ i > x`, and completing a square shows that it has at
most as many.

## Main results

* `TauCeti.eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent`: the number of eigenvalues above
  `x > b` is eventually the number of `i` with `ρ i > x`.
* `TauCeti.eventually_forall_eigenvalues_notMem_of_tendsto_resolvent`: a compact set above `b`
  without points `ρ i` eventually contains no eigenvalue.
* `TauCeti.tendsto_eigenvalues₀_of_tendsto_resolvent`,
  `TauCeti.tendsto_eigenvalues₀_edge_of_tendsto_resolvent` and
  `TauCeti.tendsto_eigenvalues₀_max_of_tendsto_resolvent`: the limits of the ordered eigenvalues.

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

/-- A real number exceeding every eigenvalue of a Hermitian matrix is not in its spectrum over the
base field. -/
private theorem ofReal_notMem_spectrum (hA : A.IsHermitian) {x : ℝ}
    (hx : ∀ j, hA.eigenvalues j < x) : (x : 𝕜) ∉ spectrum 𝕜 A := by
  rw [← RCLike.algebraMap_eq_ofReal, spectrum.algebraMap_mem_iff]
  exact hA.notMem_spectrum_of_forall_eigenvalues_lt hx

/-- The vectors at which the coordinates in `I` of a linear map vanish form a subspace of
codimension at most `#I`. -/
private theorem exists_submodule_finrank_le {V J : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (L : V →ₗ[𝕜] J → 𝕜) (I : Finset J) :
    ∃ W : Submodule 𝕜 V, Module.finrank 𝕜 V ≤ #I + Module.finrank 𝕜 W ∧
      ∀ v ∈ W, ∀ i ∈ I, L v i = 0 := by
  set L' := LinearMap.funLeft 𝕜 𝕜 (Subtype.val : I → J) ∘ₗ L
  refine ⟨LinearMap.ker L', ?_, fun v hv i hi ↦ congrFun (LinearMap.mem_ker.1 hv) ⟨i, hi⟩⟩
  rw [← LinearMap.finrank_range_add_finrank_ker L']
  gcongr
  simpa using Submodule.finrank_le (LinearMap.range L')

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
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.ofReal_notMem_spectrum hx))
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
    rw [← hform, star_dotProduct_conjTranspose_mul_mul_mulVec, sub_mulVec, dotProduct_sub,
      smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  -- The coordinate subspace of `I` has dimension at least `#I`, and `R U` is injective on it.
  obtain ⟨S, hdim, hS⟩ :=
    exists_submodule_finrank_le (LinearMap.id : (m → 𝕜) →ₗ[𝕜] m → 𝕜) Iᶜ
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
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.ofReal_notMem_spectrum hx))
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
    rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, hT, add_mulVec, dotProduct_add,
      ← star_dotProduct_conjTranspose_mul_mul_mulVec, conjTranspose_conjTranspose,
      sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, map_add,
      map_sub, RCLike.re_ofReal_mul]
  obtain ⟨W, hdim, hWI⟩ := exists_submodule_finrank_le Uᴴ.mulVecLin I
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

/-! ### Auxiliary facts -/

/-- For a decreasing family on `Fin N`, more than `j` members exceed `x` exactly when the member
with index `j` does. -/
private theorem lt_card_filter_lt_iff {N : ℕ} {f : Fin N → ℝ} (hf : Antitone f) (j : Fin N)
    {x : ℝ} : (j : ℕ) < #{i | x < f i} ↔ x < f j := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hle
    have hsub : ({i | x < f i} : Finset (Fin N)) ⊆ Iio j := fun i hi ↦ by
      rw [mem_filter_univ] at hi
      exact mem_Iio.2 (lt_of_not_ge fun hji ↦ (hi.trans_le (hf hji)).not_ge hle)
    exact absurd (card_le_card hsub) (by simpa using h)
  · have hsub : Iic j ⊆ ({i | x < f i} : Finset (Fin N)) := fun i hi ↦
      (mem_filter_univ _).2 (h.trans_le (hf (mem_Iic.1 hi)))
    simpa using card_le_card hsub

variable {𝕜 : Type*} [RCLike 𝕜] {κ : Type*} {l : Filter κ} {m : Type*} [Fintype m]
  [DecidableEq m]

open scoped Matrix.Norms.L2Operator in
/-- If matrices tend to a real diagonal matrix whose entries with index in `S` are positive, then
eventually their Hermitian form is positive at every nonzero vector supported on `S`. -/
private theorem eventually_forall_pos_of_tendsto_diagonal {N : κ → Matrix m m 𝕜} {d : m → ℝ}
    (hN : Tendsto N l (𝓝 (diagonal fun i ↦ (d i : 𝕜)))) {S : Set m} (hd : ∀ i ∈ S, 0 < d i) :
    ∀ᶠ k in l, ∀ a : m → 𝕜, (∀ i ∉ S, a i = 0) → a ≠ 0 →
      0 < RCLike.re (star a ⬝ᵥ N k *ᵥ a) := by
  obtain ⟨δ, hδd, hδ⟩ : ∃ δ, (∀ i, i ∈ S → δ ≤ d i) ∧ 0 < δ := by
    have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, i ∈ S → δ ≤ d i := eventually_all.2 fun i ↦ by
      by_cases hi : i ∈ S
      · filter_upwards [Ioo_mem_nhdsGT (hd i hi)] with δ hδ _ using hδ.2.le
      · exact .of_forall fun _ h ↦ absurd h hi
    exact (h.and self_mem_nhdsWithin).exists
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 hN).eventually_lt_const hδ]
    with k hk a haS ha
  have hsq : 0 < ‖WithLp.toLp 2 a‖ := norm_pos_iff.2 (by simpa using ha)
  have hdiag : δ * ‖WithLp.toLp 2 a‖ ^ 2 ≤
      RCLike.re (star a ⬝ᵥ (diagonal fun i ↦ (d i : 𝕜)) *ᵥ a) := by
    rw [star_dotProduct_diagonal_mulVec, EuclideanSpace.norm_sq_eq, mul_sum, map_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [RCLike.re_ofReal_mul, RCLike.ofReal_re]
    by_cases hi : i ∈ S
    · exact mul_le_mul_of_nonneg_right (hδd i hi) (sq_nonneg _)
    · simp [haS i hi]
  have herr := (RCLike.abs_re_le_norm _).trans
    (norm_star_dotProduct_mulVec_le_l2_opNorm (N k - diagonal fun i ↦ (d i : 𝕜)) a a)
  rw [sub_mulVec, dotProduct_sub, map_sub] at herr
  nlinarith [(abs_le.1 herr).1, mul_pos (sub_pos.2 hk) (pow_pos hsq 2)]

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
    filter_upwards [hx, eventually_forall_pos_of_tendsto_diagonal hlim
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
      (hH k).star_dotProduct_inv_sub_smul_one_mulVec ((hH k).ofReal_notMem_spectrum hk), map_sum]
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
  filter_upwards [hx, eventually_forall_pos_of_tendsto_diagonal hlim
    (S := {i | 0 < 1 + θ i * σ}) fun i hi ↦ sub_pos.2 (ht i hi)] with k hk hpos
  exact (hH k).card_le_eigenvalues₀_le hk (U k) _ _ t
    (fun c hc ↦ hpos c fun i hi ↦ hc i (by simpa using hi)) (hB k)

/-! ### Locating the outliers

From here on the limits `s x` of the isotropic resolvents are known at every real `x > b`, and the
secular functions `1 + θ i * s x` change sign from negative to positive at the points `ρ i`. -/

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

/-- If fewer than `r + 1` of the points `ρ i` exceed `c ≥ b`, then the eigenvalue `μ k` of
`H k + U Θ Uᴴ` with index `r` is eventually below every point `a > c`. -/
private theorem eventually_eigenvalues₀_lt {c a : ℝ} (hbc : b ≤ c) (hca : c < a) {r : ℕ}
    (hr : #{i | c < ρ i} ≤ r) {μ : κ → ℝ}
    (hμ : ∀ᶠ k in l, ∃ h : r < Fintype.card (ι k), (hB k).eigenvalues₀ ⟨r, h⟩ = μ k) :
    ∀ᶠ k in l, μ k < a := by
  obtain ⟨x, ⟨hcx, hxa⟩, hxρ⟩ :=
    ((Set.Ioo_infinite hca).sdiff (Set.finite_range ρ)).nonempty
  filter_upwards [hμ, eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent hH hB hb hiso hneg
    hpos (hbc.trans_lt hcx) fun i hi ↦ hxρ ⟨i, hi⟩] with k ⟨hrk, hμk⟩ hk
  refine hμk.symm.trans_lt (lt_of_le_of_lt (not_lt.1 fun h ↦ ?_) hxa)
  have h1 : r < _ := (lt_card_filter_lt_iff (hB k).eigenvalues₀_antitone ⟨r, hrk⟩).2 h
  have h2 : #{i | x < ρ i} ≤ #{i | c < ρ i} :=
    card_le_card (monotone_filter_right _ fun _ _ h ↦ hcx.trans h)
  omega

/-- **The ordered outliers of a finite-rank perturbation** (Benaych-Georges–Nadakuditi,
Theorem 2.1). Let the eigenvalues of the Hermitian matrices `H k` eventually lie below every
`y > b`, let `Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at every real `x > b`, and let `1 + θ i * s x` be
negative for `b < x < ρ i` and positive for `x > ρ i`, `x > b`. If `c > b` is the member with index
`r` in the decreasing order of the points `ρ i`, that is, if at most `r` of them exceed `c` and more
than `r` of them are at least `c`, then the eigenvalue `μ k` with index `r` of `H k + U Θ Uᴴ`, in
decreasing order, tends to `c`. Here `μ k` need only be this eigenvalue eventually, so some of the
matrices may have size at most `r`. -/
theorem tendsto_eigenvalues₀_of_tendsto_resolvent {c : ℝ} (hc : b < c) {r : ℕ}
    (hr : #{i | c < ρ i} ≤ r) (hr' : r < #{i | c ≤ ρ i}) {μ : κ → ℝ}
    (hμ : ∀ᶠ k in l, ∃ h : r < Fintype.card (ι k), (hB k).eigenvalues₀ ⟨r, h⟩ = μ k) :
    Tendsto μ l (𝓝 c) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦
    eventually_eigenvalues₀_lt hH hB hb hiso hneg hpos hc.le ha hr hμ⟩
  obtain ⟨x, ⟨hax, hxc⟩, hxρ⟩ :=
    ((Set.Ioo_infinite (max_lt ha hc)).sdiff (Set.finite_range ρ)).nonempty
  filter_upwards [hμ, eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent hH hB hb hiso hneg
    hpos ((le_max_right a b).trans_lt hax) fun i hi ↦ hxρ ⟨i, hi⟩] with k ⟨hrk, hμk⟩ hk
  refine (((le_max_left a b).trans_lt hax).trans
    ((lt_card_filter_lt_iff (hB k).eigenvalues₀_antitone ⟨r, hrk⟩).1 ?_)).trans_eq hμk
  change r < _
  have h2 : #{i | c ≤ ρ i} ≤ #{i | x < ρ i} :=
    card_le_card (monotone_filter_right _ fun _ _ h ↦ hxc.trans_le h)
  omega

/-- **The remaining eigenvalues of a finite-rank perturbation stick to the edge**
(Benaych-Georges–Nadakuditi, Theorem 2.1). Under the hypotheses of
`TauCeti.tendsto_eigenvalues₀_of_tendsto_resolvent`, suppose that for every `y < b` the number of
eigenvalues of `H k` greater than `y` tends to infinity. If at most `r` of the points `ρ i` exceed
`b`, then the eigenvalue `μ k` with index `r` of `H k + U Θ Uᴴ`, in decreasing order, tends to
`b`. -/
theorem tendsto_eigenvalues₀_edge_of_tendsto_resolvent
    (hbulk : ∀ y, y < b → Tendsto (fun k ↦ #{j | y < (hH k).eigenvalues₀ j}) l atTop) {r : ℕ}
    (hr : #{i | b < ρ i} ≤ r) {μ : κ → ℝ}
    (hμ : ∀ᶠ k in l, ∃ h : r < Fintype.card (ι k), (hB k).eigenvalues₀ ⟨r, h⟩ = μ k) :
    Tendsto μ l (𝓝 b) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦
    eventually_eigenvalues₀_lt hH hB hb hiso hneg hpos le_rfl ha hr hμ⟩
  filter_upwards [hμ, (hbulk a ha).eventually_gt_atTop (r + Fintype.card m)]
    with k ⟨hrk, hμk⟩ hk
  refine ((lt_card_filter_lt_iff (hB k).eigenvalues₀_antitone ⟨r, hrk⟩).1 ?_).trans_eq hμk
  change r < _
  -- A perturbation of rank at most `card m` moves at most `card m` eigenvalues across `a`.
  have hrank := (hB k).card_eigenvalues₀_le_le_card_add_rank (hH k) a
  rw [add_sub_cancel_left] at hrank
  have hm := ((U k * diagonal (fun i ↦ (θ i : 𝕜))).rank_mul_le_left (U k)ᴴ).trans
    (rank_le_card_width _)
  have h1 := card_filter_add_card_filter_not (s := univ) fun j ↦ (hB k).eigenvalues₀ j ≤ a
  have h2 := card_filter_add_card_filter_not (s := univ) fun j ↦ (hH k).eigenvalues₀ j ≤ a
  simp only [not_le] at h1 h2
  omega

end Outliers

/-- **The ordered outliers for a decreasing family of locations.** Under the hypotheses of
`TauCeti.tendsto_eigenvalues₀_of_tendsto_resolvent` for points `ρ i` indexed decreasingly by
`Fin r`, suppose that for every `y < b` the number of eigenvalues of `H k` greater than `y` tends to
infinity. Then the eigenvalue `μ k` with index `i < r` of `H k + U Θ Uᴴ`, in decreasing order,
tends to `max (ρ i) b`. -/
theorem tendsto_eigenvalues₀_max_of_tendsto_resolvent {r : ℕ} {U : ∀ k, Matrix (ι k) (Fin r) 𝕜}
    {θ ρ : Fin r → ℝ} (hB : ∀ k, (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ).IsHermitian)
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
    (hiso : ∀ x : ℝ, b < x →
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hneg : ∀ i x, b < x → x < ρ i → 1 + θ i * s x < 0)
    (hpos : ∀ i x, b < x → ρ i < x → 0 < 1 + θ i * s x)
    (hbulk : ∀ y, y < b → Tendsto (fun k ↦ #{j | y < (hH k).eigenvalues₀ j}) l atTop)
    (hρ : Antitone ρ) (i : Fin r) {μ : κ → ℝ}
    (hμ : ∀ᶠ k in l, ∃ h : i < Fintype.card (ι k), (hB k).eigenvalues₀ ⟨i, h⟩ = μ k) :
    Tendsto μ l (𝓝 (max (ρ i) b)) := by
  -- At most `i` of the points exceed any `c ≥ ρ i`.
  have hcard {c : ℝ} (hc : ρ i ≤ c) : #{i' | c < ρ i'} ≤ (i : ℕ) := by
    have h := (lt_card_filter_lt_iff hρ i (x := c)).not.2 hc.not_gt
    omega
  rcases le_or_gt (ρ i) b with h | h
  · rw [max_eq_right h]
    exact tendsto_eigenvalues₀_edge_of_tendsto_resolvent hH hB hb hiso hneg hpos hbulk (hcard h) hμ
  · rw [max_eq_left h.le]
    refine tendsto_eigenvalues₀_of_tendsto_resolvent hH hB hb hiso hneg hpos h (hcard le_rfl) ?_ hμ
    have hsub : Iic i ⊆ ({i' | ρ i ≤ ρ i'} : Finset (Fin r)) := fun i' hi' ↦
      (mem_filter_univ _).2 (hρ (mem_Iic.1 hi'))
    simpa using card_le_card hsub

end TauCeti
