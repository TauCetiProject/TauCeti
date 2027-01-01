/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.ExtremeEigenvalues
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.Probability.Distributions.Semicircle.Spike
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.IsotropicResolvent
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Principle
import TauCeti.Topology.Order.Lattice

/-!
# GOE and GUE with finitely many spikes

Let `H_N = gaussianEnsemble β N G` be built from an array `G` of independent standard Gaussian
coordinates, the GOE for `β = 1` and the GUE otherwise, with any coupling of the arrays across `N`.
Let `θ` be a fixed finite family of real numbers, `Θ = diagonal θ`, and let `U = U_N` be
deterministic matrices with one column for every `θ i` whose Gram matrices `Uᴴ U` tend to `1`; for
example, `U` can have orthonormal columns. This file describes the outliers of the spiked matrices

`H_N + U Θ Uᴴ = H_N + ∑ i, θ i • uᵢ uᵢᴴ`,

where `uᵢ` are the columns of `U`, in the form of Benaych-Georges and Nadakuditi. A spike `θ i` with
`|θ i| > 1` creates an outlier at `θ i + 1 / θ i`, outside the support `[-2, 2]` of the semicircle
law, and the other spikes are invisible in the limit. All statements hold almost surely, for all
indices, spectral windows and eigenvectors at once:

* the largest eigenvalues tend to `θ i + 1 / θ i` for the spikes `θ i > 1`, in decreasing order, and
  the following ones to `2`; the smallest eigenvalues tend to `θ i + 1 / θ i` for the spikes
  `θ i < -1`, in increasing order, and the following ones to `-2`;
* away from `[-2, 2]` there are eventually no eigenvalues other than those near the outliers;
* the compression `Uᴴ P U` of the spectral projector `P` of `H_N + U Θ Uᴴ` on a neighbourhood of the
  outlier of `t`, `|t| > 1`, tends to the diagonal matrix with entries `1 - 1 / t ^ 2` at the
  indices `i` with `θ i = t`, and `0` at the others. Spikes may coincide: the projector gives the
  limit for the whole eigenspace of a repeated spike;
* for unit eigenvectors at the outlier of `t`, the sum of the squared overlaps with the columns `uᵢ`
  such that `θ i = t` tends to `1 - 1 / t ^ 2`; the overlaps with all other columns vanish, and so
  do all overlaps of unit eigenvectors whose eigenvalues tend to a point that is no outlier, in the
  bulk or at the edges included.

The deterministic part is in `TauCeti.Probability.Distributions.Semicircle.Spike`. It takes three
almost sure properties of `H_N`: the extreme eigenvalues tend to `±2`
(`TauCeti.Probability.ae_tendsto_iSup_eigenvalues_gaussianEnsemble` and
`TauCeti.Probability.ae_tendsto_iInf_eigenvalues_gaussianEnsemble`), the number of eigenvalues in
every open interval that meets `(-2, 2)` tends to infinity, and the compressed resolvents satisfy
the isotropic semicircle law
(`TauCeti.Probability.ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul`).

The rank-one case is in `TauCeti.Probability.RandomMatrices.GaussianEnsemble.Spike`.

## Main results

* `TauCeti.Probability.ae_forall_tendsto_eigenvalues₀_gaussianEnsemble_add`,
  `TauCeti.Probability.ae_forall_tendsto_eigenvalues₀_rev_gaussianEnsemble_add`: the largest and the
  smallest eigenvalues.
* `TauCeti.Probability.ae_forall_eventually_eigenvalues_gaussianEnsemble_add_notMem`: no other
  outliers.
* `TauCeti.Probability.ae_forall_tendsto_conjTranspose_mul_cfc_indicator_gaussianEnsemble_add_mul`:
  the spectral projectors at the outliers.
* `TauCeti.Probability.ae_forall_tendsto_sum_norm_star_col_dotProduct_sq_gaussianEnsemble_add`,
  `TauCeti.Probability.ae_forall_tendsto_norm_star_col_dotProduct_sq_zero_gaussianEnsemble_add`: the
  overlaps of eigenvectors with the spikes.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521, Theorems 2.1–2.3, §3.1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix Set
open scoped NNReal

namespace TauCeti.Probability

variable {β : ℕ}

/-- The spiked GOE or GUE matrix `gaussianEnsemble β n g + U Θ Uᴴ`, `Θ = diagonal θ` with real
entries, is Hermitian. -/
theorem isHermitian_gaussianEnsemble_add_mul_diagonal_mul_conjTranspose {m : Type*} [Fintype m]
    [DecidableEq m] (β n : ℕ) (g : Fin n × Fin n → ℝ) (U : Matrix (Fin n) m ℂ) (θ : m → ℝ) :
    (gaussianEnsemble β n g + U * diagonal (fun i ↦ (θ i : ℂ)) * Uᴴ).IsHermitian :=
  (isHermitian_gaussianEnsemble β n g).add
    (isHermitian_mul_mul_conjTranspose U (isHermitian_diagonal_ofReal θ))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}

/-- Almost surely, every open set that meets `(-2, 2)` eventually contains more than `r` eigenvalues
of `gaussianEnsemble β N (G n)`, `N = n + 1`, for every `r`. -/
private theorem ae_forall_eventually_exists_card_gaussianEnsemble
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, ∀ V : Set ℝ, IsOpen V → (V ∩ Ioo (-2) 2).Nonempty → ∀ r : ℕ, ∀ᶠ n in atTop,
      ∃ J : Finset (Fin (Fintype.card (Fin (n + 1)))), r < J.card ∧
        ∀ j ∈ J, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues₀ j ∈ V := by
  filter_upwards [ae_tendsto_spectralMeasure_gaussianEnsemble_of_hasLaw (β := β) hG]
    with ω hω V hV ⟨x, hx⟩ r
  -- Choose `r + 1` points of the support in `V`, with disjoint open neighbourhoods `W`.
  obtain ⟨S, hSV, hS⟩ := (infinite_of_mem_nhds x
    ((hV.inter isOpen_Ioo).mem_nhds hx)).exists_subset_card_eq (r + 1)
  obtain ⟨W, hW, hWS⟩ := S.finite_toSet.t2_separation
  have hev : ∀ᶠ n in atTop, ∀ y ∈ S, ∃ j,
      (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues₀ j ∈ W y ∩ V := by
    refine (Finset.eventually_all S).2 fun y hy ↦
      eventually_exists_eigenvalues₀_mem_of_tendsto_spectralMeasure hω (x := y) ?_
        (((hW y).2.inter hV).mem_nhds ⟨(hW y).1, (hSV hy).1⟩)
    simpa using Ioo_subset_Icc_self (hSV hy).2
  filter_upwards [hev] with n hn
  choose! j hj using hn
  refine ⟨S.image j, ?_, fun i hi ↦ ?_⟩
  · rw [Finset.card_image_of_injOn fun y hy y' hy' h ↦ ?_, hS]
    · exact r.lt_succ_self
    · by_contra hne
      exact Set.disjoint_left.1 (hWS hy hy' hne) (hj y hy).1 (h ▸ (hj y' hy').1)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hi
    exact (hj y hy).2

/-- The support `[a - 2√v, a + 2√v]` of the standard semicircle law is `[-2, 2]`. -/
private theorem edges_eq :
    (0 : ℝ) - 2 * √((1 : ℝ≥0) : ℝ) = -2 ∧ (0 : ℝ) + 2 * √((1 : ℝ≥0) : ℝ) = 2 := by
  simp

/-- The almost sure inputs for the spiked GOE and GUE: eventually every eigenvalue of `H_N` lies
below any `y > 2` and above any `y < -2`, and the compressed resolvents satisfy the isotropic
semicircle law at the real points off `[-2, 2]` and in the upper half-plane. The edges `±2` are
written as the edges `a ± 2√v` of `semicircleReal a v` at `a = 0`, `v = 1`. -/
private theorem ae_eigenvalues_and_resolvent_gaussianEnsemble {m : Type*} [Countable m]
    [DecidableEq m] {U : ∀ n : ℕ, Matrix (Fin (n + 1)) m ℂ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : Tendsto (fun n ↦ (U n)ᴴ * U n) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, (∀ y, 0 + 2 * √((1 : ℝ≥0) : ℝ) < y → ∀ᶠ n in atTop, ∀ j,
        (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues j < y) ∧
      (∀ y, y < 0 - 2 * √((1 : ℝ≥0) : ℝ) → ∀ᶠ n in atTop, ∀ j,
        y < (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues j) ∧
      (∀ x : ℝ, x ∉ Icc (0 - 2 * √((1 : ℝ≥0) : ℝ)) (0 + 2 * √((1 : ℝ≥0) : ℝ)) → Tendsto (fun n ↦
        (U n)ᴴ * (gaussianEnsemble β (n + 1) (G n ω) - (x : ℂ) • 1)⁻¹ * U n) atTop
          (𝓝 (((resolventTransform (semicircleReal 0 1) x : ℝ) : ℂ) • 1))) ∧
      ∀ z : ℂ, 0 < z.im → Tendsto (fun n ↦
        (U n)ᴴ * (gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ * U n) atTop
          (𝓝 (resolventTransform (semicircleReal 0 1) z • 1)) := by
  filter_upwards [ae_tendsto_iSup_eigenvalues_gaussianEnsemble (β := β) hG,
    ae_tendsto_iInf_eigenvalues_gaussianEnsemble (β := β) hG,
    ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul (β := β) hG hU]
    with ω hmax hmin hiso
  have hH (n : ℕ) := isHermitian_gaussianEnsemble β (n + 1) (G n ω)
  have hb (y : ℝ) (hy : 0 + 2 * √((1 : ℝ≥0) : ℝ) < y) :=
    eventually_forall_lt_of_tendsto_ciSup hmax (edges_eq.2 ▸ hy)
  have hb' (y : ℝ) (hy : y < 0 - 2 * √((1 : ℝ≥0) : ℝ)) :
      ∀ᶠ n in atTop, ∀ j, y < (hH n).eigenvalues j :=
    (hmin.eventually_const_lt (edges_eq.1 ▸ hy)).mono fun n hn j ↦
      hn.trans_le (ciInf_le (Finite.bddBelow_range _) j)
  exact ⟨hb, hb', fun x hx ↦ tendsto_conjTranspose_mul_inv_sub_ofReal_smul_one_mul_semicircleReal hH
    (fun z hz ↦ hiso z hz.ne') hb hb' hx, fun z hz ↦ hiso z hz.ne'⟩

/-! ### Eigenvalues -/

/-- **The largest eigenvalues of a GOE or GUE with finitely many spikes**
(Benaych-Georges–Nadakuditi, Theorem 2.1 and §3.1). Let each array `G n` have independent standard
Gaussian coordinates, with any coupling across `n`, let `U n` be deterministic matrices with `r`
columns such that `(U n)ᴴ * U n` tends to `1`, and let `t i = max (θ i) 1` be nonincreasing in `i`;
the order of the spikes `θ i ≤ 1` does not matter. Then almost surely, for every `j`, the eigenvalue
with index `j` of `H_N + U Θ Uᴴ`, `H_N = gaussianEnsemble β N (G n)`, `N = n + 1`, in decreasing
order and counted from `0`, tends to `t j + (t j)⁻¹` if `j < r`, and to `2` if `j ≥ r`. The first
limit is `θ j + (θ j)⁻¹` if `θ j > 1`, and `2` otherwise. -/
theorem ae_forall_tendsto_eigenvalues₀_gaussianEnsemble_add
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) {r : ℕ}
    {U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin r) ℂ}
    (hU : Tendsto (fun n ↦ (U n)ᴴ * U n) atTop (𝓝 1)) {θ : Fin r → ℝ}
    (hθ : Antitone fun i ↦ max (θ i) 1) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, Tendsto (fun n ↦ if h : j < Fintype.card (Fin (n + 1)) then
        (isHermitian_gaussianEnsemble_add_mul_diagonal_mul_conjTranspose β (n + 1) (G n ω) (U n)
          θ).eigenvalues₀ ⟨j, h⟩ else 0) atTop
      (𝓝 (if h : j < r then max (θ ⟨j, h⟩) 1 + (max (θ ⟨j, h⟩) 1)⁻¹ else 2)) := by
  filter_upwards [ae_forall_eventually_exists_card_gaussianEnsemble (β := β) hG,
    ae_eigenvalues_and_resolvent_gaussianEnsemble (β := β) hG hU] with ω hbulk ⟨hb, _, hiso, _⟩ j
  refine (congrArg (Tendsto _ atTop <| 𝓝 ·) ?_).mp
    (tendsto_eigenvalues₀_of_tendsto_resolvent_semicircleReal (a := 0) (v := 1)
      (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω))
      (fun n ↦ isHermitian_gaussianEnsemble_add_mul_diagonal_mul_conjTranspose β (n + 1) (G n ω)
        (U n) θ) hb (fun y hy r ↦ ?_) (fun x hx ↦ hiso x fun h ↦ h.2.not_gt hx)
      (by simpa using hθ) (j := j)
      ((eventually_ge_atTop j).mono fun n hn ↦ ?_))
  · simp
  · rw [edges_eq.2] at hy
    have hne : (Ioi y ∩ Ioo (-2) 2).Nonempty := by
      obtain ⟨t, ht, ht₂⟩ := exists_between (max_lt hy (by norm_num : (-2 : ℝ) < 2))
      exact ⟨t, (le_max_left _ _).trans_lt ht, (le_max_right _ _).trans_lt ht, ht₂⟩
    filter_upwards [hbulk (Ioi y) isOpen_Ioi hne r] with n ⟨J, hJ, hJy⟩
    exact hJ.trans_le (Finset.card_le_card fun i hi ↦ (Finset.mem_filter_univ i).2 (hJy i hi))
  · have h : j < Fintype.card (Fin (n + 1)) := by simpa using Nat.lt_succ_of_le hn
    exact ⟨h, by rw [dite_eq_left h]⟩

/-- **The smallest eigenvalues of a GOE or GUE with finitely many spikes**
(Benaych-Georges–Nadakuditi, Theorem 2.1 and §3.1). In the setting of
`TauCeti.Probability.ae_forall_tendsto_eigenvalues₀_gaussianEnsemble_add`, let instead
`t i = min (θ i) (-1)` be nondecreasing in `i`; the order of the spikes `θ i ≥ -1` does not matter.
Then almost surely, for every `j`, the eigenvalue with index `j` of `H_N + U Θ Uᴴ`, in increasing
order and counted from `0`, tends to `t j + (t j)⁻¹` if `j < r`, and to `-2` if `j ≥ r`. The first
limit is `θ j + (θ j)⁻¹` if `θ j < -1`, and `-2` otherwise. -/
theorem ae_forall_tendsto_eigenvalues₀_rev_gaussianEnsemble_add
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) {r : ℕ}
    {U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin r) ℂ}
    (hU : Tendsto (fun n ↦ (U n)ᴴ * U n) atTop (𝓝 1)) {θ : Fin r → ℝ}
    (hθ : Monotone fun i ↦ min (θ i) (-1)) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, Tendsto (fun n ↦ if h : j < Fintype.card (Fin (n + 1)) then
        (isHermitian_gaussianEnsemble_add_mul_diagonal_mul_conjTranspose β (n + 1) (G n ω) (U n)
          θ).eigenvalues₀ (Fin.rev ⟨j, h⟩) else 0) atTop
      (𝓝 (if h : j < r then min (θ ⟨j, h⟩) (-1) + (min (θ ⟨j, h⟩) (-1))⁻¹ else -2)) := by
  filter_upwards [ae_forall_eventually_exists_card_gaussianEnsemble (β := β) hG,
    ae_eigenvalues_and_resolvent_gaussianEnsemble (β := β) hG hU] with ω hbulk ⟨_, hb, hiso, _⟩ j
  refine (congrArg (Tendsto _ atTop <| 𝓝 ·) ?_).mp
    (tendsto_eigenvalues₀_rev_of_tendsto_resolvent_semicircleReal (a := 0) (v := 1)
      (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω))
      (fun n ↦ isHermitian_gaussianEnsemble_add_mul_diagonal_mul_conjTranspose β (n + 1) (G n ω)
        (U n) θ) hb (fun y hy r ↦ ?_) (fun x hx ↦ hiso x fun h ↦ h.1.not_gt hx)
      (by simpa using hθ) (j := j)
      ((eventually_ge_atTop j).mono fun n hn ↦ ?_))
  · simp
  · rw [edges_eq.1] at hy
    have hne : (Iio y ∩ Ioo (-2) 2).Nonempty := by
      obtain ⟨t, ht₂, ht⟩ := exists_between (lt_min hy (by norm_num : (-2 : ℝ) < 2))
      exact ⟨t, ht.trans_le (min_le_left _ _), ht₂, ht.trans_le (min_le_right _ _)⟩
    filter_upwards [hbulk (Iio y) isOpen_Iio hne r] with n ⟨J, hJ, hJy⟩
    exact hJ.trans_le (Finset.card_le_card fun i hi ↦ (Finset.mem_filter_univ i).2 (hJy i hi))
  · have h : j < Fintype.card (Fin (n + 1)) := by simpa using Nat.lt_succ_of_le hn
    exact ⟨h, by rw [dite_eq_left h]⟩

variable {m : Type*} [Fintype m] [DecidableEq m] {U : ∀ n : ℕ, Matrix (Fin (n + 1)) m ℂ}

/-- **No other outliers of a GOE or GUE with finitely many spikes** (Benaych-Georges–Nadakuditi,
Theorem 2.1 and §3.1). Let each array `G n` have independent standard Gaussian coordinates, with any
coupling across `n`, and let `U n` be deterministic matrices with a fixed finite number of columns
such that `(U n)ᴴ * U n` tends to `1`. Then almost surely every closed set `K` of real numbers that
is disjoint from `[-2, 2]` and contains none of the points `θ i + (θ i)⁻¹`, `|θ i| > 1`, eventually
contains no eigenvalue of `H_N + U Θ Uᴴ`, `H_N = gaussianEnsemble β N (G n)`, `N = n + 1`. -/
theorem ae_forall_eventually_eigenvalues_gaussianEnsemble_add_notMem
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : Tendsto (fun n ↦ (U n)ᴴ * U n) atTop (𝓝 1)) (θ : m → ℝ) :
    ∀ᵐ ω ∂P, ∀ K : Set ℝ, IsClosed K → Disjoint K (Icc (-2) 2) →
      (∀ i, 1 < |θ i| → θ i + (θ i)⁻¹ ∉ K) → ∀ᶠ n in atTop, ∀ j,
        (isHermitian_gaussianEnsemble_add_mul_diagonal_mul_conjTranspose β (n + 1) (G n ω) (U n)
          θ).eigenvalues j ∉ K := by
  filter_upwards [ae_eigenvalues_and_resolvent_gaussianEnsemble (β := β) hG hU]
    with ω ⟨hb, hb', hiso, _⟩ K hK hKI hKθ
  exact eventually_forall_eigenvalues_notMem_of_tendsto_resolvent_semicircleReal
    (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) _ hb hb' hiso hK
    (by simpa only [edges_eq] using hKI) (by simpa using hKθ)

/-! ### Spectral projectors and eigenvectors -/

/-- **The spectral projectors at the outliers of a GOE or GUE with finitely many spikes**
(Benaych-Georges–Nadakuditi, Theorem 2.2 and §3.1). In the setting of
`TauCeti.Probability.ae_forall_eventually_eigenvalues_gaussianEnsemble_add_notMem`, almost surely
the following holds for every `t` with `|t| > 1` and every neighbourhood `V` of the outlier
`t + t⁻¹` whose closure is disjoint from `[-2, 2]` and contains no outlier of a spike `θ i ≠ t`. If
`P` is the spectral projector of `H_N + U Θ Uᴴ` on `V`, then `Uᴴ P U` tends to the diagonal matrix
with entries `1 - 1 / t ^ 2` at the indices `i` with `θ i = t`, and `0` at the others. -/
theorem ae_forall_tendsto_conjTranspose_mul_cfc_indicator_gaussianEnsemble_add_mul
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : Tendsto (fun n ↦ (U n)ᴴ * U n) atTop (𝓝 1)) (θ : m → ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 1 < |t| → ∀ V ∈ 𝓝 (t + t⁻¹), Disjoint (closure V) (Icc (-2) 2) →
      (∀ i, 1 < |θ i| → θ i + (θ i)⁻¹ ∈ closure V → θ i = t) →
      Tendsto (fun n ↦ (U n)ᴴ * cfc (V.indicator 1)
          (gaussianEnsemble β (n + 1) (G n ω) + U n * diagonal (fun i ↦ (θ i : ℂ)) * (U n)ᴴ) * U n)
        atTop (𝓝 (diagonal fun i ↦ if θ i = t then ((1 - 1 / t ^ 2 : ℝ) : ℂ) else 0)) := by
  filter_upwards [ae_eigenvalues_and_resolvent_gaussianEnsemble (β := β) hG hU]
    with ω ⟨hb, hb', hiso, _⟩ t ht V hV hVI hVθ
  refine (congrArg (Tendsto _ atTop <| 𝓝 ·) ?_).mp
    (tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent_semicircleReal
      (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) hb hb' hiso (t := t) (Ω := V)
      (by simpa using ht) (by simpa using hV) (by simpa only [edges_eq] using hVI)
      (by simpa using hVθ) (f := 1) continuousAt_const)
  simp only [Pi.one_apply, one_mul, NNReal.coe_one, Complex.coe_algebraMap]

/-- **The overlaps of outlier eigenvectors of a GOE or GUE with finitely many spikes**
(Benaych-Georges–Nadakuditi, Theorem 2.2 and §3.1). In the setting of
`TauCeti.Probability.ae_forall_eventually_eigenvalues_gaussianEnsemble_add_notMem`, almost surely
the following holds for every `t` with `|t| > 1` and all unit eigenvectors `e n` of `H_N + U Θ Uᴴ`
whose eigenvalues `μ n` tend to the outlier `t + t⁻¹`: the sum of the squared overlaps of `e n` with
the columns `i` of `U n` such that `θ i = t` tends to `1 - 1 / t ^ 2`. -/
theorem ae_forall_tendsto_sum_norm_star_col_dotProduct_sq_gaussianEnsemble_add
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : Tendsto (fun n ↦ (U n)ᴴ * U n) atTop (𝓝 1)) (θ : m → ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 1 < |t| → ∀ (μ : ℕ → ℝ) (e : ∀ n : ℕ, Fin (n + 1) → ℂ),
      Tendsto μ atTop (𝓝 (t + t⁻¹)) →
      (∀ᶠ n in atTop, (gaussianEnsemble β (n + 1) (G n ω) +
        U n * diagonal (fun i ↦ (θ i : ℂ)) * (U n)ᴴ) *ᵥ e n = (μ n : ℂ) • e n) →
      (∀ᶠ n in atTop, star (e n) ⬝ᵥ e n = 1) →
      Tendsto (fun n ↦ ∑ i with θ i = t, ‖star ((U n).col i) ⬝ᵥ e n‖ ^ 2) atTop
        (𝓝 (1 - 1 / t ^ 2)) := by
  filter_upwards [ae_eigenvalues_and_resolvent_gaussianEnsemble (β := β) hG hU]
    with ω ⟨hb, hb', hiso, _⟩ t ht μ e hμ he he₁
  simpa only [NNReal.coe_one] using
    tendsto_sum_norm_star_col_dotProduct_sq_of_tendsto_resolvent_semicircleReal
      (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) hb hb' hiso (t := t)
      (by simpa using ht) (by simpa using hμ) he he₁

/-- **Vanishing overlaps of a GOE or GUE with finitely many spikes** (Benaych-Georges–Nadakuditi,
Theorems 2.2 and 2.3 and §3.1). In the setting of
`TauCeti.Probability.ae_forall_eventually_eigenvalues_gaussianEnsemble_add_notMem`, almost surely
the following holds for every index `i`, every `x` and all unit eigenvectors `e n` of
`H_N + U Θ Uᴴ` whose eigenvalues `μ n` tend to `x`: unless `|θ i| > 1` and `x` is the outlier
`θ i + (θ i)⁻¹`, the squared overlap of `e n` with the column `i` of `U n` tends to `0`. The point
`x` may lie in `(-2, 2)` or at the edges `±2`. -/
theorem ae_forall_tendsto_norm_star_col_dotProduct_sq_zero_gaussianEnsemble_add
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : Tendsto (fun n ↦ (U n)ᴴ * U n) atTop (𝓝 1)) (θ : m → ℝ) :
    ∀ᵐ ω ∂P, ∀ (i : m) (x : ℝ), |θ i| ≤ 1 ∨ x ≠ θ i + (θ i)⁻¹ →
      ∀ (μ : ℕ → ℝ) (e : ∀ n : ℕ, Fin (n + 1) → ℂ), Tendsto μ atTop (𝓝 x) →
      (∀ᶠ n in atTop, (gaussianEnsemble β (n + 1) (G n ω) +
        U n * diagonal (fun i ↦ (θ i : ℂ)) * (U n)ᴴ) *ᵥ e n = (μ n : ℂ) • e n) →
      (∀ᶠ n in atTop, star (e n) ⬝ᵥ e n = 1) →
      Tendsto (fun n ↦ ‖star ((U n).col i) ⬝ᵥ e n‖ ^ 2) atTop (𝓝 0) := by
  filter_upwards [ae_eigenvalues_and_resolvent_gaussianEnsemble (β := β) hG hU]
    with ω ⟨_, _, _, hiso⟩ i x hx μ e hμ he he₁
  exact tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_resolvent_semicircleReal (a := 0)
    (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) hiso one_ne_zero (by simpa using hx)
    hμ he he₁

end TauCeti.Probability
