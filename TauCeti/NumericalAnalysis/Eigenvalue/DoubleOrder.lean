/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Eigenvalue.SolutionOperatorConvergence
public import TauCeti.Analysis.InnerProductSpace.Variational.RitzGalerkin
public import TauCeti.Analysis.Normed.Module.Submodule.DistanceGap
import TauCeti.NumericalAnalysis.Eigenvalue.RayleighQuotientError
import TauCeti.NumericalAnalysis.Galerkin.QuasiOptimality
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SuccessiveMinima

/-!
# The double order of convergence of Galerkin eigenvalues

Let `P` be a real compact form pair on Hilbert spaces `V` and `H`, with inclusion `j : V → H` and a
coercive form `a`, `α ‖u‖² ≤ a(u, u)` with `α > 0`, and let `Lᵢ` be trial subspaces of `V` with
solution maps `Sᵢ` converging in norm: `‖T - Tᵢ‖ → 0` for the solution operators `T = j ∘ S₀`
and `Tᵢ = j ∘ Sᵢ` on `H`. For the `k`-th eigenvalue `λ_k = rayleighMinMax ⊤ k` of `P` and its
variational eigenspace `E`, the `k`-th Ritz value of `Lᵢ` satisfies

`rayleighMinMax Lᵢ k ≤ λ_k + C δ(E, Lᵢ)²`

for all large `i`, where `δ(E, Lᵢ)` is the directed gap from `E` to `Lᵢ` in the norm of `V`
(`TauCeti.CompactFormPair.rayleighMinMax_le_add_sq_directedGap`): the eigenvalue error is of the
order of the square of the approximation error of the eigenspace. Here `rayleighMinMax ⊤ k` is an
eigenvalue when `⊤` has a `(k + 1)`-dimensional submodule; otherwise it is the junk value `0` and
the bound is trivial. Since `λ_k ≤ rayleighMinMax Lᵢ k`
(`TauCeti.CompactFormPair.eigenvalue_le_rayleighMinMax`), this is the double order of convergence
of the Ritz values. Only the eigenspace of `λ_k` enters the bound, not the eigenvectors of the lower
eigenvalues.

More generally, the bound holds for any variational eigenvectors `u₀, …, u_k` with orthonormal
images and nondecreasing eigenvalues `λ₀ ≤ ⋯ ≤ λ_k`, without completeness of `V` or `H`
(`TauCeti.CompactFormPair.rayleighMinMax_le_eigenvalue_add_sq_directedGap`). The statement with
`λ_k = rayleighMinMax ⊤ k` uses the completeness of `V` and `H`: for infinite-dimensional `H` it
follows from the ordered eigenbasis of the pair and Courant–Fischer, and for finite-dimensional `H`
norm convergence forces `Lᵢ = V` for all large `i`.

## Proof

Let `k₀ ≤ k` be the first index with `λ_{k₀} = λ_k`, so that `λᵢ < λ_k` for `i < k₀`. The test
space is spanned by the Galerkin approximations `Sᵢ (λₗ j uₗ)` of `u₀, …, u_k`. Its lower part, the
approximations of `u₀, …, u_{k₀-1}`, keeps a strict Rayleigh bound `q < (λ_k - g) ‖j ·‖²` for large
`i`, by stability of strict bounds (`TauCeti.CompactFormPair.eventually_forall_energy_sum_lt`).
Its upper part consists of the Galerkin approximations `x = Sᵢ (λ_k j e)` of the eigenvectors `e`
in the span of `u_{k₀}, …, u_k`. For `z = y + x` with `y` in the lower part:

* by Galerkin orthogonality `a(y, x) = a(y, e)`, so the cross term of
  `q(z) - λ_k ‖j z‖²` is `-2 λ_k ⟪j y, j (x - e)⟫`, which half the margin `g ‖j y‖²` absorbs;
* by the quadratic Rayleigh identity
  (`TauCeti.CompactFormPair.abs_energy_sub_mul_norm_sq_le_of_mem_formEigenspace`),
  `q(x) - λ_k ‖j x‖² = O(‖x - e‖²)`;
* by Céa's lemma `‖x - e‖ ≤ C δ(E, Lᵢ) ‖e‖`
  (`TauCeti.CompactFormPair.norm_solutionMap_apply_sub_le_directedGap`);
* and `‖j e‖ ≤ C ‖j z‖` once `‖Sᵢ - S₀‖` is small, which also shows that the test space has
  dimension `k + 1`.

Hence `q(z) ≤ (λ_k + C δ(E, Lᵢ)²) ‖j z‖²` on the test space, and the min–max principle gives the
bound. This direct min–max argument replaces the route of the source through the Babuška–Osborn
estimate for the eigenvalue of the solution operator.

## Main results

* `TauCeti.CompactFormPair.norm_solutionMap_apply_sub_le_directedGap`: the Galerkin approximation
  `S (λ j e)` of an eigenvector `e` has error at most `√(‖a‖ / α) δ(E_λ, L) ‖e‖`.
* `TauCeti.CompactFormPair.tendsto_rayleighMinMax_of_tendsto_norm`: norm convergence of the solution
  operators implies `rayleighMinMax Lᵢ k → rayleighMinMax ⊤ k` for every `k`.
* `TauCeti.CompactFormPair.rayleighMinMax_le_eigenvalue_add_sq_directedGap`: the double order bound
  for an ordered family of eigenvectors with orthonormal images.
* `TauCeti.CompactFormPair.rayleighMinMax_le_add_sq_directedGap`: the double order bound with the
  eigenvalues `rayleighMinMax ⊤ k`, for Hilbert spaces `V` and `H`.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Theorem 9.12, p. 64 (derived there from Corollary 9.8, (9.5), p. 63).
-/

public section

open Filter Metric Topology Submodule
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {P : CompactFormPair ℝ V H}

/-- **Galerkin approximation of an eigenvector.** For a coercive pair, `α ‖u‖² ≤ a(u, u)` with
`α > 0`, and a solution map `S` on a subspace `L`, the Galerkin approximation `S (λ j e)` of a
variational eigenvector `e` of eigenvalue `λ`, which is its energy projection onto `L`, satisfies
`‖S (λ j e) - e‖ ≤ √(‖a‖ / α) δ(E_λ, L) ‖e‖`, with `δ(E_λ, L)` the directed gap from the
eigenspace `E_λ` to `L`. -/
theorem norm_solutionMap_apply_sub_le_directedGap (P : CompactFormPair ℝ V H) {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (h : P.IsSolutionMap L S) {lam : ℝ} {e : V}
    (he : e ∈ P.formEigenspace lam) :
    ‖S (lam • P.inclusion e) - e‖ ≤
      √(‖P.form‖ / α) * directedGap (P.formEigenspace lam) L * ‖e‖ := by
  -- Galerkin orthogonality `a(e - S (λ j e), w) = 0` for `w ∈ L`, since `e` solves the problem.
  have hcea := ContinuousLinearMap.norm_sub_le_of_coercive_of_symm
    (P.form : V →L[ℝ] StrongDual ℝ V) L hα
    (fun v ↦ (hcoer v).trans_eq (by rw [energy_def, RCLike.re_to_real]))
    (fun v w ↦ (P.hermitian v w).trans (star_trivial _)) (u := e)
    (uh := ⟨S (lam • P.inclusion e), h.apply_mem _⟩) fun w ↦ by
      simp [map_sub, mem_formEigenspace.1 he, h.form_apply _ w.property]
  rw [norm_sub_rev] at hcea
  rw [mul_assoc]
  exact hcea.trans (mul_le_mul_of_nonneg_left (infDist_le_directedGap_mul_norm he)
    (Real.sqrt_nonneg _))

/-! ### The Rayleigh bound on one test vector -/

/-- The constant `‖a‖ + |μ| ‖j‖² + 2 μ² ‖j‖² / g` of the Rayleigh defect bound on one test
vector (`energy_add_sub_mul_norm_sq_le`). -/
private noncomputable def defectConst (P : CompactFormPair ℝ V H) (μ g : ℝ) : ℝ :=
  ‖P.form‖ + |μ| * ‖P.inclusion‖ ^ 2 + 2 * μ ^ 2 * ‖P.inclusion‖ ^ 2 / g

private theorem defectConst_nonneg {μ g : ℝ} (hg : 0 < g) : 0 ≤ P.defectConst μ g := by
  unfold defectConst
  positivity

/-- On `z = y + x`, with `x = S (μ j e)` the Galerkin approximation of an eigenvector `e` of
eigenvalue `μ` and `y ∈ L` with margin `q(y) ≤ (μ - g) ‖j y‖²`, the Rayleigh defect
`q(z) - μ ‖j z‖²` is at most `-(g / 2) ‖j y‖² + K' ‖x - e‖²`, with `K' = defectConst P μ g`. -/
private theorem energy_add_sub_mul_norm_sq_le {L : Submodule ℝ V} {S : H →L[ℝ] V}
    (hS : P.IsSolutionMap L S) {μ g : ℝ} (hg : 0 < g) {e y : V} (he : e ∈ P.formEigenspace μ)
    (hyL : y ∈ L) (hy : P.energy y ≤ (μ - g) * ‖P.inclusion y‖ ^ 2) :
    P.energy (y + S (μ • P.inclusion e)) - μ * ‖P.inclusion (y + S (μ • P.inclusion e))‖ ^ 2 ≤
      -(g / 2) * ‖P.inclusion y‖ ^ 2 + P.defectConst μ g * ‖S (μ • P.inclusion e) - e‖ ^ 2 := by
  unfold defectConst
  set x := S (μ • P.inclusion e)
  -- Galerkin orthogonality: `a(y, x) = ⟪μ j e, j y⟫ = a(e, y)`.
  have hxy : P.form y x = μ * ⟪P.inclusion e, P.inclusion y⟫_ℝ := by
    rw [P.hermitian, hS.form_apply _ hyL, real_inner_smul_left, star_trivial]
  have hE := abs_le.1 (abs_energy_sub_mul_norm_sq_le_of_mem_formEigenspace he x)
  have hadd := P.energy_add y x
  rw [RCLike.re_to_real, hxy] at hadd
  have hnorm : ‖P.inclusion (y + x)‖ ^ 2 = ‖P.inclusion y‖ ^ 2 +
      2 * ⟪P.inclusion y, P.inclusion x⟫_ℝ + ‖P.inclusion x‖ ^ 2 := by
    rw [map_add, norm_add_sq_real]
  have hinner : ⟪P.inclusion y, P.inclusion (x - e)⟫_ℝ =
      ⟪P.inclusion y, P.inclusion x⟫_ℝ - ⟪P.inclusion e, P.inclusion y⟫_ℝ := by
    rw [map_sub, inner_sub_right, real_inner_comm (P.inclusion e) (P.inclusion y)]
  -- The cross term `-2 μ ⟪j y, j (x - e)⟫` is absorbed by half of the margin `g ‖j y‖²`.
  set a := ‖P.inclusion y‖
  set b := ‖P.inclusion‖ * ‖x - e‖
  have hcross : -(μ * ⟪P.inclusion y, P.inclusion (x - e)⟫_ℝ) ≤ |μ| * (a * b) :=
    (neg_le_abs _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (P.inclusion.le_opNorm _)
        (norm_nonneg _))) (abs_nonneg μ)))
  have hamgm : 2 * (|μ| * (a * b)) ≤ g / 2 * a ^ 2 + 2 * μ ^ 2 * ‖P.inclusion‖ ^ 2 / g *
      ‖x - e‖ ^ 2 := by
    have h0 : 0 ≤ (g * a - 2 * |μ| * b) ^ 2 / (2 * g) := by positivity
    have : g / 2 * a ^ 2 + 2 * μ ^ 2 * ‖P.inclusion‖ ^ 2 / g * ‖x - e‖ ^ 2 - 2 * (|μ| * (a * b)) =
        (g * a - 2 * |μ| * b) ^ 2 / (2 * g) := by
      simp only [b]
      rw [← sq_abs μ]
      field_simp
      ring
    linarith
  rw [hinner, mul_sub] at hcross
  rw [hnorm, hadd]
  linarith

/-- The real inequality behind the lower bound `‖j e‖² ≤ 2 (3 + 6 |μ| / g) ‖j z‖²`: from
`-μ Z² ≤ -(g / 2) Y² + K' D²`, `E ≤ Z + Y + J D` and `D² ≤ s E²` with `s` small. -/
private theorem sq_le_of_le_add_add {E Z Y D J K' μ g s : ℝ} (hg : 0 < g) (hK' : 0 ≤ K')
    (hE : 0 ≤ E) (h1 : -(μ * Z ^ 2) ≤ -(g / 2) * Y ^ 2 + K' * D ^ 2) (h2 : E ≤ Z + Y + J * D)
    (h3 : D ^ 2 ≤ s * E ^ 2) (h4 : s * (6 * K' / g + 3 * J ^ 2) ≤ 1 / 2) :
    E ^ 2 ≤ 2 * (3 + 6 * |μ| / g) * Z ^ 2 := by
  have hY : Y ^ 2 ≤ 2 / g * (|μ| * Z ^ 2 + K' * D ^ 2) := by
    have : μ * Z ^ 2 ≤ |μ| * Z ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self μ) (sq_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    linarith
  have hE2 : E ^ 2 ≤ 3 * (Z ^ 2 + Y ^ 2 + (J * D) ^ 2) := by
    have := pow_le_pow_left₀ hE h2 2
    nlinarith [sq_nonneg (Z - Y), sq_nonneg (Z - J * D), sq_nonneg (Y - J * D)]
  have hD : (6 * K' / g + 3 * J ^ 2) * D ^ 2 ≤ 1 / 2 * E ^ 2 :=
    calc _ ≤ (6 * K' / g + 3 * J ^ 2) * (s * E ^ 2) := by gcongr
      _ = s * (6 * K' / g + 3 * J ^ 2) * E ^ 2 := by ring
      _ ≤ _ := by gcongr
  have : E ^ 2 ≤ (3 + 6 * |μ| / g) * Z ^ 2 + (6 * K' / g + 3 * J ^ 2) * D ^ 2 :=
    calc _ ≤ 3 * (Z ^ 2 + Y ^ 2 + (J * D) ^ 2) := hE2
      _ ≤ 3 * (Z ^ 2 + 2 / g * (|μ| * Z ^ 2 + K' * D ^ 2) + (J * D) ^ 2) := by gcongr
      _ = _ := by ring
  linarith

/-- The two estimates for one test vector `z = y + S (μ j e)`: the lower bound
`‖j e‖² ≤ 2 (3 + 6 |μ| / g) ‖j z‖²` and the Rayleigh bound `q(z) ≤ (μ + C δ(E_μ, L)²) ‖j z‖²`, once
`‖S - S₀‖` is small. Here `K` bounds `‖e‖ ≤ K ‖j e‖` on the eigenspace. -/
private theorem norm_sq_le_and_energy_le {L : Submodule ℝ V} {S₀ S : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀) (hS : P.IsSolutionMap L S) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {μ g K : ℝ} (hg : 0 < g)
    (hK : ∀ e ∈ P.formEigenspace μ, ‖e‖ ≤ K * ‖P.inclusion e‖)
    (hsmall : (|μ| * ‖S - S₀‖) ^ 2 * (6 * P.defectConst μ g / g + 3 * ‖P.inclusion‖ ^ 2) ≤
      1 / 2)
    {e y : V} (he : e ∈ P.formEigenspace μ) (hyL : y ∈ L)
    (hy : P.energy y ≤ (μ - g) * ‖P.inclusion y‖ ^ 2) :
    ‖P.inclusion e‖ ^ 2 ≤ 2 * (3 + 6 * |μ| / g) * ‖P.inclusion (y + S (μ • P.inclusion e))‖ ^ 2 ∧
      P.energy (y + S (μ • P.inclusion e)) ≤ (μ + 2 * P.defectConst μ g * (‖P.form‖ / α) * K ^ 2 *
        (3 + 6 * |μ| / g) * directedGap (P.formEigenspace μ) L ^ 2) *
          ‖P.inclusion (y + S (μ • P.inclusion e))‖ ^ 2 := by
  have hkey := energy_add_sub_mul_norm_sq_le hS hg he hyL hy
  have hgap := P.norm_solutionMap_apply_sub_le_directedGap hα hcoer hS he
  have hS₀e := h₀.apply_smul_inclusion_of_mem_formEigenspace hα hcoer he
  set x := S (μ • P.inclusion e)
  set z := y + x
  set K' := P.defectConst μ g
  have hK' : 0 ≤ K' := defectConst_nonneg hg
  set δ := directedGap (P.formEigenspace μ) L
  have hz0 : 0 ≤ P.energy z := (by positivity : 0 ≤ α * ‖z‖ ^ 2).trans (hcoer z)
  have hd : ‖x - e‖ ^ 2 ≤ (|μ| * ‖S - S₀‖) ^ 2 * ‖P.inclusion e‖ ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖x - e‖ = ‖(S - S₀) (μ • P.inclusion e)‖ := by rw [sub_apply, hS₀e]
      _ ≤ ‖S - S₀‖ * ‖μ • P.inclusion e‖ := (S - S₀).le_opNorm _
      _ = _ := by rw [norm_smul, Real.norm_eq_abs]; ring
  have htri : ‖P.inclusion e‖ ≤ ‖P.inclusion z‖ + ‖P.inclusion y‖ + ‖P.inclusion‖ * ‖x - e‖ := by
    have : P.inclusion e = P.inclusion z - P.inclusion y - P.inclusion (x - e) := by
      simp only [z, map_add, map_sub]
      abel
    calc ‖P.inclusion e‖ ≤ ‖P.inclusion z - P.inclusion y‖ + ‖P.inclusion (x - e)‖ := by
          rw [this]; exact norm_sub_le _ _
      _ ≤ _ := add_le_add (norm_sub_le _ _) (P.inclusion.le_opNorm _)
  have hfirst := sq_le_of_le_add_add (μ := μ) hg (by positivity) (norm_nonneg _)
    (by linarith) htri hd hsmall
  refine ⟨hfirst, ?_⟩
  have hgap' : ‖x - e‖ ^ 2 ≤ ‖P.form‖ / α * δ ^ 2 * K ^ 2 * ‖P.inclusion e‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hgap.trans (mul_le_mul_of_nonneg_left (hK e he)
      (mul_nonneg (Real.sqrt_nonneg _) (directedGap_nonneg _ _)))) 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at this
    linarith
  calc P.energy z ≤ μ * ‖P.inclusion z‖ ^ 2 + K' * ‖x - e‖ ^ 2 := by
        nlinarith [sq_nonneg ‖P.inclusion y‖]
    _ ≤ μ * ‖P.inclusion z‖ ^ 2 + K' * (‖P.form‖ / α * δ ^ 2 * K ^ 2 * ‖P.inclusion e‖ ^ 2) := by
        gcongr
    _ ≤ μ * ‖P.inclusion z‖ ^ 2 + K' * (‖P.form‖ / α * δ ^ 2 * K ^ 2 *
        (2 * (3 + 6 * |μ| / g) * ‖P.inclusion z‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-! ### The test space -/

/-- The min–max bound from the test family `w = (wG, S (μ j uE))`: lower vectors `wG` in `L` with
a strict margin `q < (μ - g) ‖j ·‖²`, and the Galerkin approximations of eigenvectors `uE` of
eigenvalue `μ` with orthonormal images, `a + m = k + 1` vectors in all. -/
private theorem rayleighMinMax_le_of_testFamily {L : Submodule ℝ V} {S₀ S : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀) (hS : P.IsSolutionMap L S) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {μ g K : ℝ} (hg : 0 < g)
    (hK : ∀ e ∈ P.formEigenspace μ, ‖e‖ ≤ K * ‖P.inclusion e‖)
    (hsmall : (|μ| * ‖S - S₀‖) ^ 2 * (6 * P.defectConst μ g / g + 3 * ‖P.inclusion‖ ^ 2) ≤
      1 / 2)
    {a m k : ℕ} (hk : a + m = k + 1) {wG : Fin a → V} (hwG : ∀ i, wG i ∈ L)
    (hG : ∀ c : Fin a → ℝ, c ≠ 0 →
      P.energy (∑ i, c i • wG i) < (μ - g) * ‖P.inclusion (∑ i, c i • wG i)‖ ^ 2)
    {uE : Fin m → V} (huE : Orthonormal ℝ fun i ↦ P.inclusion (uE i))
    (hE : ∀ i, uE i ∈ P.formEigenspace μ) :
    P.rayleighMinMax L k ≤ μ + 2 * P.defectConst μ g * (‖P.form‖ / α) * K ^ 2 *
      (3 + 6 * |μ| / g) * directedGap (P.formEigenspace μ) L ^ 2 := by
  set w : Fin a ⊕ Fin m → V := Sum.elim wG fun i ↦ S (μ • P.inclusion (uE i))
  have hdecomp (c : Fin a ⊕ Fin m → ℝ) : ∑ x, c x • w x =
      ∑ i, c (.inl i) • wG i + S (μ • P.inclusion (∑ i, c (.inr i) • uE i)) := by
    simp [w, Fintype.sum_sum_type, map_sum, map_smul, Finset.smul_sum, smul_comm μ]
  have hy (c : Fin a → ℝ) :
      P.energy (∑ i, c i • wG i) ≤ (μ - g) * ‖P.inclusion (∑ i, c i • wG i)‖ ^ 2 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp [energy_zero]
    · exact (hG c hc).le
  have hbound (c : Fin a ⊕ Fin m → ℝ) := norm_sq_le_and_energy_le h₀ hS hα hcoer hg hK hsmall
    (sum_mem fun i _ ↦ smul_mem _ _ (hE i) : ∑ i, c (.inr i) • uE i ∈ P.formEigenspace μ)
    (L.sum_mem fun i _ ↦ L.smul_mem _ (hwG i)) (hy fun i ↦ c (.inl i))
  -- A vanishing combination has vanishing eigenvector part by the lower bound of `hbound`, and
  -- then vanishing lower part by the strict margin.
  have hli : LinearIndependent ℝ w := by
    refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
    have h1 := (hbound c).1
    rw [← hdecomp, hc, map_zero, norm_zero] at h1
    have hje : P.inclusion (∑ i, c (.inr i) • uE i) = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff]
      exact le_antisymm (by simpa using h1) (sq_nonneg _)
    have hcE : ∀ i, c (.inr i) = 0 := Fintype.linearIndependent_iff.1 huE.linearIndependent _
      (by simpa [map_sum] using hje)
    have hcG : (fun i ↦ c (.inl i)) = 0 := by
      by_contra hne
      have hy0 : ∑ i, c (.inl i) • wG i = 0 := by simpa [hdecomp, hcE] using hc
      simpa [hy0] using hG _ hne
    rintro (i | i)
    · exact congrFun hcG i
    · exact hcE i
  refine rayleighMinMax_le_of_forall_mem (M := span ℝ (Set.range w)) (span_le.2 ?_) ?_
    fun v hv ↦ ?_
  · rintro _ ⟨i | i, rfl⟩
    · exact hwG i
    · exact hS.apply_mem _
  · rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hk]
  · obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 hv
    rw [hdecomp]
    exact (hbound c).2

/-- The eigenvectors `u₀, …, u_{k₀-1}` with eigenvalues below `μ` have a strict margin below `μ`
on their span: `q(v) < (μ - g) ‖j v‖²` for some `g > 0` and every nonzero combination `v`. -/
private theorem exists_pos_forall_energy_sum_lt {u : ℕ → V} {lam : ℕ → ℝ} {k₀ : ℕ}
    (hu : Orthonormal ℝ fun i : Fin k₀ ↦ P.inclusion (u i)) (hlam : MonotoneOn lam (Set.Iio k₀))
    (heq : ∀ i < k₀, u i ∈ P.formEigenspace (lam i)) {μ : ℝ} (hlow : ∀ i < k₀, lam i < μ) :
    ∃ g, 0 < g ∧ ∀ c : Fin k₀ → ℝ, c ≠ 0 →
      P.energy (∑ i, c i • u i) < (μ - g) * ‖P.inclusion (∑ i, c i • u i)‖ ^ 2 := by
  obtain _ | n := k₀
  · exact ⟨1, one_pos, fun c hc ↦ (hc (Subsingleton.elim _ _)).elim⟩
  · have hn := hlow n n.lt_succ_self
    refine ⟨(μ - lam n) / 2, by linarith, fun c hc ↦ ?_⟩
    convert energy_sum_smul_lt (u := u) (lam := lam) (n := n) (ε := (μ - lam n) / 2) (by linarith)
      (fun i hi ↦ hlam (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 n.lt_succ_self) hi) hu
      (fun i hi ↦ heq i (by omega)) c hc using 2
    ring

/-! ### The double order of convergence -/

/-- **Double-order upper bound for the Ritz values**, for an ordered family of eigenvectors.
Let `P` be a real compact form pair with coercive form, `α ‖u‖² ≤ a(u, u)` with `α > 0`, and let
`S i` be solution maps on subspaces `L i` whose solution operators converge in norm,
`‖j ∘ S₀ - j ∘ S i‖ → 0` along `l`. Let `u₀, …, u_k` be variational eigenvectors with orthonormal
images `j uₖ` and nondecreasing eigenvalues `λ₀ ≤ ⋯ ≤ λ_k`. Then there is `C` with
`rayleighMinMax (L i) k ≤ λ_k + C δ(E, L i)²` eventually along `l`, where `δ(E, L i)` is the
directed gap in `V` from the eigenspace `E` of `λ_k` to `L i`. When `u₀, …, u_k` are eigenvectors
of the first `k + 1` eigenvalues, so that `λ_k` is the `k`-th eigenvalue, this is the double order
of convergence of the Ritz values (`rayleighMinMax_le_add_sq_directedGap`). -/
theorem rayleighMinMax_le_eigenvalue_add_sq_directedGap (P : CompactFormPair ℝ V H) {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {ι : Type*} {l : Filter ι}
    (L : ι → Submodule ℝ V) {S₀ : H →L[ℝ] V} (hS₀ : P.IsSolutionMap ⊤ S₀)
    {S : ι → H →L[ℝ] V} (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hconv : Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0))
    {u : ℕ → V} {lam : ℕ → ℝ} (k : ℕ) (hu : Orthonormal ℝ fun i : Fin (k + 1) ↦ P.inclusion (u i))
    (hlam : MonotoneOn lam (Set.Iic k)) (heq : ∀ i ≤ k, u i ∈ P.formEigenspace (lam i)) :
    ∃ C, ∀ᶠ i in l, P.rayleighMinMax (L i) k ≤
      lam k + C * directedGap (P.formEigenspace (lam k)) (L i) ^ 2 := by
  classical
  -- `Nat.find hex` is the first index of the cluster of `λ_k`.
  have hex : ∃ i, lam i = lam k := ⟨k, rfl⟩
  have hk₀ : Nat.find hex ≤ k := Nat.find_min' hex rfl
  have hlam' {i j : ℕ} (hj : j ≤ k) (hij : i ≤ j) : lam i ≤ lam j :=
    hlam (Set.mem_Iic.2 (hij.trans hj)) (Set.mem_Iic.2 hj) hij
  obtain ⟨g, hg, hG⟩ := exists_pos_forall_energy_sum_lt (k₀ := Nat.find hex)
    (hu.comp (Fin.castLE (by omega)) (Fin.castLE_injective _))
    (hlam.mono fun i hi ↦ Set.mem_Iic.2 (by rw [Set.mem_Iio] at hi; omega))
    (fun i hi ↦ heq i (by omega))
    fun i hi ↦ (hlam' le_rfl (hi.le.trans hk₀)).lt_of_ne (Nat.find_min hex hi)
  obtain ⟨K, -, hK⟩ := P.exists_norm_le_mul_norm_inclusion_of_mem_formEigenspace (lam k)
  have hSconv := P.tendsto_solutionMap_of_tendsto_norm hα hcoer hS₀ hS hconv
  have hsmall : ∀ᶠ i in l,
      (|lam k| * ‖S i - S₀‖) ^ 2 * (6 * P.defectConst (lam k) g / g + 3 * ‖P.inclusion‖ ^ 2) ≤
        1 / 2 := by
    have h0 := ((tendsto_iff_norm_sub_tendsto_zero.1 hSconv).const_mul |lam k|).pow 2
    rw [mul_zero, zero_pow two_ne_zero] at h0
    refine ((by simpa using h0.mul_const _ :
      Tendsto (fun i ↦ (|lam k| * ‖S i - S₀‖) ^ 2 * _) l (𝓝 0)).eventually_lt_const
        (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h ↦ h.le
  -- The Galerkin approximations of `u₀, …, u_{k₀-1}` converge to them.
  have hlim : Tendsto (fun i ↦ fun j : Fin (Nat.find hex) ↦ S i (lam j • P.inclusion (u j))) l
      (𝓝 fun j ↦ u j) := tendsto_pi_nhds.2 fun j ↦ by
    simpa only [hS₀.apply_smul_inclusion_of_mem_formEigenspace hα hcoer
      (heq j (j.isLt.trans_le hk₀).le), Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℝ V (lam j • P.inclusion (u j))).continuous.tendsto S₀).comp
        hSconv
  have huE : Orthonormal ℝ fun j : Fin (k + 1 - Nat.find hex) ↦
      P.inclusion (u (Nat.find hex + j)) :=
    hu.comp (fun j : Fin (k + 1 - Nat.find hex) ↦
      (⟨Nat.find hex + j, by omega⟩ : Fin (k + 1)))
      fun a b h ↦ Fin.ext (by simpa using h)
  refine ⟨_, (hsmall.and (hlim.eventually (eventually_forall_energy_sum_lt hG))).mono
    fun i ⟨hi, hGi⟩ ↦ rayleighMinMax_le_of_testFamily hS₀ (hS i) hα hcoer hg
      (fun e he ↦ hK _ le_rfl e he) hi (m := k + 1 - Nat.find hex) (by omega)
      (fun j ↦ (hS i).apply_mem _) hGi (uE := fun j ↦ u (Nat.find hex + j))
      huE fun j ↦ ?_⟩
  have hj : lam (Nat.find hex + j) = lam k :=
    (hlam' le_rfl (by omega)).antisymm ((Nat.find_spec hex).symm.le.trans (hlam' (by omega)
      (by omega)))
  simpa [hj] using heq (Nat.find hex + j) (by omega)

/-- **Convergence of the Ritz values under norm convergence.** For a real compact form pair on
Hilbert spaces with coercive form, `α ‖u‖² ≤ a(u, u)` with `α > 0`, and solution maps `S i` on
subspaces `L i` whose solution operators converge in norm, `‖j ∘ S₀ - j ∘ S i‖ → 0` along `l`,
every min–max value of `L i` converges to that of `V`:
`rayleighMinMax (L i) k → rayleighMinMax ⊤ k`. -/
theorem tendsto_rayleighMinMax_of_tendsto_norm [CompleteSpace V] [CompleteSpace H]
    (P : CompactFormPair ℝ V H) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {ι : Type*} {l : Filter ι}
    {L : ι → Submodule ℝ V} {S₀ : H →L[ℝ] V} (hS₀ : P.IsSolutionMap ⊤ S₀)
    {S : ι → H →L[ℝ] V} (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hconv : Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun i ↦ P.rayleighMinMax (L i) k) l (𝓝 (P.rayleighMinMax ⊤ k)) := by
  by_cases hH : FiniteDimensional ℝ H
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [P.eventually_eq_top_of_finiteDimensional hS₀ hS hconv] with i hi
    rw [hi]
  obtain ⟨b, u, lam, hb, hmono, -, heq⟩ := P.exists_ordered_eigenbasis hH
  rw [← eigenvalue_eq_rayleighMinMax b hb hmono heq k]
  refine tendsto_rayleighMinMax_of_tendsto_infDist b hb hmono heq fun m _ ↦ ?_
  -- `Sᵢ (λₘ j uₘ) ∈ Lᵢ` converges to `S₀ (λₘ j uₘ) = uₘ`.
  have hSu := ((ContinuousLinearMap.apply ℝ V (lam m • P.inclusion (u m))).continuous.tendsto
    S₀).comp (P.tendsto_solutionMap_of_tendsto_norm hα hcoer hS₀ hS hconv)
  rw [ContinuousLinearMap.apply_apply,
    hS₀.apply_smul_inclusion_of_mem_formEigenspace hα hcoer (heq m)] at hSu
  exact squeeze_zero (fun _ ↦ infDist_nonneg)
    (fun i ↦ infDist_le_dist_of_mem ((hS i).apply_mem (lam m • P.inclusion (u m))))
    (by simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.1 hSu)

/-- **Double order of convergence of the Ritz values** (Boffi, Theorem 9.12). Let `P` be a real
compact form pair on Hilbert spaces with coercive form, `α ‖u‖² ≤ a(u, u)` with `α > 0`, and let
`S i` be solution maps on subspaces `L i` whose solution operators converge in norm,
`‖j ∘ S₀ - j ∘ S i‖ → 0` along `l`. For every `k` there is `C` with
`rayleighMinMax (L i) k ≤ λ_k + C δ(E, L i)²` eventually along `l`, where
`λ_k = rayleighMinMax ⊤ k` is the `k`-th eigenvalue of `P` when `⊤` has a `(k + 1)`-dimensional
submodule (otherwise `rayleighMinMax ⊤ k` is the junk value `0` and the bound is trivial), and
`δ(E, L i)` is the directed gap in `V` from its eigenspace `E` to `L i`. For finite-dimensional `H`,
`C = 0` works. -/
theorem rayleighMinMax_le_add_sq_directedGap [CompleteSpace V] [CompleteSpace H]
    (P : CompactFormPair ℝ V H) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {ι : Type*} {l : Filter ι}
    (L : ι → Submodule ℝ V) {S₀ : H →L[ℝ] V} (hS₀ : P.IsSolutionMap ⊤ S₀)
    {S : ι → H →L[ℝ] V} (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hconv : Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0)) (k : ℕ) :
    ∃ C, ∀ᶠ i in l, P.rayleighMinMax (L i) k ≤ P.rayleighMinMax ⊤ k +
      C * directedGap (P.formEigenspace (P.rayleighMinMax ⊤ k)) (L i) ^ 2 := by
  -- Finite-dimensional `H`: `L i = V` eventually. Otherwise: the eigen-family version applied to
  -- the ordered eigenbasis of the pair.
  by_cases hH : FiniteDimensional ℝ H
  · refine ⟨0, (P.eventually_eq_top_of_finiteDimensional hS₀ hS hconv).mono fun i hi ↦ ?_⟩
    rw [hi, zero_mul, add_zero]
  obtain ⟨b, u, lam, hb, hmono, -, heq⟩ := P.exists_ordered_eigenbasis hH
  rw [← eigenvalue_eq_rayleighMinMax b hb hmono heq k]
  exact P.rayleighMinMax_le_eigenvalue_add_sq_directedGap hα hcoer L hS₀ hS hconv k
    ((orthonormal_inclusion_of_hilbertBasis b hb).comp _ Fin.val_injective) (hmono.monotoneOn _)
    fun i _ ↦ heq i

end CompactFormPair

end TauCeti
