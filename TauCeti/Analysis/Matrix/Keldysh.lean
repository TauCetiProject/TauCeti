/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.LinearAlgebra.Matrix.Adjugate.Kernel

/-!
# Keldysh's theorem at simple eigenvalues

Let `F` be a square matrix of analytic functions of one variable. The *eigenvalues* of `F` are the
zeros of `det F`, and the right and left *eigenvectors* at an eigenvalue `μ` are the nonzero `v`
and `w` with `F(μ) v = 0` and `wᵀ F(μ) = 0`. Keldysh's theorem describes the poles of `F(z)⁻¹`. At
an eigenvalue that is a simple zero of `det F` the eigenvectors can be normalized by
`wᵀ F'(μ) v = 1`, and then `F(z)⁻¹ - (z - μ)⁻¹ v wᵀ` is analytic at `μ`. If all eigenvalues in a
set `Ω` are simple and they form a finite set `Λ`, then off `Λ`

`F(z)⁻¹ = ∑ μ ∈ Λ, (z - μ)⁻¹ v_μ w_μᵀ + R(z)`

with `R` analytic on `Ω`. For `F(z) = z - A` this is the expansion of the resolvent of `A` in its
spectral projections `v_μ w_μᵀ`.

The proof does not use the Smith form of `F`. By Jacobi's formula
`(det F)'(μ) = trace (adj F(μ) F'(μ))`, the adjugate of `F(μ)` is nonzero at a simple zero `μ`. It
is a multiple of `v wᵀ` because it has rank at most one
(`Matrix.exists_adjugate_eq_smul_vecMulVec`), and by the normalization the multiple is
`(det F)'(μ)`. The claim follows from `F(z)⁻¹ = (det F(z))⁻¹ adj F(z)`.

Everything except the last theorem holds over any nontrivially normed field, with the left
eigenvectors entering through `wᵀ`.

## Main results

* `Matrix.exists_eigenvectors_of_analyticOrderAt_det_eq_one`: normalized left and right
  eigenvectors exist at a simple zero of the determinant.
* `Matrix.adjugate_eq_deriv_det_smul_vecMulVec`: the adjugate of `F(μ)` is `(det F)'(μ) v wᵀ`.
* `Matrix.exists_analyticAt_inv_eq_smul_vecMulVec_add`: Keldysh's theorem near one simple
  eigenvalue, for every normalized pair of eigenvectors.
* `Matrix.exists_analyticOnNhd_inv_eq_sum_smul_vecMulVec_add`: Keldysh's theorem on a set with
  finitely many eigenvalues, all simple, for every choice of normalized eigenvectors.
* `Matrix.exists_inv_eq_sum_smul_vecMulVec_star_add`: the same over `ℂ`, with the existence of
  the eigenvectors, and left eigenvectors entering through the conjugate transpose.

## References

* S. Güttel and F. Tisseur, *The nonlinear eigenvalue problem*, Acta Numerica 26 (2017), 1–94,
  Theorem 2.8.
-/

public section

open Filter Topology

namespace Matrix

variable {𝕜 n : Type*} [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
  {F : 𝕜 → Matrix n n 𝕜} {μ : 𝕜}

/-- At a simple zero `μ` of `det F`, the determinant is `(z - μ) g(z)` near `μ` for an analytic `g`
with `g(μ) = (det F)'(μ) ≠ 0`. -/
private theorem exists_det_eq_mul (hF : ∀ i j, AnalyticAt 𝕜 (fun z ↦ F z i j) μ)
    (hdet : analyticOrderAt (fun z ↦ (F z).det) μ = 1) :
    ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g μ ∧ g μ ≠ 0 ∧ deriv (fun z ↦ (F z).det) μ = g μ ∧
      ∀ᶠ z in 𝓝 μ, (F z).det = (z - μ) * g z := by
  obtain ⟨g, hg, hg0, hfg⟩ := ((AnalyticAt.matrix_det hF).analyticOrderAt_eq_natCast (n := 1)).1
    (by simpa using hdet)
  simp only [pow_one, smul_eq_mul] at hfg
  refine ⟨g, hg, hg0, ?_, hfg⟩
  rw [EventuallyEq.deriv_eq hfg]
  simpa using (((hasDerivAt_id μ).sub_const μ).fun_mul hg.differentiableAt.hasDerivAt).deriv

/-- **Jacobi's formula** for a matrix of differentiable functions, with entrywise derivatives. -/
private theorem deriv_det_eq_trace (hF : ∀ i j, DifferentiableAt 𝕜 (fun z ↦ F z i j) μ) :
    deriv (fun z ↦ (F z).det) μ =
      ((F μ).adjugate * of fun i j ↦ deriv (fun z ↦ F z i j) μ).trace :=
  (hasDerivAt_det_of_entries_adjugate fun i j ↦ (hF i j).hasDerivAt).deriv

/-- If `F` is differentiable at `μ`, then the adjugate of `F(μ)` is `(det F)'(μ) v wᵀ` for all right
and left eigenvectors `v` and `w` at `μ` with `wᵀ F'(μ) v = 1`. -/
theorem adjugate_eq_deriv_det_smul_vecMulVec
    (hF : ∀ i j, DifferentiableAt 𝕜 (fun z ↦ F z i j) μ)
    {v w : n → 𝕜} (hv : F μ *ᵥ v = 0) (hw : w ᵥ* F μ = 0)
    (hvw : w ⬝ᵥ ((of fun i j ↦ deriv (fun z ↦ F z i j) μ) *ᵥ v) = 1) :
    (F μ).adjugate = deriv (fun z ↦ (F z).det) μ • vecMulVec v w := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hvw
  have hw0 : w ≠ 0 := by rintro rfl; simp at hvw
  obtain ⟨t, ht⟩ := exists_adjugate_eq_smul_vecMulVec hv0 hv hw0 hw
  rw [deriv_det_eq_trace hF, ht, smul_mul, trace_smul, vecMulVec_mul, trace_vecMulVec,
    dotProduct_comm, ← dotProduct_mulVec, hvw, smul_eq_mul, mul_one]

/-- **Normalized eigenvectors at a simple eigenvalue.** If `F` is analytic at `μ` and `det F` has a
simple zero there, then there are `v` and `w` with `F(μ) v = 0`, `wᵀ F(μ) = 0` and
`wᵀ F'(μ) v = 1`. -/
theorem exists_eigenvectors_of_analyticOrderAt_det_eq_one
    (hF : ∀ i j, AnalyticAt 𝕜 (fun z ↦ F z i j) μ)
    (hdet : analyticOrderAt (fun z ↦ (F z).det) μ = 1) :
    ∃ v w : n → 𝕜, F μ *ᵥ v = 0 ∧ w ᵥ* F μ = 0 ∧
      w ⬝ᵥ ((of fun i j ↦ deriv (fun z ↦ F z i j) μ) *ᵥ v) = 1 := by
  obtain ⟨g, -, hg0, hg, hfg⟩ := exists_det_eq_mul hF hdet
  have hdet0 : (F μ).det = 0 := by simpa using hfg.self_of_nhds
  rw [deriv_det_eq_trace fun i j ↦ (hF i j).differentiableAt] at hg
  obtain ⟨a, b, hab⟩ : ∃ a b, (F μ).adjugate a b ≠ 0 := by
    by_contra! h
    rw [show (F μ).adjugate = 0 from ext h, Matrix.zero_mul, trace_zero] at hg
    exact hg0 hg.symm
  -- The nonzero column `b` and row `a` of the adjugate are eigenvectors.
  have hv : F μ *ᵥ (F μ).adjugate.col b = 0 := by
    rw [← col_mul_eq_mulVec_col, mul_adjugate, hdet0, zero_smul]; rfl
  have hw : (F μ).adjugate.row a ᵥ* F μ = 0 := by
    rw [← row_mul_eq_vecMul_row, adjugate_mul, hdet0, zero_smul]; rfl
  obtain ⟨t, ht⟩ := exists_adjugate_eq_smul_vecMulVec (fun h ↦ hab (congrFun h a)) hv
    (fun h ↦ hab (congrFun h b)) hw
  rw [ht, smul_mul, trace_smul, vecMulVec_mul, trace_vecMulVec, dotProduct_comm,
    ← dotProduct_mulVec, smul_eq_mul] at hg
  refine ⟨(g μ)⁻¹ • t • (F μ).adjugate.col b, (F μ).adjugate.row a, ?_, hw, ?_⟩
  · simp only [mulVec_smul, hv, smul_zero]
  · rw [mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact (congrArg _ hg).trans (inv_mul_cancel₀ hg0)

/-- **Keldysh's theorem at a simple eigenvalue.** Let `F` be analytic at `μ` and let `det F` have a
simple zero there. For all `v` and `w` with `F(μ) v = 0`, `wᵀ F(μ) = 0` and `wᵀ F'(μ) v = 1`, the
difference `F(z)⁻¹ - (z - μ)⁻¹ v wᵀ` extends analytically to `μ`.

The zero must be simple: `F(z) = diag(z, z)` and `v = w = e₁` satisfy the other hypotheses at `0`,
and `F(z)⁻¹ - z⁻¹ e₁ e₁ᵀ = diag(0, z⁻¹)`. -/
theorem exists_analyticAt_inv_eq_smul_vecMulVec_add
    (hF : ∀ i j, AnalyticAt 𝕜 (fun z ↦ F z i j) μ)
    (hdet : analyticOrderAt (fun z ↦ (F z).det) μ = 1) {v w : n → 𝕜}
    (hv : F μ *ᵥ v = 0) (hw : w ᵥ* F μ = 0)
    (hvw : w ⬝ᵥ ((of fun i j ↦ deriv (fun z ↦ F z i j) μ) *ᵥ v) = 1) :
    ∃ R : 𝕜 → Matrix n n 𝕜, (∀ i j, AnalyticAt 𝕜 (fun z ↦ R z i j) μ) ∧
      ∀ᶠ z in 𝓝[≠] μ, (F z)⁻¹ = (z - μ)⁻¹ • vecMulVec v w + R z := by
  obtain ⟨g, hga, hg0, hg, hfg⟩ := exists_det_eq_mul hF hdet
  have hadj := adjugate_eq_deriv_det_smul_vecMulVec (fun i j ↦ (hF i j).differentiableAt) hv hw hvw
  rw [hg] at hadj
  -- `F⁻¹ = (z - μ)⁻¹ q` with `q = g⁻¹ adj F` analytic at `μ` and `q μ = v wᵀ`.
  let q : n → n → 𝕜 → 𝕜 := fun i j z ↦ (g z)⁻¹ * (F z).adjugate i j
  have hq (i j) : AnalyticAt 𝕜 (q i j) μ := (hga.inv hg0).mul (AnalyticAt.matrix_adjugate hF i j)
  have hqμ (i j) : q i j μ = vecMulVec v w i j := by
    simp only [q, hadj, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hg0]
  refine ⟨fun z ↦ of fun i j ↦ dslope (q i j) μ z, fun i j ↦ by
    simpa only [of_apply] using (hq i j).dslope μ, ?_⟩
  filter_upwards [hfg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hne
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, of_apply, dslope_of_ne _ hne, slope_def_module, hqμ,
    inv_def, hz, Ring.inverse_eq_inv', Matrix.smul_apply]
  simp only [q, smul_eq_mul, mul_inv]
  ring

/-- **Keldysh's theorem for simple eigenvalues.** Let `F` be analytic on a neighbourhood of `Ω`.
Suppose that the zeros of `det F` in `Ω` belong to a finite set `Λ` and that `det F` has a
simple zero at every point of `Λ`. For all normalized right and left eigenvectors `v μ` and `w μ`,
the inverse of `F` is, at the points of `Ω` outside `Λ`, the sum of `∑ μ ∈ Λ, (z - μ)⁻¹ v_μ w_μᵀ`
and a function analytic on a neighbourhood of `Ω`. -/
theorem exists_analyticOnNhd_inv_eq_sum_smul_vecMulVec_add {Ω : Set 𝕜} {Λ : Finset 𝕜}
    (hF : ∀ i j, AnalyticOnNhd 𝕜 (fun z ↦ F z i j) Ω)
    (hΛ : ∀ z ∈ Ω, (F z).det = 0 → z ∈ Λ)
    (hsimple : ∀ μ ∈ Λ, analyticOrderAt (fun z ↦ (F z).det) μ = 1) {v w : 𝕜 → n → 𝕜}
    (hv : ∀ μ ∈ Λ, F μ *ᵥ v μ = 0) (hw : ∀ μ ∈ Λ, w μ ᵥ* F μ = 0)
    (hvw : ∀ μ ∈ Λ, w μ ⬝ᵥ ((of fun i j ↦ deriv (fun z ↦ F z i j) μ) *ᵥ v μ) = 1) :
    ∃ R : 𝕜 → Matrix n n 𝕜, (∀ i j, AnalyticOnNhd 𝕜 (fun z ↦ R z i j) Ω) ∧
      ∀ z ∈ Ω, z ∉ Λ → (F z)⁻¹ = ∑ μ ∈ Λ, (z - μ)⁻¹ • vecMulVec (v μ) (w μ) + R z := by
  classical
  let h : n → n → 𝕜 → 𝕜 := fun i j z ↦
    (F z)⁻¹ i j - ∑ μ ∈ Λ, (z - μ)⁻¹ * vecMulVec (v μ) (w μ) i j
  have hpole {z : 𝕜} {s : Finset 𝕜} (hz : z ∉ s) (i j : n) : AnalyticAt 𝕜
      (fun y ↦ ∑ μ ∈ s, (y - μ)⁻¹ * vecMulVec (v μ) (w μ) i j) z :=
    Finset.analyticAt_fun_sum _ fun μ hμ ↦ by
      have hzμ : z - μ ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hμ hz).symm
      fun_prop (disch := exact hzμ)
  have hreg {z : 𝕜} (hzΩ : z ∈ Ω) (hz : z ∉ Λ) (i j : n) : AnalyticAt 𝕜 (h i j) z :=
    (AnalyticAt.matrix_inv_apply (fun i j ↦ hF i j z hzΩ) (mt (hΛ z hzΩ) hz) i j).sub
      (hpole hz i j)
  -- Near every point of `Ω`, `h` is analytic up to its value at that point.
  have hloc {z : 𝕜} (hzΩ : z ∈ Ω) (i j : n) : ∃ r, AnalyticAt 𝕜 r z ∧ h i j =ᶠ[𝓝[≠] z] r := by
    by_cases hz : z ∈ Λ
    · obtain ⟨R, hR, hFR⟩ := exists_analyticAt_inv_eq_smul_vecMulVec_add
        (fun i j ↦ hF i j z hzΩ) (hsimple z hz) (hv z hz) (hw z hz) (hvw z hz)
      refine ⟨_, (hR i j).sub (hpole (Finset.notMem_erase z Λ) i j), ?_⟩
      filter_upwards [hFR] with y hy
      simp only [h, hy, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply]
      rw [← Finset.add_sum_erase _ _ hz]
      ring
    · exact ⟨_, hreg hzΩ hz i j, .rfl⟩
  have hmer (i j) : MeromorphicOn (h i j) Ω := fun z hz ↦ by
    obtain ⟨r, hr, hhr⟩ := hloc hz i j
    exact (MeromorphicAt.meromorphicAt_congr hhr).2 hr.meromorphicAt
  refine ⟨fun z ↦ of fun i j ↦ toMeromorphicNFOn (h i j) Ω z, fun i j z hz ↦ ?_,
    fun z hzΩ hz ↦ ?_⟩
  · obtain ⟨r, hr, hhr⟩ := hloc hz i j
    have hnf := (hmer i j).toMeromorphicNFOn_eq_self_on_nhdsNE hz
    have hNF := meromorphicNFOn_toMeromorphicNFOn (h i j) Ω hz
    exact hNF.meromorphicOrderAt_nonneg_iff_analyticAt.1
      (meromorphicOrderAt_congr (hnf.trans hhr) ▸ hr.meromorphicOrderAt_nonneg)
  · ext i j
    simp only [Matrix.add_apply, of_apply]
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (hmer i j) hzΩ,
      toMeromorphicNFAt_eq_self.2 (hreg hzΩ hz i j).meromorphicNFAt, Matrix.sum_apply]
    simp [h]

/-- **Keldysh's theorem for simple eigenvalues, over the complex numbers.** Let `F` be holomorphic
on a neighbourhood of `Ω`. Suppose that the zeros of `det F` in `Ω` belong to a finite set
`Λ ⊆ Ω` and that `det F` has a simple zero at every point of `Λ`. Then there are right and left
eigenvectors `v_μ` and `w_μ`, normalized by `w_μᴴ F'(μ) v_μ = 1`, such that at
the points of `Ω` outside `Λ` the inverse of `F` is the sum of `∑ μ ∈ Λ, (z - μ)⁻¹ v_μ w_μᴴ` and a
function holomorphic on a neighbourhood of `Ω`. -/
theorem exists_inv_eq_sum_smul_vecMulVec_star_add {F : ℂ → Matrix n n ℂ} {Ω : Set ℂ}
    {Λ : Finset ℂ} (hF : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) Ω) (hΛΩ : ↑Λ ⊆ Ω)
    (hΛ : ∀ z ∈ Ω, (F z).det = 0 → z ∈ Λ)
    (hsimple : ∀ μ ∈ Λ, analyticOrderAt (fun z ↦ (F z).det) μ = 1) :
    ∃ v w : ℂ → n → ℂ,
      (∀ μ ∈ Λ, F μ *ᵥ v μ = 0 ∧ star (w μ) ᵥ* F μ = 0 ∧
        star (w μ) ⬝ᵥ ((of fun i j ↦ deriv (fun z ↦ F z i j) μ) *ᵥ v μ) = 1) ∧
      ∃ R : ℂ → Matrix n n ℂ, (∀ i j, AnalyticOnNhd ℂ (fun z ↦ R z i j) Ω) ∧
        ∀ z ∈ Ω, z ∉ Λ →
          (F z)⁻¹ = ∑ μ ∈ Λ, (z - μ)⁻¹ • vecMulVec (v μ) (star (w μ)) + R z := by
  have hex (μ : ℂ) : ∃ v w : n → ℂ, μ ∈ Λ → F μ *ᵥ v = 0 ∧ w ᵥ* F μ = 0 ∧
      w ⬝ᵥ ((of fun i j ↦ deriv (fun z ↦ F z i j) μ) *ᵥ v) = 1 := by
    by_cases hμ : μ ∈ Λ
    · obtain ⟨v, w, hvw⟩ := exists_eigenvectors_of_analyticOrderAt_det_eq_one
        (fun i j ↦ hF i j μ (hΛΩ hμ)) (hsimple μ hμ)
      exact ⟨v, w, fun _ ↦ hvw⟩
    · exact ⟨0, 0, fun h ↦ absurd h hμ⟩
  choose v w hvw using hex
  refine ⟨v, fun μ ↦ star (w μ), fun μ hμ ↦ by simpa only [star_star] using hvw μ hμ, ?_⟩
  simpa only [star_star] using exists_analyticOnNhd_inv_eq_sum_smul_vecMulVec_add hF hΛ hsimple
    (fun μ hμ ↦ (hvw μ hμ).1) (fun μ hμ ↦ (hvw μ hμ).2.1) fun μ hμ ↦ (hvw μ hμ).2.2

end Matrix
