/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.LinearAlgebra.Charpoly.Roots
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup

/-!
# Geometric power bounds for endomorphisms

A bound on the complex characteristic roots yields geometric control of powers in any
finite-dimensional real normed space. In finite-dimensional complex normed spaces, an eigenvalue
bound controls powers in operator norm (`Module.End.exists_norm_pow_le_of_hasEigenvalue`) and
pointwise (`LinearMap.exists_norm_pow_apply_le_of_hasEigenvalue`), by Gelfand’s formula. In
particular, when every complex characteristic root of a real endomorphism has modulus `< 1`, all
its orbits converge to `0` (`LinearMap.tendsto_pow_apply_of_aroots_lt_one`); and when `f * g = 1`
and `f` expands an invariant subspace `W`, `g` contracts `W` geometrically
(`LinearMap.exists_norm_pow_apply_le_mul_pow_of_one_lt_aroots_restrict`), so the orbits `gᵏ x` of
the points of `W` converge to `0` (`LinearMap.tendsto_pow_apply_of_one_lt_aroots_restrict`).
-/

public section

open Module Polynomial
open scoped Matrix

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Strict bounds on the complex characteristic roots of a real endomorphism give a common
geometric bound for the action of its powers. -/
theorem exists_norm_pow_apply_le_of_aroots (f : End ℝ E) {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x : E), ‖(f ^ k) x‖ ≤ C * r ^ k * ‖x‖ := by
  let b := Module.finBasis ℝ E
  let e := b.equivFun.toContinuousLinearEquiv
  let M := f.toMatrix b b
  have hM : ∀ z ∈ M.charpoly.aroots ℂ, ‖z‖ < r := by
    simpa only [M, LinearMap.charpoly_toMatrix] using hf
  obtain ⟨C, hC, hb⟩ := M.exists_norm_pow_mulVec_le_of_aroots hr hM
  let A := max 1 ‖e.toContinuousLinearMap‖
  let B := max 1 ‖e.symm.toContinuousLinearMap‖
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B * C * A, mul_pos (mul_pos hB hC) hA, fun k x ↦ ?_⟩
  have hcoord : e ((f ^ k) x) = (M ^ k) *ᵥ e x := by
    dsimp only [M]
    rw [LinearMap.toMatrix_pow b f k]
    exact (LinearMap.toMatrix_mulVec_repr b b (f ^ k) x).symm
  have hnorm (y : E) : ‖e y‖ ≤ A * ‖y‖ :=
    (e.toContinuousLinearMap.le_opNorm y).trans (by gcongr; exact le_max_right _ _)
  calc
    ‖(f ^ k) x‖ = ‖e.symm (e ((f ^ k) x))‖ := by rw [e.symm_apply_apply]
    _ ≤ B * ‖e ((f ^ k) x)‖ :=
      (e.symm.toContinuousLinearMap.le_opNorm _).trans (by gcongr; exact le_max_right _ _)
    _ ≤ B * (C * r ^ k * (A * ‖x‖)) := by
      rw [hcoord]
      exact mul_le_mul_of_nonneg_left ((hb k (e x)).trans (by gcongr; exact hnorm x)) hB.le
    _ = _ := by ring

/-- If all the complex characteristic roots are contracting, the powers decay geometrically:
`‖fᵏ x‖ ≤ C rᵏ ‖x‖` for some `r < 1`. -/
theorem exists_norm_pow_apply_le_mul_pow_of_aroots_lt_one (f : End ℝ E)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ < 1) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ (k : ℕ) (x : E), ‖(f ^ k) x‖ ≤ C * r ^ k * ‖x‖ := by
  -- The finitely many roots lie in a disc of some radius `0 < r < 1`.
  obtain ⟨r, hr, hr1⟩ := Finset.exists_between'
    (insert 0 ((f.charpoly.aroots ℂ).toFinset.image (‖·‖))) {1} <| by
      simpa only [Finset.forall_mem_insert, Finset.forall_mem_image, Multiset.mem_toFinset,
        Finset.mem_singleton, forall_eq] using ⟨one_pos, hf⟩
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image, Multiset.mem_toFinset,
    Finset.mem_singleton, forall_eq] at hr hr1
  obtain ⟨hr0, hr⟩ := hr
  obtain ⟨C, hC, h⟩ := f.exists_norm_pow_apply_le_of_aroots hr0 hr
  exact ⟨C, r, hC, hr0, hr1, h⟩

open Filter Topology in
/-- If all the complex characteristic roots of `f` are contracting, every orbit `fᵏ x` converges
to `0`. -/
theorem tendsto_pow_apply_of_aroots_lt_one (f : End ℝ E)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ < 1) (x : E) :
    Tendsto (fun k ↦ (f ^ k) x) atTop (𝓝 0) := by
  obtain ⟨C, r, -, hr0, hr1, h⟩ := f.exists_norm_pow_apply_le_mul_pow_of_aroots_lt_one hf
  refine squeeze_zero_norm (fun k ↦ h k x) ?_
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C).mul_const ‖x‖

/-- If all the complex characteristic roots are expanding, the map is invertible and its inverse
powers decay geometrically: `‖f⁻ᵏ x‖ ≤ C rᵏ ‖x‖` for some `r < 1`. -/
theorem exists_equiv_norm_inv_pow_apply_le_mul_pow_of_one_lt_aroots (f : End ℝ E)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, 1 < ‖z‖) :
    ∃ (e : E ≃ₗ[ℝ] E), (e : End ℝ E) = f ∧ ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ (k : ℕ) (x : E), ‖((e.symm : End ℝ E) ^ k) x‖ ≤ C * r ^ k * ‖x‖ := by
  have hdet : LinearMap.det f ≠ 0 := by
    intro hd
    have hc : LinearMap.det (f.baseChange ℂ) = 0 := by rw [det_baseChange, hd, map_zero]
    have hz : Module.End.HasEigenvalue (f.baseChange ℂ) 0 :=
      ((hasEigenvalue_zero_tfae (f.baseChange ℂ)).out 4 1).1 hc
    have hh := hf 0 (Module.End.hasEigenvalue_baseChange_iff f |>.1 hz)
    exact (not_lt_of_ge zero_le_one) (by simpa only [norm_zero] using hh)
  let e := f.equivOfDetNeZero hdet
  let eC := e.baseChange ℝ ℂ E E
  let g := GeneralLinearGroup.ofLinearEquiv eC
  have hcoe : (e : End ℝ E) = f := rfl
  have hforward : (g : _) = f.baseChange ℂ := by
    apply LinearMap.ext
    intro x
    simp only [g, eC, GeneralLinearGroup.coe_ofLinearEquiv]
    exact DFunLike.congr_fun (LinearEquiv.coe_baseChange ℝ ℂ E E e |>.trans
      (congrArg (LinearMap.baseChange ℂ) hcoe)) x
  have hinverse : (↑(g⁻¹) : _) = (e.symm : End ℝ E).baseChange ℂ := by
    apply LinearMap.ext
    intro x
    simp only [g, ← GeneralLinearGroup.ofLinearEquiv_inv, GeneralLinearGroup.coe_ofLinearEquiv, eC]
    exact DFunLike.congr_fun ((LinearEquiv.coe_baseChange ℝ ℂ E E e.symm) :
      ((e.symm.baseChange ℝ ℂ E E : _) : End ℂ (TensorProduct ℝ ℂ E)) = _) x
  have hroots : ∀ z ∈ (e.symm : End ℝ E).charpoly.aroots ℂ, ‖z‖ < 1 := by
    intro z hz
    have hzE := (Module.End.hasEigenvalue_baseChange_iff (e.symm : End ℝ E)).2 hz
    rw [← hinverse] at hzE
    by_cases hz0 : z = 0
    · simp [hz0]
    let zU := Units.mk0 z hz0
    have hi := (GeneralLinearGroup.hasEigenvalue_inv_iff g zU).1 hzE
    rw [hforward] at hi
    have hh := hf z⁻¹ ((Module.End.hasEigenvalue_baseChange_iff f).1 hi)
    rw [norm_inv] at hh
    exact (one_lt_inv₀ (norm_pos_iff.2 hz0)).1 hh
  obtain ⟨C, r, hC, hr0, hr1, h⟩ :=
    (e.symm : End ℝ E).exists_norm_pow_apply_le_mul_pow_of_aroots_lt_one hroots
  exact ⟨e, hcoe, C, r, hC, hr0, hr1, h⟩

/-- If all the complex characteristic roots are expanding, the map is invertible and its inverse
powers are uniformly bounded. -/
theorem exists_equiv_norm_inv_pow_apply_le_of_one_lt_aroots (f : End ℝ E)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, 1 < ‖z‖) :
    ∃ (e : E ≃ₗ[ℝ] E), (e : End ℝ E) = f ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x : E), ‖((e.symm : End ℝ E) ^ k) x‖ ≤ C * ‖x‖ := by
  obtain ⟨e, he, C, r, hC, hr0, hr1, h⟩ :=
    f.exists_equiv_norm_inv_pow_apply_le_mul_pow_of_one_lt_aroots hf
  refine ⟨e, he, C, hC, fun k x ↦ (h k x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le (pow_le_one₀ hr0.le hr1.le))
    (norm_nonneg x)

/-- **Geometric contraction by a right inverse.** If `g` is a right inverse of `f`, `f * g = 1`,
and the restriction of `f` to an invariant subspace `W` has only expanding complex characteristic
roots, then some `C > 0` and `0 < r < 1` satisfy `‖gᵏ x‖ ≤ C rᵏ ‖x‖` for every `x ∈ W`: on `W`,
`g` is the inverse of the restriction of `f`. -/
theorem exists_norm_pow_apply_le_mul_pow_of_one_lt_aroots_restrict {f g : End ℝ E}
    (hfg : f * g = 1) {W : Submodule ℝ E} (hW : ∀ x ∈ W, f x ∈ W)
    (hf : ∀ z ∈ (f.restrict hW).charpoly.aroots ℂ, 1 < ‖z‖) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ (k : ℕ), ∀ x ∈ W, ‖(g ^ k) x‖ ≤ C * r ^ k * ‖x‖ := by
  obtain ⟨e, he, C, r, hC, hr0, hr1, hdecay⟩ :=
    (f.restrict hW).exists_equiv_norm_inv_pow_apply_le_mul_pow_of_one_lt_aroots hf
  have hg (y : W) : g y = ((e.symm : End ℝ W) y : E) := by
    have hy : (y : E) = f ((e.symm y : W) : E) := by
      rw [← coe_restrict_apply hW, ← he]
      simp
    rw [hy, ← mul_apply_eq_comp, mul_eq_one_comm.1 hfg, one_apply_eq_self]
    simp
  have hgk (k : ℕ) (y : W) : (g ^ k) y = (((e.symm : End ℝ W) ^ k) y : E) := by
    induction k generalizing y with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, hg, ih, pow_succ, mul_apply_eq_comp]
  refine ⟨C, r, hC, hr0, hr1, fun k x hx ↦ ?_⟩
  have := hdecay k ⟨x, hx⟩
  rwa [← Submodule.norm_coe, ← hgk] at this

open Filter Topology in
/-- **Contraction by a right inverse.** If `g` is a right inverse of `f`, `f * g = 1`, and the
restriction of `f` to an invariant subspace `W` has only expanding complex characteristic roots,
then the orbit `gᵏ x` of every `x ∈ W` converges to `0`: on `W`, `g` is the inverse of the
restriction of `f`. -/
theorem tendsto_pow_apply_of_one_lt_aroots_restrict {f g : End ℝ E} (hfg : f * g = 1)
    {W : Submodule ℝ E} (hW : ∀ x ∈ W, f x ∈ W)
    (hf : ∀ z ∈ (f.restrict hW).charpoly.aroots ℂ, 1 < ‖z‖) {x : E} (hx : x ∈ W) :
    Tendsto (fun k ↦ (g ^ k) x) atTop (𝓝 0) := by
  obtain ⟨C, r, -, hr0, hr1, hdecay⟩ :=
    exists_norm_pow_apply_le_mul_pow_of_one_lt_aroots_restrict hfg hW hf
  exact squeeze_zero_norm (fun k ↦ hdecay k x hx) (by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C).mul_const ‖x‖)

/-- **Uniform expansion of a power.** If all the complex characteristic roots of `f` are
expanding, then for every `c`, some positive power of `f` multiplies every norm by at least `c`. -/
theorem exists_mul_norm_le_norm_pow_apply_of_one_lt_aroots (f : End ℝ E)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, 1 < ‖z‖) (c : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : E, c * ‖x‖ ≤ ‖(f ^ N) x‖ := by
  obtain ⟨e, rfl, C, r, hC, hr0, hr1, h⟩ :=
    f.exists_equiv_norm_inv_pow_apply_le_mul_pow_of_one_lt_aroots hf
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (max c 1 * C) by positivity) hr1
  refine ⟨n + 1, n.succ_pos, fun x ↦ ?_⟩
  have hle := h (n + 1) (((e : End ℝ E) ^ (n + 1)) x)
  rw [← mul_apply_eq_comp, pow_mul_pow_eq_one _ (LinearMap.ext e.symm_apply_apply),
    one_apply_eq_self] at hle
  rw [lt_div_iff₀ (by positivity)] at hn
  calc c * ‖x‖ ≤ max c 1 * (C * r ^ (n + 1) * ‖((e : End ℝ E) ^ (n + 1)) x‖) := by
        gcongr
        exact le_max_left c 1
    _ = r ^ (n + 1) * (max c 1 * C) * ‖((e : End ℝ E) ^ (n + 1)) x‖ := by ring
    _ ≤ 1 * ‖((e : End ℝ E) ^ (n + 1)) x‖ := by
        gcongr
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0.le hr1.le n.le_succ)
          (by positivity)).trans hn.le
    _ = ‖((e : End ℝ E) ^ (n + 1)) x‖ := one_mul _

end LinearMap

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A nonnegative rate strictly above the moduli of the eigenvalues of a finite-dimensional
complex endomorphism bounds the growth of its powers in operator norm. -/
theorem _root_.Module.End.exists_norm_pow_le_of_hasEigenvalue (f : End ℂ E) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ μ, f.HasEigenvalue μ → ‖μ‖ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖(LinearMap.toContinuousLinearMap f) ^ k‖ ≤ C * r ^ k := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨1, one_pos, fun k ↦ ?_⟩
    rw [Subsingleton.elim (LinearMap.toContinuousLinearMap f ^ k) 0, norm_zero]
    positivity
  have := FiniteDimensional.completeSpace ℂ E
  let g := LinearMap.toContinuousLinearMap f
  lift r to NNReal using hr
  have hρ := spectralRadius_lt_of_forall_mem_spectrum_lt g (r := r) fun μ hμ ↦ by
    rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
    exact_mod_cast hf μ hμ
  rw [spectralRadius_eq_gelfandRadius,
    ENNReal.ofReal_lt_coe_iff (gelfandRadius_nonneg g)] at hρ
  exact norm_pow_le_mul_pow_of_gelfandRadius_lt g hρ

/-- If every eigenvalue of an endomorphism `f` of a finite-dimensional complex normed space has
modulus less than `r`, the powers of `f` grow at most like `rᵏ`: `‖fᵏ x‖ ≤ C rᵏ ‖x‖`. -/
theorem exists_norm_pow_apply_le_of_hasEigenvalue (f : End ℂ E) {r : ℝ}
    (hf : ∀ μ, f.HasEigenvalue μ → ‖μ‖ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x : E), ‖(f ^ k) x‖ ≤ C * r ^ k * ‖x‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, one_pos, fun k x ↦ by simp [Subsingleton.elim x 0]⟩
  obtain ⟨μ, hμ⟩ := f.exists_eigenvalue
  obtain ⟨C, hC, hCk⟩ := f.exists_norm_pow_le_of_hasEigenvalue
    ((norm_nonneg μ).trans (hf μ hμ).le) hf
  let g := LinearMap.toContinuousLinearMap f
  refine ⟨C, hC, fun k x ↦ ?_⟩
  calc ‖(f ^ k) x‖ = ‖(g ^ k) x‖ := by simp [g, FunLike.coe_pow_eq_iterate]
    _ ≤ ‖g ^ k‖ * ‖x‖ := (g ^ k).le_opNorm x
    _ ≤ C * r ^ k * ‖x‖ := by gcongr; exact hCk k

end LinearMap
