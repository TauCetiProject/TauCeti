/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Analysis.Matrix.L2OpNorm.Compression
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Compression
import TauCeti.Analysis.Matrix.Resolvent.Stability
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Woodbury
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.Topology.Instances.Matrix

/-!
# Eigenvectors of finite-rank perturbations at their outliers

Let `B k = H k + U Θ Uᴴ` with Hermitian matrices `H k` and a fixed number of columns in `U k`. Let
the eigenvalues of `H k` eventually stay away from a real point `ρ₀`, and let the compressed
resolvents `Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` for `x` near `ρ₀`, where `s` has a derivative
`s' ≠ 0` at `ρ₀`. This file computes limits for eigenvectors of `B k` whose eigenvalues tend to
`ρ₀`.

Let the columns of `X k` be approximate eigenvectors of `B k` at `ρ₀`, with Gram matrices that tend
to `C`. By the equations for the compression `Uᴴ X` in
`TauCeti.LinearAlgebra.Matrix.Nonsingular.Woodbury`, the secular residual
`(1 + s ρ₀ • Θ) (Uᴴ X)` tends to `0`, and the Gram matrices of the columns of `Θ (Uᴴ X)` tend to
`s'⁻¹ • C`. The products `Uᴴ X` themselves need not converge.

For `Θ = diagonal θ` and unit eigenvectors `e k` this gives limits of overlaps with the columns of
`U k`: the overlaps with the columns `i` whose secular equation `1 + θ i * s x = 0` is not solved by
`ρ₀` tend to `0`, and the squared overlaps with the other columns have a sum that tends to
`s ρ₀ ^ 2 / s'`. Unlike the limits for the spectral projectors in
`TauCeti.Analysis.Matrix.Resolvent.FiniteRank.SpectralProjector`, these do not require the other
eigenvalues of `B k` near `ρ₀` to tend to `ρ₀`.

## Main results

* `TauCeti.tendsto_conjTranspose_mul_of_tendsto_sub_smul_one_mul`: the secular residual and the Gram
  matrices for approximate eigenvectors at `ρ₀`, for an arbitrary matrix `Θ`.
* `TauCeti.tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_resolvent`: the overlaps with the
  columns whose secular equation is not solved by `ρ₀` vanish in the limit.
* `TauCeti.tendsto_sum_norm_star_col_dotProduct_sq_of_tendsto_resolvent`: the limit of the sum of
  the squared overlaps with the other columns.
* `TauCeti.tendsto_sum_sq_mul_norm_star_col_dotProduct_sq_of_tendsto_resolvent`: the sum of the
  squared overlaps with weights `θ i ^ 2` tends to `s'⁻¹`.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
-/

public section

noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {κ : Type*} {l : Filter κ} {m : Type*} [Fintype m]
  [DecidableEq m] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
  {H : ∀ k, Matrix (ι k) (ι k) 𝕜} (hH : ∀ k, (H k).IsHermitian) {U : ∀ k, Matrix (ι k) m 𝕜}
  {θ : m → ℝ} {δ ρ₀ s' : ℝ} {s : ℝ → ℝ}

include hH

/-- **Approximate eigenvectors at an outlier.** Let the eigenvalues of the Hermitian matrices `H k`
eventually have distance at least `δ > 0` from `ρ₀`, let `Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at
every real `x` in a neighbourhood of `ρ₀`, and let `s` have derivative `s' ≠ 0` at `ρ₀`. Let the
columns of `X k` be approximate eigenvectors of `B k = H k + U Θ Uᴴ` at `ρ₀`, in the sense that
`(B k - ρ₀) X` tends to `0` in norm, and let their Gram matrices `Xᴴ X` tend to `C`.
Then `(1 + s ρ₀ • Θ) (Uᴴ X)` tends to `0`, and the Gram matrices of the columns of `Θ (Uᴴ X)` tend
to `s'⁻¹ • C`. The matrices `U k` need not be bounded. -/
theorem tendsto_conjTranspose_mul_of_tendsto_sub_smul_one_mul {q : Type*} [Fintype q]
    [DecidableEq q] {X : ∀ k, Matrix (ι k) q 𝕜} {C : Matrix q q 𝕜} {Θ : Matrix m m 𝕜} (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ₀ : 𝕜)‖) (hiso : ∀ᶠ x : ℝ in 𝓝 ρ₀,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hs : HasDerivAt s s' ρ₀) (hs' : s' ≠ 0)
    (hX : Tendsto (fun k ↦ ‖(H k + U k * Θ * (U k)ᴴ - (ρ₀ : 𝕜) • 1) * X k‖) l (𝓝 0))
    (hC : Tendsto (fun k ↦ (X k)ᴴ * X k) l (𝓝 C)) :
    Tendsto (fun k ↦ (1 + (s ρ₀ : 𝕜) • Θ) * ((U k)ᴴ * X k)) l (𝓝 0) ∧
    Tendsto (fun k ↦ (Θ * ((U k)ᴴ * X k))ᴴ * (Θ * ((U k)ᴴ * X k))) l (𝓝 ((s' : 𝕜)⁻¹ • C)) := by
  set D := fun k ↦ (H k + U k * Θ * (U k)ᴴ - (ρ₀ : 𝕜) • 1) * X k
  obtain ⟨hR, hr⟩ := eventually_inv_sub_ofReal_smul_one_mul_and_norm_le hH hδ hgap
  set R := fun k ↦ (H k - (ρ₀ : 𝕜) • 1)⁻¹
  set Y := fun k ↦ Θ * ((U k)ᴴ * X k)
  have hM := hiso.self_of_nhds
  have hM₂ := tendsto_conjTranspose_mul_inv_sub_smul_one_mul_self_mul_of_smul_one hH hδ hgap hiso hs
  obtain ⟨w, hw⟩ := exists_eventually_norm_mul_le_of_tendsto_conjTranspose_mul_mul_self_mul hM₂
    (hR.mono fun _ h ↦ h.2)
  obtain ⟨c, hc⟩ := hC.exists_eventually_l2_opNorm_le_of_conjTranspose_mul_self
  have hRD : Tendsto (fun k ↦ ‖R k * D k‖) l (𝓝 0) :=
    squeeze_zero' (.of_forall fun k ↦ norm_nonneg _)
      (hr.mono fun k hk ↦ l2_opNorm_mul_le_of_le hk le_rfl) (mul_zero δ⁻¹ ▸ hX.const_mul δ⁻¹)
  obtain ⟨a, ha⟩ := exists_eventually_norm_conjTranspose_mul_le_of_norm_le hR hM hM₂ hs'
    (q := fun _ ↦ q) hr hc (hX.eventually_le_const one_pos)
  have hY : ∀ᶠ k in l, ‖Y k‖ ≤ ‖Θ‖ * a := ha.mono fun k hk ↦ l2_opNorm_mul_le_of_le le_rfl hk
  constructor
  · have hsub := (hM.sub_const ((s ρ₀ : 𝕜) • 1)).norm
    rw [sub_self, norm_zero] at hsub
    have h := (hw.tendsto_conjTranspose_mul_zero hX).sub (squeeze_zero_norm' (hY.mono fun k hk ↦
      l2_opNorm_mul_le_of_le le_rfl hk) (zero_mul (‖Θ‖ * a) ▸ hsub.mul_const (‖Θ‖ * a)))
    rw [sub_zero] at h
    refine h.congr' (hR.mono fun k hk ↦ ?_)
    have halg (M : Matrix m m 𝕜) (V : Matrix m q 𝕜) :
        V + M * (Θ * V) - (M - (s ρ₀ : 𝕜) • 1) * (Θ * V) = (1 + (s ρ₀ : 𝕜) • Θ) * V := by
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      abel
    simp only [add_sub_right_comm (H k)]
    rw [conjTranspose_mul_mul_add_mul_mul_mul hk.1 hk.2]
    exact halg _ _
  · -- The Gram matrix of `R D - X` also tends to `C`, since `R D` tends to `0`.
    have hE := tendsto_conjTranspose_sub_mul_sub hC hRD
    have hsub := (hM₂.sub_const ((s' : 𝕜) • 1)).norm
    rw [sub_self, norm_zero] at hsub
    have h := (hE.sub (hY.tendsto_conjTranspose_mul_mul_zero hY hsub)).const_smul (s' : 𝕜)⁻¹
    rw [sub_zero] at h
    refine h.congr' (hR.mono fun k hk ↦ ?_)
    have halg (M : Matrix m m 𝕜) (V : Matrix m q 𝕜) :
        Vᴴ * M * V - Vᴴ * (M - (s' : 𝕜) • 1) * V = (s' : 𝕜) • (Vᴴ * V) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      abel
    simp only [D, add_sub_right_comm (H k)]
    rw [conjTranspose_mul_add_mul_mul_mul_sub_mul_self hk.1 hk.2]
    exact (congrArg _ (halg _ _)).trans (inv_smul_smul₀ (RCLike.ofReal_ne_zero.2 hs') _)

variable {e : ∀ k, ι k → 𝕜} {μ : κ → ℝ}

/-- The two limits of `tendsto_conjTranspose_mul_of_tendsto_sub_smul_one_mul` for unit eigenvectors,
in terms of the overlaps with the columns of `U k`. -/
private theorem tendsto_star_col_dotProduct_of_tendsto_resolvent (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ₀ : 𝕜)‖) (hiso : ∀ᶠ x : ℝ in 𝓝 ρ₀,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hs : HasDerivAt s s' ρ₀) (hs' : s' ≠ 0) (hμ : Tendsto μ l (𝓝 ρ₀))
    (he : ∀ᶠ k in l,
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) *ᵥ e k = (μ k : 𝕜) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    (∀ i, Tendsto (fun k ↦ (1 + θ i * s ρ₀ : 𝕜) * (star ((U k).col i) ⬝ᵥ e k)) l (𝓝 0)) ∧
      Tendsto (fun k ↦ ∑ i, θ i ^ 2 * ‖star ((U k).col i) ⬝ᵥ e k‖ ^ 2) l (𝓝 s'⁻¹) := by
  have hX₁ : ∀ᶠ k in l, (replicateCol Unit (e k))ᴴ * replicateCol Unit (e k) = 1 :=
    he₁.mono fun k hk ↦ by rw [conjTranspose_replicateCol_mul_replicateCol, hk, one_smul]
  have hX : Tendsto (fun k ↦ ‖(H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ -
      (ρ₀ : 𝕜) • 1) * replicateCol Unit (e k)‖) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun k ↦ norm_nonneg _) ?_
      (tendsto_iff_norm_sub_tendsto_zero.1 hμ)
    filter_upwards [he, hX₁] with k hk hk₁
    have hk₂ : ‖replicateCol Unit (e k)‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← l2_opNorm_conjTranspose_mul_self, hk₁]
      exact l2_opNorm_one_le
    have hres : (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ - (ρ₀ : 𝕜) • 1) *
        replicateCol Unit (e k) = ((μ k - ρ₀ : ℝ) : 𝕜) • replicateCol Unit (e k) := by
      rw [← replicateCol_mulVec, ← replicateCol_smul, sub_mulVec, hk]
      simp only [smul_mulVec, one_mulVec, RCLike.ofReal_sub, sub_smul]
    rw [hres, norm_smul, RCLike.norm_ofReal]
    exact mul_le_of_le_one_right (abs_nonneg _) hk₂
  obtain ⟨h₁, h₂⟩ := tendsto_conjTranspose_mul_of_tendsto_sub_smul_one_mul hH hδ hgap hiso hs hs' hX
    (tendsto_const_nhds.congr' (hX₁.mono fun k hk ↦ hk.symm))
  have hcol (k : κ) (i : m) :
      ((U k)ᴴ * replicateCol Unit (e k)) i () = star ((U k).col i) ⬝ᵥ e k := by
    simpa only [Matrix.mul_one, one_mulVec, col_replicateCol] using
      conjTranspose_mul_mul_apply (U k) 1 (replicateCol Unit (e k)) i ()
  refine ⟨fun i ↦ (tendsto_iff_tendsto_apply.1 h₁ i ()).congr fun k ↦ ?_,
    (((RCLike.continuous_re.tendsto _).comp (tendsto_iff_tendsto_apply.1 h₂ () ())).congr
      fun k ↦ ?_).trans_eq ?_⟩
  · simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, diagonal_mul, hcol, smul_eq_mul]
    ring
  · have h : ((diagonal (fun i ↦ (θ i : 𝕜)) * ((U k)ᴴ * replicateCol Unit (e k)))ᴴ *
        (diagonal (fun i ↦ (θ i : 𝕜)) * ((U k)ᴴ * replicateCol Unit (e k)))) () () =
          ((∑ i, θ i ^ 2 * ‖star ((U k).col i) ⬝ᵥ e k‖ ^ 2 : ℝ) : 𝕜) := by
      have hG := conjTranspose_mul_mul_apply
        (diagonal (fun i ↦ (θ i : 𝕜)) * ((U k)ᴴ * replicateCol Unit (e k))) 1
        (diagonal (fun i ↦ (θ i : 𝕜)) * ((U k)ᴴ * replicateCol Unit (e k))) () ()
      rw [Matrix.mul_one, one_mulVec, ← ofReal_sum_norm_sq_eq_dotProduct_star_self] at hG
      rw [hG]
      simp only [col_apply, diagonal_mul, hcol, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
    rw [Function.comp_apply, h, RCLike.ofReal_re]
  · rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, ← RCLike.ofReal_inv,
      RCLike.ofReal_re]

/-- **Overlaps at an outlier of other spikes** (Benaych-Georges–Nadakuditi, Theorem 2.2). Let the
eigenvalues of the Hermitian matrices `H k` eventually have distance at least `δ > 0` from `ρ₀`, let
`Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at every real `x` in a neighbourhood of `ρ₀`, and let `s` have
derivative `s' ≠ 0` at `ρ₀`. Let `e k` be unit eigenvectors of `H k + U Θ Uᴴ`, `Θ = diagonal θ`, for
eigenvalues that tend to `ρ₀`. If `ρ₀` does not solve the secular equation `1 + θ i * s x = 0`, then
the squared overlap of `e k` with the column `i` of `U k` tends to `0`. -/
theorem tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_resolvent (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ₀ : 𝕜)‖) (hiso : ∀ᶠ x : ℝ in 𝓝 ρ₀,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hs : HasDerivAt s s' ρ₀) (hs' : s' ≠ 0) (hμ : Tendsto μ l (𝓝 ρ₀))
    (he : ∀ᶠ k in l,
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) *ᵥ e k = (μ k : 𝕜) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) {i : m} (hi : 1 + θ i * s ρ₀ ≠ 0) :
    Tendsto (fun k ↦ ‖star ((U k).col i) ⬝ᵥ e k‖ ^ 2) l (𝓝 0) := by
  have hi' : (1 + θ i * s ρ₀ : 𝕜) ≠ 0 := by exact_mod_cast hi
  have h := ((tendsto_star_col_dotProduct_of_tendsto_resolvent hH hδ hgap hiso hs hs' hμ he
    he₁).1 i).const_mul (1 + θ i * s ρ₀ : 𝕜)⁻¹
  simpa [inv_mul_cancel_left₀ hi'] using h.norm.pow 2

/-- **The weighted overlaps of an outlier eigenvector.** Let the
eigenvalues of the Hermitian matrices `H k` eventually have distance at least `δ > 0` from `ρ₀`, let
`Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at every real `x` in a neighbourhood of `ρ₀`, and let `s` have
derivative `s' ≠ 0` at `ρ₀`. Let `e k` be unit eigenvectors of `H k + U Θ Uᴴ`, `Θ = diagonal θ`, for
eigenvalues that tend to `ρ₀`. Then the sum over all `i` of `θ i ^ 2` times the squared
overlap of `e k` with the column `i` of `U k` tends to `s'⁻¹`. -/
theorem tendsto_sum_sq_mul_norm_star_col_dotProduct_sq_of_tendsto_resolvent (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ₀ : 𝕜)‖) (hiso : ∀ᶠ x : ℝ in 𝓝 ρ₀,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hs : HasDerivAt s s' ρ₀) (hs' : s' ≠ 0) (hμ : Tendsto μ l (𝓝 ρ₀))
    (he : ∀ᶠ k in l,
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) *ᵥ e k = (μ k : 𝕜) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ∑ i, θ i ^ 2 * ‖star ((U k).col i) ⬝ᵥ e k‖ ^ 2) l (𝓝 s'⁻¹) :=
  (tendsto_star_col_dotProduct_of_tendsto_resolvent hH hδ hgap hiso hs hs' hμ he he₁).2

/-- **The overlap of an outlier eigenvector with the spikes that create the outlier**
(Benaych-Georges–Nadakuditi, Theorem 2.2). Let the
eigenvalues of the Hermitian matrices `H k` eventually have distance at least `δ > 0` from `ρ₀`, let
`Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at every real `x` in a neighbourhood of `ρ₀`, and let `s` have
derivative `s' ≠ 0` at `ρ₀`. Let `e k` be unit eigenvectors of `H k + U Θ Uᴴ`, `Θ = diagonal θ`, for
eigenvalues that tend to `ρ₀`. Then the sum of the squared overlaps of `e k` with the
columns `i` of `U k` such that `1 + θ i * s ρ₀ = 0` tends to `s ρ₀ ^ 2 / s'`. These indices `i`
share one value of `θ i`; if it is attained once, then this is the limit of a single squared
overlap. -/
theorem tendsto_sum_norm_star_col_dotProduct_sq_of_tendsto_resolvent (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ₀ : 𝕜)‖) (hiso : ∀ᶠ x : ℝ in 𝓝 ρ₀,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hs : HasDerivAt s s' ρ₀) (hs' : s' ≠ 0) (hμ : Tendsto μ l (𝓝 ρ₀))
    (he : ∀ᶠ k in l,
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) *ᵥ e k = (μ k : 𝕜) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ∑ i with 1 + θ i * s ρ₀ = 0, ‖star ((U k).col i) ⬝ᵥ e k‖ ^ 2) l
      (𝓝 (s ρ₀ ^ 2 / s')) := by
  have h₀ : Tendsto (fun k ↦ ∑ i with ¬1 + θ i * s ρ₀ = 0,
      θ i ^ 2 * ‖star ((U k).col i) ⬝ᵥ e k‖ ^ 2) l (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ.filter fun i ↦ ¬1 + θ i * s ρ₀ = 0) fun i hi ↦
      (tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_resolvent hH hδ hgap hiso hs hs' hμ he
        he₁ ((Finset.mem_filter_univ i).1 hi)).const_mul (θ i ^ 2)
    simpa only [mul_zero, Finset.sum_const_zero] using h
  refine (((tendsto_sum_sq_mul_norm_star_col_dotProduct_sq_of_tendsto_resolvent hH hδ hgap hiso hs
    hs' hμ he he₁).sub h₀).const_mul (s ρ₀ ^ 2)).congr (fun k ↦ ?_) |>.trans_eq
      (by rw [sub_zero, div_eq_mul_inv])
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i ↦ 1 + θ i * s ρ₀ = 0), add_sub_cancel_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  -- At these indices `(s ρ₀ * θ i) ^ 2 = 1`.
  have hsq : s ρ₀ ^ 2 * θ i ^ 2 = 1 := by
    linear_combination (θ i * s ρ₀ - 1) * (Finset.mem_filter_univ i).1 hi
  rw [← mul_assoc, hsq, one_mul]

end TauCeti
