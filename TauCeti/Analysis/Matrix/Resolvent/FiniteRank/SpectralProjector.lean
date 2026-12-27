/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvalues
import TauCeti.Analysis.Matrix.Resolvent.Stability
import TauCeti.LinearAlgebra.Matrix.SecularEquation
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Spectral projectors of finite-rank perturbations at their outliers

Let `B k = H k + U k diag(θ) (U k)ᴴ` be perturbations of a fixed rank of Hermitian matrices whose
compressed resolvents `(U k)ᴴ (H k - x)⁻¹ U k` tend to `s x • 1` for `x` above the edge `b`. This
file computes the limit of the compressions `(U k)ᴴ P U k` of the spectral projectors `P` of `B k`
at an outlier `ρ₀ > b`: the diagonal matrix with entries `1 / (θ i ^ 2 * s' ρ₀)` at the indices `i`
whose secular equation `1 + θ i * s x = 0` is solved by `ρ₀`, and `0` at the others.

The proof uses no contour integral. Since `(B k - ρ₀) P` is small, the compression of `P` solves two
linear equations up to small errors, whose limit determines it.

## Main results

* `TauCeti.tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le`: the limit when
  the eigenvalues in a neighbourhood of `ρ₀` tend to `ρ₀`.
* `TauCeti.tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent`: the limit on a compact
  neighbourhood isolating `ρ₀` from the other outliers.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
-/

public section

noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Matrix.IsHermitian

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {A B : Matrix n n 𝕜}

/-- A bound for a function at the eigenvalues in `Ω` bounds the norm of the corresponding part of
the functional calculus. -/
private theorem l2_opNorm_cfc_indicator_le (hB : B.IsHermitian) {Ω : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ j, hB.eigenvalues j ∈ Ω → |f (hB.eigenvalues j)| ≤ c) :
    ‖cfc (Ω.indicator f) B‖ ≤ c := by
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  refine norm_cfc_le hc fun x hx ↦ ?_
  rw [hB.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  by_cases hj : hB.eigenvalues j ∈ Ω
  · rw [Set.indicator_of_mem hj]
    exact h j hj
  · rwa [Set.indicator_of_notMem hj, norm_zero]

/-- The shift of a Hermitian matrix by a real number, as a function of the matrix. -/
private theorem sub_smul_one_eq_cfc (hB : B.IsHermitian) (ρ : ℝ) :
    B - (ρ : 𝕜) • 1 = cfc (fun x ↦ x - ρ) B := by
  rw [cfc_sub (fun x ↦ x) (fun _ ↦ ρ) B, cfc_id' ℝ B hB.isSelfAdjoint,
    cfc_const ρ B hB.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- The spectral projector on `Ω` commutes with a shift of the matrix, and their product is the
function `x ↦ x - ρ` cut off outside `Ω`. -/
private theorem cfc_indicator_one_mul_sub_smul_one (hB : B.IsHermitian) (Ω : Set ℝ) (ρ : ℝ) :
    cfc (Ω.indicator 1) B * (B - (ρ : 𝕜) • 1) = cfc (Ω.indicator fun x ↦ x - ρ) B ∧
      (B - (ρ : 𝕜) • 1) * cfc (Ω.indicator 1) B = cfc (Ω.indicator fun x ↦ x - ρ) B := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ B) := B.finite_real_spectrum.continuousOn f
  rw [hB.sub_smul_one_eq_cfc, ← _root_.cfc_mul _ _ B (hc _) (hc _),
    ← _root_.cfc_mul _ _ B (hc _) (hc _)]
  constructor <;> congr 1 <;> ext x <;> by_cases hx : x ∈ Ω <;> simp [hx]

/-- The complementary spectral projector is a multiple of the shift of the matrix by a point `ρ` of
`Ω`. -/
private theorem one_sub_cfc_indicator_one (hB : B.IsHermitian) {Ω : Set ℝ} {ρ : ℝ} (hρ : ρ ∈ Ω) :
    1 - cfc (Ω.indicator 1) B =
      cfc (Ωᶜ.indicator fun x ↦ (x - ρ)⁻¹) B * (B - (ρ : 𝕜) • 1) := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ B) := B.finite_real_spectrum.continuousOn f
  rw [hB.sub_smul_one_eq_cfc, ← _root_.cfc_mul _ _ B (hc _) (hc _), ← cfc_one ℝ B hB.isSelfAdjoint,
    ← cfc_sub _ _ B (hc _) (hc _)]
  congr 1
  ext x
  by_cases hx : x ∈ Ω
  · simp [hx]
  · have hne : x - ρ ≠ 0 := sub_ne_zero.2 fun h ↦ hx (h ▸ hρ)
    simp [hx, hne]

end Matrix.IsHermitian

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {κ : Type*} {l : Filter κ} {m : Type*} [Fintype m]
  [DecidableEq m] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
  {H : ∀ k, Matrix (ι k) (ι k) 𝕜} (hH : ∀ k, (H k).IsHermitian) {U : ∀ k, Matrix (ι k) m 𝕜}
  {θ : m → ℝ} {b C ρ₀ s' : ℝ} {s : ℝ → ℝ}

omit [∀ k, DecidableEq (ι k)] in
/-- Matrices with bounded columns, and boundedly many of them, are bounded in operator norm. -/
private theorem exists_eventually_l2_opNorm_le (hU : ∀ᶠ k in l, ∀ i, ∑ a, ‖U k a i‖ ^ 2 ≤ C) :
    ∃ D : ℝ, ∀ᶠ k in l, ‖U k‖ ≤ D := by
  refine ⟨√(Fintype.card m * C), hU.mono fun k hk ↦ Real.le_sqrt_of_sq_le ?_⟩
  refine (l2_opNorm_sq_le_sum_sum_norm_sq _).trans ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun i _ ↦ hk i).trans_eq (by simp)

/-- The compression `Uᴴ X U` is bounded by the bounds of the factors. -/
private theorem l2_opNorm_conjTranspose_mul_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n m 𝕜} {X : Matrix n n 𝕜} {D c : ℝ} (hV : ‖V‖ ≤ D) (hX : ‖X‖ ≤ c) :
    ‖Vᴴ * X * V‖ ≤ D * c * D := by
  have hD := (norm_nonneg _).trans hV
  refine (l2_opNorm_mul _ _).trans (mul_le_mul ((l2_opNorm_mul _ _).trans ?_) hV (norm_nonneg _)
    (mul_nonneg hD ((norm_nonneg _).trans hX)))
  rw [l2_opNorm_conjTranspose]
  exact mul_le_mul hV hX (norm_nonneg _) hD

include hH in
/-- The compressed squares of the resolvents tend to the derivative of the limiting transform at a
real point above the edge. -/
private theorem tendsto_conjTranspose_mul_resolvent_sq_mul {D : ℝ} (hU : ∀ᶠ k in l, ‖U k‖ ≤ D)
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
    (hiso : ∀ x : ℝ, b < x →
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hρ : b < ρ₀) (hs : HasDerivAt s s' ρ₀) :
    Tendsto (fun k ↦ (U k)ᴴ * ((H k - (ρ₀ : 𝕜) • 1)⁻¹ * (H k - (ρ₀ : 𝕜) • 1)⁻¹) * U k) l
      (𝓝 ((s' : 𝕜) • 1)) := by
  set δ := (ρ₀ - b) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hev := hb (ρ₀ - δ) (by simp only [δ]; linarith)
  -- Compare with the difference quotients of the compressed resolvents at the steps `h ↓ 0`.
  refine tendsto_of_eventually_dist_le (l := 𝓝[>] (0 : ℝ))
    (F := fun h k ↦ ((h⁻¹ : ℝ) : 𝕜) • ((U k)ᴴ * (H k - ((ρ₀ + h : ℝ) : 𝕜) • 1)⁻¹ * U k -
      (U k)ᴴ * (H k - (ρ₀ : 𝕜) • 1)⁻¹ * U k))
    (L := fun h ↦ ((h⁻¹ : ℝ) : 𝕜) • ((s (ρ₀ + h) : 𝕜) • 1 - (s ρ₀ : 𝕜) • 1))
    (u := fun h ↦ D * (h / (δ * δ) * δ⁻¹) * D) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact ((hiso _ (by linarith)).sub (hiso _ hρ)).const_smul _
  · have h1 := (RCLike.continuous_ofReal (K := 𝕜)).tendsto s' |>.comp hs.tendsto_slope_zero_right
    refine (h1.smul_const (1 : Matrix m m 𝕜)).congr fun h ↦ ?_
    rw [← sub_smul, smul_smul, Function.comp_apply, smul_eq_mul]
    push_cast
    rfl
  · have hc : Continuous fun h : ℝ ↦ D * (h / (δ * δ) * δ⁻¹) * D := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    filter_upwards [hpos.prod_mk (hU.and hev)] with ⟨h, k⟩ ⟨hh, hUk, hk⟩
    have hgap {y : ℝ} (hy : ρ₀ ≤ y) (j : ι k) : δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (y : 𝕜)‖ := by
      rw [← RCLike.ofReal_sub, RCLike.norm_ofReal, abs_sub_comm]
      exact (by linarith [hk j] : δ ≤ y - (hH k).eigenvalues j).trans (le_abs_self _)
    have hunit {y : ℝ} (hy : ρ₀ ≤ y) : IsUnit (H k - (y : 𝕜) • 1) :=
      isUnit_sub_smul_one_of_notMem_spectrum
        ((hH k).notMem_spectrum_of_forall_le_norm_sub hδ (hgap hy))
    have hρh : ρ₀ ≤ ρ₀ + h := by linarith
    have hres := inv_sub_smul_one_sub_inv_sub_smul_one_eq
      (iff_of_true (hunit hρh) (hunit le_rfl))
    have hnorm := (hH k).norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_div hδ hδ (hgap hρh)
      (hgap le_rfl)
    have hh' : ((ρ₀ + h : ℝ) : 𝕜) - ρ₀ = (h : 𝕜) := by push_cast; ring
    rw [hh'] at hres hnorm
    rw [RCLike.norm_ofReal, abs_of_pos hh] at hnorm
    set R := (H k - (ρ₀ : 𝕜) • 1)⁻¹
    set R' := (H k - ((ρ₀ + h : ℝ) : 𝕜) • 1)⁻¹
    have hdiff : (U k)ᴴ * (R * R) * U k - ((h⁻¹ : ℝ) : 𝕜) • ((U k)ᴴ * R' * U k - (U k)ᴴ * R * U k) =
        -((U k)ᴴ * ((R' - R) * R) * U k) := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hres, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        ← RCLike.ofReal_mul, inv_mul_cancel₀ hh.ne', RCLike.ofReal_one, one_smul, ← hres]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [dist_eq_norm, hdiff, norm_neg]
    refine l2_opNorm_conjTranspose_mul_mul_le hUk ((l2_opNorm_mul _ _).trans ?_)
    gcongr
    exact (hH k).l2_opNorm_inv_sub_smul_one_le_inv hδ (hgap le_rfl)

/-- The two projector equations. Let `R` be the inverse of `A - ρ` and `B = A + U Θ Uᴴ`, and let
`P` commute with `B - ρ` and `1 - P = G (B - ρ)`. -/
private theorem projector_equations {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} {ρ : 𝕜} {U : Matrix n m 𝕜} {Θ : Matrix m m 𝕜}
    {R P G : Matrix n n 𝕜} (h₁ : (A - ρ • 1) * R = 1) (h₂ : R * (A - ρ • 1) = 1)
    (hG : 1 - P = G * (A + U * Θ * Uᴴ - ρ • 1)) :
    (1 + Uᴴ * R * U * Θ) * (Uᴴ * P * U) = Uᴴ * R * ((A + U * Θ * Uᴴ - ρ • 1) * P) * U ∧
    Uᴴ * P * U * Θ * (Uᴴ * (R * R) * U) + Uᴴ * R * U - Uᴴ * G * U * (1 + Θ * (Uᴴ * R * U)) =
      Uᴴ * (P * (A + U * Θ * Uᴴ - ρ • 1)) * (R * R) * U := by
  have hP : P = 1 - G * (A + U * Θ * Uᴴ - ρ • 1) := by rw [← hG, sub_sub_cancel]
  rw [add_sub_right_comm] at hP ⊢
  generalize A - ρ • 1 = D at h₁ h₂ hP ⊢
  have h₁' (X : Matrix n m 𝕜) : D * (R * X) = X := by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have h₂' (X : Matrix n m 𝕜) : R * (D * X) = X := by rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  constructor
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc, h₂']
  · have hPR : P * (R * U) = R * U - G * (U + U * (Θ * (Uᴴ * (R * U)))) := by
      rw [hP]
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.add_mul, h₁']
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc, h₁', hPR,
      Matrix.mul_sub]
    abel

/-- In the two projector equations of `projector_equations`, the compressed resolvent `M` and its
square `M₂` may be replaced by their scalar limits. -/
private theorem tendsto_zero_of_projector_equations {Q M M₂ T E₁ E₂ : κ → Matrix m m 𝕜}
    {Θ : Matrix m m 𝕜} {σ D D' : ℝ} (hQ : ∀ᶠ k in l, ‖Q k‖ ≤ D) (hT : ∀ᶠ k in l, ‖T k‖ ≤ D')
    (hM : Tendsto M l (𝓝 ((σ : 𝕜) • 1))) (hM₂ : Tendsto M₂ l (𝓝 ((s' : 𝕜) • 1)))
    (hE₁ : Tendsto E₁ l (𝓝 0)) (hE₂ : Tendsto E₂ l (𝓝 0))
    (h₁ : ∀ᶠ k in l, (1 + M k * Θ) * Q k = E₁ k)
    (h₂ : ∀ᶠ k in l, Q k * Θ * M₂ k + M k - T k * (1 + Θ * M k) = E₂ k) :
    Tendsto (fun k ↦ (1 + (σ : 𝕜) • Θ) * Q k) l (𝓝 0) ∧
      Tendsto (fun k ↦ (s' : 𝕜) • (Q k * Θ) + (σ : 𝕜) • 1 - T k * (1 + (σ : 𝕜) • Θ)) l (𝓝 0) := by
  have hQb : IsBoundedUnder (· ≤ ·) l (norm ∘ Q) := ⟨D, hQ⟩
  have hTb : IsBoundedUnder (· ≤ ·) l (norm ∘ T) := ⟨D', hT⟩
  have hM₀ : Tendsto (fun k ↦ M k - (σ : 𝕜) • 1) l (𝓝 0) := by
    simpa using hM.sub_const ((σ : 𝕜) • 1)
  have hM₂₀ : Tendsto (fun k ↦ M₂ k - (s' : 𝕜) • 1) l (𝓝 0) := by
    simpa using hM₂.sub_const ((s' : 𝕜) • 1)
  constructor
  · have h := hE₁.sub ((by simpa using hM₀.mul_const Θ :
      Tendsto (fun k ↦ (M k - (σ : 𝕜) • 1) * Θ) l (𝓝 0)).zero_mul_isBoundedUnder_le hQb)
    rw [sub_zero] at h
    refine h.congr' (h₁.mono fun k hk ↦ ?_)
    rw [← hk]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
    abel
  · have h := ((hE₂.sub (isBoundedUnder_le_mul_tendsto_zero hQb (by simpa using hM₂₀.const_mul Θ :
      Tendsto (fun k ↦ Θ * (M₂ k - (s' : 𝕜) • 1)) l (𝓝 0)))).sub hM₀).add
        (isBoundedUnder_le_mul_tendsto_zero hTb (by simpa using hM₀.const_mul Θ :
          Tendsto (fun k ↦ Θ * (M k - (σ : 𝕜) • 1)) l (𝓝 0)))
    rw [sub_zero, sub_zero, add_zero] at h
    refine h.congr' (h₂.mono fun k hk ↦ ?_)
    rw [← hk]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
    abel

/-- The entries of matrices `Q` that satisfy the two limiting projector equations: the rows with
`1 + θ i * σ ≠ 0` tend to zero, and the columns with `1 + θ j * σ = 0` converge after scaling. -/
private theorem tendsto_apply_of_projector_equations {Q T : κ → Matrix m m 𝕜} {σ : ℝ}
    (h₁ : Tendsto (fun k ↦ (1 + (σ : 𝕜) • diagonal fun i ↦ (θ i : 𝕜)) * Q k) l (𝓝 0))
    (h₂ : Tendsto (fun k ↦ (s' : 𝕜) • (Q k * diagonal fun i ↦ (θ i : 𝕜)) + (σ : 𝕜) • 1 -
      T k * (1 + (σ : 𝕜) • diagonal fun i ↦ (θ i : 𝕜))) l (𝓝 0)) (i j : m) :
    (1 + θ i * σ ≠ 0 → Tendsto (fun k ↦ Q k i j) l (𝓝 0)) ∧
      (1 + θ j * σ = 0 → Tendsto (fun k ↦ (s' : 𝕜) * (Q k i j * θ j)) l
        (𝓝 (-((σ : 𝕜) * (1 : Matrix m m 𝕜) i j)))) := by
  have hσ (i : m) : 1 + (σ : 𝕜) * θ i = ((1 + θ i * σ : ℝ) : 𝕜) := by push_cast; ring
  refine ⟨fun hi ↦ ?_, fun hj ↦ ?_⟩
  · have h := ((h₁.apply_nhds i).apply_nhds j).const_mul ((1 + θ i * σ : ℝ) : 𝕜)⁻¹
    rw [Matrix.zero_apply, mul_zero] at h
    refine h.congr fun k ↦ ?_
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
      diagonal_mul, smul_eq_mul, ← mul_assoc, ← one_add_mul, hσ,
      inv_mul_cancel_left₀ (RCLike.ofReal_ne_zero.2 hi)]
  · have h := ((h₂.apply_nhds i).apply_nhds j).sub_const ((σ : 𝕜) * (1 : Matrix m m 𝕜) i j)
    rw [Matrix.zero_apply, zero_sub] at h
    have hz := hσ j
    rw [hj, RCLike.ofReal_zero] at hz
    refine h.congr fun k ↦ ?_
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, mul_diagonal,
      smul_eq_mul, smul_eq_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply,
      Matrix.smul_apply, mul_diagonal, smul_eq_mul]
    linear_combination -T k i j * hz

/-- The limit of matrices `Q` of a fixed size that satisfy the two projector equations of
`projector_equations` up to errors tending to `0`. -/
private theorem tendsto_of_projector_equations {Q M M₂ T E₁ E₂ : κ → Matrix m m 𝕜} {σ D D' : ℝ}
    (hQ : ∀ᶠ k in l, ‖Q k‖ ≤ D) (hT : ∀ᶠ k in l, ‖T k‖ ≤ D') (hQh : ∀ k, (Q k).IsHermitian)
    (hM : Tendsto M l (𝓝 ((σ : 𝕜) • 1))) (hM₂ : Tendsto M₂ l (𝓝 ((s' : 𝕜) • 1)))
    (hE₁ : Tendsto E₁ l (𝓝 0)) (hE₂ : Tendsto E₂ l (𝓝 0))
    (h₁ : ∀ᶠ k in l, (1 + M k * diagonal (fun i ↦ (θ i : 𝕜))) * Q k = E₁ k)
    (h₂ : ∀ᶠ k in l, Q k * diagonal (fun i ↦ (θ i : 𝕜)) * M₂ k + M k -
      T k * (1 + diagonal (fun i ↦ (θ i : 𝕜)) * M k) = E₂ k) :
    Tendsto Q l (𝓝 (diagonal fun i ↦
      if 1 + θ i * σ = 0 then (((θ i ^ 2 * s')⁻¹ : ℝ) : 𝕜) else 0)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨h₁', h₂'⟩ := tendsto_zero_of_projector_equations hQ hT hM hM₂ hE₁ hE₂ h₁ h₂
  have hrow (i j : m) := (tendsto_apply_of_projector_equations h₁' h₂' i j).1
  have hcol (i j : m) := (tendsto_apply_of_projector_equations h₁' h₂' i j).2
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  by_cases hi : 1 + θ i * σ = 0
  · by_cases hj : 1 + θ j * σ = 0
    · have hθ (i : m) (hi : 1 + θ i * σ = 0) : θ i ≠ 0 := by
        rintro h
        simp [h] at hi
      have hs' : s' ≠ 0 := by
        rintro rfl
        have h0 := hcol i i hi
        simp only [RCLike.ofReal_zero, zero_mul, one_apply_eq, mul_one] at h0
        have hσ0 := tendsto_nhds_unique h0 tendsto_const_nhds
        rw [neg_eq_zero, RCLike.ofReal_eq_zero] at hσ0
        simp [hσ0] at hi
      have hne : (s' : 𝕜) * θ j ≠ 0 :=
        mul_ne_zero (RCLike.ofReal_ne_zero.2 hs') (RCLike.ofReal_ne_zero.2 (hθ j hj))
      have h := (hcol i j hj).const_mul ((s' : 𝕜) * θ j)⁻¹
      refine (h.congr fun k ↦ ?_).trans_eq ?_
      · rw [mul_comm (Q k i j), ← mul_assoc (s' : 𝕜), inv_mul_cancel_left₀ hne]
      · rcases eq_or_ne i j with rfl | hij
        · rw [diagonal_apply_eq, ite_eq_left hi, one_apply_eq, mul_one, ← RCLike.ofReal_neg,
            ← RCLike.ofReal_mul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
          congr 2
          have h1 := hθ i hi
          field_simp
          linear_combination -hi
        · rw [diagonal_apply_ne _ hij, one_apply_ne hij, mul_zero, neg_zero, mul_zero]
    · have hij : i ≠ j := by rintro rfl; exact hj hi
      rw [diagonal_apply_ne _ hij]
      simpa only [(hQh _).apply, star_zero] using (hrow j i hj).star
  · convert hrow i j hi
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq, ite_eq_right hi]
    · rw [diagonal_apply_ne _ hij]

variable (hB : ∀ k, (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ).IsHermitian)
  (hU : ∀ᶠ k in l, ∀ i, ∑ a, ‖U k a i‖ ^ 2 ≤ C)
  (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
  (hiso : ∀ x : ℝ, b < x →
    Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))

include hH hU hb hiso

omit hH hU hb hiso in
/-- Compressions of matrices whose norms tend to zero tend to zero. -/
private theorem tendsto_conjTranspose_mul_mul_zero {D : ℝ} (hUD : ∀ᶠ k in l, ‖U k‖ ≤ D)
    {X : ∀ k, Matrix (ι k) (ι k) 𝕜} (hX : Tendsto (fun k ↦ ‖X k‖) l (𝓝 0)) :
    Tendsto (fun k ↦ (U k)ᴴ * X k * U k) l (𝓝 0) := by
  exact squeeze_zero_norm' (hUD.mono fun k hk ↦ l2_opNorm_conjTranspose_mul_mul_le hk le_rfl)
    (by simpa using (hX.const_mul D).mul_const D)

omit hH hU hb hiso in
/-- Cutting off a function that is small at the eigenvalues in `Ω` gives a small matrix. -/
private theorem tendsto_l2_opNorm_cfc_indicator {Ω : Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ ε, 0 < ε → ∀ᶠ k in l, ∀ j, (hB k).eigenvalues j ∈ Ω →
      |f ((hB k).eigenvalues j)| ≤ ε) :
    Tendsto (fun k ↦ ‖cfc (Ω.indicator f)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ)‖) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ (hf _ (half_pos hε)).mono fun k hk ↦ ?_
  rw [dist_zero_right, norm_norm]
  exact ((hB k).l2_opNorm_cfc_indicator_le (half_pos hε).le hk).trans_lt (half_lt_self hε)

/-- The compressed spectral projector at an outlier: the case `f = 1` of
`TauCeti.tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le`. -/
private theorem tendsto_conjTranspose_mul_cfc_indicator_one_mul (hρ : b < ρ₀)
    (hs : HasDerivAt s s' ρ₀) {Ω : Set ℝ} (hΩ : Ω ∈ 𝓝 ρ₀)
    (hev : ∀ ε, 0 < ε → ∀ᶠ k in l, ∀ j, (hB k).eigenvalues j ∈ Ω →
      |(hB k).eigenvalues j - ρ₀| ≤ ε) :
    Tendsto (fun k ↦ (U k)ᴴ * cfc (Ω.indicator 1)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k) l
      (𝓝 (diagonal fun i ↦
        if 1 + θ i * s ρ₀ = 0 then (((θ i ^ 2 * s')⁻¹ : ℝ) : 𝕜) else 0)) := by
  obtain ⟨D, hUD⟩ := exists_eventually_l2_opNorm_le hU
  obtain ⟨g, hg, hgΩ⟩ := Metric.mem_nhds_iff.1 hΩ
  set δ := (ρ₀ - b) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  -- The resolvents of `H k` at `ρ₀` are bounded by `δ⁻¹`.
  have hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ₀ : 𝕜)‖ := by
    filter_upwards [hb (ρ₀ - δ) (by simp only [δ]; linarith)] with k hk j
    rw [← RCLike.ofReal_sub, RCLike.norm_ofReal, abs_sub_comm]
    exact (by linarith [hk j] : δ ≤ ρ₀ - (hH k).eigenvalues j).trans (le_abs_self _)
  have hR : ∀ᶠ k in l, ‖(H k - (ρ₀ : 𝕜) • 1)⁻¹‖ ≤ δ⁻¹ :=
    hgap.mono fun k hk ↦ (hH k).l2_opNorm_inv_sub_smul_one_le_inv hδ hk
  -- The product of the projector and `B k - ρ₀` tends to `0` in norm.
  have hΔ := tendsto_l2_opNorm_cfc_indicator (f := fun x ↦ x - ρ₀) hB hev
  refine tendsto_of_projector_equations (M := fun k ↦ (U k)ᴴ * (H k - (ρ₀ : 𝕜) • 1)⁻¹ * U k)
    (T := fun k ↦ (U k)ᴴ * cfc (Ωᶜ.indicator fun x ↦ (x - ρ₀)⁻¹)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k)
    (D := D * 1 * D) (D' := D * g⁻¹ * D) ?_ ?_ (fun k ↦ ?_) (hiso ρ₀ hρ)
    (tendsto_conjTranspose_mul_resolvent_sq_mul hH hUD hb hiso hρ hs)
    (tendsto_conjTranspose_mul_mul_zero hUD (X := fun k ↦ (H k - (ρ₀ : 𝕜) • 1)⁻¹ *
      cfc (Ω.indicator fun x ↦ x - ρ₀) (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ))
      (squeeze_zero' (.of_forall fun k ↦ norm_nonneg _)
        (hR.mono fun k hk ↦ norm_mul_le_of_le hk le_rfl) (by simpa using hΔ.const_mul δ⁻¹)))
    (tendsto_conjTranspose_mul_mul_zero hUD (X := fun k ↦ cfc (Ω.indicator fun x ↦ x - ρ₀)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) *
        ((H k - (ρ₀ : 𝕜) • 1)⁻¹ * (H k - (ρ₀ : 𝕜) • 1)⁻¹))
      (squeeze_zero' (.of_forall fun k ↦ norm_nonneg _)
        (hR.mono fun k hk ↦ norm_mul_le_of_le le_rfl (norm_mul_le_of_le hk hk))
        (by simpa using hΔ.mul_const (δ⁻¹ * δ⁻¹)))) ?_ ?_
  · exact hUD.mono fun k hk ↦ l2_opNorm_conjTranspose_mul_mul_le hk
      ((hB k).l2_opNorm_cfc_indicator_le zero_le_one fun j _ ↦ by simp)
  · refine hUD.mono fun k hk ↦ l2_opNorm_conjTranspose_mul_mul_le hk
      ((hB k).l2_opNorm_cfc_indicator_le (inv_nonneg.2 hg.le) fun j hj ↦ ?_)
    rw [abs_inv]
    refine inv_anti₀ hg (not_lt.1 fun h ↦ hj (hgΩ ?_))
    rwa [Metric.mem_ball, Real.dist_eq]
  · exact isHermitian_conjTranspose_mul_mul _ (cfc_predicate _ _)
  all_goals
    filter_upwards [hgap] with k hk
    have hunit := (isUnit_iff_isUnit_det _).1 (isUnit_sub_smul_one_of_notMem_spectrum
      ((hH k).notMem_spectrum_of_forall_le_norm_sub hδ hk))
    have hcomm := (hB k).cfc_indicator_one_mul_sub_smul_one (𝕜 := 𝕜) Ω ρ₀
    have heq := projector_equations (mul_nonsing_inv _ hunit) (nonsing_inv_mul _ hunit)
      ((hB k).one_sub_cfc_indicator_one (mem_of_mem_nhds hΩ))
    rw [hcomm.1, hcomm.2] at heq
  · simpa only [Matrix.mul_assoc] using heq.1
  · simpa only [Matrix.mul_assoc] using heq.2

/-- **The compressed spectral projector at an outlier** (Benaych-Georges–Nadakuditi, Theorem 2.2).
Let the eigenvalues of the Hermitian matrices `H k` eventually lie below every `y > b`, let the
columns of `U k` be bounded, let `Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at every real `x > b`, and let
`s` have derivative `s'` at `ρ₀ > b`. If the eigenvalues of `B k = H k + U Θ Uᴴ`, `Θ = diagonal θ`,
in the neighbourhood `Ω` of `ρ₀` tend to `ρ₀`, and `f` is continuous at `ρ₀`, then
`Uᴴ (1_Ω f)(B k) U` tends to the diagonal matrix with entries `f ρ₀ / (θ i ^ 2 * s')` at the indices
`i` with `1 + θ i * s ρ₀ = 0`, and `0` at the others. For `f = 1` the middle factor is the spectral
projector of `B k` on `Ω`. -/
theorem tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le (hρ : b < ρ₀)
    (hs : HasDerivAt s s' ρ₀) {Ω : Set ℝ} (hΩ : Ω ∈ 𝓝 ρ₀)
    (hev : ∀ ε, 0 < ε → ∀ᶠ k in l, ∀ j, (hB k).eigenvalues j ∈ Ω →
      |(hB k).eigenvalues j - ρ₀| ≤ ε) {f : ℝ → ℝ} (hf : ContinuousAt f ρ₀) :
    Tendsto (fun k ↦ (U k)ᴴ * cfc (Ω.indicator f)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k) l
      (𝓝 (diagonal fun i ↦
        if 1 + θ i * s ρ₀ = 0 then ((f ρ₀ / (θ i ^ 2 * s') : ℝ) : 𝕜) else 0)) := by
  obtain ⟨D, hUD⟩ := exists_eventually_l2_opNorm_le hU
  -- Reduce to the projector: on the eigenvalues in `Ω`, `f` differs little from `f ρ₀`.
  have hP := tendsto_conjTranspose_mul_cfc_indicator_one_mul hH hB hU hb hiso hρ hs hΩ hev
  have hdiff : Tendsto (fun k ↦ (U k)ᴴ * cfc (Ω.indicator fun x ↦ f x - f ρ₀)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k) l (𝓝 0) := by
    refine tendsto_conjTranspose_mul_mul_zero hUD
      (tendsto_l2_opNorm_cfc_indicator hB fun ε hε ↦ ?_)
    obtain ⟨η, hη, hfη⟩ := Metric.continuousAt_iff.1 hf ε hε
    filter_upwards [hev (η / 2) (half_pos hη)] with k hk j hj
    exact (hfη ((hk j hj).trans_lt (half_lt_self hη))).le
  convert (hP.const_smul (f ρ₀ : 𝕜)).add hdiff using 2 with k
  · have hc (f : ℝ → ℝ) : ContinuousOn f
        (spectrum ℝ (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ)) :=
      Matrix.finite_real_spectrum.continuousOn f
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add,
      ← RCLike.real_smul_eq_coe_smul, ← cfc_smul _ _ _ (hc _), ← cfc_add _ _ _ (hc _) (hc _)]
    congr 3
    ext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  · rw [add_zero, ← diagonal_smul]
    congr 1
    ext i
    rw [Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero, ← RCLike.ofReal_mul, div_eq_mul_inv]

/-- **The compressed spectral projector on a window around an outlier** (Benaych-Georges–Nadakuditi,
Theorem 2.2). Let the eigenvalues of the Hermitian matrices `H k` eventually lie below every
`y > b`, let the columns of `U k` be bounded, let `Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at every real
`x > b`, and let `1 + θ i * s x` be negative for `b < x < ρ i` and positive for `x > ρ i`, `x > b`.
Let `s` have derivative `s'` at `ρ₀ > b`, and let `Ω` be a compact neighbourhood of `ρ₀` in
`(b, ∞)` that contains no point `ρ i` other than `ρ₀`. If `f` is continuous at `ρ₀`, then
`Uᴴ (1_Ω f)(H k + U Θ Uᴴ) U`, `Θ = diagonal θ`, tends to the diagonal matrix with entries
`f ρ₀ / (θ i ^ 2 * s')` at the indices `i` with `ρ i = ρ₀`, and `0` at the others. For `f = 1` the
middle factor is the spectral projector on `Ω`. -/
theorem tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent {ρ : m → ℝ}
    (hneg : ∀ i x, b < x → x < ρ i → 1 + θ i * s x < 0)
    (hpos : ∀ i x, b < x → ρ i < x → 0 < 1 + θ i * s x) (hs : HasDerivAt s s' ρ₀) {Ω : Set ℝ}
    (hΩ : Ω ∈ 𝓝 ρ₀) (hΩc : IsCompact Ω) (hΩb : ∀ x ∈ Ω, b < x) (hΩρ : ∀ i, ρ i ∈ Ω → ρ i = ρ₀)
    {f : ℝ → ℝ} (hf : ContinuousAt f ρ₀) :
    Tendsto (fun k ↦ (U k)ᴴ * cfc (Ω.indicator f)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k) l
      (𝓝 (diagonal fun i ↦ if ρ i = ρ₀ then ((f ρ₀ / (θ i ^ 2 * s') : ℝ) : 𝕜) else 0)) := by
  have hB (k : κ) : (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ).IsHermitian :=
    (hH k).add (isHermitian_mul_mul_conjTranspose _
      (isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ RCLike.conj_ofReal _)))
  have hρ₀ : b < ρ₀ := hΩb _ (mem_of_mem_nhds hΩ)
  have hiff (i : m) : 1 + θ i * s ρ₀ = 0 ↔ ρ i = ρ₀ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_trichotomy (ρ i) ρ₀ with hlt | heq | hlt
      · exact absurd h (hpos i ρ₀ hρ₀ hlt).ne'
      · exact heq
      · exact absurd h (hneg i ρ₀ hρ₀ hlt).ne
    · have hc : ContinuousAt (fun x ↦ 1 + θ i * s x) ρ₀ :=
        (hs.continuousAt.const_mul (θ i)).const_add 1
      refine le_antisymm ?_ ?_
      · refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio ρ₀))) ?_
        filter_upwards [Ioo_mem_nhdsLT hρ₀] with x hx
        exact (hneg i x hx.1 (hx.2.trans_eq h.symm)).le
      · refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi ρ₀))) ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hpos i x (hρ₀.trans hx) (h.trans_lt hx)).le
  simp_rw [← hiff]
  refine tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le hH hB hU hb hiso
    hρ₀ hs hΩ (fun ε hε ↦ ?_) hf
  -- The part of `Ω` away from `ρ₀` is a compact set without outliers.
  filter_upwards [eventually_forall_eigenvalues_notMem_of_tendsto_resolvent hH hB hb hiso hneg hpos
    (hΩc.diff (Metric.isOpen_ball (x := ρ₀) (ε := ε))) (fun x hx ↦ hΩb x hx.1) fun i hi ↦
      hi.2 (by rw [hΩρ i hi.1]; exact Metric.mem_ball_self hε)] with k hk j hj
  by_contra! hlt
  exact hk j ⟨hj, fun h ↦ hlt.not_gt (by rwa [Metric.mem_ball, Real.dist_eq] at h)⟩

end TauCeti
