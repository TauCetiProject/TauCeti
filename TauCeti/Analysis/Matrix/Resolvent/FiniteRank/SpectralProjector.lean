/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.Eigenvalues.SpectralProjector
import TauCeti.Analysis.Matrix.L2OpNorm.Compression
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvalues
import TauCeti.Analysis.Matrix.Resolvent.Stability
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.SecularEquation

/-!
# Spectral projectors of finite-rank perturbations at their outliers

Let `B k = H k + U k diag(θ) (U k)ᴴ`, where the `U k` are bounded with a fixed number of columns,
the eigenvalues of the Hermitian matrices `H k` eventually lie below every `y > b`, and the
compressed resolvents `(U k)ᴴ (H k - x)⁻¹ U k` tend to `s x • 1` for `x > b`. This file computes the
limit of the compressions `(U k)ᴴ P U k` of the spectral projectors `P` of `B k` at an outlier
`ρ₀ > b` where `s` is differentiable: the diagonal matrix with entries `1 / (θ i ^ 2 * s' ρ₀)` at
the indices `i` whose secular equation `1 + θ i * s x = 0` is solved by `ρ₀`, and `0` at the others.

The proof uses no contour integral. Since `(B k - ρ₀) P` is small, the compression of `P` solves two
linear equations up to small errors. By compactness it tends to the unique solution in the limit.

## Main results

* `TauCeti.tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le`: the limit when
  the eigenvalues of `B k` near `ρ₀` tend to `ρ₀` and the compressed resolvents converge near `ρ₀`.
  Here `ρ₀` need not lie above the spectra of `H k`, but only stay away from them.
* `TauCeti.tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent`: the limit on a closed
  neighbourhood isolating `ρ₀` from the other outliers, under the sign conditions on the secular
  functions `1 + θ i * s x` that locate the outliers.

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
  {θ : m → ℝ} {b C δ ρ₀ s' : ℝ} {s : ℝ → ℝ}

/-- The two projector equations. Let `R` be the inverse of `A - ρ`, let `B = A + U Θ Uᴴ`, and let
`1 - P = G (B - ρ)`. The equations relate the compressions `Uᴴ P U` and `Uᴴ G U` to those of `R` and
`R²`, with error terms that contain `(B - ρ) P` and `P (B - ρ)`. -/
private theorem projector_equations {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
    {ρ : 𝕜} {U : Matrix n m 𝕜} {Θ : Matrix m m 𝕜} {R P G : Matrix n n 𝕜} (h₁ : (A - ρ • 1) * R = 1)
    (hG : 1 - P = G * (A + U * Θ * Uᴴ - ρ • 1)) :
    (1 + Uᴴ * R * U * Θ) * (Uᴴ * P * U) = Uᴴ * R * ((A + U * Θ * Uᴴ - ρ • 1) * P) * U ∧
    Uᴴ * P * U * Θ * (Uᴴ * (R * R) * U) + Uᴴ * R * U - Uᴴ * G * U * (1 + Θ * (Uᴴ * R * U)) =
      Uᴴ * (P * (A + U * Θ * Uᴴ - ρ • 1)) * (R * R) * U := by
  have hP : P = 1 - G * (A + U * Θ * Uᴴ - ρ • 1) := by rw [← hG, sub_sub_cancel]
  rw [add_sub_right_comm] at hP ⊢
  generalize A - ρ • 1 = D at h₁ hP ⊢
  have h₂ : R * D = 1 := mul_eq_one_comm.mp h₁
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

/-- The two projector equations of `projector_equations` without the error terms, and with the
compressions `Uᴴ R U` and `Uᴴ R² U` of the resolvent and of its square replaced by multiples of the
identity, determine the compressed projector `Q = Uᴴ P U`, if it is Hermitian. -/
private theorem eq_diagonal_of_projector_equations {Q T : Matrix m m 𝕜} {σ : ℝ}
    (hQ : Q.IsHermitian) (h₁ : (1 + (σ : 𝕜) • 1 * diagonal fun i ↦ (θ i : 𝕜)) * Q = 0)
    (h₂ : Q * (diagonal fun i ↦ (θ i : 𝕜)) * (s' : 𝕜) • 1 + (σ : 𝕜) • 1 -
      T * (1 + (diagonal fun i ↦ (θ i : 𝕜)) * (σ : 𝕜) • 1) = 0) :
    Q = diagonal fun i ↦ if 1 + θ i * σ = 0 then (((θ i ^ 2 * s')⁻¹ : ℝ) : 𝕜) else 0 := by
  have hrow (i j : m) (hi : 1 + θ i * σ ≠ 0) : Q i j = 0 := by
    have h := congrFun₂ h₁ i j
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, diagonal_mul, smul_eq_mul, Matrix.zero_apply] at h
    exact (mul_eq_zero.1 (by linear_combination h : (1 + θ i * σ : 𝕜) * Q i j = 0)).resolve_left
      (by exact_mod_cast hi)
  have hcol (i j : m) (hj : 1 + θ j * σ = 0) : Q i j * (θ j ^ 2 * s') = (1 : Matrix m m 𝕜) i j := by
    have hj' : (1 + θ j * σ : 𝕜) = 0 := by exact_mod_cast hj
    have h := congrFun₂ h₂ i j
    simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, mul_diagonal, smul_eq_mul, Matrix.zero_apply] at h
    linear_combination θ j * h + (T i j * θ j - (1 : Matrix m m 𝕜) i j) * hj'
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [diagonal_apply_eq]
    split_ifs with hi
    · have h := hcol i i hi
      rw [one_apply_eq] at h
      rw [eq_inv_of_mul_eq_one_left h, RCLike.ofReal_inv, RCLike.ofReal_mul, RCLike.ofReal_pow]
    · exact hrow i i hi
  · rw [diagonal_apply_ne _ hij]
    by_cases hj : 1 + θ j * σ = 0
    · have h := hcol j j hj
      rw [one_apply_eq] at h
      exact (mul_eq_zero.1 ((hcol i j hj).trans (one_apply_ne hij))).resolve_right
        (right_ne_zero_of_mul_eq_one h)
    · rw [← hQ.apply, hrow j i hj, star_zero]

/-- The limit of bounded Hermitian matrices `Q` of a fixed size that satisfy the two projector
equations of `projector_equations` up to errors tending to `0`, with a bounded matrix `T` in place
of `Uᴴ G U` and coefficients `M` and `M₂` that tend to multiples of the identity. -/
private theorem tendsto_of_projector_equations {Q M M₂ T E₁ E₂ : κ → Matrix m m 𝕜} {σ D D' : ℝ}
    (hQ : ∀ᶠ k in l, ‖Q k‖ ≤ D) (hT : ∀ᶠ k in l, ‖T k‖ ≤ D') (hQh : ∀ k, (Q k).IsHermitian)
    (hM : Tendsto M l (𝓝 ((σ : 𝕜) • 1))) (hM₂ : Tendsto M₂ l (𝓝 ((s' : 𝕜) • 1)))
    (hE₁ : Tendsto E₁ l (𝓝 0)) (hE₂ : Tendsto E₂ l (𝓝 0))
    (h₁ : ∀ᶠ k in l, (1 + M k * diagonal (fun i ↦ (θ i : 𝕜))) * Q k = E₁ k)
    (h₂ : ∀ᶠ k in l, Q k * diagonal (fun i ↦ (θ i : 𝕜)) * M₂ k + M k -
      T k * (1 + diagonal (fun i ↦ (θ i : 𝕜)) * M k) = E₂ k) :
    Tendsto Q l (𝓝 (diagonal fun i ↦
      if 1 + θ i * σ = 0 then (((θ i ^ 2 * s')⁻¹ : ℝ) : 𝕜) else 0)) := by
  have : ProperSpace (Matrix m m 𝕜) := FiniteDimensional.proper_rclike 𝕜 _
  -- Along an ultrafilter the bounded matrices `Q k` and `T k` converge, and the limits satisfy the
  -- equations without error terms.
  refine (tendsto_iff_ultrafilter _ _ _).2 fun u hu ↦ ?_
  have hlim {X : κ → Matrix m m 𝕜} {c : ℝ} (hX : ∀ᶠ k in l, ‖X k‖ ≤ c) :
      ∃ X₀, Tendsto X u (𝓝 X₀) := by
    obtain ⟨X₀, -, h⟩ := (isCompact_closedBall (0 : Matrix m m 𝕜) c).ultrafilter_le_nhds'
      (u.map X) (hu (hX.mono fun k hk ↦ mem_closedBall_zero_iff.2 hk))
    exact ⟨X₀, h⟩
  obtain ⟨⟨Q₀, hQ₀⟩, T₀, hT₀⟩ := And.intro (hlim hQ) (hlim hT)
  replace hM := hM.mono_left hu
  have e₁ := tendsto_nhds_unique (((hM.mul_const _).const_add 1).mul hQ₀)
    ((hE₁.mono_left hu).congr' (hu (h₁.mono fun _ h ↦ h.symm)))
  have e₂ := tendsto_nhds_unique ((((hQ₀.mul_const _).mul (hM₂.mono_left hu)).add hM).sub
    (hT₀.mul ((hM.const_mul _).const_add 1)))
    ((hE₂.mono_left hu).congr' (hu (h₂.mono fun _ h ↦ h.symm)))
  have hQ₀h : Q₀.IsHermitian := isClosed_setOfPred_isHermitian.mem_of_tendsto hQ₀ (.of_forall hQh)
  exact eq_diagonal_of_projector_equations hQ₀h e₁ e₂ ▸ hQ₀

variable (hB : ∀ k, (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ).IsHermitian)
  (hU : ∀ᶠ k in l, ∀ i, ∑ a, ‖U k a i‖ ^ 2 ≤ C)

include hH hU

/-- The compressed spectral projector at an outlier: the case `f = 1` of
`TauCeti.tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le`. -/
private theorem tendsto_conjTranspose_mul_cfc_indicator_one_mul (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ₀ : 𝕜)‖) (hiso : ∀ᶠ x : ℝ in 𝓝 ρ₀,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hs : HasDerivAt s s' ρ₀) {Ω : Set ℝ} (hΩ : Ω ∈ 𝓝 ρ₀)
    (hev : ∀ ε, 0 < ε → ∀ᶠ k in l, ∀ j, (hB k).eigenvalues j ∈ Ω →
      |(hB k).eigenvalues j - ρ₀| ≤ ε) :
    Tendsto (fun k ↦ (U k)ᴴ * cfc (Ω.indicator 1)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k) l
      (𝓝 (diagonal fun i ↦ if 1 + θ i * s ρ₀ = 0 then (((θ i ^ 2 * s')⁻¹ : ℝ) : 𝕜) else 0)) := by
  set D := √(Fintype.card m * C)
  have hUD : ∀ᶠ k in l, ‖U k‖ ≤ D := hU.mono fun k ↦ l2_opNorm_le_sqrt_card_mul
  obtain ⟨g, hg, hgΩ⟩ := Metric.mem_nhds_iff.1 hΩ
  -- The resolvents of `H k` at `ρ₀` are bounded by `δ⁻¹`.
  have hR : ∀ᶠ k in l, ‖(H k - (ρ₀ : 𝕜) • 1)⁻¹‖ ≤ δ⁻¹ :=
    hgap.mono fun k hk ↦ (hH k).l2_opNorm_inv_sub_smul_one_le_inv hδ hk
  -- The product of the projector and `B k - ρ₀` tends to `0` in norm.
  have hΔ := tendsto_l2_opNorm_cfc_indicator (f := fun x ↦ x - ρ₀) hB hev
  have hs₁ : HasDerivAt (fun x ↦ (s x : 𝕜) • (1 : Matrix m m 𝕜)) ((s' : 𝕜) • 1) ρ₀ := by
    let := Matrix.l2OpNormedSpaceReal (m := m) (n := m) (𝕜 := 𝕜)
    simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hs.smul_const (1 : Matrix m m 𝕜)
  refine tendsto_of_projector_equations (M := fun k ↦ (U k)ᴴ * (H k - (ρ₀ : 𝕜) • 1)⁻¹ * U k)
    (T := fun k ↦ (U k)ᴴ * cfc (Ωᶜ.indicator fun x ↦ (x - ρ₀)⁻¹)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k)
    (D := D * 1 * D) (D' := D * g⁻¹ * D) ?_ ?_ (fun k ↦ ?_) hiso.self_of_nhds
    (tendsto_conjTranspose_mul_inv_sub_smul_one_mul_self_mul hH hδ hgap hiso hs₁)
    (hUD.tendsto_conjTranspose_mul_mul_zero (X := fun k ↦ (H k - (ρ₀ : 𝕜) • 1)⁻¹ *
      cfc (Ω.indicator fun x ↦ x - ρ₀) (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ))
      (squeeze_zero' (.of_forall fun k ↦ norm_nonneg _)
        (hR.mono fun k hk ↦ norm_mul_le_of_le hk le_rfl) (by simpa using hΔ.const_mul δ⁻¹)))
    (hUD.tendsto_conjTranspose_mul_mul_zero (X := fun k ↦ cfc (Ω.indicator fun x ↦ x - ρ₀)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) *
        ((H k - (ρ₀ : 𝕜) • 1)⁻¹ * (H k - (ρ₀ : 𝕜) • 1)⁻¹))
      (squeeze_zero' (.of_forall fun k ↦ norm_nonneg _)
        (hR.mono fun k hk ↦ norm_mul_le_of_le le_rfl (norm_mul_le_of_le hk hk))
        (by simpa using hΔ.mul_const (δ⁻¹ * δ⁻¹)))) ?_ ?_
  · exact hUD.mono fun k hk ↦ l2_opNorm_conjTranspose_mul_mul_le hk
      ((hB k).l2_opNorm_cfc_indicator_le zero_le_one fun j _ ↦ by simp) hk
  · refine hUD.mono fun k hk ↦ l2_opNorm_conjTranspose_mul_mul_le hk
      ((hB k).l2_opNorm_cfc_indicator_le (inv_nonneg.2 hg.le) fun j hj ↦ ?_) hk
    rw [abs_inv]
    refine inv_anti₀ hg (not_lt.1 fun h ↦ hj (hgΩ ?_))
    rwa [Metric.mem_ball, Real.dist_eq]
  · exact isHermitian_conjTranspose_mul_mul _ (cfc_predicate _ _)
  all_goals
    filter_upwards [hgap] with k hk
    have hunit := (isUnit_iff_isUnit_det _).1 (isUnit_sub_smul_one_of_notMem_spectrum
      ((hH k).notMem_spectrum_of_forall_le_norm_sub hδ hk))
    have heq := projector_equations (mul_nonsing_inv _ hunit)
      ((hB k).one_sub_cfc_indicator_one (mem_of_mem_nhds hΩ))
    rw [(hB k).cfc_indicator_one_mul_sub_smul_one, (hB k).sub_smul_one_mul_cfc_indicator_one] at heq
  · simpa only [Matrix.mul_assoc] using heq.1
  · simpa only [Matrix.mul_assoc] using heq.2

/-- **The compressed spectral projector at an outlier** (Benaych-Georges–Nadakuditi, Theorem 2.2).
Let the eigenvalues of the Hermitian matrices `H k` eventually have distance at least `δ > 0` from
`ρ₀`, let the columns of `U k` be bounded, let `Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at every real
`x` in a neighbourhood of `ρ₀`, and let `s` have derivative `s'` at `ρ₀`. If the eigenvalues of
`B k = H k + U Θ Uᴴ`, `Θ = diagonal θ`, in the neighbourhood `Ω` of `ρ₀` tend to `ρ₀`, and `f` is
continuous at `ρ₀`, then `Uᴴ (1_Ω f)(B k) U` tends to the diagonal matrix with entries
`f ρ₀ / (θ i ^ 2 * s')` at the indices `i` with `1 + θ i * s ρ₀ = 0`, and `0` at the others. For
`f = 1` the middle factor is the spectral projector of `B k` on `Ω`. -/
theorem tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ₀ : 𝕜)‖) (hiso : ∀ᶠ x : ℝ in 𝓝 ρ₀,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hs : HasDerivAt s s' ρ₀) {Ω : Set ℝ} (hΩ : Ω ∈ 𝓝 ρ₀)
    (hev : ∀ ε, 0 < ε → ∀ᶠ k in l, ∀ j, (hB k).eigenvalues j ∈ Ω →
      |(hB k).eigenvalues j - ρ₀| ≤ ε) {f : ℝ → ℝ} (hf : ContinuousAt f ρ₀) :
    Tendsto (fun k ↦ (U k)ᴴ * cfc (Ω.indicator f)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k) l (𝓝 (diagonal fun i ↦
        if 1 + θ i * s ρ₀ = 0 then ((f ρ₀ / (θ i ^ 2 * s') : ℝ) : 𝕜) else 0)) := by
  set D := √(Fintype.card m * C)
  have hUD : ∀ᶠ k in l, ‖U k‖ ≤ D := hU.mono fun k ↦ l2_opNorm_le_sqrt_card_mul
  -- Reduce to the projector: on the eigenvalues in `Ω`, `f` differs little from `f ρ₀`.
  have hP := tendsto_conjTranspose_mul_cfc_indicator_one_mul hH hB hU hδ hgap hiso hs hΩ hev
  have hdiff : Tendsto (fun k ↦ (U k)ᴴ * cfc (Ω.indicator fun x ↦ f x - f ρ₀)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k) l (𝓝 0) := by
    refine hUD.tendsto_conjTranspose_mul_mul_zero (tendsto_l2_opNorm_cfc_indicator hB fun ε hε ↦ ?_)
    obtain ⟨η, hη, hfη⟩ := Metric.continuousAt_iff.1 hf ε hε
    simp only [Real.dist_eq] at hfη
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
Let `s` have derivative `s'` at `ρ₀ > b`, and let the closed set `Ω` of real numbers greater than
`b` be a neighbourhood of `ρ₀` that contains no point `ρ i` other than `ρ₀`. For the largest outlier
`ρ₀` this can be `[c, ∞)` with `b < c < ρ₀`, if `c` also exceeds every `ρ i` other than `ρ₀`. If `f`
is continuous at `ρ₀`, then `Uᴴ (1_Ω f)(H k + U Θ Uᴴ) U`, `Θ = diagonal θ`, tends to the diagonal
matrix with entries `f ρ₀ / (θ i ^ 2 * s')` at the indices `i` with `ρ i = ρ₀`, and `0` at the
others. For `f = 1` the middle factor is the spectral projector on `Ω`. -/
theorem tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent {ρ : m → ℝ}
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y) (hiso : ∀ x : ℝ, b < x →
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hneg : ∀ i x, b < x → x < ρ i → 1 + θ i * s x < 0)
    (hpos : ∀ i x, b < x → ρ i < x → 0 < 1 + θ i * s x) (hs : HasDerivAt s s' ρ₀) {Ω : Set ℝ}
    (hΩ : Ω ∈ 𝓝 ρ₀) (hΩc : IsClosed Ω) (hΩb : ∀ x ∈ Ω, b < x) (hΩρ : ∀ i, ρ i ∈ Ω → ρ i = ρ₀)
    {f : ℝ → ℝ} (hf : ContinuousAt f ρ₀) :
    Tendsto (fun k ↦ (U k)ᴴ * cfc (Ω.indicator f)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k) l
      (𝓝 (diagonal fun i ↦ if ρ i = ρ₀ then ((f ρ₀ / (θ i ^ 2 * s') : ℝ) : 𝕜) else 0)) := by
  have hB (k : κ) : (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ).IsHermitian :=
    (hH k).add (isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_ofReal _))
  have hρ₀ : b < ρ₀ := hΩb _ (mem_of_mem_nhds hΩ)
  have hiff (i : m) : 1 + θ i * s ρ₀ = 0 ↔ ρ i = ρ₀ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_trichotomy (ρ i) ρ₀ with hlt | heq | hlt
      · exact absurd h (hpos i ρ₀ hρ₀ hlt).ne'
      · exact heq
      · exact absurd h (hneg i ρ₀ hρ₀ hlt).ne
    · have hc : ContinuousAt (fun x ↦ 1 + θ i * s x) ρ₀ :=
        (hs.continuousAt.const_mul (θ i)).const_add 1
      exact le_antisymm (le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) (mem_of_superset
          (Ioo_mem_nhdsLT hρ₀) fun x hx ↦ (hneg i x hx.1 (hx.2.trans_eq h.symm)).le))
        (ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) (mem_of_superset (Ioo_mem_nhdsGT
          (lt_add_one ρ₀)) fun x hx ↦ (hpos i x (hρ₀.trans hx.1) (h.trans_lt hx.1)).le))
  simp_rw [← hiff]
  obtain ⟨b', hbb', hb'⟩ := exists_between hρ₀
  refine tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le hH hB hU
    (sub_pos.2 hb') ((hb b' hbb').mono fun k hk ↦ (hH k).le_norm_eigenvalues_sub_ofReal fun j ↦
      by linarith [hk j]) ((eventually_gt_nhds hρ₀).mono hiso) hs hΩ (fun ε hε ↦ ?_) hf
  -- The part of `Ω` away from `ρ₀` is a closed set without outliers.
  filter_upwards [eventually_forall_eigenvalues_notMem_of_tendsto_resolvent hH hB hb hiso hneg hpos
    (hΩc.sdiff (Metric.isOpen_ball (x := ρ₀) (ε := ε))) (fun x hx ↦ hΩb x hx.1) fun i hi ↦
      hi.2 (by rw [hΩρ i hi.1]; exact Metric.mem_ball_self hε)] with k hk j hj
  by_contra! hlt
  exact hk j ⟨hj, fun h ↦ hlt.not_gt (by rwa [Metric.mem_ball, Real.dist_eq] at h)⟩

end TauCeti
