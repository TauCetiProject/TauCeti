/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Analysis.Matrix.Eigenvalues.SpectralProjector
import TauCeti.Analysis.Matrix.L2OpNorm.Compression
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvalues
import TauCeti.Analysis.Matrix.Resolvent.Stability
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Order.LeftRight

/-!
# Spectral projectors and eigenvectors of finite-rank perturbations at their outliers

Let `B k = H k + U k diag(θ) (U k)ᴴ` with a fixed number of columns in `U k`, let the eigenvalues of
the Hermitian matrices `H k` eventually lie below every `y > b`, and let the compressed resolvents
`(U k)ᴴ (H k - x)⁻¹ U k` tend to `s x • 1` for `x > b`. Let `s` have a derivative `s' ρ₀ ≠ 0` at a
point `ρ₀ > b`, and let `Ω` be a neighbourhood of `ρ₀` that isolates `ρ₀`, in the sense that the
eigenvalues of `B k` in `Ω` tend to `ρ₀`. This file computes the limit of the compressions
`(U k)ᴴ P U k` of the spectral projectors `P` of `B k` on `Ω`: the diagonal matrix with entries
`1 / (θ i ^ 2 * s' ρ₀)` at the indices `i` whose secular equation `1 + θ i * s x = 0` is solved by
`ρ₀`, and `0` at the others. The matrices `U k` need not be bounded, but for `s' ρ₀ = 0` the
compressions can diverge.

If the secular functions `1 + θ i * s x` change sign as in
`TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvalues`, then `s' ρ₀ ≠ 0` at every outlier
`ρ₀ > b` at which `s` is differentiable, and a neighbourhood `Ω` of `ρ₀` isolates `ρ₀` if its
closure lies above `b` and contains no other outlier.

The proof uses no contour integral. Since `(B k - ρ₀) P` is small, the compression of `P` solves two
linear equations up to small errors. Its boundedness follows from the same kind of equations and
`s' ρ₀ ≠ 0`, since the products `(H k - ρ₀)⁻¹ U k` are bounded. By compactness it tends to the
unique solution in the limit.

The equations for `P U` are a case of two equations for the compression `(U k)ᴴ X` of any matrix
`X` with the rows of `B k` and any columns, whose error terms contain `(B k - ρ₀) X`. Together with
an identity for the Gram matrix of the columns of `Θ (U k)ᴴ X`, `Θ = diagonal θ`, they give the
limits of `(U k)ᴴ X` when the columns of `X` are approximate eigenvectors of `B k` at `ρ₀` with
convergent Gram matrices. For unit eigenvectors `e k` of `B k` whose eigenvalues tend to `ρ₀` these
are the limits of the overlaps with the columns of `U k`: the overlaps with the columns `i` whose
secular equation is not solved by `ρ₀` tend to `0`, and the squared overlaps with the other columns
have a sum that tends to `s ρ₀ ^ 2 / s' ρ₀`. Unlike the limits for the projectors, these do not
require the other eigenvalues of `B k` near `ρ₀` to tend to `ρ₀`.

## Main results

* `TauCeti.tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le`: the limit when
  the eigenvalues of `B k` near `ρ₀` tend to `ρ₀`, the compressed resolvents converge near `ρ₀`, and
  `s` has a nonzero derivative at `ρ₀`. Here `ρ₀` need not lie above the spectra of `H k`, but only
  stay away from them.
* `TauCeti.tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent`: the limit on a
  neighbourhood whose closure isolates `ρ₀` from the other outliers, under the sign conditions on
  the secular functions `1 + θ i * s x` that locate the outliers.
* `TauCeti.tendsto_conjTranspose_mul_of_tendsto_sub_smul_one_mul`: the limits for matrices `X` of
  approximate eigenvectors at `ρ₀`.
* `TauCeti.tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_resolvent`,
  `TauCeti.tendsto_sum_norm_star_col_dotProduct_sq_of_tendsto_resolvent`: the limits of the squared
  overlaps of outlier eigenvectors with the columns of `U k`.
* `TauCeti.tendsto_sum_sq_mul_norm_star_col_dotProduct_sq_of_tendsto_resolvent`: the sum of the
  squared overlaps with weights `θ i ^ 2` tends to `(s' ρ₀)⁻¹`.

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
  {θ : m → ℝ} {b δ ρ₀ s' : ℝ} {s : ℝ → ℝ}

omit [DecidableEq m] in
/-- Two equations for the compression `Uᴴ X` of any matrix `X`. Let `R` be Hermitian and inverse to
`A - ρ`, and let `B = A + U Θ Uᴴ`. The right-hand sides contain `(B - ρ) X`, and `U` only in the
product `R U`. -/
private theorem compression_equations {n q : Type*} [Fintype n] [DecidableEq n]
    {A R : Matrix n n 𝕜} {ρ : 𝕜} {U : Matrix n m 𝕜} (Θ : Matrix m m 𝕜) (h₁ : (A - ρ • 1) * R = 1)
    (hR : R.IsHermitian) (X : Matrix n q 𝕜) :
    Uᴴ * X + Uᴴ * R * U * (Θ * (Uᴴ * X)) = (R * U)ᴴ * ((A + U * Θ * Uᴴ - ρ • 1) * X) ∧
    Uᴴ * (R * R) * U * (Θ * (Uᴴ * X)) =
      (R * U)ᴴ * (R * ((A + U * Θ * Uᴴ - ρ • 1) * X) - X) := by
  rw [add_sub_right_comm, conjTranspose_mul, hR.eq]
  generalize A - ρ • 1 = D at h₁ ⊢
  have h₂ (Y : Matrix n q 𝕜) : R * (D * Y) = Y := by
    rw [← Matrix.mul_assoc, mul_eq_one_comm.mp h₁, Matrix.one_mul]
  constructor <;> simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, h₂,
    add_sub_cancel_left]

omit [DecidableEq m] in
/-- The equation for the Gram matrices that follows from `(B - ρ) X = (A - ρ) X + U Y` for
`Y = Θ (Uᴴ X)`, where `R` is Hermitian and inverse to `A - ρ` and `B = A + U Θ Uᴴ`: the right-hand
side contains the matrix `R U Y = R ((B - ρ) X) - X`. -/
private theorem gram_equation {n q : Type*} [Fintype n] [DecidableEq n]
    {A R : Matrix n n 𝕜} {ρ : 𝕜} {U : Matrix n m 𝕜} (Θ : Matrix m m 𝕜) (h₁ : (A - ρ • 1) * R = 1)
    (hR : R.IsHermitian) (X : Matrix n q 𝕜) :
    (Θ * (Uᴴ * X))ᴴ * (Uᴴ * (R * R) * U) * (Θ * (Uᴴ * X)) =
      (R * ((A + U * Θ * Uᴴ - ρ • 1) * X) - X)ᴴ * (R * ((A + U * Θ * Uᴴ - ρ • 1) * X) - X) := by
  have h : R * ((A + U * Θ * Uᴴ - ρ • 1) * X) - X = R * U * (Θ * (Uᴴ * X)) := by
    have h₂ : R * ((A - ρ • 1) * X) = X := by
      rw [← Matrix.mul_assoc, mul_eq_one_comm.mp h₁, Matrix.one_mul]
    simp only [add_sub_right_comm, Matrix.add_mul, Matrix.mul_add, h₂, Matrix.mul_assoc,
      sub_self, zero_add]
  rw [h, conjTranspose_mul (R * U), conjTranspose_mul R, hR.eq]
  simp only [Matrix.mul_assoc]

/-- The two projector equations. Let `R` be Hermitian and inverse to `A - ρ`, let `P` be the
spectral projector of `B = A + U Θ Uᴴ` on `Ω`, and let `(B - ρ) G = 1 - P`. The equations relate the
compressions `Uᴴ P U` and `Uᴴ G U` to those of `R` and `R²`. On the right-hand sides `U` occurs only
in the products `R U` and `P U`. -/
private theorem projector_equations {n : Type*} [Fintype n] [DecidableEq n] {A B R G : Matrix n n 𝕜}
    {U : Matrix n m 𝕜} {Θ : Matrix m m 𝕜} (hAB : A + U * Θ * Uᴴ = B) (hB : B.IsHermitian)
    (hΘ : Θ.IsHermitian) {ρ : ℝ} (h₁ : (A - (ρ : 𝕜) • 1) * R = 1) (hR : R.IsHermitian) {Ω : Set ℝ}
    (hG : G.IsHermitian) (hGP : (B - (ρ : 𝕜) • 1) * G = 1 - cfc (Ω.indicator 1) B) :
    (1 + Uᴴ * R * U * Θ) * (Uᴴ * cfc (Ω.indicator 1) B * U) =
      (R * U)ᴴ * cfc (Ω.indicator fun x ↦ x - ρ) B * (cfc (Ω.indicator 1) B * U) ∧
    Uᴴ * cfc (Ω.indicator 1) B * U * Θ * (Uᴴ * (R * R) * U) + Uᴴ * R * U -
        Uᴴ * G * U * (1 + Θ * (Uᴴ * R * U)) =
      (cfc (Ω.indicator 1) B * U)ᴴ * (cfc (Ω.indicator fun x ↦ x - ρ) B * R) * (R * U) := by
  have hP : (cfc (Ω.indicator 1) B).IsHermitian := cfc_predicate _ _
  have hE : (cfc (Ω.indicator fun x ↦ x - ρ) B).IsHermitian := cfc_predicate _ _
  have hPU := compression_equations (U := U) Θ h₁ hR (cfc (Ω.indicator 1) B * U)
  have hGU := (compression_equations (U := U) Θ h₁ hR (G * U)).1
  rw [hAB, ← Matrix.mul_assoc (B - _), hB.sub_smul_one_mul_cfc_indicator_one,
    cfc_indicator_mul_eq B Ω (fun x ↦ x - ρ)] at hPU
  rw [hAB, ← Matrix.mul_assoc (B - _), hGP, Matrix.sub_mul, Matrix.one_mul] at hGU
  refine ⟨?_, conjTranspose_injective ?_⟩
  · simpa only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc] using hPU.1
  · -- The adjoint of the second equation is the difference of the equations for `P U` and `G U`.
    have h := congrArg₂ (· - ·) hPU.2 hGU
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_mul, conjTranspose_one,
      conjTranspose_conjTranspose, hP.eq, hE.eq, hG.eq, hR.eq, hΘ.eq, Matrix.mul_sub,
      Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc] at h ⊢
    linear_combination (norm := abel) h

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

section Bounds

/-! ### A priori bounds

The matrices `U k` may be unbounded. Let `R k` be Hermitian and inverse to `H k - ρ`, and let
`(U k)ᴴ R U` and `(U k)ᴴ R² U` tend to `σ • 1` and `s' • 1`. If `s' ≠ 0`, then `U k` enters the
projector equations only through bounded products. -/

variable {σ : ℝ} {ρ : 𝕜} {Θ : Matrix m m 𝕜} {R : ∀ k, Matrix (ι k) (ι k) 𝕜}
  (hR : ∀ᶠ k in l, (H k - ρ • 1) * R k = 1 ∧ (R k).IsHermitian)
  (hM : Tendsto (fun k ↦ (U k)ᴴ * R k * U k) l (𝓝 ((σ : 𝕜) • 1)))
  (hM₂ : Tendsto (fun k ↦ (U k)ᴴ * (R k * R k) * U k) l (𝓝 ((s' : 𝕜) • 1)))

omit [∀ k, DecidableEq (ι k)] in
include hM₂ in
/-- The product `R U` is bounded, since `(R U)ᴴ (R U) = Uᴴ R² U` converges. Here the matrices `R k`
need only be Hermitian. -/
private theorem exists_eventually_norm_resolvent_mul_le (hRh : ∀ᶠ k in l, (R k).IsHermitian) :
    ∃ w, ∀ᶠ k in l, ‖R k * U k‖ ≤ w :=
  Tendsto.exists_eventually_l2_opNorm_le_of_conjTranspose_mul_self
    (hM₂.congr' (hRh.mono fun k hk ↦ by simp only [conjTranspose_mul, hk.eq, Matrix.mul_assoc]))

include hR hM hM₂

/-- The compression `(U k)ᴴ X` of matrices `X k` is bounded if the right-hand sides of
`compression_equations` are. -/
private theorem exists_eventually_norm_conjTranspose_mul_le (hs' : s' ≠ 0) {c₁ c₂ : ℝ}
    {q : κ → Type*} [∀ k, Fintype (q k)] [∀ k, DecidableEq (q k)] {X : ∀ k, Matrix (ι k) (q k) 𝕜}
    (h₁ : ∀ᶠ k in l, ‖(R k * U k)ᴴ * ((H k + U k * Θ * (U k)ᴴ - ρ • 1) * X k)‖ ≤ c₁)
    (h₂ : ∀ᶠ k in l,
      ‖(R k * U k)ᴴ * (R k * ((H k + U k * Θ * (U k)ᴴ - ρ • 1) * X k) - X k)‖ ≤ c₂) :
    ∃ c, ∀ᶠ k in l, ‖(U k)ᴴ * X k‖ ≤ c := by
  have hs₀ := abs_pos.2 hs'
  have hsub := (hM₂.sub_const ((s' : 𝕜) • 1)).norm
  rw [sub_self, norm_zero] at hsub
  refine ⟨c₁ + (‖(σ : 𝕜) • (1 : Matrix m m 𝕜)‖ + 1) * (2 * c₂ / |s'|), ?_⟩
  filter_upwards [hR, h₁, h₂, hsub.eventually_le_const (half_pos hs₀),
    hM.norm.eventually_le_const (lt_add_one _)] with k ⟨hRk, hRh⟩ hk₁ hk₂ hk₃ hk₄
  rw [← (compression_equations Θ hRk hRh (X k)).1] at hk₁
  rw [← (compression_equations Θ hRk hRh (X k)).2] at hk₂
  -- The second equation bounds `Y = Θ Uᴴ X`, and then the first one bounds `Uᴴ X`.
  set Y := Θ * ((U k)ᴴ * X k)
  have hY : ‖Y‖ ≤ 2 * c₂ / |s'| := by
    have h : ‖(s' : 𝕜) • Y‖ ≤ c₂ + |s'| / 2 * ‖Y‖ := by
      calc ‖(s' : 𝕜) • Y‖ = ‖(U k)ᴴ * (R k * R k) * U k * Y -
            ((U k)ᴴ * (R k * R k) * U k - (s' : 𝕜) • 1) * Y‖ := by simp [Matrix.sub_mul]
        _ ≤ _ := norm_sub_le_of_le hk₂ ((l2_opNorm_mul _ _).trans (by gcongr))
    rw [norm_smul, RCLike.norm_ofReal] at h
    rw [le_div_iff₀ hs₀]
    linarith
  calc ‖(U k)ᴴ * X k‖ = ‖(U k)ᴴ * X k + (U k)ᴴ * R k * U k * Y - (U k)ᴴ * R k * U k * Y‖ := by
        rw [add_sub_cancel_right]
    _ ≤ _ := norm_sub_le_of_le hk₁ ((l2_opNorm_mul _ _).trans (by gcongr))

/-- If the matrices `X k` and the products `(H k + U Θ Uᴴ - ρ) X` are bounded, then `(U k)ᴴ X` is
bounded. -/
private theorem exists_eventually_norm_conjTranspose_mul_le_of_norm_le (hs' : s' ≠ 0)
    {q : κ → Type*} [∀ k, Fintype (q k)] [∀ k, DecidableEq (q k)] {X : ∀ k, Matrix (ι k) (q k) 𝕜}
    {r c d : ℝ} (hr : ∀ᶠ k in l, ‖R k‖ ≤ r) (hX : ∀ᶠ k in l, ‖X k‖ ≤ c)
    (hd : ∀ᶠ k in l, ‖(H k + U k * Θ * (U k)ᴴ - ρ • 1) * X k‖ ≤ d) :
    ∃ D, ∀ᶠ k in l, ‖(U k)ᴴ * X k‖ ≤ D := by
  obtain ⟨w, hw⟩ := exists_eventually_norm_resolvent_mul_le hM₂ (hR.mono fun _ h ↦ h.2)
  replace hw := hw.mono fun k hk ↦ (l2_opNorm_conjTranspose _).trans_le hk
  refine exists_eventually_norm_conjTranspose_mul_le hR hM hM₂ hs' (c₁ := w * d)
    (c₂ := w * (r * d + c)) (hw.mp (hd.mono fun k hdk hk ↦ l2_opNorm_mul_le_of_le hk hdk)) ?_
  filter_upwards [hr, hw, hd, hX] with k hrk hk hdk hXk
  exact l2_opNorm_mul_le_of_le hk (norm_sub_le_of_le (l2_opNorm_mul_le_of_le hrk hdk) hXk)

/-- If `X k` are bounded Hermitian matrices such that the products `(H k + U Θ Uᴴ - ρ) X` are
bounded, then `X U` is bounded. -/
private theorem exists_eventually_norm_mul_le (hs' : s' ≠ 0) {X : ∀ k, Matrix (ι k) (ι k) 𝕜}
    {r c d : ℝ} (hr : ∀ᶠ k in l, ‖R k‖ ≤ r) (hX : ∀ᶠ k in l, (X k).IsHermitian ∧ ‖X k‖ ≤ c)
    (hd : ∀ᶠ k in l, ‖(H k + U k * Θ * (U k)ᴴ - ρ • 1) * X k‖ ≤ d) :
    ∃ D, ∀ᶠ k in l, ‖X k * U k‖ ≤ D := by
  obtain ⟨D, hD⟩ := exists_eventually_norm_conjTranspose_mul_le_of_norm_le hR hM hM₂ hs' hr
    (hX.mono fun _ h ↦ h.2) hd
  refine ⟨D, hD.mp (hX.mono fun k hXk hk ↦ ?_)⟩
  rwa [← l2_opNorm_conjTranspose, conjTranspose_mul, hXk.1.eq]

/-- If `R U`, `P U` and `G U` are bounded, where `(H k + U Θ Uᴴ - ρ) G = 1 - P`, then `(U k)ᴴ G U`
is bounded. -/
private theorem exists_eventually_norm_conjTranspose_mul_mul_le (hs' : s' ≠ 0) {r w p c : ℝ}
    {P G : ∀ k, Matrix (ι k) (ι k) 𝕜} (hr : ∀ᶠ k in l, ‖R k‖ ≤ r)
    (hw : ∀ᶠ k in l, ‖R k * U k‖ ≤ w) (hp : ∀ᶠ k in l, ‖P k * U k‖ ≤ p)
    (hc : ∀ᶠ k in l, ‖G k * U k‖ ≤ c)
    (hG : ∀ᶠ k in l, (H k + U k * Θ * (U k)ᴴ - ρ • 1) * G k = 1 - P k) :
    ∃ t, ∀ᶠ k in l, ‖(U k)ᴴ * G k * U k‖ ≤ t := by
  replace hG : ∀ᶠ k in l,
      (H k + U k * Θ * (U k)ᴴ - ρ • 1) * (G k * U k) = U k - P k * U k := by
    filter_upwards [hG] with k hk
    rw [← Matrix.mul_assoc, hk, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc (_)ᴴ (G _)]
  refine exists_eventually_norm_conjTranspose_mul_le hR hM hM₂ hs' (Θ := Θ) (q := fun _ ↦ m)
    (X := fun k ↦ G k * U k) (c₁ := ‖(σ : 𝕜) • (1 : Matrix m m 𝕜)‖ + 1 + w * p)
    (c₂ := w * (w + r * p + c)) ?_ ?_
  · filter_upwards [hR, hw, hp, hG, hM.norm.eventually_le_const (lt_add_one _)]
      with k hRk hwk hpk hGk hMk
    rw [hGk, Matrix.mul_sub]
    refine norm_sub_le_of_le ?_
      (l2_opNorm_mul_le_of_le ((l2_opNorm_conjTranspose _).trans_le hwk) hpk)
    rwa [conjTranspose_mul, hRk.2.eq]
  · filter_upwards [hr, hw, hp, hc, hG] with k hrk hwk hpk hck hGk
    rw [hGk, Matrix.mul_sub (R k)]
    exact l2_opNorm_mul_le_of_le ((l2_opNorm_conjTranspose _).trans_le hwk) (norm_sub_le_of_le
      (norm_sub_le_of_le hwk (l2_opNorm_mul_le_of_le hrk hpk)) hck)

/-- Let `P k` and `G k` be bounded Hermitian matrices such that `(B - ρ) P` is bounded and
`(B - ρ) G = 1 - P`, where `B = H k + U Θ Uᴴ`. Then `R U`, `P U` and `(U k)ᴴ G U` are bounded. -/
private theorem exists_eventually_norm_compressions_le (hs' : s' ≠ 0) {r g : ℝ}
    {P G : ∀ k, Matrix (ι k) (ι k) 𝕜} (hr : ∀ᶠ k in l, ‖R k‖ ≤ r)
    (hP : ∀ᶠ k in l, (P k).IsHermitian ∧ ‖P k‖ ≤ 1)
    (hE : ∀ᶠ k in l, ‖(H k + U k * Θ * (U k)ᴴ - ρ • 1) * P k‖ ≤ 1)
    (hG : ∀ᶠ k in l, (G k).IsHermitian ∧ ‖G k‖ ≤ g)
    (hGP : ∀ᶠ k in l, (H k + U k * Θ * (U k)ᴴ - ρ • 1) * G k = 1 - P k) :
    (∃ w, ∀ᶠ k in l, ‖R k * U k‖ ≤ w) ∧ (∃ p, ∀ᶠ k in l, ‖P k * U k‖ ≤ p) ∧
      ∃ t, ∀ᶠ k in l, ‖(U k)ᴴ * G k * U k‖ ≤ t := by
  obtain ⟨w, hw⟩ := exists_eventually_norm_resolvent_mul_le hM₂ (hR.mono fun _ h ↦ h.2)
  obtain ⟨p, hp⟩ := exists_eventually_norm_mul_le hR hM hM₂ hs' hr hP hE
  obtain ⟨c, hc⟩ := exists_eventually_norm_mul_le hR hM hM₂ hs' hr hG (d := 1 + 1) (by
    filter_upwards [hGP, hP] with k hk hPk
    rw [hk]
    exact norm_sub_le_of_le l2_opNorm_one_le hPk.2)
  exact ⟨⟨w, hw⟩, ⟨p, hp⟩,
    exists_eventually_norm_conjTranspose_mul_mul_le hR hM hM₂ hs' hr hw hp hc hGP⟩

end Bounds

variable (hB : ∀ k, (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ).IsHermitian)

include hH

/-- The compressed spectral projector at an outlier: the case `f = 1` of
`TauCeti.tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le`. The product of
the projector and `U k` is also bounded. -/
private theorem tendsto_conjTranspose_mul_cfc_indicator_one_mul (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ₀ : 𝕜)‖) (hiso : ∀ᶠ x : ℝ in 𝓝 ρ₀,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hs : HasDerivAt s s' ρ₀) (hs' : s' ≠ 0) {Ω : Set ℝ} (hΩ : Ω ∈ 𝓝 ρ₀)
    (hev : ∀ ε, 0 < ε → ∀ᶠ k in l, ∀ j, (hB k).eigenvalues j ∈ Ω →
      |(hB k).eigenvalues j - ρ₀| ≤ ε) :
    (∃ p, ∀ᶠ k in l, ‖cfc (Ω.indicator 1)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k‖ ≤ p) ∧
    Tendsto (fun k ↦ (U k)ᴴ * cfc (Ω.indicator 1)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k) l
      (𝓝 (diagonal fun i ↦ if 1 + θ i * s ρ₀ = 0 then (((θ i ^ 2 * s')⁻¹ : ℝ) : 𝕜) else 0)) := by
  obtain ⟨g, hg, hgΩ⟩ := Metric.mem_nhds_iff.1 hΩ
  set B := fun k ↦ H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ
  set R := fun k ↦ (H k - (ρ₀ : 𝕜) • 1)⁻¹
  -- The resolvents of `H k` at `ρ₀` are Hermitian and bounded by `δ⁻¹`.
  have hR : ∀ᶠ k in l, (H k - (ρ₀ : 𝕜) • 1) * R k = 1 ∧ (R k).IsHermitian :=
    hgap.mono fun k hk ↦ ⟨(hH k).sub_smul_one_mul_inv_of_forall_le_norm_sub hδ hk,
      (hH k).isHermitian_inv_sub_ofReal_smul_one ρ₀⟩
  have hr : ∀ᶠ k in l, ‖R k‖ ≤ δ⁻¹ :=
    hgap.mono fun k hk ↦ (hH k).l2_opNorm_inv_sub_smul_one_le_inv hδ hk
  have hM₂ := tendsto_conjTranspose_mul_inv_sub_smul_one_mul_self_mul_of_smul_one hH hδ hgap hiso hs
  -- The product of the projector and `B k - ρ₀` tends to `0` in norm.
  have hΔ := tendsto_l2_opNorm_cfc_indicator (f := fun x ↦ x - ρ₀) hB hev
  have hG (k : κ) : (B k - (ρ₀ : 𝕜) • 1) * cfc (Ωᶜ.indicator fun x ↦ (x - ρ₀)⁻¹) (B k) =
      1 - cfc (Ω.indicator 1) (B k) := by
    rw [(hB k).one_sub_cfc_indicator_one (mem_of_mem_nhds hΩ), (hB k).sub_smul_one_eq_cfc]
    exact cfc_commute_cfc _ _ _
  obtain ⟨⟨w, hw⟩, ⟨p, hp⟩, t, ht⟩ := exists_eventually_norm_compressions_le hR hiso.self_of_nhds
    hM₂ hs' (P := fun k ↦ cfc (Ω.indicator 1) (B k))
    (G := fun k ↦ cfc (Ωᶜ.indicator fun x ↦ (x - ρ₀)⁻¹) (B k)) (g := g⁻¹) hr
    (.of_forall fun k ↦ ⟨cfc_predicate _ _, (hB k).l2_opNorm_cfc_indicator_le zero_le_one
      fun j _ ↦ by simp⟩)
    ((hΔ.eventually_le_const one_pos).mono fun k hk ↦ by
      rwa [(hB k).sub_smul_one_mul_cfc_indicator_one])
    (.of_forall fun k ↦ ⟨cfc_predicate _ _, (hB k).l2_opNorm_cfc_indicator_le (inv_nonneg.2 hg.le)
      fun j hj ↦ by
        rw [abs_inv]
        refine inv_anti₀ hg (not_lt.1 fun h ↦ hj (hgΩ ?_))
        rwa [Metric.mem_ball, Real.dist_eq]⟩)
    (.of_forall hG)
  refine ⟨⟨p, hp⟩, ?_⟩
  -- The error terms of the two equations are compressions of matrices tending to `0`.
  refine tendsto_of_projector_equations (D := p * 1 * p) (hp.mono fun k hk ↦ ?_) ht
    (fun k ↦ isHermitian_conjTranspose_mul_mul _ (cfc_predicate _ _)) hiso.self_of_nhds hM₂
    (hw.tendsto_conjTranspose_mul_mul_zero hp hΔ)
    (hp.tendsto_conjTranspose_mul_mul_zero hw (X := fun k ↦
      cfc (Ω.indicator fun x ↦ x - ρ₀) (B k) * R k) (squeeze_zero' (.of_forall fun k ↦
        norm_nonneg _) (hr.mono fun k hk ↦ norm_mul_le_of_le le_rfl hk)
          (by simpa using hΔ.mul_const δ⁻¹))) ?_ ?_
  · rw [conjTranspose_mul_cfc_indicator_mul_eq]
    exact l2_opNorm_conjTranspose_mul_mul_le hk
      ((hB k).l2_opNorm_cfc_indicator_le zero_le_one fun j _ ↦ by simp) hk
  · exact hR.mono fun k hk ↦
      (projector_equations rfl (hB k) (isHermitian_diagonal_ofReal θ) hk.1 hk.2
        (cfc_predicate _ _) (hG k)).1
  · exact hR.mono fun k hk ↦
      (projector_equations rfl (hB k) (isHermitian_diagonal_ofReal θ) hk.1 hk.2
        (cfc_predicate _ _) (hG k)).2

/-- **The compressed spectral projector at an outlier** (Benaych-Georges–Nadakuditi, Theorem 2.2).
Let the eigenvalues of the Hermitian matrices `H k` eventually have distance at least `δ > 0` from
`ρ₀`, let `Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at every real `x` in a neighbourhood of `ρ₀`, and let
`s` have derivative `s' ≠ 0` at `ρ₀`. The matrices `U k` need not be bounded. If the eigenvalues of
`B k = H k + U Θ Uᴴ`, `Θ = diagonal θ`, in the neighbourhood `Ω` of `ρ₀` tend to `ρ₀`, and `f` is
continuous at `ρ₀`, then `Uᴴ (1_Ω f)(B k) U` tends to the diagonal matrix with entries
`f ρ₀ / (θ i ^ 2 * s')` at the indices `i` with `1 + θ i * s ρ₀ = 0`, and `0` at the others. For
`f = 1` the middle factor is the spectral projector of `B k` on `Ω`.

If `s' = 0`, the compressions need not even be bounded: for the `1 × 1` matrices `H k = -k` and
`U k = √k`, with `θ = 1` and `ρ₀ = 0`, the function `s` is constant and `Uᴴ (1_Ω)(B k) U = k`. -/
theorem tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ₀ : 𝕜)‖) (hiso : ∀ᶠ x : ℝ in 𝓝 ρ₀,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hs : HasDerivAt s s' ρ₀) (hs' : s' ≠ 0) {Ω : Set ℝ} (hΩ : Ω ∈ 𝓝 ρ₀)
    (hev : ∀ ε, 0 < ε → ∀ᶠ k in l, ∀ j, (hB k).eigenvalues j ∈ Ω →
      |(hB k).eigenvalues j - ρ₀| ≤ ε) {f : ℝ → ℝ} (hf : ContinuousAt f ρ₀) :
    Tendsto (fun k ↦ (U k)ᴴ * cfc (Ω.indicator f)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k) l (𝓝 (diagonal fun i ↦
        if 1 + θ i * s ρ₀ = 0 then ((f ρ₀ / (θ i ^ 2 * s') : ℝ) : 𝕜) else 0)) := by
  obtain ⟨⟨p, hp⟩, hP⟩ :=
    tendsto_conjTranspose_mul_cfc_indicator_one_mul hH hB hδ hgap hiso hs hs' hΩ hev
  -- Reduce to the projector: on the eigenvalues in `Ω`, `f` differs little from `f ρ₀`.
  have hdiff : Tendsto (fun k ↦ (U k)ᴴ * cfc (Ω.indicator fun x ↦ f x - f ρ₀)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k) l (𝓝 0) := by
    refine (hp.tendsto_conjTranspose_mul_mul_zero hp (tendsto_l2_opNorm_cfc_indicator hB
      (Ω := Ω) (f := fun x ↦ f x - f ρ₀) fun ε hε ↦ ?_)).congr fun k ↦ ?_
    · obtain ⟨η, hη, hfη⟩ := Metric.continuousAt_iff.1 hf ε hε
      simp only [Real.dist_eq] at hfη
      filter_upwards [hev (η / 2) (half_pos hη)] with k hk j hj
      exact (hfη ((hk j hj).trans_lt (half_lt_self hη))).le
    · exact (conjTranspose_mul_cfc_indicator_mul_eq _ _ _ _).symm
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
`y > b`, let `Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at every real `x > b`, and let `1 + θ i * s x` be
negative for `b < x < ρ i` and positive for `x > ρ i`, `x > b`. The matrices `U k` need not be
bounded. Let `s` have derivative `s'` at `ρ₀ > b`, and let `Ω` be a neighbourhood of `ρ₀` whose
closure consists of real numbers greater than `b` and contains no point `ρ i` other than `ρ₀`. For
the largest outlier `ρ₀` this can be `(c, ∞)` or `[c, ∞)` with `b < c < ρ₀`, if `c` also exceeds
every `ρ i` other than `ρ₀`. If `f` is continuous at `ρ₀`, then `Uᴴ (1_Ω f)(H k + U Θ Uᴴ) U`,
`Θ = diagonal θ`, tends to the diagonal matrix with entries `f ρ₀ / (θ i ^ 2 * s')` at the indices
`i` with `ρ i = ρ₀`, and `0` at the others. For `f = 1` the middle factor is the spectral projector
on `Ω`. -/
theorem tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent {ρ : m → ℝ}
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y) (hiso : ∀ x : ℝ, b < x →
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hneg : ∀ i x, b < x → x < ρ i → 1 + θ i * s x < 0)
    (hpos : ∀ i x, b < x → ρ i < x → 0 < 1 + θ i * s x) (hs : HasDerivAt s s' ρ₀) {Ω : Set ℝ}
    (hΩ : Ω ∈ 𝓝 ρ₀) (hΩb : ∀ x ∈ closure Ω, b < x) (hΩρ : ∀ i, ρ i ∈ closure Ω → ρ i = ρ₀)
    {f : ℝ → ℝ} (hf : ContinuousAt f ρ₀) :
    Tendsto (fun k ↦ (U k)ᴴ * cfc (Ω.indicator f)
      (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) * U k) l
      (𝓝 (diagonal fun i ↦ if ρ i = ρ₀ then ((f ρ₀ / (θ i ^ 2 * s') : ℝ) : 𝕜) else 0)) := by
  have hB (k : κ) : (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ).IsHermitian :=
    (hH k).add (isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_ofReal _))
  have hρ₀ : b < ρ₀ := hΩb _ (subset_closure (mem_of_mem_nhds hΩ))
  have hρ₀' : ∀ᶠ x in 𝓝 ρ₀, b < x := eventually_gt_nhds hρ₀
  have hiff (i : m) : 1 + θ i * s ρ₀ = 0 ↔ ρ i = ρ₀ :=
    (((hs.continuousAt.const_mul (θ i)).const_add 1).apply_eq_iff_of_eventually_lt_of_eventually_gt
      (hρ₀'.mono (hneg i)) (hρ₀'.mono (hpos i))).trans eq_comm
  by_cases h₀ : ∃ i, ρ i = ρ₀
  · obtain ⟨i, hi⟩ := h₀
    rcases l.eq_or_neBot with rfl | _
    · exact tendsto_bot
    have : Nonempty m := ⟨i⟩
    obtain ⟨b', hbb', hb'⟩ := exists_between hρ₀
    have hδ := sub_pos.2 hb'
    have hgap (x : ℝ) : ∀ᶠ k in l, ∀ j, x - b' ≤ ‖((hH k).eigenvalues j : 𝕜) - (x : 𝕜)‖ :=
      (hb b' hbb').mono fun k hk ↦
        (hH k).le_norm_eigenvalues_sub_ofReal fun j ↦ by linarith [hk j]
    have hiso' := hρ₀'.mono hiso
    -- The secular function of `i` vanishes at `ρ₀` but not to its right, so `s` is not constant.
    have hs' : s' ≠ 0 := ne_zero_of_tendsto_conjTranspose_mul_inv_sub_smul_one_mul hH hδ (hgap ρ₀)
      hiso' hs (by linarith) (hgap (ρ₀ + 1)) (hiso _ (by linarith)) fun h ↦
        (hpos i (ρ₀ + 1) (by linarith) (by linarith)).ne' (by rw [h, (hiff i).2 hi])
    simp_rw [← hiff]
    refine tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le hH hB hδ
      (hgap ρ₀) hiso' hs hs' hΩ (fun ε hε ↦ ?_) hf
    -- The part of the closure of `Ω` away from `ρ₀` is a closed set without outliers.
    filter_upwards [eventually_forall_eigenvalues_notMem_of_tendsto_resolvent hH hB hb hiso hneg
      hpos (isClosed_closure.sdiff (Metric.isOpen_ball (x := ρ₀) (ε := ε)))
      (fun x hx ↦ hΩb x hx.1) fun i hi ↦
        hi.2 (by rw [hΩρ i hi.1]; exact Metric.mem_ball_self hε)] with k hk j hj
    by_contra! hlt
    exact hk j ⟨subset_closure hj, fun h ↦
      hlt.not_gt (by rwa [Metric.mem_ball, Real.dist_eq] at h)⟩
  · -- If no `ρ i` equals `ρ₀`, then eventually no eigenvalue lies in `Ω`.
    simp only [not_exists.1 h₀, ite_false, diagonal_zero]
    refine tendsto_const_nhds.congr' ((eventually_forall_eigenvalues_notMem_of_tendsto_resolvent hH
      hB hb hiso hneg hpos isClosed_closure hΩb fun i hi ↦ h₀ ⟨i, hΩρ i hi⟩).mono fun k hk ↦ ?_)
    simp only [norm_le_zero_iff.1 ((hB k).l2_opNorm_cfc_indicator_le (f := f) le_rfl fun j hj ↦
      (hk j (subset_closure hj)).elim), Matrix.mul_zero, Matrix.zero_mul]

/-! ### Eigenvectors at an outlier -/

section Eigenvectors

variable {q : Type*} [Fintype q] [DecidableEq q] {X : ∀ k, Matrix (ι k) q 𝕜} {C : Matrix q q 𝕜}

/-- **Approximate eigenvectors at an outlier.** Let the eigenvalues of the Hermitian matrices `H k`
eventually have distance at least `δ > 0` from `ρ₀`, let `Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at
every real `x` in a neighbourhood of `ρ₀`, and let `s` have derivative `s' ≠ 0` at `ρ₀`. Let the
columns of `X k` be approximate eigenvectors of `B k = H k + U Θ Uᴴ`, `Θ = diagonal θ`, at `ρ₀`, in
the sense that `(B k - ρ₀) X` tends to `0` in norm, and let their Gram matrices `Xᴴ X` tend to `C`.
Then `(1 + s ρ₀ • Θ) (Uᴴ X)` tends to `0`, and the Gram matrices of the columns of `Θ (Uᴴ X)` tend
to `s'⁻¹ • C`. The matrices `U k` need not be bounded. -/
theorem tendsto_conjTranspose_mul_of_tendsto_sub_smul_one_mul (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ₀ : 𝕜)‖) (hiso : ∀ᶠ x : ℝ in 𝓝 ρ₀,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hs : HasDerivAt s s' ρ₀) (hs' : s' ≠ 0)
    (hX : Tendsto (fun k ↦ ‖(H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ -
      (ρ₀ : 𝕜) • 1) * X k‖) l (𝓝 0))
    (hC : Tendsto (fun k ↦ (X k)ᴴ * X k) l (𝓝 C)) :
    Tendsto (fun k ↦ (1 + (s ρ₀ : 𝕜) • diagonal (fun i ↦ (θ i : 𝕜))) * ((U k)ᴴ * X k)) l (𝓝 0) ∧
    Tendsto (fun k ↦ (diagonal (fun i ↦ (θ i : 𝕜)) * ((U k)ᴴ * X k))ᴴ *
      (diagonal (fun i ↦ (θ i : 𝕜)) * ((U k)ᴴ * X k))) l (𝓝 ((s' : 𝕜)⁻¹ • C)) := by
  set Θ : Matrix m m 𝕜 := diagonal fun i ↦ (θ i : 𝕜)
  set D := fun k ↦ (H k + U k * Θ * (U k)ᴴ - (ρ₀ : 𝕜) • 1) * X k
  set R := fun k ↦ (H k - (ρ₀ : 𝕜) • 1)⁻¹
  set Y := fun k ↦ Θ * ((U k)ᴴ * X k)
  have hR : ∀ᶠ k in l, (H k - (ρ₀ : 𝕜) • 1) * R k = 1 ∧ (R k).IsHermitian :=
    hgap.mono fun k hk ↦ ⟨(hH k).sub_smul_one_mul_inv_of_forall_le_norm_sub hδ hk,
      (hH k).isHermitian_inv_sub_ofReal_smul_one ρ₀⟩
  have hr : ∀ᶠ k in l, ‖R k‖ ≤ δ⁻¹ :=
    hgap.mono fun k hk ↦ (hH k).l2_opNorm_inv_sub_smul_one_le_inv hδ hk
  have hM := hiso.self_of_nhds
  have hM₂ := tendsto_conjTranspose_mul_inv_sub_smul_one_mul_self_mul_of_smul_one hH hδ hgap hiso hs
  obtain ⟨w, hw⟩ := exists_eventually_norm_resolvent_mul_le hM₂ (hR.mono fun _ h ↦ h.2)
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
    rw [← (compression_equations Θ hk.1 hk.2 (X k)).1]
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
    rw [← gram_equation Θ hk.1 hk.2 (X k)]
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

/-- **The weighted overlaps of an outlier eigenvector.** Under the hypotheses of
`TauCeti.tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_resolvent`, the sum over all `i` of
`θ i ^ 2` times the squared overlap of `e k` with the column `i` of `U k` tends to `s'⁻¹`. -/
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
(Benaych-Georges–Nadakuditi, Theorem 2.2). Under the hypotheses of
`TauCeti.tendsto_norm_star_col_dotProduct_sq_zero_of_tendsto_resolvent`, the sum of the squared
overlaps of `e k` with the columns `i` of `U k` such that `1 + θ i * s ρ₀ = 0` tends to
`s ρ₀ ^ 2 / s'`. These indices `i` share one value of `θ i`; if it is attained once, then this is
the limit of a single squared overlap. -/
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

end Eigenvectors

end TauCeti
