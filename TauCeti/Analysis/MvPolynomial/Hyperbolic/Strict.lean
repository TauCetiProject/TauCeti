/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Hyperbolic.Complex
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Analysis.MvPolynomial.L1Norm
import TauCeti.Analysis.Polynomial.RealRoots.OffAxis
import TauCeti.RingTheory.MvPolynomial.Line.Restriction

/-!
# Strictly hyperbolic polynomials

A complex polynomial `P` of total degree `m`, with principal part `P_m`, is *strictly hyperbolic
with respect to* a real direction `θ` (`MvPolynomial.IsStrictlyHyperbolicWrt`) if `P_m(θ) ≠ 0`
and, for every real `ξ` not parallel to `θ`, the restriction `s ↦ P_m(ξ + sθ)` has `m` distinct
real roots. The condition only involves the principal part, so adding terms of lower degree
keeps it (`MvPolynomial.isStrictlyHyperbolicWrt_add_iff`). For instance the wave polynomial
`-ξ₀² + |ξ'|²` is strictly hyperbolic with respect to `(1, 0, …, 0)`, the roots being
`-ξ₀ ± |ξ'|` (`MvPolynomial.isStrictlyHyperbolicWrt_neg_X_sq_add_sum_X_sq`), while `ξ₀²` is
hyperbolic but not strictly hyperbolic.

The main result is that a strictly hyperbolic polynomial is hyperbolic
(`MvPolynomial.IsStrictlyHyperbolicWrt.isHyperbolicWrt`, Gårding 1951; Hörmander II, §12.4):
so `P_m + Q` is hyperbolic with respect to `θ` whenever `P_m` is strictly
hyperbolic and `Q` has lower degree, whatever the lower order terms `Q`
(`MvPolynomial.IsStrictlyHyperbolicWrt.isHyperbolicWrt_add`). This fails for
hyperbolic `P_m` with multiple characteristics: `-ξ₀² + iξ₁`, the symbol of `∂ₜ² + ∂ₓ`, is not
hyperbolic with respect to `(1, 0)`, although `-ξ₀²` is
(`MvPolynomial.not_isHyperbolicWrt_neg_X_sq_add_I_mul_X`).

The proof goes through the lower bound
(`IsStrictlyHyperbolicWrt.exists_pos_mul_abs_mul_pow_le_norm_eval_homogeneousComponent`)

`c |τ| ρ^(m - 1) ≤ |P_m(ξ + iτθ)|`, `ρ = max ‖ξ‖ |τ|`,

for real `ξ` and `τ`, with `c > 0`. Since the lower order terms of `P` are `O(ρ^(m - 1))` for
`|τ| ≥ 1`, they cannot cancel `P_m(ξ + iτθ)` once `|τ|` is large. By homogeneity it suffices to
prove the lower bound on the unit sphere of `(ξ, τ)`. The restriction `f(z) = P_m(ξ + zθ)` has
only real roots, so `|f(0)| ≤ |f(iτ)|` and `|τ| |f'(0)| ≤ m |f(iτ)|`
(`Polynomial.norm_eval_ofReal_le_norm_eval_add_mul_I`,
`Polynomial.abs_mul_norm_eval_derivative_le`). The continuous function
`|f(0)| + |f'(0)| + |f(iτ)|` of `(ξ, τ)` does not vanish on the sphere, because `0` is not a
double root of `f` by strict hyperbolicity, and so has a positive minimum there.

## Main definitions

* `MvPolynomial.IsStrictlyHyperbolicWrt P θ`: the complex polynomial `P` is strictly hyperbolic
  with respect to the real direction `θ`.

## Main results

* `MvPolynomial.isStrictlyHyperbolicWrt_add_iff`: strict hyperbolicity is unchanged by adding
  terms of lower degree.
* `MvPolynomial.isStrictlyHyperbolicWrt_neg_X_sq_add_sum_X_sq`: the wave polynomial
  `-ξ₀² + |ξ'|²` is strictly hyperbolic with respect to `(1, 0, …, 0)`.
* `IsStrictlyHyperbolicWrt.exists_pos_mul_abs_mul_pow_le_norm_eval_homogeneousComponent`: the lower
  bound `c |τ| max(‖ξ‖, |τ|)^(m - 1) ≤ |P_m(ξ + iτθ)|`.
* `MvPolynomial.IsStrictlyHyperbolicWrt.isHyperbolicWrt`: a strictly hyperbolic polynomial is
  hyperbolic.
* `MvPolynomial.IsStrictlyHyperbolicWrt.isHyperbolicWrt_add`: if `P` is strictly hyperbolic,
  then `P + Q` is hyperbolic for every `Q` of lower degree.
* `MvPolynomial.not_isHyperbolicWrt_neg_X_sq_add_I_mul_X`: `-ξ₀² + iξ₁` is not hyperbolic, so
  strictness cannot be dropped.

## References

* L. Gårding, *Linear hyperbolic partial differential equations with constant coefficients*,
  Acta Math. 85 (1951), 1–62.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators II*, Springer, 1983,
  §12.4.
-/

public section

open Complex

namespace MvPolynomial

variable {ι : Type*} {P Q : MvPolynomial ι ℂ} {θ : ι → ℝ}

/-- A complex polynomial `P` of total degree `m`, with principal part
`P_m = homogeneousComponent m P`, is *strictly hyperbolic with respect to* the real direction `θ`
if `P_m(θ) ≠ 0` and, for every real `ξ` not parallel to `θ`, `s ↦ P_m(ξ + sθ)` has `m` distinct
real roots. -/
structure IsStrictlyHyperbolicWrt (P : MvPolynomial ι ℂ) (θ : ι → ℝ) : Prop where
  /-- The principal part of a strictly hyperbolic polynomial does not vanish at the direction. -/
  eval_homogeneousComponent_ne_zero :
    eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P) ≠ 0
  /-- On every real line in the direction `θ` that does not pass through the origin, the principal
  part has as many distinct real roots as its degree. -/
  exists_injective_eval_homogeneousComponent_eq_zero (ξ : ι → ℝ) (hξ : ∀ c : ℝ, ξ ≠ c • θ) :
    ∃ s : Fin P.totalDegree → ℝ, Function.Injective s ∧
      ∀ k, eval (fun i ↦ (ξ i : ℂ) + s k * θ i) (homogeneousComponent P.totalDegree P) = 0

/-- Strict hyperbolicity only depends on the principal part: adding a polynomial of lower degree
does not change it. -/
theorem isStrictlyHyperbolicWrt_add_iff (hQ : Q.totalDegree < P.totalDegree) :
    IsStrictlyHyperbolicWrt (P + Q) θ ↔ IsStrictlyHyperbolicWrt P θ := by
  have hdeg : (P + Q).totalDegree = P.totalDegree := totalDegree_add_eq_left_of_totalDegree_lt hQ
  have hcomp : homogeneousComponent (P + Q).totalDegree (P + Q) =
      homogeneousComponent P.totalDegree P := by
    rw [hdeg, map_add, homogeneousComponent_eq_zero _ _ hQ, add_zero]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨hcomp ▸ h₁, fun ξ hξ ↦ ?_⟩
    obtain ⟨s, hs, hroot⟩ := h₂ ξ hξ
    exact ⟨s ∘ Fin.cast hdeg.symm, hs.comp (Fin.cast_injective _), fun k ↦ hcomp ▸ hroot _⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨hcomp ▸ h₁, fun ξ hξ ↦ ?_⟩
    obtain ⟨s, hs, hroot⟩ := h₂ ξ hξ
    exact ⟨s ∘ Fin.cast hdeg, hs.comp (Fin.cast_injective _), fun k ↦ hcomp ▸ hroot _⟩

/-- The wave polynomial `-ξ₀² + |ξ'|²` of `∂ₜ² - Δ` in `n` space dimensions is strictly hyperbolic
with respect to the time direction `(1, 0, …, 0)`: for `ξ' ≠ 0` the roots of
`s ↦ -(ξ₀ + s)² + |ξ'|²` are the distinct reals `-ξ₀ ± |ξ'|`. -/
theorem isStrictlyHyperbolicWrt_neg_X_sq_add_sum_X_sq (n : ℕ) :
    IsStrictlyHyperbolicWrt (-X 0 ^ 2 + ∑ i : Fin n, X i.succ ^ 2 : MvPolynomial (Fin (n + 1)) ℂ)
      (Pi.single 0 1) := by
  set W : MvPolynomial (Fin (n + 1)) ℂ := -X 0 ^ 2 + ∑ i : Fin n, X i.succ ^ 2
  have hhom : W.IsHomogeneous 2 :=
    (isHomogeneous_X_pow _ _).neg.add (IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X_pow _ _)
  have hθ : eval (fun i ↦ ((Pi.single 0 1 : Fin (n + 1) → ℝ) i : ℂ)) W = -1 := by
    simp [W, Pi.single_apply, Fin.succ_ne_zero]
  have hdeg : W.totalDegree = 2 := hhom.totalDegree fun h ↦ by simp [h] at hθ
  refine ⟨by rw [hdeg, homogeneousComponent_eq_self hhom, hθ]; norm_num, fun ξ hξ ↦ ?_⟩
  rw [hdeg, homogeneousComponent_eq_self hhom]
  -- `ξ` is not parallel to `θ`, so `|ξ'| > 0`.
  set r := Real.sqrt (∑ i : Fin n, ξ i.succ ^ 2)
  have hr : 0 < r := by
    refine Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) fun h ↦ hξ (ξ 0) ?_)
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (ξ i.succ)).1 h.symm
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simpa [Fin.succ_ne_zero] using h' j (Finset.mem_univ _)
  have hr2 : (r : ℂ) ^ 2 = ∑ i : Fin n, (ξ i.succ : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ ∑ i : Fin n, ξ i.succ ^ 2)
  refine ⟨![-ξ 0 + r, -ξ 0 - r], fun a b hab ↦ ?_, fun k ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd (by simp at hab; linarith) hr.ne'
  · fin_cases k
    · simp [W, Pi.single_apply, Fin.succ_ne_zero, ← hr2]
    · simp [W, Pi.single_apply, Fin.succ_ne_zero, ← hr2]
      ring

namespace IsStrictlyHyperbolicWrt

/-! ### The restriction of the principal part to a line -/

/-- The restriction `z ↦ P_m(η + zθ)` of the principal part of `P` to the complex line through
the real point `η` in the direction `θ`. -/
private noncomputable abbrev restrict (P : MvPolynomial ι ℂ) (θ η : ι → ℝ) : Polynomial ℂ :=
  aeval (fun i ↦ Polynomial.C (η i : ℂ) + Polynomial.C (θ i : ℂ) * Polynomial.X)
    (homogeneousComponent P.totalDegree P)

private theorem eval_restrict (P : MvPolynomial ι ℂ) (θ η : ι → ℝ) (z : ℂ) :
    (restrict P θ η).eval z =
      eval (fun i ↦ (η i : ℂ) + z * θ i) (homogeneousComponent P.totalDegree P) :=
  eval_aeval_ofReal_add_mul_X _ η θ z

private theorem natDegree_restrict (hP : IsStrictlyHyperbolicWrt P θ) (η : ι → ℝ) :
    (restrict P θ η).natDegree = P.totalDegree :=
  natDegree_aeval_C_add_C_mul_X_of_isHomogeneous (homogeneousComponent_isHomogeneous _ _) _
    hP.eval_homogeneousComponent_ne_zero

private theorem restrict_ne_zero (hP : IsStrictlyHyperbolicWrt P θ) (η : ι → ℝ) :
    restrict P θ η ≠ 0 :=
  aeval_C_add_C_mul_X_ne_zero_of_isHomogeneous (homogeneousComponent_isHomogeneous _ _) _
    hP.eval_homogeneousComponent_ne_zero

/-- On the line through a multiple of `θ`, `P_m(cθ + zθ) = (c + z)^m P_m(θ)`. -/
private theorem eval_smul_add_mul (P : MvPolynomial ι ℂ) (θ : ι → ℝ) (c : ℝ) (z : ℂ) :
    eval (fun i ↦ ((c • θ) i : ℂ) + z * θ i) (homogeneousComponent P.totalDegree P) =
      (c + z) ^ P.totalDegree *
        eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P) := by
  rw [← (homogeneousComponent_isHomogeneous _ _).eval_smul]
  refine congrArg (fun x ↦ eval x _) ?_
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul]
  ring

/-- On the line through `cθ`, the only root of the restriction is `-c`, since
`P_m(cθ + zθ) = (c + z)^m P_m(θ)` and `P_m(θ) ≠ 0`. -/
private theorem eq_neg_of_eval_restrict_smul_eq_zero (hP : IsStrictlyHyperbolicWrt P θ) {c : ℝ}
    {z : ℂ} (hz : (restrict P θ (c • θ)).eval z = 0) : z = -c := by
  rw [eval_restrict, eval_smul_add_mul] at hz
  linear_combination (pow_eq_zero_iff'.1 ((mul_eq_zero.1 hz).resolve_right
    hP.eval_homogeneousComponent_ne_zero)).1

/-- Off the multiples of `θ`, the roots of the restriction are the `m` distinct real roots given
by strict hyperbolicity. -/
private theorem roots_restrict_eq (hP : IsStrictlyHyperbolicWrt P θ) {η : ι → ℝ}
    (hη : ∀ c : ℝ, η ≠ c • θ) :
    ∃ s : Fin P.totalDegree → ℝ, Function.Injective s ∧
      (restrict P θ η).roots = Finset.univ.val.map fun k ↦ (s k : ℂ) := by
  obtain ⟨s, hs, hroot⟩ := hP.exists_injective_eval_homogeneousComponent_eq_zero η hη
  refine ⟨s, hs, (Multiset.eq_of_le_of_card_le ?_ ?_).symm⟩
  · have hnd : (Finset.univ.val.map fun k ↦ (s k : ℂ)).Nodup :=
      Finset.univ.nodup.map (ofReal_injective.comp hs)
    refine (Multiset.le_iff_subset hnd).2 fun z hz ↦ ?_
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hz
    rw [Polynomial.mem_roots (hP.restrict_ne_zero η), Polynomial.IsRoot, eval_restrict]
    exact hroot k
  · simpa [hP.natDegree_restrict η] using Polynomial.card_roots' (restrict P θ η)

/-- Every root of the restriction of the principal part is real. -/
private theorem im_eq_zero_of_mem_roots (hP : IsStrictlyHyperbolicWrt P θ) (η : ι → ℝ) :
    ∀ z ∈ (restrict P θ η).roots, z.im = 0 := by
  intro z hz
  by_cases hη : ∃ c : ℝ, η = c • θ
  · obtain ⟨c, rfl⟩ := hη
    rw [Polynomial.mem_roots (hP.restrict_ne_zero _), Polynomial.IsRoot] at hz
    simp [hP.eq_neg_of_eval_restrict_smul_eq_zero hz]
  · simp only [not_exists] at hη
    obtain ⟨s, -, hs⟩ := hP.roots_restrict_eq hη
    rw [hs] at hz
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ofReal_im _

/-! ### The lower bound -/

/-- For `|σ| ≤ 1`, `|σ| (|f(0)| + |f'(0)| + |f(iσ)|) ≤ (m + 2) |f(iσ)|`, since the restriction
`f(z) = P_m(η + zθ)` of degree `m` has only real roots. -/
private theorem abs_mul_le (hP : IsStrictlyHyperbolicWrt P θ) (η : ι → ℝ) {σ : ℝ}
    (hσ : |σ| ≤ 1) :
    |σ| * (‖(restrict P θ η).eval 0‖ + ‖(Polynomial.derivative (restrict P θ η)).eval 0‖ +
      ‖(restrict P θ η).eval (σ * I)‖) ≤
        (P.totalDegree + 2) * ‖(restrict P θ η).eval (σ * I)‖ := by
  have h₁ := Polynomial.norm_eval_ofReal_le_norm_eval_add_mul_I (hP.im_eq_zero_of_mem_roots η) 0 σ
  have h₂ := Polynomial.abs_mul_norm_eval_derivative_le (hP.im_eq_zero_of_mem_roots η) 0 σ
  rw [hP.natDegree_restrict] at h₂
  simp only [ofReal_zero, zero_add] at h₁ h₂
  have h₃ := mul_le_of_le_one_left (norm_nonneg ((restrict P θ η).eval 0)) hσ
  have h₄ := mul_le_of_le_one_left (norm_nonneg ((restrict P θ η).eval (σ * I))) hσ
  linarith

section LowerBound

variable [Fintype ι]

private theorem eval_derivative_restrict_zero (P : MvPolynomial ι ℂ) (θ η : ι → ℝ) :
    (Polynomial.derivative (restrict P θ η)).eval 0 = eval (fun i ↦ (η i : ℂ))
      (∑ i, (θ i : ℂ) • pderiv i (homogeneousComponent P.totalDegree P)) := by
  rw [restrict, derivative_aeval_C_add_C_mul_X, eval_aeval_C_add_C_mul_X, zero_smul, add_zero]

omit [Fintype ι] in
/-- The function `(η, σ) ↦ |f(0)| + |f'(0)| + |f(iσ)|` for the restriction `f(z) = P_m(η + zθ)` is
continuous: its three terms are values of polynomials. -/
private theorem continuous_restrict [Finite ι] (P : MvPolynomial ι ℂ) (θ : ι → ℝ) :
    Continuous fun y : (ι → ℝ) × ℝ ↦ ‖(restrict P θ y.1).eval 0‖ +
      ‖(Polynomial.derivative (restrict P θ y.1)).eval 0‖ +
        ‖(restrict P θ y.1).eval (y.2 * I)‖ := by
  have := Fintype.ofFinite ι
  simp only [eval_derivative_restrict_zero, eval_restrict, zero_mul, add_zero]
  have hc : ∀ R : MvPolynomial ι ℂ, Continuous fun x : ι → ℂ ↦ eval x R :=
    fun R ↦ continuous_eval R
  refine ((((hc _).comp ?_).norm.add ((hc _).comp ?_).norm).add ((hc _).comp ?_).norm) <;>
    exact continuous_pi fun i ↦ by fun_prop

/-- On the unit sphere of `(η, σ)`, the values `f(0)`, `f'(0)` and `f(iσ)` of the restriction
`f(z) = P_m(η + zθ)` do not all vanish. -/
private theorem pos_of_max_eq_one (hP : IsStrictlyHyperbolicWrt P θ) {η : ι → ℝ} {σ : ℝ}
    (h : max ‖η‖ |σ| = 1) :
    0 < ‖(restrict P θ η).eval 0‖ + ‖(Polynomial.derivative (restrict P θ η)).eval 0‖ +
      ‖(restrict P θ η).eval (σ * I)‖ := by
  classical
  refine lt_of_le_of_ne (by positivity) fun hsum ↦ ?_
  -- A sum of norms vanishes only if every term does.
  obtain ⟨h01, h2⟩ := (add_eq_zero_iff_of_nonneg_left (by positivity) (norm_nonneg _)).1 hsum.symm
  obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg_left (norm_nonneg _) (norm_nonneg _)).1 h01
  rw [norm_eq_zero] at h0 h1 h2
  by_cases hη : ∃ c : ℝ, η = c • θ
  · -- On the line through `cθ`, the only root of `f` is `-c`: `f(0) = 0` forces `c = 0`, and
    -- then `f(iσ) = 0` forces `σ = 0`, which is not on the sphere.
    obtain ⟨c, rfl⟩ := hη
    have hc : c = 0 := by simpa using hP.eq_neg_of_eval_restrict_smul_eq_zero h0
    subst hc
    have hσ : σ = 0 := by simpa using hP.eq_neg_of_eval_restrict_smul_eq_zero h2
    simp [hσ] at h
  · -- Off the multiples of `θ`, the roots of `f` are simple, so `0` is not a double root.
    simp only [not_exists] at hη
    obtain ⟨s, hs, hroots⟩ := hP.roots_restrict_eq hη
    have hmult : 1 < (restrict P θ η).rootMultiplicity 0 :=
      (Polynomial.one_lt_rootMultiplicity_iff_isRoot (hP.restrict_ne_zero η)).2 ⟨h0, h1⟩
    rw [← Polynomial.count_roots, hroots] at hmult
    exact (Multiset.nodup_iff_count_le_one.1
      (Finset.univ.nodup.map (ofReal_injective.comp hs)) 0).not_gt hmult

/-- **The lower bound for strictly hyperbolic polynomials.** If `P`, of total degree `m ≠ 0`, is
strictly hyperbolic with respect to `θ`, then for some `c > 0` its principal part satisfies
`c |τ| max(‖ξ‖, |τ|)^(m - 1) ≤ |P_m(ξ + iτθ)|` for all real `ξ` and `τ`. -/
theorem exists_pos_mul_abs_mul_pow_le_norm_eval_homogeneousComponent
    (hP : IsStrictlyHyperbolicWrt P θ) (hm : P.totalDegree ≠ 0) :
    ∃ c > 0, ∀ (ξ : ι → ℝ) (τ : ℝ), c * |τ| * max ‖ξ‖ |τ| ^ (P.totalDegree - 1) ≤
      ‖eval (fun i ↦ (ξ i : ℂ) + τ * I * θ i) (homogeneousComponent P.totalDegree P)‖ := by
  -- The minimum of `|f(0)| + |f'(0)| + |f(iσ)|` on the unit sphere of `(η, σ)` is positive.
  let Φ : (ι → ℝ) × ℝ → ℝ := fun y ↦ ‖(restrict P θ y.1).eval 0‖ +
    ‖(Polynomial.derivative (restrict P θ y.1)).eval 0‖ + ‖(restrict P θ y.1).eval (y.2 * I)‖
  have hΦ : Continuous Φ := continuous_restrict P θ
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : (ι → ℝ) × ℝ) 1).exists_isMinOn
    ⟨(0, 1), by simp⟩ hΦ.continuousOn
  have hpos : 0 < Φ y₀ := hP.pos_of_max_eq_one (by simpa [Prod.norm_def] using hy₀)
  refine ⟨Φ y₀ / (P.totalDegree + 2), by positivity, fun ξ τ ↦ ?_⟩
  have hτρ : |τ| ≤ max ‖ξ‖ |τ| := le_max_right _ _
  generalize hρdef : max ‖ξ‖ |τ| = ρ at hτρ ⊢
  rcases ((abs_nonneg τ).trans hτρ).eq_or_lt with hρ | hρ
  · have hτ : τ = 0 := abs_eq_zero.1 (le_antisymm (hρ ▸ hτρ) (abs_nonneg _))
    simp [hτ]
  -- Rescale `(ξ, τ)` to the point `(η, σ) = ρ⁻¹ (ξ, τ)` of the unit sphere.
  set η := ρ⁻¹ • ξ
  set σ := ρ⁻¹ * τ
  have hy : max ‖η‖ |σ| = 1 := by
    simp only [η, σ, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hρ]
    rw [← mul_max_of_nonneg _ _ (inv_nonneg.2 hρ.le), hρdef, inv_mul_cancel₀ hρ.ne']
  have hσ : |σ| ≤ 1 := hy ▸ le_max_right _ _
  have hmin' : Φ y₀ ≤ Φ (η, σ) := hmin (by simpa [Prod.norm_def] using hy)
  have hkey := hP.abs_mul_le η hσ
  have hscale : eval (fun i ↦ (ξ i : ℂ) + τ * I * θ i) (homogeneousComponent P.totalDegree P) =
      (ρ : ℂ) ^ P.totalDegree * (restrict P θ η).eval (σ * I) := by
    rw [eval_restrict, ← (homogeneousComponent_isHomogeneous _ _).eval_smul]
    refine congrArg (fun x ↦ eval x _) ?_
    funext i
    have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    simp only [Pi.smul_apply, smul_eq_mul, η, σ, ofReal_mul, ofReal_inv]
    field_simp
  rw [hscale, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ.le]
  have hσρ : |τ| = ρ * |σ| := by
    rw [abs_mul, abs_inv, abs_of_pos hρ, mul_inv_cancel_left₀ hρ.ne']
  have hm' : ρ ^ P.totalDegree = ρ * ρ ^ (P.totalDegree - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)]
  calc Φ y₀ / (P.totalDegree + 2) * |τ| * ρ ^ (P.totalDegree - 1) =
        ρ * ρ ^ (P.totalDegree - 1) * (|σ| * Φ y₀) / (P.totalDegree + 2) := by
          rw [hσρ]; ring
    _ ≤ ρ * ρ ^ (P.totalDegree - 1) * (|σ| * Φ (η, σ)) / (P.totalDegree + 2) := by gcongr
    _ ≤ ρ * ρ ^ (P.totalDegree - 1) *
        ((P.totalDegree + 2) * ‖(restrict P θ η).eval (σ * I)‖) / (P.totalDegree + 2) := by
          gcongr
    _ = ρ ^ P.totalDegree * ‖(restrict P θ η).eval (σ * I)‖ := by
          rw [hm']; field_simp

/-- `‖ξ + iτθ‖ ≤ max(‖ξ‖, |τ|) (1 + ‖θ‖)` for the sup norms. -/
private theorem norm_add_mul_I_mul_le (ξ θ : ι → ℝ) (τ : ℝ) :
    ‖fun i ↦ (ξ i : ℂ) + τ * I * θ i‖ ≤ max ‖ξ‖ |τ| * (1 + ‖θ‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  calc ‖(ξ i : ℂ) + τ * I * θ i‖ ≤ ‖(ξ i : ℂ)‖ + ‖(τ : ℂ) * I * θ i‖ := norm_add_le _ _
    _ = ‖ξ i‖ + |τ| * ‖θ i‖ := by simp
    _ ≤ max ‖ξ‖ |τ| + max ‖ξ‖ |τ| * ‖θ‖ := by
      gcongr
      · exact (norm_le_pi_norm ξ i).trans (le_max_left _ _)
      · exact le_max_right _ _
      · exact norm_le_pi_norm θ i
    _ = max ‖ξ‖ |τ| * (1 + ‖θ‖) := by ring

end LowerBound

/-- The main theorem for finitely many variables: the lower order terms of `P` are
`O(max(‖ξ‖, |τ|)^(m - 1))` for `|τ| ≥ 1`, so they cannot cancel `P_m(ξ + iτθ)` for large `|τ|`. -/
private theorem isHyperbolicWrt_of_finite [Finite ι] (hP : IsStrictlyHyperbolicWrt P θ) :
    IsHyperbolicWrt P θ := by
  have := Fintype.ofFinite ι
  refine ⟨hP.eval_homogeneousComponent_ne_zero, ?_⟩
  rcases eq_or_ne P.totalDegree 0 with hm | hm
  · -- A strictly hyperbolic polynomial of degree `0` is a nonzero constant.
    have h := hP.eval_homogeneousComponent_ne_zero
    rw [hm, homogeneousComponent_zero, eval_C] at h
    refine ⟨0, fun ξ τ _ ↦ ?_⟩
    rwa [totalDegree_eq_zero_iff_eq_C.1 hm, eval_C]
  obtain ⟨c, hc, hlow⟩ := hP.exists_pos_mul_abs_mul_pow_le_norm_eval_homogeneousComponent hm
  -- `P = P_m + R` with `R` of degree at most `m - 1`.
  set R := ∑ k ∈ Finset.range P.totalDegree, homogeneousComponent k P
  have hPR : P = homogeneousComponent P.totalDegree P + R := by
    conv_lhs => rw [← sum_homogeneousComponent P, Finset.sum_range_succ, add_comm]
  have hR : R.totalDegree ≤ P.totalDegree - 1 := totalDegree_finsetSum_le fun k hk ↦
    (homogeneousComponent_isHomogeneous k P).totalDegree_le.trans
      (Nat.le_sub_one_of_lt (Finset.mem_range.1 hk))
  -- For `|τ| ≥ 1`, `|R(ξ + iτθ)| ≤ K ρ^(m - 1)` with `ρ = max ‖ξ‖ |τ|`, and
  -- `|P_m(ξ + iτθ)| ≥ c |τ| ρ^(m - 1)` is larger once `|τ| > K / c`.
  set K := R.l1Norm * (1 + ‖θ‖) ^ (P.totalDegree - 1)
  refine ⟨max 1 (K / c), fun ξ τ hτ ↦ ?_⟩
  have hτ1 : 1 ≤ |τ| := by
    rw [abs_of_neg (by linarith [le_max_left 1 (K / c)])]
    linarith [le_max_left 1 (K / c)]
  have hτK : K < c * |τ| := by
    rw [← div_lt_iff₀' hc, abs_of_neg (by linarith [le_max_left 1 (K / c)])]
    linarith [le_max_right 1 (K / c)]
  set w : ι → ℂ := fun i ↦ (ξ i : ℂ) + τ * I * θ i
  have hρ1 : 1 ≤ max ‖ξ‖ |τ| := hτ1.trans (le_max_right _ _)
  have hw : max 1 ‖w‖ ≤ max ‖ξ‖ |τ| * (1 + ‖θ‖) :=
    max_le (hρ1.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (norm_nonneg _)))) (norm_add_mul_I_mul_le ξ θ τ)
  have hRw : ‖eval w R‖ ≤ K * max ‖ξ‖ |τ| ^ (P.totalDegree - 1) := by
    refine (norm_eval_le_l1Norm_mul_max_one_pow R w).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (l1Norm_nonneg R)
    exact (pow_le_pow_right₀ (le_max_left _ _) hR).trans
      (pow_le_pow_left₀ (by positivity) (by rwa [mul_comm]) _)
  intro h0
  rw [hPR, eval_add, add_eq_zero_iff_eq_neg] at h0
  have hlow' : c * |τ| * max ‖ξ‖ |τ| ^ (P.totalDegree - 1) ≤
      ‖eval w (homogeneousComponent P.totalDegree P)‖ := hlow ξ τ
  rw [h0, norm_neg] at hlow'
  have hpow : 0 < max ‖ξ‖ |τ| ^ (P.totalDegree - 1) := by positivity
  nlinarith [hlow'.trans hRw]

/-! ### Reduction to finitely many variables -/

section Rename

variable {κ : Type*} {f : κ → ι}

/-- Strict hyperbolicity of `rename f P` with respect to `θ` gives strict hyperbolicity of `P` with
respect to `θ ∘ f`: a real point of `κ` not parallel to `θ ∘ f` extends to a real point of `ι` not
parallel to `θ`. -/
private theorem of_rename (hf : Function.Injective f) {P : MvPolynomial κ ℂ}
    (hP : IsStrictlyHyperbolicWrt (rename f P) θ) : IsStrictlyHyperbolicWrt P (θ ∘ f) := by
  have hdeg := totalDegree_rename_of_injective hf P
  have hcomp : homogeneousComponent (rename f P).totalDegree (rename f P) =
      rename f (homogeneousComponent P.totalDegree P) := by
    rw [hdeg, rename_homogeneousComponent]
  refine ⟨?_, fun ξ hξ ↦ ?_⟩
  · simpa [hcomp, eval_rename, Function.comp_def] using hP.eval_homogeneousComponent_ne_zero
  have hξ' : Function.extend f ξ 0 ∘ f = ξ := _root_.funext (hf.extend_apply ξ 0)
  obtain ⟨s, hs, hroot⟩ :=
    hP.exists_injective_eval_homogeneousComponent_eq_zero (Function.extend f ξ 0)
      fun c hc ↦ hξ c (by rw [← hξ', hc]; funext i; simp)
  refine ⟨s ∘ Fin.cast hdeg.symm, hs.comp (Fin.cast_injective _), fun k ↦ ?_⟩
  have h := hroot (Fin.cast hdeg.symm k)
  rw [hcomp, eval_rename] at h
  simpa only [Function.comp_def, hf.extend_apply] using h

end Rename

/-- **Strictly hyperbolic polynomials are hyperbolic** (Gårding 1951). If `P` is strictly
hyperbolic with respect to `θ`, then it is hyperbolic with respect to `θ`. For the lower order
terms see `MvPolynomial.IsStrictlyHyperbolicWrt.isHyperbolicWrt_add`. -/
theorem isHyperbolicWrt (hP : IsStrictlyHyperbolicWrt P θ) : IsHyperbolicWrt P θ := by
  -- `P` only involves finitely many variables.
  obtain ⟨s, P, rfl⟩ := exists_finset_rename P
  exact (isHyperbolicWrt_of_finite (hP.of_rename Subtype.val_injective)).rename

/-- **Strict hyperbolicity is stable under lower order terms** (Gårding 1951). If `P` is strictly
hyperbolic with respect to `θ`, then `P + Q` is hyperbolic with respect to `θ` for every `Q` of
lower total degree. -/
theorem isHyperbolicWrt_add (hP : IsStrictlyHyperbolicWrt P θ)
    (hQ : Q.totalDegree < P.totalDegree) : IsHyperbolicWrt (P + Q) θ :=
  ((isStrictlyHyperbolicWrt_add_iff hQ).2 hP).isHyperbolicWrt

end IsStrictlyHyperbolicWrt

/-- Strictness cannot be dropped from `MvPolynomial.IsStrictlyHyperbolicWrt.isHyperbolicWrt_add`:
the principal part `-ξ₀²` is hyperbolic with respect to `(1, 0)`, but the symbol `-ξ₀² + iξ₁` of
`∂ₜ² + ∂ₓ` is not, since it vanishes at `(τ, 2τ²) + iτ(1, 0)` for every real `τ`. -/
theorem not_isHyperbolicWrt_neg_X_sq_add_I_mul_X :
    ¬ IsHyperbolicWrt (-X 0 ^ 2 + C I * X 1 : MvPolynomial (Fin 2) ℂ) (Pi.single 0 1) := by
  rintro ⟨-, τ₀, h⟩
  refine h ![-|τ₀| - 1, 2 * (-|τ₀| - 1) ^ 2] (-|τ₀| - 1) (by linarith [le_abs_self τ₀]) ?_
  simp [Pi.single_apply]
  linear_combination -(-((|τ₀| : ℝ) : ℂ) - 1) ^ 2 * I_sq

end MvPolynomial
