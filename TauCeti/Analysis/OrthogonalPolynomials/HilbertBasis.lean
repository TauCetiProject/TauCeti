/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.OrthogonalPolynomials.System
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation

/-!
# Orthogonal expansions in polynomials

Let `μ` be a measure on `ℝ` with one finite exponential moment, `∫ e^{a|x|} dμ < ∞` for some
`a > 0`; every finite measure concentrated on a bounded interval is one. Then the polynomials are
dense in `L²(μ; 𝕜)` for `𝕜 = ℝ` or `ℂ`, so every `f` in this space is the sum of its expansion in
any orthogonal system `p` for `μ`,
`f = ∑ₙ λₙ pₙ` with `λₙ = hₙ⁻¹ ∫ pₙ f dμ` and `hₙ = ∫ pₙ² dμ`,
and `∑ₙ hₙ |λₙ|² = ‖f‖²`.

The support of `μ` may be finite. Then `hₙ = 0` and `pₙ = 0` in `L²(μ)` from some `n` on, and with
`0⁻¹ = 0` the expansion is a finite sum. If the support is infinite, the orthonormal polynomials
form a Hilbert basis.

In the statements, `g n` is the class of `p n` in `L²(μ; 𝕜)`: any element of this space that is
almost everywhere equal to `p n`.

## Main results

* `TauCeti.OrthogonalPolynomials.IsOrthogonal.hasSum_expansion`: the expansion of `f ∈ L²(μ; 𝕜)` in
  an orthogonal system.
* `TauCeti.OrthogonalPolynomials.IsOrthogonal.hasSum_normSq_mul_norm_sq`: Parseval's identity.
* `TauCeti.OrthogonalPolynomials.hasSum_orthonormal_expansion`: the expansion in the orthonormal
  polynomials.
* `TauCeti.OrthogonalPolynomials.exists_hilbertBasis_orthonormal`: the orthonormal polynomials form
  a Hilbert basis when the support of `μ` is infinite.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 5.7.4, p. 264 (a finite interval).
* *NIST Digital Library of Mathematical Functions*, 18.2.24–18.2.25.
-/

public section

open MeasureTheory Polynomial
open scoped InnerProductSpace

namespace TauCeti.OrthogonalPolynomials

variable {𝕜 : Type*} [RCLike 𝕜] {μ : Measure ℝ} {p : ℕ → ℝ[X]} {g : ℕ → Lp 𝕜 2 μ}

/-- The inner product in `L²(μ; 𝕜)` with the class `u` of a real polynomial on the left. -/
private theorem inner_eq_integral {q : ℝ[X]} {u : Lp 𝕜 2 μ}
    (hu : u =ᵐ[μ] fun x ↦ algebraMap ℝ 𝕜 (q.eval x)) (f : Lp 𝕜 2 μ) :
    ⟪u, f⟫_𝕜 = ∫ x, algebraMap ℝ 𝕜 (q.eval x) * f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu] with x hx
  rw [hx, RCLike.inner_apply, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, mul_comm]

/-- The inner product of the classes of two real polynomials is their pairing. -/
private theorem inner_eq_pairing {q r : ℝ[X]} {u v : Lp 𝕜 2 μ}
    (hu : u =ᵐ[μ] fun x ↦ algebraMap ℝ 𝕜 (q.eval x))
    (hv : v =ᵐ[μ] fun x ↦ algebraMap ℝ 𝕜 (r.eval x)) :
    ⟪u, v⟫_𝕜 = (pairing μ q r : 𝕜) := by
  rw [inner_eq_integral hu, pairing_def, ← integral_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hv] with x hx
  simp [hx]

/-- The squared norm of the class of a real polynomial is its pairing with itself. -/
private theorem norm_sq_eq_pairing {q : ℝ[X]} {u : Lp 𝕜 2 μ}
    (hu : u =ᵐ[μ] fun x ↦ algebraMap ℝ 𝕜 (q.eval x)) : ‖u‖ ^ 2 = pairing μ q q := by
  have h := inner_eq_pairing hu hu
  rw [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

/-- Under one exponential moment, only `0` is orthogonal to all members of a sequence of polynomials
of degrees `0, 1, 2, …`. -/
private theorem orthogonal_span_range_eq_bot
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x ↦ Real.exp (a * |x|)) μ)
    (hdeg : ∀ n, (p n).degree = n)
    (hg : ∀ n, g n =ᵐ[μ] fun x ↦ algebraMap ℝ 𝕜 ((p n).eval x)) :
    (Submodule.span 𝕜 (Set.range g))ᗮ = ⊥ := by
  -- The completeness theorem is stated for `μ` with a density; take the density `1`.
  suffices H : ∀ ν : Measure ℝ, ν = μ → ∀ u : ℕ → Lp 𝕜 2 ν,
      (∀ n, u n =ᵐ[ν] fun x ↦ algebraMap ℝ 𝕜 ((p n).eval x)) →
      (Submodule.span 𝕜 (Set.range u))ᗮ = ⊥ → (Submodule.span 𝕜 (Set.range g))ᗮ = ⊥ by
    have hν : μ.withDensity (fun _ ↦ ENNReal.ofReal 1) = μ := by simp
    have hmem := memLp_two_bareNormalized (𝕜 := 𝕜) (hν.symm ▸ hexp) p fun _ ↦ 1
    refine H _ hν _ (fun n ↦ ?_) (orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := 𝕜) p
      (fun _ ↦ 1) (fun _ ↦ 1) hdeg (fun _ ↦ one_pos) (hν.symm ▸ hexp) hmem)
    simpa using coeFn_bareNormalizedLp (𝕜 := 𝕜) (fun n x ↦ (p n).eval x) (fun _ ↦ 1) (fun _ ↦ 1)
      hmem n
  rintro _ rfl u hu h
  rwa [show g = u from funext fun n ↦ Lp.ext ((hg n).trans (hu n).symm)]

/-- **The orthogonal expansion.** If `μ` has one finite exponential moment and `p` is an orthogonal
system for `μ`, then every `f ∈ L²(μ; 𝕜)` is the sum of `λₙ pₙ` with `λₙ = hₙ⁻¹ ∫ pₙ f dμ`. Here
`g n` is the class of `p n`. -/
theorem IsOrthogonal.hasSum_expansion (hp : IsOrthogonal μ p)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x ↦ Real.exp (a * |x|)) μ)
    (hg : ∀ n, g n =ᵐ[μ] fun x ↦ algebraMap ℝ 𝕜 ((p n).eval x)) (f : Lp 𝕜 2 μ) :
    HasSum (fun n ↦
      ((normSq μ p n : 𝕜)⁻¹ * ∫ x, algebraMap ℝ 𝕜 ((p n).eval x) * f x ∂μ) • g n) f := by
  have horth : OrthogonalFamily 𝕜 (fun n ↦ 𝕜 ∙ g n) fun n ↦ (𝕜 ∙ g n).subtypeₗᵢ :=
    .of_pairwise fun m n hmn ↦ Submodule.isOrtho_span.2 <| by
      rintro _ rfl _ rfl
      rw [inner_eq_pairing (hg m) (hg n), hp.pairing_eq_zero m n hmn, RCLike.ofReal_zero]
  have hmem : f ∈ (⨆ n, 𝕜 ∙ g n).topologicalClosure := by
    rw [← Submodule.span_range_eq_iSup, Submodule.topologicalClosure_eq_top_iff.2
      (orthogonal_span_range_eq_bot hexp hp.degree_eq hg)]
    exact Submodule.mem_top
  refine (horth.hasSum_starProjection hmem).congr_fun fun n ↦ ?_
  rw [Submodule.starProjection_singleton, norm_sq_eq_pairing (hg n), ← normSq_def,
    inner_eq_integral (hg n), div_eq_inv_mul]

/-- **Parseval's identity** for an orthogonal system: `∑ₙ hₙ |λₙ|² = ‖f‖²`, where
`λₙ = hₙ⁻¹ ∫ pₙ f dμ` are the coefficients of the expansion of `f ∈ L²(μ; 𝕜)`. -/
theorem IsOrthogonal.hasSum_normSq_mul_norm_sq (hp : IsOrthogonal μ p)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x ↦ Real.exp (a * |x|)) μ) (f : Lp 𝕜 2 μ) :
    HasSum (fun n ↦ normSq μ p n *
      ‖(normSq μ p n : 𝕜)⁻¹ * ∫ x, algebraMap ℝ 𝕜 ((p n).eval x) * f x ∂μ‖ ^ 2) (‖f‖ ^ 2) := by
  have hg (n : ℕ) := (memLp_two_algebraMap_eval (𝕜 := 𝕜) hexp (p n)).coeFn_toLp
  refine (hasSum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := 𝕜) (fun m n hmn ↦ ?_)
    (hp.hasSum_expansion hexp hg f)).congr_fun fun n ↦ ?_
  · change ⟪_ • _, _ • _⟫_𝕜 = 0
    rw [inner_smul_left, inner_smul_right, inner_eq_pairing (hg m) (hg n),
      hp.pairing_eq_zero m n hmn, RCLike.ofReal_zero, mul_zero, mul_zero]
  · rw [norm_smul, mul_pow, norm_sq_eq_pairing (hg n), ← normSq_def, mul_comm]

/-- **The expansion in the orthonormal polynomials** (DLMF 18.2.24–18.2.25). If `μ` has one finite
exponential moment, every `f ∈ L²(μ; 𝕜)` is the sum of `(∫ qₙ f dμ) qₙ`, where `qₙ` is
`orthonormal μ n`. The support of `μ` may be finite: from its number of points on, `qₙ = 0`. -/
theorem hasSum_orthonormal_expansion
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x ↦ Real.exp (a * |x|)) μ) (f : Lp 𝕜 2 μ) :
    ∃ g : ℕ → Lp 𝕜 2 μ,
      (∀ n, g n =ᵐ[μ] fun x ↦ algebraMap ℝ 𝕜 ((orthonormal μ n).eval x)) ∧
      HasSum (fun n ↦
        (∫ x, algebraMap ℝ 𝕜 ((orthonormal μ n).eval x) * f x ∂μ) • g n) f := by
  have hg (n : ℕ) := (memLp_two_algebraMap_eval (𝕜 := 𝕜) hexp (monic μ n)).coeFn_toLp
  refine ⟨fun n ↦ (algebraMap ℝ 𝕜 (√(normSq μ (monic μ) n))⁻¹) •
    (memLp_two_algebraMap_eval hexp (monic μ n)).toLp _, fun n ↦ ?_, ?_⟩
  · filter_upwards [hg n, Lp.coeFn_smul (algebraMap ℝ 𝕜 (√(normSq μ (monic μ) n))⁻¹)
      ((memLp_two_algebraMap_eval (𝕜 := 𝕜) hexp (monic μ n)).toLp _)] with x hx hsmul
    rw [hsmul, Pi.smul_apply, hx, orthonormal_def, eval_mul, eval_C, map_mul, smul_eq_mul]
  · refine ((isOrthogonal_monic (integrable_pow_of_exp_moment hexp)).hasSum_expansion hexp hg
      f).congr_fun fun n ↦ ?_
    have hsq : (√(normSq μ (monic μ) n))⁻¹ * (√(normSq μ (monic μ) n))⁻¹ =
        (normSq μ (monic μ) n)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (normSq_nonneg _ _ _)]
    simp only [orthonormal_def, eval_mul, eval_C, map_mul, mul_assoc, integral_const_mul]
    rw [smul_smul, mul_right_comm, ← map_mul, hsq, map_inv₀]

/-- **The orthonormal polynomials form a Hilbert basis** of `L²(μ; 𝕜)` if `μ` has infinite support
and one finite exponential moment. -/
theorem exists_hilbertBasis_orthonormal (hμ : μ.support.Infinite)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x ↦ Real.exp (a * |x|)) μ) :
    ∃ b : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 μ),
      ∀ n, b n =ᵐ[μ] fun x ↦ algebraMap ℝ 𝕜 ((orthonormal μ n).eval x) := by
  obtain ⟨hp, hone, -⟩ := orthonormal_spec ⟨integrable_pow_of_exp_moment hexp, hμ⟩
  have hg (n : ℕ) := (memLp_two_algebraMap_eval (𝕜 := 𝕜) hexp (orthonormal μ n)).coeFn_toLp
  refine ⟨.mkOfOrthogonalEqBot (orthonormal_iff_ite.2 fun m n ↦ ?_)
    (orthogonal_span_range_eq_bot hexp hp.degree_eq hg), fun n ↦ ?_⟩
  · rw [inner_eq_pairing (hg m) (hg n), hp.pairing_eq, hone]
    split_ifs <;> simp
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact hg n

end TauCeti.OrthogonalPolynomials
