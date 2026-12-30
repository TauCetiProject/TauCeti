/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.WeightedOrthogonalBasis
public import TauCeti.Probability.Moments.VanishingMoments
public import Mathlib.Algebra.Polynomial.Sequence
import TauCeti.MeasureTheory.Function.L2Space.Integral

/-!
# Completeness of an orthogonal polynomial system from moment determinacy

`TauCeti.hilbertBasisOfWeightedMeasure` assembles a `HilbertBasis` of `L²(w·μ)` from an
orthogonality relation *and* a completeness hypothesis `(span …)ᗮ = ⊥`, but nothing in the library
discharges that hypothesis. This file supplies it for a family of polynomials of exact degree,
the case every classical orthogonal family falls under.

The mechanism is moment determinacy. If the weighted measure `w·μ` carries one finite
exponential moment then `TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp`
says a `g ∈ L²(w·μ)` orthogonal to every *monomial* vanishes. So the only thing completeness needs
of the family is that it **spans `ℝ[X]`**, and that is the hypothesis the core theorem takes.

Exact degrees are one sufficient route to spanning, not the content of the argument: a family with
`(p n).degree = n` spans, because over a field every nonzero leading coefficient is a unit
(`Polynomial.Sequence.span`). That case is kept as a corollary, since it is the one every classical
orthogonal family satisfies. Requiring `degree` rather than `natDegree` matters there:
`natDegree 0 = 0` would admit `p 0 = 0`, which silently destroys the basis.

## Main statements

* `TauCeti.memLp_two_algebraMap_eval` — polynomials lie in `L²` of a measure carrying one finite
  exponential moment, via `TauCeti.integrable_pow_of_exp_moment`.
* `TauCeti.memLp_two_bareNormalized` — the normalized-family `MemLp` obligation, discharged from
  that same exponential moment so callers need not repeat it.
* `TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot_of_span_eq_top` — the completeness input
  of `TauCeti.hilbertBasisOfWeightedMeasure`, from spanning alone.
* `TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot` — its exact-degree specialization.
* `TauCeti.orthogonal_span_range_polynomialEval_eq_bot` — unweighted polynomial classes.
-/

public section

namespace TauCeti

open MeasureTheory Polynomial

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every polynomial lies in `L²` of a measure carrying one finite exponential moment. -/
theorem memLp_two_algebraMap_eval {ν : Measure ℝ}
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) (q : Polynomial ℝ) :
    MemLp (fun x : ℝ => (algebraMap ℝ 𝕜) (q.eval x)) 2 ν :=
  memLp_algebraMap_eval_of_forall_integrable_pow (𝕜 := 𝕜) ENNReal.ofNat_ne_top
    (integrable_pow_of_exp_moment hexp) q

/-- Dividing by a constant keeps a polynomial in `L²`: `q/r` is again the evaluation of a
polynomial, namely `C r⁻¹ * q`. This also covers `r = 0`, where both sides are `0`. -/
theorem memLp_two_algebraMap_eval_div {ν : Measure ℝ}
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (q : Polynomial ℝ) (r : ℝ) :
    MemLp (fun x : ℝ => (algebraMap ℝ 𝕜) (q.eval x / r)) 2 ν := by
  simpa [div_eq_mul_inv, mul_comm] using
    memLp_two_algebraMap_eval (𝕜 := 𝕜) hexp (Polynomial.C r⁻¹ * q)

/-- The `MemLp` obligation of `TauCeti.bareNormalizedLp` for a polynomial family, discharged from
the one exponential moment that the completeness theorem already assumes. Supplied as the default
value of that theorem's `hmem` argument, so callers do not repeat this proof. -/
theorem memLp_two_bareNormalized {ν : Measure ℝ}
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (p : ℕ → Polynomial ℝ) (c : ℕ → ℝ) (n : ℕ) :
    MemLp (fun x : ℝ => (algebraMap ℝ 𝕜) ((p n).eval x / Real.sqrt (c n))) 2 ν :=
  memLp_two_algebraMap_eval_div (𝕜 := 𝕜) hexp (p n) _

/-- **Spanning transfers a vanishing integral from a family to every polynomial.** If every
pairing `q ↦ ∫ q(x)·G(x)` is integrable, each pairing against a member `p n` vanishes, and the
`p n` span `ℝ[X]`, then the pairing against every polynomial vanishes.

Stated for an arbitrary measure and integrand: those three are the only inputs. -/
private theorem integral_algebraMap_eval_mul_eq_zero_of_span_eq_top {ν : Measure ℝ}
    {G : ℝ → 𝕜} {p : ℕ → Polynomial ℝ} (hspan : Submodule.span ℝ (Set.range p) = ⊤)
    (hint : ∀ q : Polynomial ℝ, Integrable (fun x : ℝ => (algebraMap ℝ 𝕜) (q.eval x) * G x) ν)
    (hfam : ∀ n : ℕ, ∫ x, (algebraMap ℝ 𝕜) ((p n).eval x) * G x ∂ν = 0) (q : Polynomial ℝ) :
    ∫ x, (algebraMap ℝ 𝕜) (q.eval x) * G x ∂ν = 0 := by
  -- The pairing is `ℝ`-linear, so Mathlib's spanning criterion applies to it directly.
  let F : Polynomial ℝ →ₗ[ℝ] 𝕜 :=
    { toFun := fun q => ∫ x, (algebraMap ℝ 𝕜) (q.eval x) * G x ∂ν
      map_add' := fun a b => by
        rw [← integral_add (hint a) (hint b)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp [map_add, add_mul]
      map_smul' := fun r a => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp [map_mul, Algebra.smul_def, mul_assoc] }
  have hF : F = 0 := (Submodule.linearMap_eq_zero_iff_of_span_eq_top F hspan).2 <| by
    rintro ⟨_, n, rfl⟩
    exact hfam n
  simpa [F] using LinearMap.congr_fun hF q

/-- **Completeness of a spanning polynomial family.**

If the weighted measure `w·μ` carries one finite exponential moment and `p` spans `ℝ[X]`, then the
normalized polynomials span a dense subspace of `L²(w·μ)` — the orthogonal complement of their span
is trivial. This is the `hcomplete` input that `TauCeti.hilbertBasisOfWeightedMeasure` consumes.

Spanning is all the argument uses; see
`TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot` for the exact-degree families that motivate
it. -/
theorem orthogonal_span_range_bareNormalizedLp_eq_bot_of_span_eq_top {μ : Measure ℝ}
    (p : ℕ → Polynomial ℝ) (w : ℝ → ℝ) (c : ℕ → ℝ)
    (hspan : Submodule.span ℝ (Set.range p) = ⊤) (hc : ∀ n, 0 < c n)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|))
      (μ.withDensity fun x => ENNReal.ofReal (w x)))
    (hmem : ∀ n, MemLp (fun x => (algebraMap ℝ 𝕜) ((p n).eval x / Real.sqrt (c n))) 2
      (μ.withDensity fun x => ENNReal.ofReal (w x)) :=
      fun n => memLp_two_bareNormalized (𝕜 := 𝕜) hexp p c n) :
    (Submodule.span 𝕜 (Set.range
      (bareNormalizedLp (𝕜 := 𝕜) (fun n x => (p n).eval x) w c hmem)))ᗮ = ⊥ := by
  set ν : Measure ℝ := μ.withDensity (fun x => ENNReal.ofReal (w x))
  rw [Submodule.eq_bot_iff]
  intro G hG
  -- Integrability of `q · G` for every polynomial `q`, by Cauchy–Schwarz.
  have hGmem : MemLp (⇑G) 2 ν := Lp.memLp G
  have hint : ∀ q : Polynomial ℝ,
      Integrable (fun x : ℝ => (algebraMap ℝ 𝕜) (q.eval x) * G x) ν := fun q => by
    simpa only [Pi.mul_def] using
      (memLp_two_algebraMap_eval (𝕜 := 𝕜) hexp q).integrable_mul hGmem
  -- `G` is orthogonal to each member of the family, hence to each `p n` after clearing `√cₙ`.
  have hfam : ∀ n : ℕ, ∫ x, (algebraMap ℝ 𝕜) ((p n).eval x) * G x ∂ν = 0 := by
    intro n
    have h0 := (Submodule.mem_orthogonal _ _).mp hG _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [L2.inner_eq_integral_algebraMap_mul
      (coeFn_bareNormalizedLp (𝕜 := 𝕜) (fun n x => (p n).eval x) w c hmem n)] at h0
    have hs : Real.sqrt (c n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hc n))
    have h2 : ∀ x : ℝ, (algebraMap ℝ 𝕜) ((p n).eval x) * G x
        = (algebraMap ℝ 𝕜 (Real.sqrt (c n)))
          * ((algebraMap ℝ 𝕜) ((p n).eval x / Real.sqrt (c n)) * G x) := fun x => by
      rw [← mul_assoc, ← map_mul]
      congr 2
      field_simp
    simp_rw [h2]
    rw [integral_const_mul, h0, mul_zero]
  -- Transfer to every polynomial through the spanning hypothesis.
  have hpoly := integral_algebraMap_eval_mul_eq_zero_of_span_eq_top hspan hint hfam
  -- In particular every monomial moment vanishes, so moment determinacy applies.
  have hmom : ∀ n : ℕ, ∫ x, (algebraMap ℝ 𝕜 x) ^ n * G x ∂ν = 0 := fun n => by
    simpa [eval_pow, eval_X, map_pow] using hpoly (Polynomial.X ^ n)
  have := ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp hexp hGmem hmom
  exact (Lp.eq_zero_iff_ae_eq_zero).mpr this

/-- **Completeness of an exact-degree polynomial family** — the specialization of
`TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot_of_span_eq_top` that every classical
orthogonal family satisfies.

Exact degrees make `p` a `Polynomial.Sequence`, and over a field every nonzero leading coefficient
is a unit, so `p` spans `ℝ[X]`. -/
theorem orthogonal_span_range_bareNormalizedLp_eq_bot {μ : Measure ℝ}
    (p : ℕ → Polynomial ℝ) (w : ℝ → ℝ) (c : ℕ → ℝ)
    (hdeg : ∀ n, (p n).degree = (n : WithBot ℕ)) (hc : ∀ n, 0 < c n)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|))
      (μ.withDensity fun x => ENNReal.ofReal (w x)))
    (hmem : ∀ n, MemLp (fun x => (algebraMap ℝ 𝕜) ((p n).eval x / Real.sqrt (c n))) 2
      (μ.withDensity fun x => ENNReal.ofReal (w x)) :=
      fun n => memLp_two_bareNormalized (𝕜 := 𝕜) hexp p c n) :
    (Submodule.span 𝕜 (Set.range
      (bareNormalizedLp (𝕜 := 𝕜) (fun n x => (p n).eval x) w c hmem)))ᗮ = ⊥ :=
  orthogonal_span_range_bareNormalizedLp_eq_bot_of_span_eq_top p w c
    (Polynomial.Sequence.span (⟨p, hdeg⟩ : Polynomial.Sequence ℝ) fun i =>
      isUnit_iff_ne_zero.mpr <| Polynomial.leadingCoeff_ne_zero.mpr <|
        Polynomial.Sequence.ne_zero (⟨p, hdeg⟩ : Polynomial.Sequence ℝ) i)
    hc hexp hmem

/-- Under one exponential moment, only `0` is orthogonal to all members of a sequence of polynomials
of degrees `0, 1, 2, …`. -/
theorem orthogonal_span_range_polynomialEval_eq_bot {μ : Measure ℝ}
    {p : ℕ → ℝ[X]} {g : ℕ → Lp 𝕜 2 μ}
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

end TauCeti
