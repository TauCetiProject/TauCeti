/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity.Smooth
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.OperatorNorm

/-!
# Removal of a branch point of a pseudoholomorphic curve

Let `u : S → N` be a nonconstant closed pseudoholomorphic curve factoring as `u = v ∘ π` through a
finite holomorphic branched cover `π : S → S₀`, such as the quotient of `S` by the coincident
branches of `u` (`TauCeti.CoincidentBranchQuotient`). Off the finitely many branch values of `π`,
the curve `v` is a local composite of `u` with holomorphic local inverses of `π`, hence
pseudoholomorphic. At a branch value, in centred holomorphic coordinates in which `π` reads
`χ ↦ χ ^ e`, the curve `v` is only known to satisfy `v (χ ^ e) = f χ` for a smooth `f`, the
reading of `u`. This file shows that this suffices for `v` to extend across the branch value: its
Dirichlet energy is finite there, so the removal of singularities theorem applies.

**The energy near a branch value.** Let `v` solve `∂ₜv = J ∂ₛv` on the punctured disc
`B(z₀, ρ ^ e) \ {z₀}`, with `J² = -1` and `‖J‖ ≤ M` along `v`, and suppose that the pullback
`χ ↦ v (z₀ + χ ^ e)` has `‖∂ₛ (v (z₀ + χ ^ e))‖ ≤ B` on the punctured disc `B(0, ρ) \ {0}`. For
`w = z₀ + χ ^ e` the chain rule gives `∂ₛ (v (z₀ + χ ^ e)) = Dv(w) (e χ ^ (e - 1))`, and the
Cauchy--Riemann equation makes `Dv(w)` complex linear for `J`, so it multiplies `e χ ^ (e - 1)` by a
factor comparable to `‖∂ₛv(w)‖`
(`ContinuousLinearMap.norm_mul_norm_apply_one_le_of_apply_I_eq`). Hence

`‖∂ₛv(w)‖ ≤ (1 + M) B / (e ‖χ‖ ^ (e - 1)) = ((1 + M) B / e) ‖w - z₀‖ ^ (1 / e - 1)`,

and `‖∂ₛv‖ ^ 2 ≤ C ‖w - z₀‖ ^ (-2 (e - 1) / e)`, a power of the distance to the centre of exponent
greater than `-2`, which is integrable on the disc
(`TauCeti.integrableOn_norm_fderiv_apply_one_sq_of_comp_pow`). This is the change of variables for
the branched cover in the energy, done pointwise.

**The extension.** With the finite energy, the removal of singularities theorem
(`TauCeti.SymplecticForm.exists_contDiffOn_update_of_finite_energy`) fills the branch value: if
`v` is `C³` on the punctured disc with image in a compact set on which a `C^ℓ` structure `J`
is tamed, and `χ ↦ v (z₀ + χ ^ e)` agrees on the punctured disc with a map `C¹` on the closed disc
`‖χ‖ ≤ ρ`, then `v` has a limit at `z₀` and the filled map is a `C^ℓ` solution of the
Cauchy--Riemann equation on the whole disc
(`TauCeti.SymplecticForm.exists_contDiffOn_update_of_comp_pow`).

This is the local step in the normalization of a closed pseudoholomorphic curve through a simple
curve: the curve `v` on the quotient by coincident branches is smooth and pseudoholomorphic at the
images of the critical values of `u` (McDuff--Salamon, proof of Proposition 2.5.1).

## Main results

* `TauCeti.norm_fderiv_apply_one_mul_le_of_comp_pow`,
  `TauCeti.norm_fderiv_apply_one_sq_le_of_comp_pow`: the pointwise bounds on `‖∂ₛv‖` near `z₀`.
* `TauCeti.integrableOn_norm_fderiv_apply_one_sq_of_comp_pow`: a solution of the
  Cauchy--Riemann equation whose pullback by `χ ↦ z₀ + χ ^ e` has bounded derivative has finite
  energy near `z₀`.
* `TauCeti.SymplecticForm.exists_contDiffOn_update_of_comp_pow`: such a solution, whose pullback
  extends `C¹` across `0`, extends to a `C^ℓ` solution across `z₀`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Proposition 2.5.1 and its proof, and
  Theorem 4.1.2 (removal of singularities).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Derivative bound near a branch value.** If `v` solves `∂ₜv = J ∂ₛv` at `w = z₀ + χ ^ e`,
with `J² = -1` and `‖J‖ ≤ M`, and the pullback `χ ↦ v (z₀ + χ ^ e)` has
`‖∂ₛ (v (z₀ + χ ^ e))‖ ≤ B` at `χ`, then `‖∂ₛv(w)‖ (e ‖χ‖ ^ (e - 1)) ≤ (1 + M) B`: the chain rule
gives `∂ₛ (v (z₀ + χ ^ e)) = Dv(w) (e χ ^ (e - 1))`, and `Dv(w)` is complex linear for `J`. -/
theorem norm_fderiv_apply_one_mul_le_of_comp_pow {v : ℂ → V} {A : V →L[ℝ] V} {M B : ℝ} {e : ℕ}
    {χ w z₀ : ℂ} (hχ : χ ^ e = w - z₀) (hv : DifferentiableAt ℝ v w)
    (hCR : fderiv ℝ v w I = A (fderiv ℝ v w 1)) (hA : ∀ x, A (A x) = -x) (hAM : ‖A‖ ≤ M)
    (hB : ‖fderiv ℝ (fun χ ↦ v (z₀ + χ ^ e)) χ 1‖ ≤ B) :
    ‖fderiv ℝ v w 1‖ * (e * ‖χ‖ ^ (e - 1)) ≤ (1 + M) * B := by
  have hw : z₀ + χ ^ e = w := by rw [hχ]; ring
  have hcomp : fderiv ℝ (fun χ ↦ v (z₀ + χ ^ e)) χ 1 = fderiv ℝ v w ((e : ℂ) * χ ^ (e - 1)) := by
    have hv' : DifferentiableAt ℝ v (z₀ + χ ^ e) := by rw [hw]; exact hv
    have h : HasFDerivAt (fun χ ↦ v (z₀ + χ ^ e)) _ χ :=
      hv'.hasFDerivAt.comp χ (((hasDerivAt_pow e χ).const_add z₀).hasFDerivAt.restrictScalars ℝ)
    rw [h.fderiv]
    simp [hw]
  have hkey := (fderiv ℝ v w).norm_mul_norm_apply_one_le_of_apply_I_eq hCR hA hAM
    ((e : ℂ) * χ ^ (e - 1))
  rw [← hcomp] at hkey
  have hM : 0 ≤ 1 + M := by linarith [(norm_nonneg A).trans hAM]
  calc ‖fderiv ℝ v w 1‖ * (e * ‖χ‖ ^ (e - 1))
      = ‖(e : ℂ) * χ ^ (e - 1)‖ * ‖fderiv ℝ v w 1‖ := by
        rw [norm_mul, norm_pow, Complex.norm_natCast, mul_comm]
    _ ≤ (1 + M) * B := hkey.trans (by gcongr)

/-- **Pointwise energy bound near a branch value.** If `v` solves `∂ₜv = J ∂ₛv` at `w = z₀ + χ ^ e`,
`χ ≠ 0`, `0 < e`, with `J² = -1` and `‖J‖ ≤ M`, and the pullback `χ ↦ v (z₀ + χ ^ e)` has
`‖∂ₛ (v (z₀ + χ ^ e))‖ ≤ B` at `χ`, then
`‖∂ₛv(w)‖ ^ 2 ≤ ((1 + M) B / e) ^ 2 ‖w - z₀‖ ^ (-2 (e - 1) / e)`. -/
theorem norm_fderiv_apply_one_sq_le_of_comp_pow {v : ℂ → V} {A : V →L[ℝ] V} {M B : ℝ}
    {e : ℕ} (he : 0 < e) {χ w z₀ : ℂ} (hχ₀ : χ ≠ 0) (hχ : χ ^ e = w - z₀)
    (hv : DifferentiableAt ℝ v w) (hCR : fderiv ℝ v w I = A (fderiv ℝ v w 1))
    (hA : ∀ x, A (A x) = -x) (hAM : ‖A‖ ≤ M)
    (hB : ‖fderiv ℝ (fun χ ↦ v (z₀ + χ ^ e)) χ 1‖ ≤ B) :
    ‖fderiv ℝ v w 1‖ ^ 2 ≤ ((1 + M) * B / e) ^ 2 * ‖w - z₀‖ ^ (-(2 * ((e : ℝ) - 1) / e)) := by
  have hsq := pow_le_pow_left₀ (by positivity)
    (norm_fderiv_apply_one_mul_le_of_comp_pow hχ hv hCR hA hAM hB) 2
  -- Express the powers of `‖χ‖` through `‖w - z₀‖ = ‖χ‖ ^ e`.
  have hrpow : ‖χ‖ ^ (2 * (e - 1)) = ‖w - z₀‖ ^ (2 * ((e : ℝ) - 1) / e) := by
    have he' : (e : ℝ) ≠ 0 := by positivity
    rw [← hχ, norm_pow, ← Real.rpow_natCast ‖χ‖ e, ← Real.rpow_mul (norm_nonneg χ),
      ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_sub he, Nat.cast_ofNat, Nat.cast_one]
    congr 1
    field_simp
  have ht : 0 < ‖w - z₀‖ ^ (2 * ((e : ℝ) - 1) / e) := by
    have : w - z₀ ≠ 0 := hχ ▸ pow_ne_zero e hχ₀
    positivity
  have hpos : 0 < (e : ℝ) ^ 2 * ‖w - z₀‖ ^ (2 * ((e : ℝ) - 1) / e) := by positivity
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm (e - 1), hrpow,
    ← mul_assoc, mul_comm _ ((e : ℝ) ^ 2)] at hsq
  rw [Real.rpow_neg (norm_nonneg _)]
  calc ‖fderiv ℝ v w 1‖ ^ 2
      = (e : ℝ) ^ 2 * ‖fderiv ℝ v w 1‖ ^ 2 * ‖w - z₀‖ ^ (2 * ((e : ℝ) - 1) / e) /
          ((e : ℝ) ^ 2 * ‖w - z₀‖ ^ (2 * ((e : ℝ) - 1) / e)) := by
        field_simp [ht.ne']
    _ ≤ ((1 + M) * B) ^ 2 / ((e : ℝ) ^ 2 * ‖w - z₀‖ ^ (2 * ((e : ℝ) - 1) / e)) := by
        gcongr
    _ = _ := by
        field_simp

/-- **Finite energy near a branch value.** Let `v` solve the Cauchy--Riemann equation
`∂ₜv = J ∂ₛv` on the punctured disc `B(z₀, ρ ^ e) \ {z₀}`, `0 < e`, with `J² = -1` and `‖J‖ ≤ M`
there, and suppose that its pullback by `χ ↦ z₀ + χ ^ e` has `‖∂ₛ (v (z₀ + χ ^ e))‖ ≤ B` on the
punctured disc `B(0, ρ) \ {0}`. Then the energy density `‖∂ₛv‖ ^ 2` is integrable on
`B(z₀, ρ ^ e)`: it is at most a constant times `‖w - z₀‖ ^ (-2 (e - 1) / e)`. -/
theorem integrableOn_norm_fderiv_apply_one_sq_of_comp_pow [CompleteSpace V] {v : ℂ → V}
    {J : ℂ → V →L[ℝ] V} {z₀ : ℂ} {ρ M B : ℝ} {e : ℕ} (he : 0 < e) (hρ : 0 ≤ ρ)
    (hv : DifferentiableOn ℝ v (ball z₀ (ρ ^ e) \ {z₀}))
    (hCR : ∀ w ∈ ball z₀ (ρ ^ e) \ {z₀}, fderiv ℝ v w I = J w (fderiv ℝ v w 1))
    (hJsq : ∀ w ∈ ball z₀ (ρ ^ e) \ {z₀}, ∀ x, J w (J w x) = -x)
    (hJ : ∀ w ∈ ball z₀ (ρ ^ e) \ {z₀}, ‖J w‖ ≤ M)
    (hB : ∀ χ ∈ ball (0 : ℂ) ρ \ {0}, ‖fderiv ℝ (fun χ ↦ v (z₀ + χ ^ e)) χ 1‖ ≤ B) :
    IntegrableOn (fun w ↦ ‖fderiv ℝ v w 1‖ ^ 2) (ball z₀ (ρ ^ e)) := by
  borelize V
  have hopen : IsOpen (ball z₀ (ρ ^ e) \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
  -- Translate the centre to `0` and bound by a power of the distance of exponent above `-2`.
  rw [← (measurePreserving_add_left volume z₀).integrableOn_comp_preimage
    (measurableEmbedding_addLeft z₀)]
  have hball : (z₀ + ·) ⁻¹' ball z₀ (ρ ^ e) = ball (0 : ℂ) (ρ ^ e) := by
    ext x
    simp
  rw [hball]
  have hα : 2 * ((e : ℝ) - 1) / e < Module.finrank ℝ ℂ := by
    rw [Complex.finrank_real_complex, div_lt_iff₀ (by positivity)]
    push_cast
    linarith
  refine integrableOn_ball_of_norm_le_rpow (by simp) (C := ((1 + M) * B / e) ^ 2) hα ?_
    (((measurable_fderiv_apply_const ℝ v 1).comp
      (measurable_const_add z₀)).norm.pow_const 2).aestronglyMeasurable
  have h0 : ∀ᵐ x ∂(volume.restrict (ball (0 : ℂ) (ρ ^ e))), x ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (0 : ℂ)))
  filter_upwards [ae_restrict_mem measurableSet_ball, h0] with x hx hx0
  -- A preimage `χ` of `z₀ + x` under `χ ↦ z₀ + χ ^ e` lies in the punctured disc `B(0, ρ) \ {0}`.
  obtain ⟨χ, hχ⟩ := IsAlgClosed.exists_pow_nat_eq x he
  have hχ₀ : χ ≠ 0 := by rintro rfl; exact hx0 (by simpa [he.ne'] using hχ.symm)
  have hwx : z₀ + x - z₀ = x := by ring
  have hw : z₀ + x ∈ ball z₀ (ρ ^ e) \ {z₀} := ⟨by simpa using hx, by simpa using hx0⟩
  have hχρ : χ ∈ ball (0 : ℂ) ρ \ {0} := by
    refine ⟨?_, hχ₀⟩
    rw [mem_ball_zero_iff] at hx ⊢
    rw [← hχ, norm_pow] at hx
    exact lt_of_pow_lt_pow_left₀ e hρ hx
  have h := norm_fderiv_apply_one_sq_le_of_comp_pow he hχ₀ (hχ.trans hwx.symm)
    ((hv _ hw).differentiableAt (hopen.mem_nhds hw)) (hCR _ hw) (hJsq _ hw) (hJ _ hw) (hB χ hχρ)
  rw [hwx] at h
  simpa using h

end TauCeti

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {u f : ℂ → V} {J : V → V →L[ℝ] V} {z₀ : ℂ} {ρ c : ℝ} {W K : Set V} {ℓ : ℕ∞} {e : ℕ}

open Classical in
/-- **Removal of a branch point.** Let `J` be `C^ℓ`, `2 ≤ ℓ ≤ ∞`, near a compact set `K` on which
`J² = -1`, and let `u` be a `C³` solution of `∂ₜu = J(u) ∂ₛu` on the punctured disc
`B(z₀, ρ ^ e) \ {z₀}`, `0 < e`, with image in `K` and tamed by `ω` with a uniform constant. If the
pullback `χ ↦ u (z₀ + χ ^ e)` agrees on the punctured disc `B(0, ρ) \ {0}` with a map `f` that is
`C¹` on the closed disc `‖χ‖ ≤ ρ`, then `u` has a limit `q ∈ K` at `z₀`, and the filling
`Function.update u z₀ q` is of class `C^ℓ` on `B(z₀, ρ ^ e)`, with image in `K`, and solves the
Cauchy--Riemann equation at every point of `B(z₀, ρ ^ e)`, the branch point included. -/
theorem exists_contDiffOn_update_of_comp_pow (hℓ : 2 ≤ ℓ)
    (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hc : 0 < c) (hρ : 0 < ρ) (he : 0 < e)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ℓ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hu : ContDiffOn ℝ 3 u (ball z₀ (ρ ^ e) \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ (ρ ^ e) \ {z₀}, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (huK : MapsTo u (ball z₀ (ρ ^ e) \ {z₀}) K)
    (htame : ∀ z ∈ ball z₀ (ρ ^ e) \ {z₀}, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hf : ContDiffOn ℝ 1 f (closedBall 0 ρ))
    (hfu : ∀ χ ∈ ball (0 : ℂ) ρ \ {0}, u (z₀ + χ ^ e) = f χ) :
    ∃ q ∈ K, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧ MapsTo (Function.update u z₀ q) (ball z₀ (ρ ^ e)) K ∧
      ContDiffOn ℝ ℓ (Function.update u z₀ q) (ball z₀ (ρ ^ e)) ∧
      ∀ z ∈ ball z₀ (ρ ^ e), fderiv ℝ (Function.update u z₀ q) z I =
        J (Function.update u z₀ q z) (fderiv ℝ (Function.update u z₀ q) z 1) := by
  refine exists_contDiffOn_update_of_finite_energy hℓ hg hc (by positivity) hW hJ hK hKW hJsq hu
    hCR huK htame ?_
  -- `J` is bounded on the compact set `K`, and the derivative of `f` on the closed disc.
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKW)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hf.continuousOn_fderivWithin (TauCeti.uniqueDiffOn_closedBall 0 hρ) le_rfl)
  refine integrableOn_norm_fderiv_apply_one_sq_of_comp_pow he hρ.le
    (hu.differentiableOn (by norm_num)) hCR (fun w hw ↦ hJsq _ (huK hw))
    (fun w hw ↦ hM _ (huK hw)) (B := B) fun χ hχ ↦ ?_
  -- On the open punctured disc the pullback is `f`, whose derivative is its derivative within the
  -- closed disc.
  have hopen : IsOpen (ball (0 : ℂ) ρ \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have heq : (fun χ ↦ u (z₀ + χ ^ e)) =ᶠ[𝓝 χ] f :=
    eventually_of_mem (hopen.mem_nhds hχ) hfu
  rw [heq.fderiv_eq, ← fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hχ.1)]
  calc ‖fderivWithin ℝ f (closedBall 0 ρ) χ 1‖
      ≤ ‖fderivWithin ℝ f (closedBall 0 ρ) χ‖ * ‖(1 : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ B := by simpa using hB χ (ball_subset_closedBall hχ.1)

end TauCeti.SymplecticForm
