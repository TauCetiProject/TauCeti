/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping

/-!
# Core perturbations of the input-exchange family capped at `0`

The left unit homotopy of the pair-of-pants product counts the members of the input-exchange
family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c` for `0 ≤ c ≤ 1`, on
`S = ℂ ∖ {0, 1}`. Making their moduli spaces regular calls for perturbing `K_c` by Hamiltonian
one-forms `δ = δ_s ds + δ_t dt` supported in the core of `S`, as for the pair of pants itself
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore`) and for the capping families
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.CompactCore`). This file shows that such
perturbations keep the properties of `K_c` on which the energy estimates of the family rest.

* **The family vanishes on the core.** Within distance `2 exp (2π)` of `c`, where the signed
  longitudinal coordinate of every end is at most `1`, the member `K_c` vanishes
  (`TauCeti.Floer.cappedExchangePerturbation_symm_eq_zero_of_forall_le`): there it is the plumbing
  of the negative plane into the input part of the pair-of-pants datum. For `0 ≤ c ≤ 1` this
  covers the core points of the disc `|w| < 3` for every member.
* **The perturbed family is smooth.** `K_c + δ` is `C^n` on `S × M` when the Hamiltonians and `δ`
  are (`TauCeti.Floer.contMDiffAt_cappedExchangePerturbation_add`).
* **The curvature splits.** Let `δ` vanish off a closed set `D` contained in an open set `U` of the
  disc `|w| < 3` on which the signed longitudinal coordinate of every end is at most `1`. Since
  `K_c` vanishes on `U`, the curvature of `K_c + δ` is that of `K_c` plus that of `δ`, with no
  Poisson-bracket cross term. So along every map `u` the integral of `|R_{K_c + δ}(u)|` is at most
  `B_0 + (B_0 + B_1 + B_∞)` plus that of `δ` when `|H_q| ≤ B_q`, whatever `c ∈ [0, 1]` and the neck
  length `L > 4`
  (`SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_add_le`), and
  when that of `δ` is at most `C`, the integral of the curvature over every set is at most
  `B_0 + (B_0 + B_1 + B_∞) + C` in absolute value
  (`SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_add_le`). For a
  jointly `C¹` family `δ_p` with a common compact support, over a compact parameter set,
  `SmoothTwoForm.IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact`
  bounds the integral of `|R_{δ_p}(u)|` uniformly in the parameter.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 8.1, on localized Hamiltonian variations and the
  curvature of the inhomogeneous equation.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
-/

public section

open Real Function MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.Floer

variable {M : Type*} {H : Puncture → ℝ → M → ℝ} {L c : ℝ}

/-- **The capped family vanishes on the core.** For `L ≥ 2`, at a point `z`, in real coordinates,
within distance `2 exp (2π)` of `c` and whose signed longitudinal coordinate is at most `1` on every
end, each component of the member `c` of the input-exchange family capped at `0` is the zero
function of the target point: there the member is the plumbing of the negative plane into the input
part of the pair-of-pants datum, which vanishes on the core. -/
theorem cappedExchangePerturbation_symm_eq_zero_of_forall_le (hL : 2 ≤ L) {z : ℝ × ℝ}
    (hzc : ‖Complex.equivRealProdCLM.symm z - c‖ ≤ 2 * Real.exp (2 * π))
    (hz : ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1) (v : ℂ) :
    (fun x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x v) = 0 := by
  simp_rw [cappedExchangePerturbation_of_norm_sub_le hzc]
  exact plumbedPerturbation_symm_eq_zero_of_forall_le (by decide) hL hz v

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- **A core-perturbed member of the capped family is smooth.** For a neck length `L > 4`,
period-one Hamiltonians which are `C^n` on `ℝ × M` and a perturbation `δ = δ_s ds + δ_t dt` whose
components are `C^n` on `(ℝ × ℝ) × M`, the member `c` of the input-exchange family capped at `0`
plus `δ`, as a one-form on `ℂ`, is `C^n` on `S × M`. -/
theorem contMDiffAt_cappedExchangePerturbation_add {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q))) (hL : 4 < L) (c : ℝ)
    {δs δt : ℝ × ℝ → M → ℝ} (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry δt)) :
    ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M ↦ cappedExchangePerturbation H L c p.1 p.2 +
        (δs (Complex.equivRealProdCLM p.1) p.2 • Complex.reCLM +
          δt (Complex.equivRealProdCLM p.1) p.2 • Complex.imCLM))
      (Complex.equivRealProdCLM.symm z, x) := fun z hz x ↦ by
  have he : ContMDiff (𝓘(ℝ, ℂ).prod I) (𝓘(ℝ, ℝ × ℝ).prod I) n
      (fun p : ℂ × M ↦ (Complex.equivRealProdCLM p.1, p.2)) :=
    (Complex.equivRealProdCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact (contMDiffAt_cappedExchangePerturbation_apply hH hHs hL c z hz x).add
    (((hδs.comp he).contMDiffAt.smul contMDiffAt_const).add
      ((hδt.comp he).contMDiffAt.smul contMDiffAt_const))

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {L c : ℝ}
  {δs δt : ℝ × ℝ → M → ℝ} {D U : Set (ℝ × ℝ)}

/-- **The curvature allowance of a core-perturbed member of the capped family.** Let `K_c` be the
member `c ∈ [0, 1]` of the input-exchange family capped at `0` along a neck of length `L > 4`, for
period-one `C¹` Hamiltonians `H_q` with `|H_q| ≤ B_q`, and add a perturbation `δ` whose components
vanish off a closed set `D` contained in an open set `U` of the disc `|w| < 3` on which the signed
longitudinal coordinate of every end is at most `1`. Then along every map `u`, the integral of
`|R_{K_c + δ}(u)|` is at most `B_0 + (B_0 + B_1 + B_∞)` plus the integral of `|R_δ(u)|`. -/
theorem lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_add_le
    (ω : SmoothTwoForm I M) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hD : IsClosed D)
    (hU : IsOpen U) (hDU : D ⊆ U) (hU₃ : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1 +
          δs z x)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I + δt z x) z (u z)‖ₑ ≤
      ENNReal.ofReal (B zero) + ∑ q, ENNReal.ofReal (B q) +
        ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ := by
  -- The points of `U` lie within distance `4` of `c`, where the member `c` vanishes on the core;
  -- so the curvature of the sum splits.
  have hzc (z : ℝ × ℝ) (hz : z ∈ U) :
      ‖Complex.equivRealProdCLM.symm z - c‖ ≤ 2 * Real.exp (2 * π) := by
    have h := norm_sub_le (Complex.equivRealProdCLM.symm z) (c : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hc₀] at h
    linarith [hU₃ z hz, Real.add_one_le_exp (2 * π), Real.two_le_pi]
  rw [ω.lintegral_enorm_hamiltonianCurvature_add_of_eq_zero_on hD hU hDU
    (fun z hz ↦ cappedExchangePerturbation_symm_eq_zero_of_forall_le (by linarith) (hzc z hz)
      (hcore z hz) 1)
    (fun z hz ↦ cappedExchangePerturbation_symm_eq_zero_of_forall_le (by linarith) (hzc z hz)
      (hcore z hz) Complex.I) hs ht u]
  exact add_le_add
    (ω.lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_le hH hHs hL hB hc₀ hc₁ u)
    le_rfl

/-- **The integrated curvature of a core-perturbed member of the capped family is bounded.** Under
the hypotheses of
`SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_add_le`, if the
integral of `|R_δ(u)|` is at most `C ≥ 0`, then over every set `Ω` the integral of the curvature of
`K_c + δ` along `u` is at most `B_0 + (B_0 + B_1 + B_∞) + C` in absolute value. -/
theorem abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_add_le
    (ω : SmoothTwoForm I M) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hD : IsClosed D)
    (hU : IsOpen U) (hDU : D ⊆ U) (hU₃ : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {u : ℝ × ℝ → M} {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ ≤ ENNReal.ofReal C) (Ω : Set (ℝ × ℝ)) :
    |∫ z in Ω, ω.hamiltonianCurvature
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1 +
          δs z x)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I + δt z x) z (u z)| ≤ B zero + ∑ q, B q + C := by
  have hB₀ (q : Puncture) : 0 ≤ B q := (abs_nonneg _).trans (hB q 0 (u 0))
  have hBs : 0 ≤ ∑ q, B q := Finset.sum_nonneg fun q _ ↦ hB₀ q
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (hB₀ zero) hBs) hC₀),
    ← Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_add (add_nonneg (hB₀ zero) hBs) hC₀,
    ENNReal.ofReal_add (hB₀ zero) hBs, ENNReal.ofReal_sum_of_nonneg fun q _ ↦ hB₀ q]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans
    ((ω.lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_add_le hH hHs hB hL hc₀
      hc₁ hD hU hDU hU₃ hcore hs ht u).trans (add_le_add le_rfl hC)))

end TauCeti.SmoothTwoForm
