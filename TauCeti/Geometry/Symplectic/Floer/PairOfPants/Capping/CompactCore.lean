/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capping

/-!
# Core perturbations of the capping families

The unit of the pair-of-pants product is proved with the *capping families*: the negative plane
with Hamiltonian `H_q` is plumbed into the input end `q ≠ ∞` of the pair of pants `S = ℂ ∖ {0, 1}`
with Hamiltonians `H`, along a neck of length `L`, giving the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L`. Making the moduli spaces of
these families regular calls for perturbing `K_L` by Hamiltonian one-forms `δ = δ_s ds + δ_t dt`
supported in the core of `S`, where `K_L` vanishes for `L ≥ 2`
(`TauCeti.Floer.plumbedPerturbation_eq_zero_of_forall_le`), as for the pair of pants itself
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore`). This file shows that such
perturbations keep the properties of `K_L` on which the energy estimates of the family rest.

* **The ends are untouched.** If `δ` vanishes off a set on which the longitudinal coordinate of the
  end `r` is at most `1`, then beyond the height `L` of that end `K_L + δ` is still
  `(update H q 0)_r(t) dt`
  (`TauCeti.Floer.plumbedPerturbation_single_inf_add_eq_smul_endAngularForm`), and `K_L + δ` is
  `C^n` on `S × M` when the Hamiltonians and `δ` are
  (`TauCeti.Floer.contMDiffAt_plumbedPerturbation_single_inf_add`).
* **The curvature splits.** Since `K_L` vanishes near the support of `δ`, the curvature of the
  sum is the sum of the curvatures, with no Poisson-bracket cross term
  (`SmoothTwoForm.hamiltonianCurvature_plumbedPerturbation_single_inf_add`). So it is integrable
  over `S` along every map continuous on `S`, for a `C¹` perturbation of compact support
  (`SmoothTwoForm.IsNondegenerate.integrableOn_hamiltonianCurvature_plumbedPerturbation_`
  `single_inf_add`), and its integrated absolute value is at most that of `K_L`, bounded by
  `B_q + B₀ + B₁ + B_∞` when `|H_r| ≤ B_r` whatever the neck length `L > 4`, plus that of `δ`
  (`SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_add_le`).
  For a jointly `C¹` family `δ_p` with a common compact support, over a compact parameter set,
  `SmoothTwoForm.IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact`
  bounds the second term uniformly in the parameter, so the allowance is uniform over the family
  and the neck length.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, for
  localized Hamiltonian variations and curvature in the inhomogeneous equation.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
-/

public section

open Function MeasureTheory Set
open scoped Manifold
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {M : Type*} {H : Puncture → ℝ → M → ℝ} {q : Puncture} {L : ℝ}

/-- **A core perturbation leaves the ends of the capping datum untouched.** For `L > 2`, if
`δ = δ_s ds + δ_t dt` vanishes off a set `D` on which the signed longitudinal coordinate of the end
`r` is at most `1`, then beyond the height `L` of the end `r` the perturbed capping datum
`K_L + δ` is still `(update H q 0)_r(t) dt`. -/
theorem plumbedPerturbation_single_inf_add_eq_smul_endAngularForm (hq : q ≠ inf) (hL : 2 < L)
    {δs δt : ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)} {r : Puncture}
    (hcore : ∀ z ∈ D, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {w : ℂ}
    (hw : L ≤ r.endSign * (r.endCoord w).re) (x : M) :
    plumbedPerturbation (Pi.single inf (H q)) H q L w x +
        (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
          δt (Complex.equivRealProdCLM w) x • Complex.imCLM) =
      update H q 0 r (r.endCoord w).im x • r.endAngularForm w := by
  have hwD : Complex.equivRealProdCLM w ∉ D := fun hwD ↦ by
    have := hcore _ hwD
    rw [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply] at this
    linarith
  simp only [congrFun (hs _ hwD) x, congrFun (ht _ hwD) x, Pi.zero_apply, zero_smul, add_zero,
    plumbedPerturbation_single_inf_eq_smul_endAngularForm hq hL r hw x]

/-- **A core-perturbed capping datum is smooth.** For a neck length `L > 4`, period-one
Hamiltonians which are `C^n` on `ℝ × M` and a perturbation `δ = δ_s ds + δ_t dt` whose components
are `C^n` on `(ℝ × ℝ) × M`, the perturbed capping datum `K_L + δ`, as a one-form on `ℂ`, is `C^n` on
`S × M`. -/
theorem contMDiffAt_plumbedPerturbation_single_inf_add {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
    [ChartedSpace G M] {n : ℕ∞} (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H r))) (hL : 4 < L)
    {δs δt : ℝ × ℝ → M → ℝ} (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry δt))
    (w : ThricePuncturedSphere) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M ↦ plumbedPerturbation (Pi.single inf (H q)) H q L p.1 p.2 +
        (δs (Complex.equivRealProdCLM p.1) p.2 • Complex.reCLM +
          δt (Complex.equivRealProdCLM p.1) p.2 • Complex.imCLM)) ((w : ℂ), x) := by
  have he : ContMDiff (𝓘(ℝ, ℂ).prod I) (𝓘(ℝ, ℝ × ℝ).prod I) n
      (fun p : ℂ × M ↦ (Complex.equivRealProdCLM p.1, p.2)) :=
    (Complex.equivRealProdCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact (contMDiffAt_plumbedPerturbation_single_inf hq hH hHs hL (Or.inr w.property) x).add
    (((hδs.comp he).contMDiffAt.smul contMDiffAt_const).add
      ((hδt.comp he).contMDiffAt.smul contMDiffAt_const))

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {q : Puncture} {L : ℝ}
  {δs δt : ℝ × ℝ → M → ℝ} {D U : Set (ℝ × ℝ)}

omit [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M] in
/-- On an open set `U` on which the signed longitudinal coordinate of every end is at most `1`,
each component of the capping datum, read in the real coordinates of `S`, vanishes. -/
private theorem plumbedPerturbation_single_inf_symm_eq_zero (hq : q ≠ inf) (hL : 2 ≤ L)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1) (v : ℂ) (z : ℝ × ℝ)
    (hz : z ∈ U) :
    (fun x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
      (Complex.equivRealProdCLM.symm z) x v) = 0 := by
  funext x
  simp [plumbedPerturbation_eq_zero_of_forall_le hq (by linarith)
    (fun r ↦ (fst_positiveEndCoord r z).symm.trans_le (hcore z hz r)) x]

/-- **The curvature of a core-perturbed capping datum splits.** For a neck length `L ≥ 2`, if the
components of `δ` vanish off a closed set `D` contained in an open set `U` on which the signed
longitudinal coordinate of every end is at most `1`, then the curvature of `K_L + δ` is the
curvature of `K_L` plus that of `δ`: the two data have disjoint supports in the domain, so their
Poisson bracket vanishes. -/
theorem hamiltonianCurvature_plumbedPerturbation_single_inf_add (ω : SmoothTwoForm I M)
    (hq : q ≠ inf) (hL : 2 ≤ L) (hD : IsClosed D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (z : ℝ × ℝ) (x : M) :
    ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) z x =
      ω.hamiltonianCurvature
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) z x +
        ω.hamiltonianCurvature δs δt z x :=
  ω.hamiltonianCurvature_add_of_eq_zero_on hD hU hDU
    (plumbedPerturbation_single_inf_symm_eq_zero hq hL hcore 1)
    (plumbedPerturbation_single_inf_symm_eq_zero hq hL hcore Complex.I) hs ht z x

/-- **The curvature allowance of a core-perturbed capping datum.** Plumb the negative plane with
Hamiltonian `H_q` into the input end `q` of the pair of pants with period-one `C¹` Hamiltonians `H`,
`|H_r| ≤ B_r`, along a neck of length `L > 4`, and add a perturbation `δ` whose components vanish
off a closed set `D` contained in an open set `U` on which the signed longitudinal coordinate of
every end is at most `1`. Then along every map `u`, the integral of `|R_(K_L + δ)(u)|` is at most
`B_q + B₀ + B₁ + B_∞` plus the integral of `|R_δ(u)|`. -/
theorem lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_add_le
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L) (hD : IsClosed D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) z (u z)‖ₑ ≤
      ENNReal.ofReal (B q + ∑ r, B r) + ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ := by
  have hB₀ (r : Puncture) : 0 ≤ B r := (abs_nonneg _).trans (hB r 0 (u 0))
  -- The capping datum vanishes on `U`, so the curvature of the sum splits.
  rw [ω.lintegral_enorm_hamiltonianCurvature_add_of_eq_zero_on hD hU hDU
    (plumbedPerturbation_single_inf_symm_eq_zero hq (by linarith) hcore 1)
    (plumbedPerturbation_single_inf_symm_eq_zero hq (by linarith) hcore Complex.I) hs ht u,
    ENNReal.ofReal_add (hB₀ q) (Finset.sum_nonneg fun r _ ↦ hB₀ r),
    ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hB₀ r]
  exact add_le_add
    (ω.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_le hq hH hHs hL hB u)
    le_rfl

variable [FiniteDimensional ℝ E]

/-- **The curvature of a core-perturbed capping datum is integrable.** For a finite-dimensional
manifold target with a nondegenerate two-form, a neck length `L > 4`, period-one `C¹` Hamiltonians
and a `C¹` perturbation `δ` whose components vanish off a compact set `D` contained in an open set
`U` on which the signed longitudinal coordinate of every end is at most `1`, the curvature of
`K_L + δ` along every map continuous on `S` is integrable over `S`. -/
theorem IsNondegenerate.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf_add
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hL : 4 < L)
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt))
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {u : ℝ × ℝ → M}
    (hu : ContinuousOn u thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) z (u z))
      thricePuncturedSphereReal := by
  -- `D` lies in `S`, where `u` is continuous.
  have hDS : D ⊆ thricePuncturedSphereReal :=
    (hDU.trans (subset_preimage_truncation_of_isOpen hU hcore)).trans
      (preimage_truncation_subset_thricePuncturedSphereReal 1)
  simp only [ω.hamiltonianCurvature_plumbedPerturbation_single_inf_add hq (by linarith) hD.isClosed
    hU hDU hcore hs ht]
  exact (ω.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf hq hH hHs hL hu).add
    (hω.integrable_hamiltonianCurvature_of_isCompact hδs hδt hD hs ht (hu.mono hDS)).integrableOn

end TauCeti.SmoothTwoForm
