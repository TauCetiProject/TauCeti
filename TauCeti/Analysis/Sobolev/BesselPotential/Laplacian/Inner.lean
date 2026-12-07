/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution

/-!
# The Laplacian on `H^{s+2}` as an operator on `L²`

For `s ≥ 0` an element `u` of the Bessel-potential space `H^{s+2}(E, F)` and its Laplacian
`Δu ∈ H^s(E, F)` are square integrable functions. This file proves two facts about them, for a
complex Hilbert space `F`.

* **The Laplacian is dissipative**: `Re ⟪u, Δu⟫_{L²} ≤ 0`
  (`BesselPotentialSpace.re_inner_inclusionLp_laplacianCLM_nonpos`). Writing
  `Δ = ∑ᵢ ∂_{b i} ∂_{b i}` along an orthonormal basis and integrating by parts once
  (`BesselPotentialSpace.inner_inclusionLp_lineDerivCLM_right_eq_neg_left`) gives
  `⟪u, Δu⟫ = -∑ᵢ ‖∂_{b i} u‖²`.
* **The Laplacian of a `C²` element is the classical one**: if the `L²` function of `u` is almost
  everywhere a `C²` function `f : E → F`, then that of `Δu` is almost everywhere `Δf`
  (`BesselPotentialSpace.coeFn_inclusionLp_laplacianCLM_ae_eq_laplacian`). This is the
  vector-valued form of `BesselPotentialSpace.coeFn_inclusionLp_laplacianCLM_ae_eq`.

Both are used for the viscous term of the Navier–Stokes equations in `Hˢ`.

## Main declarations

* `BesselPotentialSpace.inclusionLp_copy`: the `L²` function of `u.copy` is that of `u`.
* `BesselPotentialSpace.laplacianCLM_eq_sum_lineDerivCLM`: `Δu = ∑ᵢ ∂_{b i} ∂_{b i} u`.
* `BesselPotentialSpace.inner_inclusionLp_laplacianCLM_eq_neg_sum`: `⟪u, Δu⟫ = -∑ᵢ ‖∂_{b i} u‖²`.
* `BesselPotentialSpace.re_inner_inclusionLp_laplacianCLM_nonpos`: `Re ⟪u, Δu⟫ ≤ 0`.
* `BesselPotentialSpace.coeFn_inclusionLp_laplacianCLM_ae_eq_laplacian`: the classical Laplacian.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution
open scoped ENNReal BesselPotentialSpace InnerProductSpace Laplacian LineDeriv

namespace BesselPotentialSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {s : ℝ}

/-- **The Laplacian as a sum of second derivatives.** For an orthonormal basis `b` and
`u ∈ H^{s+2}(E, F)`, `Δu = ∑ᵢ ∂_{b i} ∂_{b i} u`, where the inner derivative maps
`H^{s+1+1} = H^{s+2}` to `H^{s+1}`. -/
theorem laplacianCLM_eq_sum_lineDerivCLM {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (u : H^{s + 2}(E, F)) :
    laplacianCLM s u = ∑ i, lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i)
      (lineDerivCLM (s := s + 1) ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i)
        (u.copy (s + 1 + 1) (by ring))) := by
  refine ext ?_
  rw [toDistr_sum, toDistr_laplacianCLM, TemperedDistribution.laplacian_eq_sum b]
  have hcopy : (u.copy (s + 1 + 1) (by ring)).toDistr = u.toDistr := toDistr_copy u (by ring)
  simp only [toDistr_lineDerivCLM, hcopy]

/-- The `L²` function of `u.copy` is that of `u`. -/
theorem inclusionLp_copy {r r' : ℝ} (hr : 0 ≤ r) (h : r = r') (u : H^{r}(E, F)) :
    inclusionLp (p := 2) (h ▸ hr) (u.copy r' h) = inclusionLp hr u := by
  rw [inclusionLp_eq_iff, toTemperedDistribution_inclusionLp]
  exact (toDistr_copy u h).symm

/-- **Integration by parts for the Laplacian.** For `s ≥ 0`, an orthonormal basis `b` and
`u ∈ H^{s+2}(E, F)`, `⟪u, Δu⟫_{L²} = -∑ᵢ ‖∂_{b i} u‖²_{L²}`. -/
theorem inner_inclusionLp_laplacianCLM_eq_neg_sum (hs : 0 ≤ s) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : H^{s + 2}(E, F)) :
    ⟪inclusionLp (p := 2) (by linarith) u, inclusionLp hs (laplacianCLM s u)⟫_ℂ =
      -∑ i, ((‖inclusionLp (p := 2) (by linarith : (0 : ℝ) ≤ s + 1)
        (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i)
          (u.copy (s + 1 + 1) (by ring)))‖ ^ 2 : ℝ) : ℂ) := by
  set u' : H^{s + 1 + 1}(E, F) := u.copy (s + 1 + 1) (by ring)
  set D : E → H^{s + 1}(E, F) →L[ℂ] H^{s}(E, F) :=
    lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top
  set D' : E → H^{s + 1 + 1}(E, F) →L[ℂ] H^{s + 1}(E, F) :=
    lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top
  -- `u`, seen in `H^{s+1}`, has the derivatives `∂_{b i} u ∈ H^s` of `u'`.
  set f : H^{s + 1}(E, F) := inclusion (by linarith) u'
  have hf : inclusionLp (p := 2) (by linarith : (0 : ℝ) ≤ s + 1) f =
      inclusionLp (by linarith) u := by
    rw [inclusionLp_inclusion]
    exact inclusionLp_copy (by linarith) (by ring) u
  have hDf (i : _) : D (b i) f = inclusion (by linarith) (D' (b i) u') := ext (by simp [D, D', f])
  rw [laplacianCLM_eq_sum_lineDerivCLM b, map_sum, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hf, inner_inclusionLp_lineDerivCLM_right_eq_neg_left hs (b i) f (D' (b i) u'), hDf,
    inclusionLp_inclusion, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- **The Laplacian is dissipative on `L²`.** For `s ≥ 0` and `u ∈ H^{s+2}(E, F)`,
`Re ⟪u, Δu⟫_{L²} ≤ 0`. -/
theorem re_inner_inclusionLp_laplacianCLM_nonpos (hs : 0 ≤ s) (u : H^{s + 2}(E, F)) :
    (⟪inclusionLp (p := 2) (by linarith) u, inclusionLp hs (laplacianCLM s u)⟫_ℂ).re ≤ 0 := by
  rw [inner_inclusionLp_laplacianCLM_eq_neg_sum hs (stdOrthonormalBasis ℝ E) u]
  simp only [Complex.neg_re, Complex.re_sum, Complex.ofReal_re, neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦ by positivity

/-- **The classical Laplacian of elements of `H^{s+2}`.** For `s ≥ 0`, if the `L²` function of
`u ∈ H^{s+2}(E, F)` is almost everywhere a `C²` function `f`, then the `L²` function of
`Δu ∈ H^s(E, F)` is almost everywhere the classical Laplacian `Δf`. In particular `Δf` is square
integrable. -/
theorem coeFn_inclusionLp_laplacianCLM_ae_eq_laplacian (hs : 0 ≤ s) {f : E → F}
    (hf : ContDiff ℝ 2 f) {u : H^{s + 2}(E, F)}
    (hu : ⇑(inclusionLp (p := 2) (by linarith) u) =ᵐ[volume] f) :
    ⇑(inclusionLp hs (laplacianCLM s u)) =ᵐ[volume] Δ f := by
  set b := stdOrthonormalBasis ℝ E
  set u' : H^{s + 1 + 1}(E, F) := u.copy (s + 1 + 1) (by ring)
  set D : E → H^{s + 1}(E, F) →L[ℂ] H^{s}(E, F) :=
    lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top
  set D' : E → H^{s + 1 + 1}(E, F) →L[ℂ] H^{s + 1}(E, F) :=
    lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top
  have hu' : ⇑(inclusionLp (p := 2) (by linarith : (0 : ℝ) ≤ s + 1 + 1) u') =ᵐ[volume] f := by
    rwa [inclusionLp_copy (by linarith) (by ring) u]
  -- Each second derivative `∂_{b i} ∂_{b i} u` is the classical one.
  have hd (i : _) : ⇑(inclusionLp hs (D (b i) (D' (b i) u'))) =ᵐ[volume]
      fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) :=
    coeFn_inclusionLp_lineDerivCLM_ae_eq_fderiv ENNReal.one_lt_two ENNReal.ofNat_ne_top hs
      ((hf.fderiv_right le_rfl).clm_apply contDiff_const)
      (coeFn_inclusionLp_lineDerivCLM_ae_eq_fderiv ENNReal.one_lt_two ENNReal.ofNat_ne_top
        (by linarith) (hf.of_le one_le_two) hu' (b i)) (b i)
  rw [laplacianCLM_eq_sum_lineDerivCLM b, map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun i ↦ inclusionLp hs (D (b i) (D' (b i) u')),
    ae_all_iff.2 hd] with x h₁ h₂
  rw [h₁, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hf.fderiv_right le_rfl).differentiable one_ne_zero x)]
  exact Finset.sum_congr rfl fun i _ ↦ h₂ i

end BesselPotentialSpace
