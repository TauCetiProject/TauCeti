/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Duhamel
import TauCeti.Analysis.PDE.Schrodinger.Mass
import TauCeti.Analysis.PDE.Semilinear.PowerNonlinearity.Estimates

/-!
# Conservation of mass for the nonlinear Schrödinger equation

Solutions of `i∂ₜu + Δu = μ|u|^α u` (`TauCeti.IsNLSSolution`) conserve their mass `‖u(t)‖₂²`.
For `α > 0` in dimension `d ≥ 1` with `dα ≤ 4`, this holds for every solution on `[0, T)`
(`TauCeti.IsNLSSolution.norm_eq_of_mul_le_four`). More generally it holds for every solution whose
nonlinearity `g(u) = μ|u|^α u` lies in the dual of some admissible pair on `(0, S]`, at every time
of `[0, S]` (`TauCeti.IsNLSSolution.norm_eq_of_ae_eq_powerNonlinearity`); this is the form the
`H¹` theory beyond the mass-critical power uses.

The proof is Ozawa's, from the integral equation alone, without regularizing the equation or the
data. By Duhamel's formula `u` solves the linear equation `i∂ₜu + Δu = Φ` with the forcing
`Φ = g(u)`, and `⟪u, g(u)⟫ = μ|u|^{α+2}` is real
(`TauCeti.Semilinear.im_powerNonlinearity_mul_conj`). A forcing that is real against the solution
conserves its mass
(`TauCeti.norm_schrodingerPropagator_sub_smul_schrodingerRetardedL_eq_of_im_inner_eq_zero`).

## References

* T. Ozawa, *Remarks on proofs of conservation laws for nonlinear Schrödinger equations*,
  Calc. Var. Partial Differential Equations 25 (2006), 403–408, Proposition 1.
* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10,
  AMS, 2003, Theorem 4.6.1 and Corollary 4.3.4 (the proof by regularization).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Module NLS
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {μ α T S : ℝ} {u : ℝ → Lp ℂ 2 (volume : Measure E)}

/-- **Conservation of mass for a solution given by Duhamel's formula.** Let `u` be a solution of
`i∂ₜu + Δu = μ|u|^α u` on `[0, T)` and let `S < T`. If its nonlinearity `g(u) = μ|u|^α u` is
represented on `(0, S]` by `Φ` in the dual of an admissible pair `(q, r)`, then
`‖u(t)‖₂ = ‖u(0)‖₂` for every `t ∈ [0, S]`. Beyond the mass-critical power this is the form that
applies to solutions whose nonlinearity is controlled by an `H¹` bound. -/
theorem IsNLSSolution.norm_eq_of_ae_eq_powerNonlinearity {p q r r' : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ r')] [p.HolderConjugate q] [r'.HolderConjugate r] (hu : IsNLSSolution μ α T u)
    (hE : 0 < finrank ℝ E) (hq : 2 ≤ q) (hn : q = 2 → 2 < finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + finrank ℝ E * (r⁻¹).toReal = finrank ℝ E / 2) (hS : S < T)
    {Φ : Lp (Lp ℂ r' (volume : Measure E)) p (volume.restrict (Ioc 0 S))}
    (hΦ : ∀ᵐ s ∂volume.restrict (Ioc 0 S), ∀ᵐ x ∂volume,
      Φ s x = Semilinear.powerNonlinearity μ (α + 1) (u s x)) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ‖u t‖ = ‖u 0‖ := by
  have heq := hu.eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL
    hE hq hn hqr hS measurableSet_Ioc (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)
    Subset.rfl hΦ
  rw [heq ht]
  refine norm_schrodingerPropagator_sub_smul_schrodingerRetardedL_eq_of_im_inner_eq_zero hE hq hn
    hqr measurableSet_Ioc (u 0) ?_ t
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hΦ] with s hs hsΦ
  have hus : schrodingerPropagator ℂ s (u 0) -
      Complex.I • schrodingerRetardedL p r' (Ioc 0 S) Φ s = u s :=
    (heq (Ioc_subset_Icc_self hs)).symm
  filter_upwards [hsΦ] with x hx
  rw [hus, hx, RCLike.inner_apply, ← Complex.star_def]
  exact Semilinear.im_powerNonlinearity_mul_conj μ (α + 1) _

/-- **Conservation of mass up to the mass-critical power.** For `α > 0` in dimension `d ≥ 1` with
`dα ≤ 4`, every solution of `i∂ₜu + Δu = μ|u|^α u` on `[0, T)` conserves its mass:
`‖u(t)‖₂ = ‖u(0)‖₂` for every `t ∈ [0, T)`. -/
theorem IsNLSSolution.norm_eq_of_mul_le_four (hu : IsNLSSolution μ α T u) (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α ≤ 4) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ‖u t‖ = ‖u 0‖ := by
  have hr := two_lt_ofReal_add_two hα
  have hq := hr.trans_le
    (ENNReal.ofReal_le_ofReal ((add_two_le_strichartzExponent_iff (E := E) hα hE).2 hd))
  have : (ENNReal.ofReal (strichartzExponent E α)).conjExponent.HolderConjugate
      (ENNReal.ofReal (strichartzExponent E α)) :=
    (ENNReal.HolderConjugate.conjExponent (one_le_two.trans hq.le)).symm
  have : (ENNReal.ofReal (α + 2)).conjExponent.HolderConjugate (ENNReal.ofReal (α + 2)) :=
    (ENNReal.HolderConjugate.conjExponent (one_le_two.trans hr.le)).symm
  obtain ⟨Φ, hΦ, -⟩ := (isNLSSolution_iff_exists_duhamel_of_mul_le_four hα hE hd).1 hu t ht.2
  exact hu.norm_eq_of_ae_eq_powerNonlinearity hE hq.le (fun h ↦ (hq.ne' h).elim)
    (two_mul_toReal_inv_ofReal_strichartzExponent_add hα.le) ht.2 hΦ ⟨ht.1, le_rfl⟩

end TauCeti
