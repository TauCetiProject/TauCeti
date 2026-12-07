/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Basic
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import TauCeti.Data.ENNReal.Holder
import TauCeti.Analysis.ODE.WeaklySingular.Lp
import TauCeti.Analysis.PDE.Incompressible.MildSolution.LinearStokes
import TauCeti.Analysis.PDE.Incompressible.MildSolution.ProdiSerrin

/-!
# Weak solutions of the Navier–Stokes equations in the plane are mild solutions

Let `E` be a real inner product space of dimension two with Lebesgue measure and let `ν > 0`. This
file proves that a weak solution `u` of the Navier–Stokes equations on `(0, T) × E` with no force
and initial value `u₀ ∈ L²_σ(E)` (`TauCeti.IsNavierStokesWeakSolution`) is a mild solution:

`u(t) = e^{νtΔ} u₀ - ∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u ⊗ u)(s) ds`

for almost every `t ∈ (0, T)`, with the Duhamel integral taken in `L⁴(E; E)`
(`TauCeti.IsNavierStokesMildSolutionAE`). By Ladyzhenskaya's inequality the solution lies in
`L⁴(0, T; L⁴)` (`TauCeti.IsNavierStokesWeakSolution.memLp_four_of_finrank_eq_two`), which in
the plane is the Prodi–Serrin class `2/4 + 2/4 = 1`, so it is the only mild solution there with
the datum `u₀`. Together with the continuity of planar weak solutions in
`L²` (`TauCeti.IsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_finrank_eq_two`), this
identifies the weak solution with the mild solution in `C([0, T]; L²) ∩ L⁴((0, T) × E)`.

The `L⁴`-valued path of the theorems is any `U` with `U(t) = u(t)` almost everywhere for almost
every `t`. The embedding `TauCeti.WeakDerivStep.toLpFourL` of `H¹(E; E)` into `L⁴` provides one.

## Main results

* `TauCeti.IsNavierStokesWeakSolution.isNavierStokesMildSolutionAE_of_finrank_eq_two`: in the
  plane a weak solution with no force is a mild solution at almost every time.
* `TauCeti.IsNavierStokesWeakSolution.ae_eq_of_isNavierStokesMildSolutionAE_of_finrank_eq_two`:
  it is the only mild solution in `L⁴(0, T; L⁴)` with its initial datum.

## The argument

Since `div u = 0`, the convective term `B(u, u) = ℙ (u · ∇) u` is the functional
`v ↦ -∫ ⟪u ⊗ u, ∇v⟫` on `H¹_σ(E)`, which is `div (u ⊗ u)`
(`TauCeti.SolenoidalW1p.convectiveFormL_apply_apply_eq_divergenceL`). So the Gelfand-triple
equation `∂ₜu = νΔu - B(u, u)` of a weak solution says that `u` solves the linear Stokes system
with the matrix force `F = -(u ⊗ u)`
(`TauCeti.IsNavierStokesWeakSolution.isLinearStokesSolution`). In the plane
`F ∈ L²(0, T; L²)` by Ladyzhenskaya's inequality, so Duhamel's formula for the linear Stokes
system with a divergence force
(`TauCeti.IsLinearStokesSolution.coe_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL`) gives
the integral equation in `L²` at every time at which its Duhamel integral converges in `L²`. The
operator `e^{τΔ} ℙ div` has norm of order `τ^{-1/2}` from `L²` to `L²` and `τ^{-3/4}` from `L²` to
`L⁴`. Both are bounded by a multiple of `τ^{-3/4}` for `τ < T`, so both Duhamel integrals
converge at almost every time (`TauCeti.ae_intervalIntegrable_oseenConvolutionL_tensorLpL_four`)
and agree there (`TauCeti.oseenDuhamel_ae_eq`).

## References

* G. P. Galdi, *An introduction to the Navier–Stokes initial-boundary value problem*, in
  Fundamental Directions in Mathematical Fluid Mechanics, Birkhäuser, 2000, 1–70, Theorem 4.1
  (uniqueness and regularity of planar weak solutions).
* P. G. Lemarié-Rieusset, *The Navier–Stokes Problem in the 21st Century*, 2nd ed., CRC Press,
  2023, Chapter 12 (weak solutions and the integral equation).
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787, §2.1
  (the Oseen kernel and Duhamel's formula).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Module Set TopologicalSpace ContinuousLinearMap SolenoidalW1p
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace IsNavierStokesWeakSolution

variable {ν a b T : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)} {U : ℝ → Lp E 4 (volume : Measure E)}

/-- **Weak solutions in the plane are mild solutions.** In dimension two, let `ν > 0` and let `u` be
a weak solution of the Navier–Stokes equations on `(0, T)` with no force and initial value
`u₀ ∈ L²_σ(E)`. Every `L⁴` path `U` that agrees with `u` almost everywhere in space at almost every
time, such as its image under `TauCeti.WeakDerivStep.toLpFourL`, solves the integral equation
`U(t) = e^{νtΔ} u₀ - ∫₀ᵗ e^{ν(t-s)Δ} ℙ div (U ⊗ U)(s) ds` at almost every `t ∈ (0, T)`, with the
integral in `L⁴`. -/
theorem isNavierStokesMildSolutionAE_of_finrank_eq_two (hd : finrank ℝ E = 2) (hν : 0 < ν)
    (h : IsNavierStokesWeakSolution ν 0 u₀ 0 T u)
    (huU : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t) :
    IsNavierStokesMildSolutionAE 2 ENNReal.ofNat_ne_top ν T (u₀ : Lp E 2 (volume : Measure E))
      U := by
  have hd' : finrank ℝ E ∈ Icc 2 4 := by rw [hd]; norm_num
  have hU₄ := h.memLp_four_of_finrank_eq_two hd huU
  lift ν to ℝ≥0 using hν.le
  have hν₀ : ν ≠ 0 := by exact_mod_cast hν.ne'
  have hL := h.isLinearStokesSolution hd' integrableOn_zero huU
  have hF : MemLp (fun t ↦ -tensorLpL 2 (U t) (U t)) 2 (volume.restrict (Ioo 0 T)) :=
    (-tensorLpL (E := E) 2).memLp_of_bilin 2 hU₄ hU₄
  obtain ⟨w, hw, hwu, hw₀⟩ := h.exists_continuousOn_ae_eq_of_finrank_eq_two hd integrableOn_zero
  rw [isNavierStokesMildSolutionAE_iff]
  filter_upwards [huU, hwu, ae_restrict_mem measurableSet_Ioo,
    ae_intervalIntegrable_oseenConvolutionL_tensorLpL_four hν le_rfl ENNReal.ofNat_ne_top
      (e := 1 / 4) (by norm_num) (by rw [hd, ENNReal.toReal_ofNat]; ring) hU₄ hU₄,
    ae_intervalIntegrable_oseenConvolutionL_tensorLpL_four hν (ENNReal.HolderTriple.le 4 4 2)
      ENNReal.ofNat_ne_top le_rfl (by rw [hd, ENNReal.toReal_ofNat]; norm_num) hU₄ hU₄]
    with t hUt hwt ht h₂ h₄
  -- Duhamel's formula for the linear Stokes system, with its Oseen integral in `L²`.
  have hO : IntegrableOn (fun s ↦ oseenConvolutionL le_rfl ((ν : ℝ) * (t - s))
      (-tensorLpL 2 (U s) (U s))) (Ioc 0 t) := by
    simpa only [map_neg, Pi.neg_def] using
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).1 h₂).neg
  have key := hL.coe_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL hν₀ integrableOn_zero hF
    hw hwu (Ioo_subset_Icc_self ht) hO
  simp only [Pi.zero_apply, map_zero, integral_zero, add_zero, sub_zero, hw₀, map_neg,
    integral_neg, ← sub_eq_add_neg,
    coe_realOperator_stokesSemigroup_apply] at key
  rw [← intervalIntegral.integral_of_le ht.1.le, ← oseenDuhamel_def] at key
  rw [← hwt] at key
  rw [key] at hUt
  -- The Oseen integrals in `L²` and in `L⁴` agree.
  refine hUt.symm.trans ((Lp.coeFn_sub _ _).trans ?_)
  filter_upwards [oseenDuhamel_ae_eq (le_rfl : (2 : ℝ≥0∞) ≤ 2) (ENNReal.HolderTriple.le 4 4 2)
    ht.1.le h₂ h₄] with x hx
  rw [Pi.sub_apply, Pi.sub_apply, hx]

/-- **Uniqueness of mild solutions in the plane.** In dimension two, let `ν > 0` and let `u` be a
weak solution of the Navier–Stokes equations on `(0, T)` with no force and initial value
`u₀ ∈ L²_σ(E)`, and `U` an `L⁴` path that agrees with `u` almost everywhere in space at almost every
time. Every mild solution `V ∈ L⁴(0, T; L⁴)` at almost every time with the datum `u₀` agrees with
`U` at almost every time. -/
theorem ae_eq_of_isNavierStokesMildSolutionAE_of_finrank_eq_two (hd : finrank ℝ E = 2)
    (hν : 0 < ν) (h : IsNavierStokesWeakSolution ν 0 u₀ 0 T u)
    (huU : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t)
    {V : ℝ → Lp E 4 (volume : Measure E)}
    (hV : IsNavierStokesMildSolutionAE 2 ENNReal.ofNat_ne_top ν T
      (u₀ : Lp E 2 (volume : Measure E)) V)
    (hV₄ : MemLp V 4 (volume.restrict (Ioo 0 T))) :
    V =ᵐ[volume.restrict (Ioo 0 T)] U :=
  hV.ae_eq (h.isNavierStokesMildSolutionAE_of_finrank_eq_two hd hν huU) (q := 4) (by norm_num)
    (by rw [hd]; norm_num) hν (by simpa using hV₄)
    (by simpa using h.memLp_four_of_finrank_eq_two hd huU)

end IsNavierStokesWeakSolution

end TauCeti
