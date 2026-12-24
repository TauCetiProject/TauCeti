/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Square integrability at a nondegenerate end

Let `u : ℝ × ℝ → V` be a map whose loops `u(s, ·)` converge uniformly to a nondegenerate
`1`-periodic orbit `x` of a Hamiltonian vector field `X_{H_t}` on a finite-dimensional symplectic
vector space, as `s → ±∞`. This file shows that `u - x` is square integrable over the part of the
end near `x` as soon as the defect `∂_t u - X_{H_t}(u)` is
(`TauCeti.SymplecticForm.exists_mem_forall_integrableOn_norm_sub_sq`). For a solution of the Floer
equation the defect is square integrable when the energy is finite
(`TauCeti.SymplecticForm.lintegral_norm_sq_sliceDefect_ne_top`).

No exponential decay is used. By
`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_nondegenerate` the distance of a
loop near `x` to `x` is at most a constant times the `L¹` norm of its defect, and the Cauchy–Schwarz
inequality on each slice, followed by integration over `s`, gives the claim. This second step holds
for every continuous time-dependent vector field
(`TauCeti.integrableOn_norm_sub_sq_of_forall_norm_sub_le_mul_integral`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on finite-energy Floer trajectories at nondegenerate orbits.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Manifold

namespace TauCeti

section Slicewise

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ℝ × ℝ → V}

/-- **Square integrability from a slicewise estimate.** Let `S × [0, 1]` be a part of the cylinder
on which the defect `∂t u - X_t(u)` is square integrable, and suppose that each loop `u(s, ·)` with
`s ∈ S` is at distance at most `C ∫₀¹ ‖∂t u - X_t(u)‖ dt` from the loop `x`. Then `u - x` is square
integrable on `S × [0, 1]`. -/
theorem integrableOn_norm_sub_sq_of_forall_norm_sub_le_mul_integral
    {X : ℝ → V → V} (hX : Continuous (uncurry X)) (hu : ContDiff ℝ 1 u) {x : ℝ → V}
    (hx : Continuous x) {S : Set ℝ} (hS : MeasurableSet S) {C : ℝ}
    (h : ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t) - x t‖ ≤ C * ∫ τ in (0 : ℝ)..1, ‖sliceDefect X u (s, τ)‖)
    (hD : ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤) :
    IntegrableOn (fun z ↦ ‖u z - x z.2‖ ^ 2) (S ×ˢ Icc 0 1) := by
  have hDc : Continuous (sliceDefect X u) := by
    rw [funext (sliceDefect_def X u)]
    exact ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
      (hX.comp (continuous_snd.prodMk hu.continuous))
  have hc : Continuous fun z : ℝ × ℝ ↦ ‖u z - x z.2‖ ^ 2 :=
    ((hu.continuous.sub (hx.comp continuous_snd)).norm).pow 2
  have hmD : Measurable fun z ↦ ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) :=
    (hDc.norm.pow 2).measurable.ennreal_ofReal
  refine ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (.of_forall fun z ↦ sq_nonneg _)).2 (lt_of_le_of_lt ?_
      (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C ^ 2)) hD.lt_top))⟩
  -- On each slice, the Cauchy–Schwarz inequality bounds `‖u - x‖²` by `C² ∫₀¹ ‖∂t u - X(u)‖²`.
  have hslice (s : ℝ) (hs : s ∈ S) : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖u (s, t) - x t‖ ^ 2) ≤
      ENNReal.ofReal (C ^ 2) *
        ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖sliceDefect X u (s, t)‖ ^ 2) := by
    have hDs : Continuous fun t ↦ ‖sliceDefect X u (s, t)‖ :=
      (hDc.comp (Continuous.prodMk_right s)).norm
    have hint : IntegrableOn (fun t ↦ ‖sliceDefect X u (s, t)‖ ^ 2) (Icc 0 1) :=
      (hDs.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hCS := sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := volume)
      (fun t ↦ ‖sliceDefect X u (s, t)‖) (Icc 0 1) (by simp) hint
    rw [Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one] at hCS
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun t ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg C)]
    refine (setLIntegral_mono measurable_const fun t ht ↦ ENNReal.ofReal_le_ofReal
      (((pow_le_pow_left₀ (norm_nonneg _) (h s hs t ht) 2).trans_eq (mul_pow _ _ 2)).trans
        (mul_le_mul_of_nonneg_left hCS (sq_nonneg C)))).trans ?_
    simp
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hc.measurable.ennreal_ofReal.aemeasurable,
    setLIntegral_prod _ hmD.aemeasurable,
    ← lintegral_const_mul _ (hmD.lintegral_prod_right' (ν := volume.restrict (Icc 0 1)))]
  exact setLIntegral_mono' hS hslice

end Slicewise

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {u : ℝ × ℝ → V}

/-- **Square integrability near a nondegenerate orbit.** Let the loops of the `C¹` map `u` converge
uniformly along `l` to the nondegenerate `1`-periodic orbit `x`. There is a member `A` of `l` such
that `u - x` is square integrable on `S × [0, 1]` for every measurable `S ⊆ A` over which the defect
of `u` is square integrable. -/
theorem exists_mem_forall_integrableOn_norm_sub_sq {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) (hu : ContDiff ℝ 1 u)
    (huper : ∀ s t, u (s, t + 1) = u (s, t)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {l : Filter ℝ} [l.NeBot] (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x l) :
    ∃ A ∈ l, ∀ S ⊆ A, MeasurableSet S → ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal
        (‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u z‖ ^ 2) ≠ ⊤ →
      IntegrableOn (fun z ↦ ‖u z - x z.2‖ ^ 2) (S ×ˢ Icc 0 1) := by
  have hx1 : x 1 = x 0 := tendsto_nhds_unique (hlim.tendsto_at 1)
    ((hlim.tendsto_at 0).congr fun s ↦ by simpa using (huper s 0).symm)
  obtain ⟨δ, hδ, C, -, hC⟩ := ω.exists_forall_norm_sub_le_mul_integral_of_nondegenerate
    (hH.of_le (by simp)) hx hx1
    fun v hv ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL (hH.of_le (by simp)) hx hnd hv
  have hX : Continuous (uncurry fun t ↦ ω.hamiltonianVectorField (H t)) :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (hH.of_le (by simp))).continuous
  refine ⟨_, Metric.tendstoUniformly_iff.1 hlim δ hδ, fun S hSA hS hD ↦
    integrableOn_norm_sub_sq_of_forall_norm_sub_le_mul_integral hX hu
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) hS (C := C)
      (fun s hs t ht ↦ ?_) hD⟩
  have h := hC (γ := fun t ↦ u (s, t)) (γ' := fun t ↦ fderiv ℝ u (s, t) (0, 1))
    (((hu.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right s)).clm_apply
      continuous_const)
    (fun t ↦ hasDerivAt_slice_right (hu.differentiable one_ne_zero _))
    (by simpa using huper s 0)
    (fun t _ ↦ by rw [← dist_eq_norm, dist_comm]; exact (hSA hs t).le) t ht
  simpa only [sliceDefect_def] using h

end SymplecticForm

end TauCeti
