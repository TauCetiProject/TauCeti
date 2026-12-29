/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.Geometry.Symplectic.Floer.Energy
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Sobolev.Cylinder.Morrey
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling
import TauCeti.Geometry.Symplectic.Floer.CylindricalEnd
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation

/-!
# Derivative bounds from `L^q` bounds on the `s`-derivative

Let `u` be a smooth map of period one in `t`, with values in a compact subset of a symplectic vector
space `(V, ω)` on which `ω` tames `J`, that solves the Floer equation of `(H, J)` at the heights `s`
in a set `S`. If `∂_s u` is the sum of a bounded continuous function of period one in `t` and of a
function in `L^q` for some `2 ≤ q < ∞`, this file shows that the derivative of `u` is bounded at
all heights about which a window of radius one lies in `S`
(`TauCeti.SymplecticForm.exists_forall_norm_fderiv_le_of_memLp_fderiv_sub`).

The energy of `u` over a window `|s - s₀| < 1` is bounded by a multiple of the square of the `L²`
norm of `∂_s u` over the window, which Hölder's inequality bounds independently of `s₀`. As no
sphere bubbles off in a vector space, a bound on the energy of the windows bounds the derivative.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 4, on derivative bounds from energy bounds.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {u : ℝ × ℝ → V} {q : ℝ≥0∞}

/-- At the points where a map with values in a compact set, on which `ω` tames `J`, solves the Floer
equation, its energy density is bounded by a multiple of `‖∂_s u‖²`. -/
private theorem exists_forall_ofReal_floerEnergyDensity_le
    (hJ : Continuous (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (huK : ∀ z, u z ∈ K) :
    ∃ c : ℝ≥0, ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V) →
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
        c * ‖fderiv ℝ u z (1, 0)‖ₑ ^ 2 := by
  obtain ⟨_, -, C, hC⟩ :=
    exists_pos_forall_mul_norm_sq_le_and_norm_le hK hJ.continuousOn hJper hJt
  set c : ℝ≥0 := ‖ω.toBilinForm.toContinuousBilinearMap‖₊ * C.toNNReal
  refine ⟨c, fun z hufl ↦ ?_⟩
  set v := fderiv ℝ u z (1, 0)
  have hv : ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = ω v (J z.2 (u z) v) := by
    rw [floerEnergyDensity_eq_of_isComplexLinearMap ω hufl,
      perturbedFDeriv_apply_stdComplexLineReal, hamiltonianVectorField_const, Pi.zero_apply,
      sub_zero, stdComplexLineReal_eq]
  have hle : ω v (J z.2 (u z) v) ≤ c * ‖v‖ ^ 2 := by
    have h₁ := (le_abs_self _).trans (ω.abs_apply_le_opNorm_mul_norm_mul_norm v (J z.2 (u z) v))
    have h₂ : ‖J z.2 (u z) v‖ ≤ C.toNNReal * ‖v‖ := ((hC z.2 _ (huK z) v).2).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg v))
    calc _ ≤ ‖ω.toBilinForm.toContinuousBilinearMap‖ * ‖v‖ * (C.toNNReal * ‖v‖) :=
          h₁.trans (by gcongr)
      _ = c * ‖v‖ ^ 2 := by simp only [c, NNReal.coe_mul, coe_nnNorm]; ring
  rw [hv]
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_pow (norm_nonneg v), ofReal_norm]

/-- **A bound on the derivative of a Floer solution.** Let `u` be a smooth map of period one in `t`,
with values in a compact set `K` on which `ω` tames `J`, that solves the Floer equation of `(H, J)`
at the points `(s, t)` with `s ∈ S`. If `∂_s u` differs from a bounded continuous map `g` of period
one in `t` by an element of `L^q` on the strip, `2 ≤ q < ∞`, then the derivative of `u` is bounded
at the points `(s, t)` with `(s - 1, s + 1) ⊆ S`. For `S = ℝ` this is a bound on the whole plane;
half-lines `S` serve for maps that solve the equation of `(H, J)` on one end only. -/
theorem exists_forall_norm_fderiv_le_of_memLp_fderiv_sub (hq : 2 ≤ q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (huper : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (huK : ∀ z, u z ∈ K) {S : Set ℝ}
    (hufl : ∀ z : ℝ × ℝ, z.1 ∈ S →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {g : ℝ × ℝ → V} (hg : Continuous g) (hgper : ∀ s t, g (s, t + 1) = g (s, t)) {M : ℝ}
    (hgM : ∀ z, ‖g z‖ ≤ M) (hug : MemLp (fun z ↦ fderiv ℝ u z (1, 0) - g z) q stripMeasure) :
    ∃ B, ∀ z : ℝ × ℝ, Ioo (z.1 - 1) (z.1 + 1) ⊆ S → ‖fderiv ℝ u z‖ ≤ B := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (mod_cast le_top)
  obtain ⟨c, hdens⟩ := exists_forall_ofReal_floerEnergyDensity_le (H := H) hJ.continuous hJper hK
    hJt huK
  have hdu : Continuous fun z ↦ fderiv ℝ u z (1, 0) :=
    (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨E, hE⟩ := CylinderSobolev.exists_forall_setLIntegral_ball_enorm_add_sq_le hq hqt
    hg.aestronglyMeasurable hgM (g := fun z ↦ fderiv ℝ u z (1, 0) - g z)
    (hdu.sub hg).stronglyMeasurable
    (fun s t ↦ by simp only [fderiv_add_snd_of_periodic_snd (fun s t ↦ huper s t), hgper]) hug
  -- The energy of every translate of `u` over the window about `(0, 1/2)` is bounded.
  obtain ⟨B, hB⟩ :=
    ω.exists_forall_norm_fderiv_le_of_lintegral_ball_floerEnergyDensity_comp_add_le hH hJ hK hJt
      (c * E)
  refine ⟨B, fun ⟨s₀, t⟩ hs₀ ↦ hB hu (fun s t ↦ huper s t) huK s₀ (fun z hz ↦ hufl z (hs₀ hz)) ?_ t⟩
  have hpre : (· + ((s₀, 0) : ℝ × ℝ)) ⁻¹' ball ((s₀, 1 / 2) : ℝ × ℝ) 1 =
      ball ((0 : ℝ), (1 / 2 : ℝ)) 1 := by
    rw [preimage_add_right_ball]
    simp
  have htr := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right (fun _ _ ↦ 0)
    (fun w ↦ H w.2) u (s₀, 0) (ball ((s₀, 1 / 2) : ℝ × ℝ) 1)
  simp only [hpre, floerEnergyDensity_constSmooth, Prod.snd_add, add_zero] at htr
  refine (le_of_eq htr).trans ?_
  calc _ ≤ ∫⁻ y in ball ((s₀, 1 / 2) : ℝ × ℝ) 1, c * ‖fderiv ℝ u y (1, 0)‖ₑ ^ 2 :=
        setLIntegral_mono' measurableSet_ball fun y hy ↦ hdens y <| hufl y <| hs₀ <| by
          have hy' := (Prod.dist_eq.trans_lt hy).trans_le' (le_max_left _ _)
          rw [Real.dist_eq, abs_lt] at hy'
          constructor <;> linarith [hy'.1, hy'.2]
    _ ≤ c * E := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        gcongr
        simpa using hE (s₀, 1 / 2)
    _ = ENNReal.ofReal (c * E) := by
        rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

end TauCeti.SymplecticForm
