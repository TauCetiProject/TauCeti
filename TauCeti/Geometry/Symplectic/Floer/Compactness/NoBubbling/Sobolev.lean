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
# Derivative bounds for Floer solutions from `L^q` bounds

A solution `u` of the Floer equation in a symplectic vector space `(V, ω)` which is obtained by
perturbing a map with bounded derivatives by a section in `W^{1,q}`, `q > 2`, satisfies
`∂_s u = g + h` with `g` bounded and `h ∈ L^q`. As `q ≠ 2`, this does not bound the energy of `u`.
This file shows that it does bound the derivative of `u`
(`TauCeti.SymplecticForm.exists_forall_norm_fderiv_le_of_memLp_fderiv_sub`).

The solution is only assumed to be defined on a band `A × ℝ` of the cylinder, for an open set
`A ⊆ ℝ`: the whole line for a connecting trajectory, and a half-line for the end of a solution on a
punctured surface. The energy of `u` over a window `|s - s₀| < 1` is bounded by a multiple of the
square of the `L²` norm of `∂_s u` over the window, which Hölder's inequality bounds independently
of `s₀`. As no sphere bubbles off in a vector space, the derivative of `u` is then bounded at the
center of the window.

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

/-- The energy density of a solution of the Floer equation with values in a compact set on which `ω`
tames `J` is bounded by a multiple of `‖∂_s u‖²`. -/
private theorem exists_forall_ofReal_floerEnergyDensity_le
    (hJ : Continuous (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x)) :
    ∃ c : ℝ≥0, ∀ z, u z ∈ K →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V) →
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
        c * ‖fderiv ℝ u z (1, 0)‖ₑ ^ 2 := by
  obtain ⟨_, -, C, hC⟩ :=
    exists_pos_forall_mul_norm_sq_le_and_norm_le hK hJ.continuousOn hJper hJt
  set c : ℝ≥0 := ‖ω.toBilinForm.toContinuousBilinearMap‖₊ * C.toNNReal
  refine ⟨c, fun z huK hufl ↦ ?_⟩
  set v := fderiv ℝ u z (1, 0)
  have hv : ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = ω v (J z.2 (u z) v) := by
    rw [floerEnergyDensity_eq_of_isComplexLinearMap ω hufl,
      perturbedFDeriv_apply_stdComplexLineReal, hamiltonianVectorField_const, Pi.zero_apply,
      sub_zero, stdComplexLineReal_eq]
  have hle : ω v (J z.2 (u z) v) ≤ c * ‖v‖ ^ 2 := by
    have h₁ := (le_abs_self _).trans (ω.abs_apply_le_opNorm_mul_norm_mul_norm v (J z.2 (u z) v))
    have h₂ : ‖J z.2 (u z) v‖ ≤ C.toNNReal * ‖v‖ := ((hC z.2 _ huK v).2).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg v))
    calc _ ≤ ‖ω.toBilinForm.toContinuousBilinearMap‖ * ‖v‖ * (C.toNNReal * ‖v‖) :=
          h₁.trans (by gcongr)
      _ = c * ‖v‖ ^ 2 := by simp only [c, NNReal.coe_mul, coe_nnNorm]; ring
  rw [hv]
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_pow (norm_nonneg v), ofReal_norm]

/-- Let `A ⊆ ℝ` be open and let `u` be `C¹` on `A × ℝ`, of period one in `t`. If `∂_s u` differs
there from a bounded continuous map `g` of period one in `t` by an element of `L^q` on the strip,
`2 ≤ q < ∞`, then the integrals of `‖∂_s u‖²` over the windows of radius one in `A × ℝ` are
bounded. -/
private theorem exists_forall_setLIntegral_ball_enorm_fderiv_sq_le (hq : 2 ≤ q) (hqt : q ≠ ∞)
    {A : Set ℝ} (hA : IsOpen A) (hu : ContDiffOn ℝ 1 u (A ×ˢ univ))
    (huper : ∀ s ∈ A, Periodic (fun t ↦ u (s, t)) 1)
    {g : ℝ × ℝ → V} (hg : ContinuousOn g (A ×ˢ univ))
    (hgper : ∀ s ∈ A, Periodic (fun t ↦ g (s, t)) 1) {M : ℝ} (hgM : ∀ z ∈ A ×ˢ univ, ‖g z‖ ≤ M)
    (hug : MemLp (fun z ↦ fderiv ℝ u z (1, 0) - g z) q (stripMeasure.restrict (A ×ˢ univ))) :
    ∃ E : ℝ≥0, ∀ z, ball z 1 ⊆ A ×ˢ univ →
      ∫⁻ y in ball z 1, ‖fderiv ℝ u y (1, 0)‖ₑ ^ 2 ≤ E := by
  have hAo : IsOpen (A ×ˢ (univ : Set ℝ)) := hA.prod isOpen_univ
  have hdu : ContinuousOn (fun z ↦ fderiv ℝ u z (1, 0)) (A ×ˢ univ) :=
    (hu.continuousOn_fderiv_of_isOpen hAo le_rfl).clm_apply continuousOn_const
  have hduper (s t : ℝ) (hs : s ∈ A) : fderiv ℝ u (s, t + 1) = fderiv ℝ u (s, t) :=
    fderiv_add_snd_of_eventually_periodic_snd (eventually_of_mem (hA.mem_nhds hs) huper) t
  have hmeas {f : ℝ × ℝ → V} (hf : ContinuousOn f (A ×ˢ univ)) :
      StronglyMeasurable ((A ×ˢ univ).indicator f) := by
    classical
    borelize V
    rw [← piecewise_eq_indicator]
    exact (hf.measurable_piecewise continuousOn_const hAo.measurableSet).stronglyMeasurable
  -- Extend `g` and `∂_s u - g` by zero to the plane.
  have hbd (z : ℝ × ℝ) : ‖(A ×ˢ univ).indicator g z‖ ≤ max M 0 := by
    by_cases hz : z ∈ A ×ˢ univ
    · simpa only [indicator_of_mem hz] using (hgM z hz).trans (le_max_left _ _)
    · simp [indicator_of_notMem hz]
  have hper (s t : ℝ) : (A ×ˢ univ).indicator (fun z ↦ fderiv ℝ u z (1, 0) - g z) (s, t + 1) =
      (A ×ˢ univ).indicator (fun z ↦ fderiv ℝ u z (1, 0) - g z) (s, t) := by
    by_cases hs : s ∈ A
    · simp [indicator, hs, hduper s t hs, hgper s hs t]
    · simp [indicator, hs]
  obtain ⟨E, hE⟩ := CylinderSobolev.exists_forall_setLIntegral_ball_enorm_add_sq_le hq hqt
    (hmeas hg).aestronglyMeasurable hbd (hmeas (hdu.sub hg)) hper
    ((memLp_indicator_iff_restrict hAo.nullMeasurableSet).2 hug)
  refine ⟨E, fun z hz ↦ (setLIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_).trans_le
    (hE z)⟩
  simp only [indicator_of_mem (hz hy), Pi.sub_apply, add_sub_cancel]

/-- **A bound on the derivative of a Floer solution.** Let `A ⊆ ℝ` be open and let `u` be a smooth
solution on `A × ℝ` of the Floer equation, of period one in `t`, with values in a compact set `K` on
which `ω` tames `J`. If `∂_s u` differs from a bounded continuous map `g` of period one in `t` by an
element of `L^q` on `A × [0, 1]`, `2 ≤ q < ∞`, then `du(s, t)` is bounded, uniformly over the `s`
with `(s - 1, s + 1) ⊆ A` and all `t`. -/
theorem exists_forall_norm_fderiv_le_of_memLp_fderiv_sub (hq : 2 ≤ q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    {A : Set ℝ} (hA : IsOpen A) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (A ×ˢ univ))
    (huper : ∀ s ∈ A, Periodic (fun t ↦ u (s, t)) 1) (huK : MapsTo u (A ×ˢ univ) K)
    (hufl : ∀ z ∈ A ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {g : ℝ × ℝ → V} (hg : ContinuousOn g (A ×ˢ univ))
    (hgper : ∀ s ∈ A, Periodic (fun t ↦ g (s, t)) 1) {M : ℝ} (hgM : ∀ z ∈ A ×ˢ univ, ‖g z‖ ≤ M)
    (hug : MemLp (fun z ↦ fderiv ℝ u z (1, 0) - g z) q (stripMeasure.restrict (A ×ˢ univ))) :
    ∃ C, ∀ s t, Ioo (s - 1) (s + 1) ⊆ A → ‖fderiv ℝ u (s, t)‖ ≤ C := by
  obtain ⟨c, hdens⟩ := exists_forall_ofReal_floerEnergyDensity_le (H := H) (u := u) hJ.continuous
    hJper hK hJt
  obtain ⟨E, hE⟩ := exists_forall_setLIntegral_ball_enorm_fderiv_sq_le hq hqt hA
    (hu.of_le (by simp)) huper hg hgper hgM hug
  -- The energy of the translates of `u` over the window about `(0, 1/2)` is bounded.
  obtain ⟨C, hC⟩ :=
    ω.exists_forall_norm_fderiv_le_of_lintegral_ball_floerEnergyDensity_comp_add_le hH hJ hK hJt
      (c * E)
  refine ⟨C, fun s₀ t hs₀ ↦ ?_⟩
  have hsub : Ioo (s₀ - 1) (s₀ + 1) ×ˢ (univ : Set ℝ) ⊆ A ×ˢ univ := prod_mono hs₀ subset_rfl
  refine hC (hu.mono hsub) (fun s hs ↦ huper s (hs₀ hs)) (fun z hz ↦ hufl z (hsub hz))
    (huK.mono_left hsub) ?_ t
  have hball : ball ((s₀, 1 / 2) : ℝ × ℝ) 1 ⊆ A ×ˢ univ := by
    rw [← ball_prod_same, Real.ball_eq_Ioo]
    exact prod_mono hs₀ (subset_univ _)
  have hpre : (· + ((s₀, 0) : ℝ × ℝ)) ⁻¹' ball ((s₀, 1 / 2) : ℝ × ℝ) 1 =
      ball ((0 : ℝ), (1 / 2 : ℝ)) 1 := by
    rw [preimage_add_right_ball]
    simp
  have htr := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right (fun _ _ ↦ 0)
    (fun w ↦ H w.2) u (s₀, 0) (ball ((s₀, 1 / 2) : ℝ × ℝ) 1)
  simp only [hpre, floerEnergyDensity_constSmooth, Prod.snd_add, add_zero] at htr
  refine (le_of_eq htr).trans ?_
  calc _ ≤ ∫⁻ y in ball ((s₀, 1 / 2) : ℝ × ℝ) 1, c * ‖fderiv ℝ u y (1, 0)‖ₑ ^ 2 :=
        setLIntegral_mono' isOpen_ball.measurableSet fun y hy ↦
          hdens y (huK (hball hy)) (hufl y (hball hy))
    _ ≤ c * E := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        gcongr
        exact hE _ hball
    _ = ENNReal.ofReal (c * E) := by
        rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

end TauCeti.SymplecticForm
