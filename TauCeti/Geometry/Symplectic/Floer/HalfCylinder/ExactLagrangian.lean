/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# Floer half-cylinders with boundary on an exact Lagrangian

Let `ω = dα` be a nondegenerate exact two-form on a finite-dimensional manifold `M` and
`H : ℝ → M → ℝ` a `C¹` time-dependent Hamiltonian, with the action

`A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt`

of loops. A Floer half-cylinder is a map `u : (-∞, b] × (ℝ ⧸ ℤ) → M` solving
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0`, with the convention `ι_{X_H} ω = dH`, for almost complex
structures tamed by `ω`. Half-cylinders which converge to a `1`-periodic orbit `x` as `s → -∞`, and
whose boundary loop `u(b, ·)` lies on an exact Lagrangian `i : N → M`, `i^*α = df`, are the
solutions counted by maps from Hamiltonian Floer homology to the homology of the loop space of `N`;
for the zero section of `T*N` these are the Viterbo maps.

Here `u` is the restriction to the half-strip `(-∞, b] × [0, 1]` of a `C²` map of the plane of
period one in `t`; the Floer equation and tameness are only assumed on the half-strip.

* The energy of `u` over the half-strip is the drop of the action from `s = -∞` to the boundary
  loop (`SmoothTwoForm.IsNondegenerate.setLIntegral_Iic_floerEnergyDensity_eq_of_tendsto`), minus
  the integral of the curvature `∂_s G` when the Hamiltonian `G_z` depends on `s`
  (`SmoothTwoForm.IsNondegenerate.setLIntegral_Iic_floerEnergyDensity_eq_of_tendsto_sub_integral`).
* On an exact Lagrangian, `α` integrates to zero along loops, so the action of the boundary loop is
  `-∫₀¹ H(t, u(b, t)) dt`. If the loops `u(s, ·)` converge in `C¹` to `x` as `s → -∞`, the
  **energy identity** reads `E(u) = A_H(x) + ∫₀¹ H(t, u(b, t)) dt`
  (`SmoothTwoForm.IsNondegenerate.setLIntegral_Iic_floerEnergyDensity_eq_of_mpullback_eq`).
  So `E(u) ≤ A_H(x) + C` if `H ≤ C` on the Lagrangian, a bound which does not depend on `u`
  (`SmoothTwoForm.IsNondegenerate.setLIntegral_Iic_floerEnergyDensity_le_of_mpullback_eq`).
* The energy is nonnegative, so `-∫₀¹ H(t, u(b, t)) dt ≤ A_H(x)`
  (`SmoothTwoForm.IsNondegenerate.neg_integral_boundary_le_of_mpullback_eq`), with equality only if
  `u(s, t) = u(b, t)` on the half-strip
  (`SmoothTwoForm.IsNondegenerate.apply_eq_apply_boundary_of_mpullback_eq`).

All names are in the namespace `TauCeti`.

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, 2015 (half-cylinders with boundary on the zero
  section and the map to the homology of the free loop space).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 4.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), §1.4 (the energy identity for Floer cylinders).
-/

public section

open Set MeasureTheory Function Filter
open scoped Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {H : ℝ → M → ℝ}
  {G : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M} {b : ℝ}

/-! ### Energy and action over a negative half-cylinder -/

section Action

/-- **The energy of a continuation half-cylinder for an exact form.** Let `ω = dα` be a
nondegenerate exact two-form on a finite-dimensional manifold, `G_z` a `C¹` family of Hamiltonians,
and `u` a `C²` map, `1`-periodic in its second coordinate, solving the Floer equation
`∂_s u + J_z (∂_t u - X_{G_z}(u)) = 0` on `(-∞, b] × [0, 1]` for almost complex structures `J z`
tamed by `ω`. If `∂_s G` is integrable along `u` over the half-strip and the actions
`-∫_{u(s, ·)} α - ∫₀¹ G(s, t, u(s, t)) dt` tend to `A` as `s → -∞`, then the energy of `u` over the
half-strip is `A` minus the action of the boundary loop `u(b, ·)` minus the integral of `∂_s G`
along `u`. -/
theorem IsNondegenerate.setLIntegral_Iic_floerEnergyDensity_eq_of_tendsto_sub_integral
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    (hint : IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal)
      (Iic b ×ˢ Icc 0 1)) {A : ℝ}
    (hbot : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, G (s, t) (u (s, t))) atBot (𝓝 A)) :
    ∫⁻ z in Iic b ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) G u z) =
      ENNReal.ofReal (A - (-pathIntegral α.val (fun t ↦ u (b, t)) 0 1 -
          ∫ t in 0..1, G (b, t) (u (b, t))) -
        ∫ z in Iic b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal) := by
  set A' : ℝ → ℝ := fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
    ∫ t in 0..1, G (s, t) (u (s, t))
  have hcont := hω.continuous_floerEnergyDensity_zero_left hG (hu.of_le one_le_two)
  -- On each rectangle `[b - n, b] × [0, 1]` the energy identity holds, with nonnegative density.
  have hE (n : ℕ) : ∫⁻ z in Icc (b - n) b ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) G u z) =
      ENNReal.ofReal (-A' b - -A' (b - n) - ∫ z in Icc (b - n) b ×ˢ Icc 0 1,
        fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal) := by
    have hsub : Icc (b - n) b ×ˢ Icc (0 : ℝ) 1 ⊆ Iic b ×ˢ Icc 0 1 :=
      Set.prod_mono Icc_subset_Iic_self le_rfl
    rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
        (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦
          hω.floerEnergyDensity_zero_left_nonneg (hJ z (hsub hz)) (hfloer z (hsub hz))),
      hω.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq hα hG hu hper
        (sub_le_self b n.cast_nonneg)]
    congr 1
    simp only [A']
    ring
  rw [setLIntegral_Iic_prod_eq_ofReal_of_tendsto_sub_integral measurableSet_Icc hint hE hbot.neg]
  congr 1
  ring

/-- **The action estimate along a continuation half-cylinder for an exact form.** Under the
hypotheses of
`IsNondegenerate.setLIntegral_Iic_floerEnergyDensity_eq_of_tendsto_sub_integral`,
the action of the boundary loop `u(b, ·)` is at most the limit `A` of the actions at `s = -∞` minus
the integral of `∂_s G` along `u`. -/
theorem IsNondegenerate.neg_pathIntegral_boundary_sub_integral_le_sub_integral
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    (hint : IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal)
      (Iic b ×ˢ Icc 0 1)) {A : ℝ}
    (hbot : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, G (s, t) (u (s, t))) atBot (𝓝 A)) :
    -pathIntegral α.val (fun t ↦ u (b, t)) 0 1 - ∫ t in 0..1, G (b, t) (u (b, t)) ≤
      A - ∫ z in Iic b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  -- On each rectangle `[b - n, b] × [0, 1]` the action estimate holds; pass to the limit.
  refine ge_of_tendsto' ((hbot.comp (tendsto_atBot_add_const_left _ b
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))).sub
      (tendsto_setIntegral_Icc_sub_prod measurableSet_Icc hint)) fun n ↦ ?_
  have h := hω.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq hα hG hu hper
    (sub_le_self b n.cast_nonneg)
  have hsub : Icc (b - n) b ×ˢ Icc (0 : ℝ) 1 ⊆ Iic b ×ˢ Icc 0 1 :=
    Set.prod_mono Icc_subset_Iic_self le_rfl
  have hnonneg := setIntegral_nonneg (μ := volume)
    ((measurableSet_Icc (a := b - n) (b := b)).prod (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (hJ z (hsub hz)) (hfloer z (hsub hz))
  simp only [comp_apply, ← sub_eq_add_neg]
  linarith

/-- **The energy of a Floer half-cylinder for an exact form.** Let `ω = dα` be a nondegenerate exact
two-form on a finite-dimensional manifold, `H` a `C¹` time-dependent Hamiltonian, and `u` a `C²`
map, `1`-periodic in its second coordinate, solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `(-∞, b] × [0, 1]` for almost complex structures `J z` tamed
by `ω`. If the actions of the loops `u(s, ·)` tend to `A` as `s → -∞`, then the energy of `u` over
the half-strip is `A` minus the action of the boundary loop `u(b, ·)`. -/
theorem IsNondegenerate.setLIntegral_Iic_floerEnergyDensity_eq_of_tendsto
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) {A : ℝ}
    (hbot : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, H t (u (s, t))) atBot (𝓝 A)) :
    ∫⁻ z in Iic b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (A - (-pathIntegral α.val (fun t ↦ u (b, t)) 0 1 -
        ∫ t in 0..1, H t (u (b, t)))) := by
  -- The curvature of the `s`-independent family `(s, t) ↦ H t` vanishes.
  have h := hω.setLIntegral_Iic_floerEnergyDensity_eq_of_tendsto_sub_integral hα
    (Floer.contMDiff_uncurry_comp_snd hH) hu hper J hJ hfloer
    (by simp [fderiv_cylindrical_apply_stdComplexLineReal]) hbot
  simpa [fderiv_cylindrical_apply_stdComplexLineReal] using h

/-- **The action decreases along a Floer half-cylinder for an exact form.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.setLIntegral_Iic_floerEnergyDensity_eq_of_tendsto`, the
action of the boundary loop `u(b, ·)` is at most the limit `A` of the actions at `s = -∞`. -/
theorem IsNondegenerate.neg_pathIntegral_boundary_sub_integral_le
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) {A : ℝ}
    (hbot : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, H t (u (s, t))) atBot (𝓝 A)) :
    -pathIntegral α.val (fun t ↦ u (b, t)) 0 1 - ∫ t in 0..1, H t (u (b, t)) ≤ A := by
  have h := hω.neg_pathIntegral_boundary_sub_integral_le_sub_integral hα
    (Floer.contMDiff_uncurry_comp_snd hH) hu hper J hJ hfloer
    (by simp [fderiv_cylindrical_apply_stdComplexLineReal]) hbot
  simpa [fderiv_cylindrical_apply_stdComplexLineReal] using h

/-- **A Floer half-cylinder of zero energy is stationary.** Let `ω` be a nondegenerate two-form, `H`
a `C¹` time-dependent Hamiltonian and `u` a `C¹` map solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `(-∞, b] × [0, 1]` for almost complex structures `J z` tamed
by `ω`. If the energy of `u` over the half-strip vanishes, then `u(s, t) = u(b, t)` there. -/
theorem IsNondegenerate.apply_eq_apply_boundary_of_setLIntegral_eq_zero
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hE : ∫⁻ z in Iic b ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) = 0)
    {s t : ℝ} (hs : s ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) : u (s, t) = u (b, t) := by
  have h0 := hω.eqOn_floerEnergyDensity_zero_of_setLIntegral_eq_zero hH hu
    (by rw [interior_prod_eq, interior_Iic, interior_Icc, closure_prod_eq, closure_Iio,
      closure_Ioo zero_ne_one]) hJ hfloer hE
  -- The curve `r ↦ u(b - r², t)` sweeps out `s ≤ b` and has zero derivative for every real `r`.
  have hcurve (r : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun q : ℝ ↦ u (b - q ^ 2, t)) r 0 := by
    have hz : ((b - r ^ 2, t) : ℝ × ℝ) ∈ Iic b ×ˢ Icc (0 : ℝ) 1 :=
      ⟨sub_le_self b (sq_nonneg r), ht⟩
    have hs0 := (hω.floerEnergyDensity_cylindrical_eq_zero_iff (hJ _ hz) (hfloer _ hz)).1 (h0 hz)
    have hq : HasDerivAt (fun q : ℝ ↦ ((b - q ^ 2, t) : ℝ × ℝ)) (-(2 * r), 0) r := by
      have h : HasDerivAt (fun q : ℝ ↦ b - q ^ 2) (-(2 * r)) r := by
        simpa using (hasDerivAt_pow 2 r).const_sub b
      exact h.prodMk (hasDerivAt_const r t)
    have h := ((hu (b - r ^ 2, t)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp r
      hq.hasFDerivAt.hasMFDerivAt
    have hzero : (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (b - r ^ 2, t)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ ((-(2 * r), 0) : ℝ × ℝ)) = 0 := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv : v • ((-(2 * r), 0) : ℝ × ℝ) = (v * -(2 * r)) • stdComplexLineReal := by
        simp [stdComplexLineReal_eq]
      have hv0 : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (b - r ^ 2, t) ((v * -(2 * r)) • stdComplexLineReal) = 0 :=
        (map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (b - r ^ 2, t)) _ _).trans (by rw [hs0, smul_zero])
      -- The composite applies `du` to `v • (-2r, 0)`, by definition.
      rw [← hv] at hv0
      exact hv0
    exact hzero ▸ h
  have h := MDifferentiable.apply_eq_of_mfderiv_eq_zero (fun r ↦ (hcurve r).mdifferentiableAt)
    (fun r ↦ (hcurve r).mfderiv) (Real.sqrt (b - s)) 0
  simpa [Real.sq_sqrt (sub_nonneg.2 hs)] using h

end Action

/-! ### Boundary on an exact Lagrangian -/

section ExactLagrangian

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {i : N → M} {f : N → ℝ}
  {c : ℝ → N} {x : ℝ → M}

omit [FiniteDimensional ℝ E] in
/-- The actions of the loops of a `C²` map converging in `C¹` to `x` as `s → -∞` tend to the action
of `x`. -/
private theorem tendsto_action_atBot (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩)) :
    Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 - ∫ t in 0..1, H t (u (s, t)))
      atBot (𝓝 (-pathIntegral α.val x 0 1 - ∫ t in 0..1, H t (x t))) :=
  tendsto_neg_pathIntegral_sub_integral (α.isSmoothForm.of_le (by simp)) hH.continuous
    (.of_forall fun _ ↦ (hu.of_le one_le_two).comp
      (contDiff_const.prodMk contDiff_id).contMDiff) hlim

/-- **The energy identity of a Floer half-cylinder with boundary on an exact Lagrangian.** Let
`ω = dα` be a nondegenerate exact two-form on a finite-dimensional manifold, `H` a `C¹`
time-dependent Hamiltonian, and `u` a `C²` map, `1`-periodic in its second coordinate, solving the
Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `(-∞, b] × [0, 1]` for almost complex
structures `J z` tamed by `ω`. Suppose that the loops `u(s, ·)` converge in `C¹` to a loop `x` as
`s → -∞`, and that the boundary loop is `u(b, t) = i(c(t))` for a `C¹` loop `c` in `N`, where
`i : N → M` pulls `α` back to an exact form `df`. Then

`E(u) = A_H(x) + ∫₀¹ H(t, u(b, t)) dt`, where `A_H(x) = -∫_x α - ∫₀¹ H(t, x(t)) dt`. -/
theorem IsNondegenerate.setLIntegral_Iic_floerEnergyDensity_eq_of_mpullback_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩))
    (hi : MDifferentiable I' I i) (hf : ContMDiff I' 𝓘(ℝ) 1 f)
    (hφ : mpullback I' I i α.val = mextDeriv (RoughForm.ofFunction I' f))
    (hc : ContMDiff 𝓘(ℝ, ℝ) I' 1 c) (hc₀₁ : c 0 = c 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, u (b, t) = i (c t)) :
    ∫⁻ z in Iic b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal ((-pathIntegral α.val x 0 1 - ∫ t in 0..1, H t (x t)) +
        ∫ t in 0..1, H t (u (b, t))) := by
  rw [hω.setLIntegral_Iic_floerEnergyDensity_eq_of_tendsto hα hH hu hper J hJ hfloer
      (tendsto_action_atBot hH hu hlim),
    pathIntegral_eq_zero_of_eqOn_comp_of_mpullback_eq (γ := fun t ↦ u (b, t)) hi hf hφ hc hc₀₁
      (by rwa [uIcc_of_le zero_le_one]), neg_zero, zero_sub, sub_neg_eq_add]

/-- **A uniform energy bound for Floer half-cylinders with boundary on an exact Lagrangian.** Under
the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.setLIntegral_Iic_floerEnergyDensity_eq_of_mpullback_eq`, if
`H(t, i(y)) ≤ C` for all `t ∈ [0, 1]` and `y`, then the energy of `u` over the half-strip is at most
`A_H(x) + C`, which depends on `u` only through its asymptotic loop `x`. -/
theorem IsNondegenerate.setLIntegral_Iic_floerEnergyDensity_le_of_mpullback_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩))
    (hi : MDifferentiable I' I i) (hf : ContMDiff I' 𝓘(ℝ) 1 f)
    (hφ : mpullback I' I i α.val = mextDeriv (RoughForm.ofFunction I' f))
    (hc : ContMDiff 𝓘(ℝ, ℝ) I' 1 c) (hc₀₁ : c 0 = c 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, u (b, t) = i (c t))
    {C : ℝ} (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, H t (i y) ≤ C) :
    ∫⁻ z in Iic b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
      ENNReal.ofReal ((-pathIntegral α.val x 0 1 - ∫ t in 0..1, H t (x t)) + C) := by
  rw [hω.setLIntegral_Iic_floerEnergyDensity_eq_of_mpullback_eq hα hH hu hper J hJ hfloer hlim hi hf
    hφ hc hc₀₁ hb]
  have hcont : Continuous fun t ↦ H t (u (b, t)) :=
    hH.continuous.comp (continuous_id.prodMk (hu.continuous.comp (by fun_prop)))
  gcongr
  simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hcont.intervalIntegrable 0 1) (intervalIntegrable_const (c := C)) fun t ht ↦
      (hb t ht).symm ▸ hC t ht (c t)

/-- **The action estimate for Floer half-cylinders with boundary on an exact Lagrangian.** Under the
hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.setLIntegral_Iic_floerEnergyDensity_eq_of_mpullback_eq`, the
action `-∫₀¹ H(t, u(b, t)) dt` of the boundary loop is at most the action of the asymptotic loop
`x`. -/
theorem IsNondegenerate.neg_integral_boundary_le_of_mpullback_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩))
    (hi : MDifferentiable I' I i) (hf : ContMDiff I' 𝓘(ℝ) 1 f)
    (hφ : mpullback I' I i α.val = mextDeriv (RoughForm.ofFunction I' f))
    (hc : ContMDiff 𝓘(ℝ, ℝ) I' 1 c) (hc₀₁ : c 0 = c 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, u (b, t) = i (c t)) :
    -∫ t in 0..1, H t (u (b, t)) ≤ -pathIntegral α.val x 0 1 - ∫ t in 0..1, H t (x t) := by
  have h := hω.neg_pathIntegral_boundary_sub_integral_le hα hH hu hper J hJ hfloer
    (tendsto_action_atBot hH hu hlim)
  rwa [pathIntegral_eq_zero_of_eqOn_comp_of_mpullback_eq (γ := fun t ↦ u (b, t)) hi hf hφ hc hc₀₁
    (by rwa [uIcc_of_le zero_le_one]), neg_zero, zero_sub] at h

/-- **Floer half-cylinders of extremal action are stationary.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.setLIntegral_Iic_floerEnergyDensity_eq_of_mpullback_eq`, if
the action of the asymptotic loop `x` is at most the action `-∫₀¹ H(t, u(b, t)) dt` of the boundary
loop, so that the two are equal, then `u(s, t) = u(b, t)` on the half-strip. -/
theorem IsNondegenerate.apply_eq_apply_boundary_of_mpullback_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩))
    (hi : MDifferentiable I' I i) (hf : ContMDiff I' 𝓘(ℝ) 1 f)
    (hφ : mpullback I' I i α.val = mextDeriv (RoughForm.ofFunction I' f))
    (hc : ContMDiff 𝓘(ℝ, ℝ) I' 1 c) (hc₀₁ : c 0 = c 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, u (b, t) = i (c t))
    (hle : -pathIntegral α.val x 0 1 - ∫ t in 0..1, H t (x t) ≤ -∫ t in 0..1, H t (u (b, t)))
    {s t : ℝ} (hs : s ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) : u (s, t) = u (b, t) := by
  refine hω.apply_eq_apply_boundary_of_setLIntegral_eq_zero hH (hu.of_le one_le_two) hJ hfloer ?_ hs
    ht
  rw [hω.setLIntegral_Iic_floerEnergyDensity_eq_of_mpullback_eq hα hH hu hper J hJ hfloer hlim hi hf
    hφ hc hc₀₁ hb, ENNReal.ofReal_eq_zero]
  linarith

end ExactLagrangian

end SmoothTwoForm

end TauCeti
