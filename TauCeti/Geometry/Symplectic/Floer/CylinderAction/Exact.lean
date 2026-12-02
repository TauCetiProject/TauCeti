/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path.Convergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.JointConvergence
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# The energy of a Floer cylinder in an exact symplectic manifold

Let `ω = dα` be a nondegenerate exact two-form on a finite-dimensional manifold `M`, such as the
symplectic form of a Liouville domain, of its completion or of a cotangent bundle, and let
`H : ℝ → M → ℝ` be a `C¹` time-dependent Hamiltonian. The action of an arbitrary loop `γ` is

`A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt`,

with no cap and no reference loop, so it is defined on every component of the free loop space.
A Floer cylinder is a map `u : ℝ × ℝ → M`, `1`-periodic in `t`, solving
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` with the convention `ι_{X_H} ω = dH`, for almost complex
structures tamed by `ω`. Over a rectangle `[a, b] × [0, 1]` its energy is the drop
`A_H(u(a, ·)) - A_H(u(b, ·))` of the action
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq`). This
file passes to the whole cylinder.

* If the actions of the loops `u(s, ·)` tend to `A₁` as `s → -∞` and to `A₂` as `s → ∞`, the
  energy of `u` over the strip `ℝ × [0, 1]` is `A₁ - A₂`
  (`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq`).
  The energy is a Lebesgue integral of the nonnegative energy density, so its finiteness is part
  of the conclusion, not a hypothesis. Moreover `A₂ ≤ A₁`
  (`SmoothTwoForm.IsNondegenerate.le_of_tendsto_of_mextDeriv_eq`).
* If the loops `u(s, ·)` converge in `C¹` to loops `x₀` as `s → -∞` and `x₁` as `s → ∞`, in the
  sense that their points and `t`-velocities converge in the tangent bundle jointly in `(s, t)`,
  then these limits are the actions of `x₀` and `x₁`
  (`TauCeti.tendsto_neg_pathIntegral_sub_integral`). This is the **energy identity**
  `E(u) = A_H(x₀) - A_H(x₁)` of a Floer cylinder from `x₀` to `x₁`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_mextDeriv_eq`),
  and the action of the output orbit is at most that of the input orbit
  (`TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_le_of_mextDeriv_eq`), the
  monotonicity behind the action filtration of the Floer complex.

For a weakly exact form the cap area replaces `-∫_γ α`, and its convergence along loops converging
to a loop that is not constant needs a cylinder joining nearby loops; that case is not treated
here.

## Main results

* `TauCeti.tendsto_neg_pathIntegral_sub_integral`: the actions of loops converging in `C¹`
  converge to the action of the limit loop.
* `SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq`:
  the energy of a Floer cylinder is the difference of the limits of the actions of its loops.
* `SmoothTwoForm.IsNondegenerate.le_of_tendsto_of_mextDeriv_eq`: the limit of the actions of the
  loops of a Floer cylinder at `s = ∞` is at most that at `s = -∞`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_mextDeriv_eq`:
  the energy of a Floer cylinder is the difference of the actions of its asymptotic loops.
* `TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_le_of_mextDeriv_eq`: the
  action of the asymptotic loop at `s = ∞` is at most that at `s = -∞`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), §1.4 (the energy identity for Floer cylinders).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2.
-/

public section

open Set MeasureTheory Function Filter
open scoped Manifold Topology Interval

namespace TauCeti

section Convergence

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I 1 M]
  {α : RoughForm I M ℝ 1} {H : ℝ → M → ℝ} {u : ℝ × ℝ → M}

/-- **The actions of loops converging in `C¹`.** Let `α` be a continuous `1`-form, `H` a continuous
time-dependent Hamiltonian and `u` a map whose loops `u(s, ·)` are eventually `C¹` along `l`. If
these loops converge in `C¹` to a loop `x` as `s` tends along `l`, in the sense that, for every
`t₀ ∈ [0, 1]`, the point `u(s, t)` with the velocity `∂_t u(s, t)` tends to `x(t₀)` with the
velocity `x'(t₀)` in the tangent bundle as `s` tends along `l` and `t` tends to `t₀` within
`[0, 1]`, then the actions
`-∫_{u(s, ·)} α - ∫₀¹ H(t, u(s, t)) dt` tend to `-∫_x α - ∫₀¹ H(t, x(t)) dt`. -/
theorem tendsto_neg_pathIntegral_sub_integral (hα : IsSmoothForm I 0 α)
    (hH : Continuous (uncurry H)) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hu : ∀ᶠ s in l, ContMDiff 𝓘(ℝ, ℝ) I 1 fun t ↦ u (s, t)) {x : ℝ → M}
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩)) :
    Tendsto (fun s ↦ -pathIntegral α (fun t ↦ u (s, t)) 0 1 - ∫ t in 0..1, H t (u (s, t))) l
      (𝓝 (-pathIntegral α x 0 1 - ∫ t in 0..1, H t (x t))) := by
  rw [← uIcc_of_le zero_le_one] at hlim
  -- The line integrals converge with the velocities.
  have hpath := hα.tendsto_pathIntegral (γ := fun s t ↦ u (s, t)) hu hlim
  -- The Hamiltonian terms converge with the points.
  have hham : Tendsto (fun s ↦ ∫ t in 0..1, H t (u (s, t))) l (𝓝 (∫ t in 0..1, H t (x t))) := by
    refine tendsto_intervalIntegral_of_tendsto_prod
      (hu.mono fun s hs ↦ (hH.comp (continuous_id.prodMk hs.continuous)).continuousOn)
      fun t ht ↦ ?_
    have hbase : Tendsto u (l ×ˢ 𝓝[[[0, 1]]] t) (𝓝 (x t)) :=
      ((FiberBundle.continuous_proj E (TangentSpace I)).tendsto _).comp (hlim t ht)
    exact (hH.tendsto (t, x t)).comp
      ((tendsto_snd.mono_right nhdsWithin_le_nhds).prodMk_nhds hbase)
  exact hpath.neg.sub hham

end Convergence

namespace SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {H : ℝ → M → ℝ}
  {u : ℝ × ℝ → M}

/-- Along a solution of the Floer equation for almost complex structures tamed by `ω`, the Floer
energy over `[-n, n] × [0, 1]` is nonnegative, and it is also the Lebesgue integral of the
energy density. -/
private theorem IsNondegenerate.integral_floerEnergyDensity_Icc_neg_nonneg_and_lintegral_eq
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) (n : ℕ) :
    0 ≤ ∫ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ∧
      ∫⁻ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
        ENNReal.ofReal (∫ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) := by
  have hsub : Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  have hnonneg : ∀ z ∈ Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1,
      0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z :=
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (hJ z (hsub hz)) (hfloer z (hsub hz))
  refine ⟨setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) hnonneg, ?_⟩
  exact (ofReal_integral_eq_lintegral_ofReal
    ((hω.continuous_floerEnergyDensity_zero_left
      (Floer.contMDiff_uncurry_comp_snd hH) hu).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) hnonneg)).symm

/-- **The energy of a Floer cylinder for an exact form, from the limits of the actions.** Let
`ω = dα` be a nondegenerate exact two-form on a finite-dimensional manifold, `H` a `C¹`
time-dependent Hamiltonian, and `u` a `C²` map, `1`-periodic in its second coordinate, solving the
Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `ℝ × [0, 1]` for almost complex structures
`J z` tamed by `ω`. If the actions `A_H(u(s, ·)) = -∫_{u(s, ·)} α - ∫₀¹ H(t, u(s, t)) dt` tend to
`A₁` as `s → -∞` and to `A₂` as `s → ∞`, then the energy of `u` is `A₁ - A₂`. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, H t (u (s, t))) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, H t (u (s, t))) atTop (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (A₁ - A₂) := by
  set A : ℝ → ℝ := fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
    ∫ t in 0..1, H t (u (s, t))
  -- On each rectangle `[-n, n] × [0, 1]` the energy is the drop of the action.
  have hE (n : ℕ) : ∫⁻ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (-A n - -A (-n)) := by
    rw [(hω.integral_floerEnergyDensity_Icc_neg_nonneg_and_lintegral_eq hH
      (hu.of_le one_le_two) J hJ hfloer n).2,
      hω.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq hα hH hu hper
        (neg_le_self n.cast_nonneg)]
    congr 1
    simp only [A]
    ring
  rw [setLIntegral_univ_prod_eq_ofReal_of_tendsto hE hbot.neg htop.neg]
  congr 1
  ring

/-- **The energy identity of a Floer cylinder for an exact form.** Let `ω = dα` be a nondegenerate
exact two-form on a finite-dimensional manifold, `H` a `C¹` time-dependent Hamiltonian, and `u` a
`C²` map, `1`-periodic in its second coordinate, solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `ℝ × [0, 1]` for almost complex structures `J z` tamed by
`ω`. Suppose that the loops `u(s, ·)` converge in `C¹` to loops `x₀` as `s → -∞` and `x₁` as
`s → ∞`: for every `t₀ ∈ [0, 1]`, the point `u(s, t)` with the velocity `∂_t u(s, t)` tends to
`x₀(t₀)` with the velocity `x₀'(t₀)` in the tangent bundle as `s → -∞` and `t → t₀` within
`[0, 1]`, and likewise at `∞`. Then the energy of `u` is the drop of the action
`A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt`:

`E(u) = A_H(x₀) - A_H(x₁)`. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal ((-pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, H t (x₀ t)) -
        (-pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, H t (x₁ t))) := by
  have hloop (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t ↦ u (s, t) :=
    (hu.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id).contMDiff
  exact hω.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq hα hH hu hper J hJ hfloer
    (tendsto_neg_pathIntegral_sub_integral (α.isSmoothForm.of_le (by simp)) hH.continuous
      (.of_forall hloop) hlim₀)
    (tendsto_neg_pathIntegral_sub_integral (α.isSmoothForm.of_le (by simp)) hH.continuous
      (.of_forall hloop) hlim₁)

/-- **The action decreases along a Floer cylinder for an exact form, from the limits of the
actions.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq`,
if the actions `A_H(u(s, ·)) = -∫_{u(s, ·)} α - ∫₀¹ H(t, u(s, t)) dt` tend to `A₁` as `s → -∞` and
to `A₂` as `s → ∞`, then `A₂ ≤ A₁`. -/
theorem IsNondegenerate.le_of_tendsto_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, H t (u (s, t))) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, H t (u (s, t))) atTop (𝓝 A₂)) :
    A₂ ≤ A₁ := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- On each rectangle `[-n, n] × [0, 1]` the energy is nonnegative and is the drop of the action.
  refine le_of_tendsto_of_tendsto' (htop.comp hn) (hbot.comp (tendsto_neg_atTop_atBot.comp hn))
    fun n ↦ ?_
  have h := (hω.integral_floerEnergyDensity_Icc_neg_nonneg_and_lintegral_eq hH
      (hu.of_le one_le_two) J hJ hfloer n).1
  rw [hω.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq hα hH hu hper
    (neg_le_self n.cast_nonneg)] at h
  simp only [comp_apply]
  linarith

/-- **The action decreases along a Floer cylinder for an exact form.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_mextDeriv_eq`, the
action `A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt` of the asymptotic loop `x₁` at `s = ∞` is at most that
of the asymptotic loop `x₀` at `s = -∞`. -/
theorem IsNondegenerate.neg_pathIntegral_sub_integral_le_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    -pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, H t (x₁ t) ≤
      -pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, H t (x₀ t) := by
  have hloop (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t ↦ u (s, t) :=
    (hu.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id).contMDiff
  exact hω.le_of_tendsto_of_mextDeriv_eq hα hH hu hper J hJ hfloer
    (tendsto_neg_pathIntegral_sub_integral (α.isSmoothForm.of_le (by simp)) hH.continuous
      (.of_forall hloop) hlim₀)
    (tendsto_neg_pathIntegral_sub_integral (α.isSmoothForm.of_le (by simp)) hH.continuous
      (.of_forall hloop) hlim₁)

end SmoothTwoForm

end TauCeti
