/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# The energy of Floer strips with boundary on isotropic subspaces

Let `(V, ω)` be a finite-dimensional symplectic vector space and `L₀, L₁ ⊆ V` isotropic subspaces,
for instance Lagrangian ones. A strip `u : ℝ × [0, 1] → V` with `u(s, 0) ∈ L₀` and `u(s, 1) ∈ L₁`
has paths `γ_s = u(s, ·)` from `L₀` to `L₁`, and the action of such a path for a time-dependent
Hamiltonian `H` is `A_H(γ) = ½ ∫₀¹ ω(γ, γ') dt + ∫₀¹ H(t, γ(t)) dt`
(`TauCeti.SymplecticForm.hamiltonianAction`). The primitive `λₓ(v) = ½ ω(x, v)` of `ω` vanishes
on `L₀ × L₀` and on `L₁ × L₁`, so along the two horizontal sides of a rectangle
`[a, b] × [0, 1]`, where `u` and `∂_s u` lie in `L₀` or in `L₁`, Green's formula for `λ` has no
contribution. This is the linear model of the exact Lagrangian boundary conditions of
`TauCeti.Geometry.Symplectic.Floer.StripAction`, with primitives `0` on `L₀` and `L₁`; it is the
strip counterpart of the cylinder statements of `TauCeti.Geometry.Symplectic.Floer.Action`, where
the horizontal sides cancel instead because they are glued.

* The symplectic area of `u` over `[a, b] × [0, 1]` is `a(γ_b) - a(γ_a)` for the path areas
  `a(γ) = ½ ∫₀¹ ω(γ, γ') dt`
  (`TauCeti.SymplecticForm.integral_symplecticForm_fderiv_eq_loopArea_sub_of_isIsotropic`).
* For the perturbation `K = H_{(s, t)} dt` of an `s`-dependent family of Hamiltonians, the Floer
  energy of `u` over the rectangle is `A_{H(b, ·)}(γ_b) - A_{H(a, ·)}(γ_a) - ∫ (∂_s H)(u)`, and for
  an `s`-independent Hamiltonian it is `A_H(γ_b) - A_H(γ_a)`.
* Over the whole strip, for a solution of the Floer equation `∂_s u + J (∂_t u - X_H(u)) = 0`
  with tame `J` whose actions converge at the two ends, the energy is the difference of the
  limiting actions, minus the integral of `∂_s H` in the `s`-dependent case.
* A constant chord `p` of `X_H` is the constant path at a point `p ∈ L₀ ∩ L₁` with
  `X_{H_t}(p) = 0`, for instance, when `L₀ = L₁ = L`, a critical point on `L` of an autonomous
  `H` whose gradient is tangent to `L`. If
  the paths `γ_s` converge in `C¹` to constant paths `p₀` and `p₁` as `s → -∞` and `s → ∞`, the
  energy of the strip is `∫₀¹ H(t, p₁) dt - ∫₀¹ H(t, p₀) dt`
  (`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_eq_of_tendstoUniformlyOn_of_isIsotropic`).
  For the autonomous Hamiltonian `ε H` this is `ε (H(p₁) - H(p₀))`, at most `|ε|` times the
  oscillation of `H` over the image of the strip, which is how the strips counted by the Floer
  complex of a `C²`-small Hamiltonian deformation are shown to have small energy.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  §2 (the action functional of a pair of Lagrangians and the energy of connecting strips).
* D. Auroux, *A beginner's introduction to Fukaya categories*, arXiv:1301.7056, §1.2 (the action
  of chords between exact Lagrangians and the energy of strips).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 8.1
  (Hamiltonian perturbations, their curvature and the energy identity).
-/

public section

open Function MeasureTheory Set Filter Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {L₀ L₁ : Submodule ℝ V} {u : ℝ × ℝ → V} {U : Set (ℝ × ℝ)} {a b : ℝ}

section Area

/-- **The symplectic area of a strip with isotropic boundary.** Let `u` be `C²` near
`[a, b] × [0, 1]`, with `u(s, 0)` in an isotropic subspace `L₀` and `u(s, 1)` in an isotropic
subspace `L₁` for `s ∈ [a, b]`, so that each `t ↦ u(s, t)` is a path from `L₀` to `L₁`. Then the
symplectic area of `u` over the rectangle is the area `½ ∫₀¹ ω(γ, γ') dt` of the path
`γ = u(b, ·)` minus that of `u(a, ·)`. -/
theorem integral_symplecticForm_fderiv_eq_loopArea_sub_of_isIsotropic (hL₀ : ω.IsIsotropic L₀)
    (hL₁ : ω.IsIsotropic L₁) (hab : a ≤ b) (hu : ∀ z ∈ Icc a b ×ˢ Icc 0 1, ContDiffAt ℝ 2 u z)
    (hu0 : ∀ s ∈ Icc a b, u (s, 0) ∈ L₀) (hu1 : ∀ s ∈ Icc a b, u (s, 1) ∈ L₁) :
    ∫ z in Icc a b ×ˢ Icc 0 1,
        ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) =
      ω.loopArea (fun t ↦ u (b, t)) - ω.loopArea (fun t ↦ u (a, t)) := by
  have hR : Icc a b ×ˢ Icc (0 : ℝ) 1 = Icc (a, 0) (b, 1) := (Icc_prod_Icc _ _ _ _)
  -- The partial derivatives of `u` are the derivatives of its restrictions to lines.
  have hpartial {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ u (s, t)) (fderiv ℝ u (s, t) (1, 0)) s ∧
        HasDerivAt (fun t ↦ u (s, t)) (fderiv ℝ u (s, t) (0, 1)) t := by
    have hd := ((hu (s, t) ⟨hs, ht⟩).differentiableAt (by norm_num)).hasFDerivAt
    exact ⟨hd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)),
      hd.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))⟩
  -- The vertical sides integrate the primitive along the paths `t ↦ u(s, t)`.
  have hvert {s : ℝ} (hs : s ∈ Icc a b) :
      ∫ t in (0 : ℝ)..1, ω (u (s, t)) (fderiv ℝ u (s, t) (0, 1)) =
        ∫ t in (0 : ℝ)..1, ω (u (s, t)) (deriv (fun t ↦ u (s, t)) t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [(hpartial hs ht).2.deriv]
  -- Along a horizontal side in an isotropic `L`, both `u` and `∂_s u` lie in `L`, where `ω`
  -- vanishes.
  have hhor {c : ℝ} {L : Submodule ℝ V} (hL : ω.IsIsotropic L) (hc : c ∈ Icc (0 : ℝ) 1)
      (hcL : ∀ s ∈ Icc a b, u (s, c) ∈ L) :
      ∫ s in a..b, ω (u (s, c)) (fderiv ℝ u (s, c) (1, 0)) = 0 := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hs' : s ∈ Icc a b := Ioo_subset_Icc_self hs
    have hmem : fderiv ℝ u (s, c) (1, 0) ∈ L := by
      rw [← (hpartial hs' hc).1.deriv, ← fderiv_apply_one_eq_deriv]
      exact fderiv_apply_mem_of_eventually_sub_mem L.isClosed_of_finiteDimensional
        (eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun y hy ↦
          L.sub_mem (hcL y hy) (hcL s hs')) 1
    exact isIsotropic_iff.1 hL _ (hcL s hs') _ hmem
  have harea := ω.integral_fderiv_apply_prod_Icc (Prod.mk_le_mk.2 ⟨hab, zero_le_one⟩) (hR ▸ hu)
  rw [hvert ⟨hab, le_rfl⟩, hvert ⟨le_rfl, hab⟩, hhor hL₁ ⟨zero_le_one, le_rfl⟩ hu1,
    hhor hL₀ ⟨le_rfl, zero_le_one⟩ hu0, ← hR] at harea
  rw [loopArea_def, loopArea_def, stdComplexLineReal_eq, stdComplexLineImag_eq, harea]
  ring

end Area

section Homotopy

variable {H : ℝ × ℝ → V → ℝ}

/-- **The energy identity of a continuation strip with isotropic boundary.** Let `H_{(s, t)}` be a
`C¹` family of Hamiltonians and let `u` be `C²` on an open neighbourhood `U` of
`[a, b] × [0, 1]`, with `u(s, 0)` and `u(s, 1)` in isotropic subspaces `L₀` and `L₁` for
`s ∈ [a, b]`. For the perturbation `K = H_{(s, t)} dt`, the Floer energy of `u` over the
rectangle is the action of the path at `s = b` for `H(b, ·)`, minus the action of the path at
`s = a` for `H(a, ·)`, minus the integral of `∂_s H` along `u`. -/
theorem integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_of_isIsotropic
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 1 (uncurry H))
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U)
    (hu0 : ∀ s ∈ Icc a b, u (s, 0) ∈ L₀) (hu1 : ∀ s ∈ Icc a b, u (s, 1) ∈ L₁) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) H u z =
      ω.hamiltonianAction (fun t ↦ H (b, t)) (fun t ↦ u (b, t)) -
        ω.hamiltonianAction (fun t ↦ H (a, t)) (fun t ↦ u (a, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal := by
  have hR : Icc a b ×ˢ Icc (0 : ℝ) 1 = Icc (a, 0) (b, 1) := (Icc_prod_Icc _ _ _ _)
  have h := ω.integral_floerEnergyDensity (Ks := fun _ _ ↦ 0) (Kt := H) hU (hu.of_le one_le_two)
    contDiffOn_const hH.contDiffOn (Prod.mk_le_mk.2 ⟨hab, zero_le_one⟩) (hR ▸ hRU)
  rw [← hR] at h
  simp only [intervalIntegral.integral_zero, hamiltonianCurvature_zero_left, sub_zero] at h
  rw [h, integral_symplecticForm_fderiv_eq_loopArea_sub_of_isIsotropic hL₀ hL₁ hab
      (fun z hz ↦ hu.contDiffAt (hU.mem_nhds (hRU hz))) hu0 hu1,
    hamiltonianAction_def, hamiltonianAction_def]
  ring

/-- **The energy of a continuation strip with isotropic boundary.** Let `H_{(s, t)}` be a `C¹`
family of Hamiltonians and let `u` be `C²` on an open neighbourhood `U` of `ℝ × [0, 1]`, with
`u(s, 0)` and `u(s, 1)` in isotropic subspaces `L₀` and `L₁` for all `s`, solving the Floer
equation `∂_s u + J_z (∂_t u - X_{H_z}(u)) = 0` there for almost complex structures `J_z` tamed
by `ω`. Suppose that `∂_s H` is integrable along `u` and that the actions
`A_{H(s, ·)}(u(s, ·))` of the paths tend to `A₁` as `s → -∞` and to `A₂` as `s → ∞`. Then the
energy of `u` is `A₂ - A₁` minus the integral of `∂_s H` along `u`. -/
theorem lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral_of_isIsotropic
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z)) (hL₀ : ω.IsIsotropic L₀)
    (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 1 (uncurry H)) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U) (hu0 : ∀ s, u (s, 0) ∈ L₀)
    (hu1 : ∀ s, u (s, 1) ∈ L₁)
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) H u z : ℝ × ℝ →ₗ[ℝ] V))
    (hint : IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal)
      ((univ : Set ℝ) ×ˢ Icc 0 1))
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))) atBot
      (𝓝 A₁))
    (htop : Tendsto (fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))) atTop
      (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) =
      ENNReal.ofReal (A₂ - A₁ -
        ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal) := by
  have hRsub (n : ℕ) : Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  have hcont := ω.continuousOn_floerEnergyDensity (Ks := fun _ _ ↦ 0) (Kt := H) hU
    (hu.of_le one_le_two) contDiffOn_const hH.contDiffOn
  -- On each rectangle `[-n, n] × [0, 1]` the energy identity holds, with nonnegative density.
  refine setLIntegral_univ_prod_eq_ofReal_of_tendsto_sub_integral measurableSet_Icc hint
    (fun n ↦ ?_) hbot htop
  rw [← integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_of_isIsotropic hL₀ hL₁ hH
      hU hu (neg_le_self n.cast_nonneg) ((hRsub n).trans hRU) (fun s _ ↦ hu0 s) (fun s _ ↦ hu1 s),
    ofReal_integral_eq_lintegral_ofReal
      ((hcont.mono ((hRsub n).trans hRU)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc))
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc)
        fun z hz ↦ ω.floerEnergyDensity_nonneg (hJ z (hRsub n hz)) (hfloer z (hRsub n hz)))]

end Homotopy

section Energy

variable {H : ℝ → V → ℝ}

/-- **The energy identity of a Floer strip with isotropic boundary.** Let `H` be a `C¹`
time-dependent Hamiltonian and let `u` be `C²` on an open neighbourhood `U` of
`[a, b] × [0, 1]`, with `u(s, 0)` and `u(s, 1)` in isotropic subspaces `L₀` and `L₁` for
`s ∈ [a, b]`. For the perturbation `K = H_t dt`, the Floer energy of `u` over the rectangle is
the action of the path at `s = b` minus the action of the path at `s = a`. -/
theorem integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_isIsotropic
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 1 (uncurry H))
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U)
    (hu0 : ∀ s ∈ Icc a b, u (s, 0) ∈ L₀) (hu1 : ∀ s ∈ Icc a b, u (s, 1) ∈ L₁) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      ω.hamiltonianAction H (fun t ↦ u (b, t)) - ω.hamiltonianAction H (fun t ↦ u (a, t)) := by
  -- A cylindrical family does not depend on `s`.
  simpa only [fderiv_cylindrical_apply_stdComplexLineReal, integral_zero, sub_zero] using
    integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_of_isIsotropic
      (H := fun w ↦ H w.2) hL₀ hL₁ (contDiff_uncurry_cylindrical hH) hU hu hab hRU hu0 hu1

/-- **The energy of a Floer strip with isotropic boundary.** Let `H` be a `C¹` time-dependent
Hamiltonian and let `u` be `C²` on an open neighbourhood `U` of `ℝ × [0, 1]`, with `u(s, 0)` and
`u(s, 1)` in isotropic subspaces `L₀` and `L₁` for all `s`, solving the Floer equation
`∂_s u + J_z (∂_t u - X_{H_t}(u)) = 0` there for almost complex structures `J_z` tamed by `ω`. If
the actions of the paths `t ↦ u(s, t)` tend to `A₁` as `s → -∞` and to `A₂` as `s → ∞`, then the
energy of `u` is `A₂ - A₁`. -/
theorem lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_of_isIsotropic
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z)) (hL₀ : ω.IsIsotropic L₀)
    (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 1 (uncurry H)) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U) (hu0 : ∀ s, u (s, 0) ∈ L₀)
    (hu1 : ∀ s, u (s, 1) ∈ L₁)
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (A₂ - A₁) := by
  simpa only [fderiv_cylindrical_apply_stdComplexLineReal, integral_zero, sub_zero] using
    lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral_of_isIsotropic
      (H := fun w ↦ H w.2) hJ hL₀ hL₁ (contDiff_uncurry_cylindrical hH) hU hu hRU hu0 hu1 hfloer
      (by simp only [fderiv_cylindrical_apply_stdComplexLineReal]; exact integrableOn_zero) hbot
      htop

/-- **The energy of a Floer strip between two constant chords.** Under the hypotheses of
`lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_of_isIsotropic`, suppose that the
paths `t ↦ u(s, t)` converge in `C¹` on `[0, 1]` to the constant path at `p₀` as
`s → -∞` and to the constant path at `p₁` as `s → ∞`: they converge uniformly on `[0, 1]`, and
their derivatives converge uniformly on `[0, 1]` to `0`. Then the energy of `u` is
`∫₀¹ H(t, p₁) dt - ∫₀¹ H(t, p₀) dt`. -/
theorem lintegral_floerEnergyDensity_eq_of_tendstoUniformlyOn_of_isIsotropic
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z)) (hL₀ : ω.IsIsotropic L₀)
    (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 1 (uncurry H)) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U) (hu0 : ∀ s, u (s, 0) ∈ L₀)
    (hu1 : ∀ s, u (s, 1) ∈ L₁)
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {p₀ p₁ : V}
    (hbot : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ p₀) atBot (Icc 0 1))
    (hbot' : TendstoUniformlyOn (fun s t ↦ deriv (fun t ↦ u (s, t)) t) (fun _ ↦ 0) atBot
      (Icc 0 1))
    (htop : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ p₁) atTop (Icc 0 1))
    (htop' : TendstoUniformlyOn (fun s t ↦ deriv (fun t ↦ u (s, t)) t) (fun _ ↦ 0) atTop
      (Icc 0 1)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal ((∫ t in (0 : ℝ)..1, H t p₁) - ∫ t in (0 : ℝ)..1, H t p₀) := by
  -- Each path `t ↦ u(s, t)` is `C²` on an open set containing `[0, 1]`.
  have hslice (s : ℝ) : ContinuousOn (fun t ↦ u (s, t)) (Icc 0 1) ∧
      ContinuousOn (deriv fun t ↦ u (s, t)) (Icc 0 1) := by
    have hO : IsOpen ((fun t : ℝ ↦ (s, t)) ⁻¹' U) := hU.preimage (by fun_prop)
    have hc : ContDiffOn ℝ 2 (fun t ↦ u (s, t)) ((fun t : ℝ ↦ (s, t)) ⁻¹' U) :=
      hu.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ ht ↦ ht
    have hsub : Icc (0 : ℝ) 1 ⊆ (fun t : ℝ ↦ (s, t)) ⁻¹' U := fun t ht ↦ hRU ⟨mem_univ s, ht⟩
    exact ⟨hc.continuousOn.mono hsub, (hc.continuousOn_deriv_of_isOpen hO one_le_two).mono hsub⟩
  -- The actions of paths converging in `C¹` to a constant path converge to its action.
  have hlim {l : Filter ℝ} [l.IsCountablyGenerated] {p : V}
      (h : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ p) l (Icc 0 1))
      (h' : TendstoUniformlyOn (fun s t ↦ deriv (fun t ↦ u (s, t)) t) (fun _ ↦ 0) l (Icc 0 1)) :
      Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) l
        (𝓝 (∫ t in (0 : ℝ)..1, H t p)) := by
    have h'' : TendstoUniformlyOn (fun s ↦ deriv (fun t ↦ u (s, t))) (deriv fun _ ↦ p) l
        (Icc 0 1) := by
      rwa [deriv_const']
    simpa only [hamiltonianAction_const] using
      ω.tendsto_hamiltonianAction (x := fun s t ↦ u (s, t)) (x₀ := fun _ ↦ p) hH.continuous
        (Eventually.of_forall fun s ↦ (hslice s).1) (Eventually.of_forall fun s ↦ (hslice s).2)
        h h''
  exact lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_of_isIsotropic hJ hL₀ hL₁ hH
    hU hu hRU hu0 hu1 hfloer (hlim hbot hbot') (hlim htop htop')

end Energy

end TauCeti.SymplecticForm
