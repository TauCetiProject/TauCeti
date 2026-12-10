/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.MeasureTheory.Integral.Rectangle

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
* The energy identities of `TauCeti.Geometry.Symplectic.Floer.Action` that only ask the two
  horizontal sides to contribute equally to the area therefore apply to such strips. For the
  perturbation `K = H_{(s, t)} dt`, the Floer energy of `u` over the rectangle is
  `A_{H(b, ·)}(γ_b) - A_{H(a, ·)}(γ_a) - ∫ (∂_s H)(u)`
  (`integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_of_integral_eq`).
  Over the whole strip, for a solution of the Floer equation `∂_s u + J (∂_t u - X_H(u)) = 0`
  with tame `J` whose actions converge at the two ends, the energy is the difference of the
  limiting actions
  (`SymplecticForm.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_of_integral_eq`).
* A constant chord `p` of `X_H` is the constant path at a point `p ∈ L₀ ∩ L₁` with
  `X_{H_t}(p) = 0`, for instance, when `L₀ = L₁ = L`, a critical point on `L` of an autonomous
  `H` whose gradient is tangent to `L`. If
  the paths `γ_s` converge in `C¹` to constant paths `p₀` and `p₁` as `s → -∞` and `s → ∞`, the
  energy of the strip is `∫₀¹ H(t, p₁) dt - ∫₀¹ H(t, p₀) dt`
  (`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_eq_of_tendstoUniformlyOn_of_isIsotropic`).
  For the autonomous Hamiltonian `ε H` this is `ε (H(p₁) - H(p₀))`, at most `|ε|` times the
  oscillation of `H` over the image of the strip, which is how the strips counted by the Floer
  complex of a `C²`-small Hamiltonian deformation are shown to have small energy.
* For the cylindrical perturbation `K = H_t dt`, the energy of a strip over a rectangle
  `[a, b] × [0, 1]` is the increase `A_H(γ_b) - A_H(γ_a)` of the action
  (`TauCeti.SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_isIsotropic`),
  also read through Fubini's theorem as the integral of the energies of the slices
  (`integrableOn_and_integral_setIntegral_floerEnergyDensity_eq_of_isIsotropic`). Along a Floer
  strip the action therefore increases in `s`
  (`TauCeti.SymplecticForm.monotoneOn_hamiltonianAction_of_floer_of_isIsotropic`), and the energy
  of a half-strip `[b, ∞) × [0, 1]` is the increase of the action up to its limit
  (`setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_hamiltonianAction_of_isIsotropic`). These are
  the strip counterparts of the cylinder statements of `TauCeti.Geometry.Symplectic.Floer.Action`
  and `TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Basic`.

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
  -- Along a horizontal side in an isotropic `L`, the primitive vanishes.
  rw [ω.integral_symplecticForm_fderiv_eq_loopArea_sub_sub_integral hab hu,
    ω.integral_symplecticForm_deriv_eq_zero_of_mem (isIsotropic_iff.1 hL₁) hab hu1,
    ω.integral_symplecticForm_deriv_eq_zero_of_mem (isIsotropic_iff.1 hL₀) hab hu0, sub_self,
    mul_zero, sub_zero]

end Area

section Energy

variable {H : ℝ → V → ℝ}

/-- **The energy of a Floer strip between two constant chords.** Let `H` be a `C¹` time-dependent
Hamiltonian and let `u` be `C²` on an open neighbourhood `U` of `ℝ × [0, 1]`, with `u(s, 0)` and
`u(s, 1)` in isotropic subspaces `L₀` and `L₁` for all `s`, solving the Floer equation
`∂_s u + J_z (∂_t u - X_{H_t}(u)) = 0` there for almost complex structures `J_z` tamed by `ω`.
Suppose that the paths `t ↦ u(s, t)` converge in `C¹` on `[0, 1]` to the constant path at `p₀` as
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
      ContinuousOn (deriv fun t ↦ u (s, t)) (Icc 0 1) :=
    ⟨hu.continuousOn.comp (by fun_prop) fun t ht ↦ hRU ⟨mem_univ s, ht⟩,
      (hu.of_le one_le_two).continuousOn_deriv_slice_right hU fun t ht ↦ hRU ⟨mem_univ s, ht⟩⟩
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
  -- Along the two horizontal sides, in the isotropic `L₀` and `L₁`, the primitive vanishes.
  refine ω.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_of_integral_eq hJ hH hU hu
    hRU (fun a b hab ↦ ?_) (fun z hz ↦ ?_) (hlim hbot hbot') (hlim htop htop')
  · rw [ω.integral_symplecticForm_deriv_eq_zero_of_mem (isIsotropic_iff.1 hL₁) hab fun s _ ↦ hu1 s,
      ω.integral_symplecticForm_deriv_eq_zero_of_mem (isIsotropic_iff.1 hL₀) hab fun s _ ↦ hu0 s]
  · simpa using (ω.isComplexLinearMap_perturbedFDeriv_iff _ _ _ u z).1 (hfloer z hz)

/-- **The energy identity of a strip with isotropic boundary.** Let `H` be a `C¹` time-dependent
Hamiltonian and let `u` be `C²` on an open neighbourhood `U` of `[a, b] × [0, 1]`, with `u(s, 0)`
in an isotropic subspace `L₀` and `u(s, 1)` in an isotropic subspace `L₁` for `s ∈ [a, b]`. For the
cylindrical perturbation `K = H_t dt`, the Floer energy of `u` over the rectangle is the action of
the path at `s = b` minus the action of the path at `s = a`. -/
theorem integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_isIsotropic
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 1 (uncurry H))
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U)
    (hu0 : ∀ s ∈ Icc a b, u (s, 0) ∈ L₀) (hu1 : ∀ s ∈ Icc a b, u (s, 1) ∈ L₁) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      ω.hamiltonianAction H (fun t ↦ u (b, t)) - ω.hamiltonianAction H (fun t ↦ u (a, t)) := by
  -- Along the two horizontal sides, in the isotropic `L₀` and `L₁`, the primitive vanishes.
  have hside : ∫ s in a..b, ω (u (s, 1)) (deriv (fun s ↦ u (s, 1)) s) =
      ∫ s in a..b, ω (u (s, 0)) (deriv (fun s ↦ u (s, 0)) s) := by
    rw [ω.integral_symplecticForm_deriv_eq_zero_of_mem (isIsotropic_iff.1 hL₁) hab hu1,
      ω.integral_symplecticForm_deriv_eq_zero_of_mem (isIsotropic_iff.1 hL₀) hab hu0]
  -- A cylindrical family does not depend on `s`.
  simpa only [fderiv_cylindrical_apply_stdComplexLineReal, integral_zero, sub_zero] using
    ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_of_integral_eq
      (H := fun w ↦ H w.2) (contDiff_uncurry_cylindrical hH) hU hu hab hRU hside

/-- **The energy identity of a strip with isotropic boundary, in slices.** Under the hypotheses of
`TauCeti.SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_isIsotropic`, the
energy `∫₀¹ e(r, t) dt` of the slice at `r` is integrable over `[a, b]`, and its integral is the
change `A_H(u(b, ·)) - A_H(u(a, ·))` of the action. -/
theorem integrableOn_and_integral_setIntegral_floerEnergyDensity_eq_of_isIsotropic
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 1 (uncurry H))
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U)
    (hu0 : ∀ s ∈ Icc a b, u (s, 0) ∈ L₀) (hu1 : ∀ s ∈ Icc a b, u (s, 1) ∈ L₁) :
    IntegrableOn (fun r ↦ ∫ t in Icc (0 : ℝ) 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (r, t)) (Icc a b) ∧
      ∫ r in Icc a b, ∫ t in Icc (0 : ℝ) 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (r, t) =
        ω.hamiltonianAction H (fun t ↦ u (b, t)) - ω.hamiltonianAction H (fun t ↦ u (a, t)) := by
  have hRint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u)
      (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    ((ω.continuousOn_floerEnergyDensity hU (hu.of_le one_le_two) contDiffOn_const
      (contDiff_uncurry_cylindrical hH).contDiffOn).mono hRU).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  refine ⟨integrableOn_setIntegral_slice hRint, ?_⟩
  rw [setIntegral_setIntegral_slice_eq_setIntegral_rect hRint]
  exact integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_isIsotropic hL₀ hL₁ hH hU hu hab
    hRU hu0 hu1

/-- **The energy of a Floer strip over a rectangle.** Under the hypotheses of
`TauCeti.SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_isIsotropic`, if
`u` solves the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the rectangle for almost
complex structures `J z` tamed by `ω`, then the Floer energy of `u` over `[a, b] × [0, 1]`, as the
lower Lebesgue integral of its nonnegative energy density, is the increase
`A_H(u(b, ·)) - A_H(u(a, ·))` of the action. -/
theorem setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub_of_isIsotropic
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, ω.Tames (J z))
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 1 (uncurry H))
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U)
    (hu0 : ∀ s ∈ Icc a b, u (s, 0) ∈ L₀) (hu1 : ∀ s ∈ Icc a b, u (s, 1) ∈ L₁)
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ∫⁻ z in Icc a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (ω.hamiltonianAction H (fun t ↦ u (b, t)) -
        ω.hamiltonianAction H (fun t ↦ u (a, t))) := by
  rw [← integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_isIsotropic hL₀ hL₁ hH hU hu hab
    hRU hu0 hu1, ofReal_integral_eq_lintegral_ofReal
      (((ω.continuousOn_floerEnergyDensity (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2) hU
        (hu.of_le one_le_two) contDiffOn_const (contDiff_uncurry_cylindrical hH).contDiffOn).mono
        hRU).integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc)
        fun z hz ↦ ω.floerEnergyDensity_nonneg (hJ z hz) (hfloer z hz))]

/-- **The action increases along a Floer strip.** Let `S` be an open interval of `s`-values, for
instance a half-line `s > a`, and let `u` be a `C²` solution of the Floer equation on `S × [0, 1]`
with tame almost complex structures, with `u(s, 0)` in an isotropic subspace `L₀` and `u(s, 1)` in
an isotropic subspace `L₁` for `s ∈ S`. Then the action `A_H(u(s, ·))` of the path at `s` is
monotone in `s ∈ S`. -/
theorem monotoneOn_hamiltonianAction_of_floer_of_isIsotropic
    {J : ℝ × ℝ → AlmostComplexStructure V} {S : Set ℝ} (hS : IsOpen S) [S.OrdConnected]
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 1 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (S ×ˢ univ)) (hu0 : ∀ s ∈ S, u (s, 0) ∈ L₀)
    (hu1 : ∀ s ∈ S, u (s, 1) ∈ L₁) (hJ : ∀ z ∈ S ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ S ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    MonotoneOn (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) S := by
  intro s₁ hs₁ s₂ hs₂ hs
  have hI : Icc s₁ s₂ ⊆ S := Set.Icc_subset S hs₁ hs₂
  have hR : Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1 ⊆ S ×ˢ Icc 0 1 := Set.prod_mono hI le_rfl
  -- The energy of the rectangle `[s₁, s₂] × [0, 1]` is nonnegative.
  have h := integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_isIsotropic hL₀ hL₁ hH
    (hS.prod isOpen_univ) hu hs (hR.trans (Set.prod_mono le_rfl (subset_univ _)))
    (fun s h ↦ hu0 s (hI h)) fun s h ↦ hu1 s (hI h)
  have h0 : 0 ≤ ∫ z in Icc s₁ s₂ ×ˢ Icc 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z :=
    setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦
      ω.floerEnergyDensity_nonneg (hJ z (hR hz)) (hfloer z (hR hz))
  simp only
  linarith

/-- **The energy of a Floer half-strip.** Let `u` be a `C²` solution of the Floer equation on
`(a, ∞) × [0, 1]` with tame almost complex structures, with `u(s, 0)` in an isotropic subspace
`L₀` and `u(s, 1)` in an isotropic subspace `L₁` for `s > a`. If the actions `A_H(u(s, ·))` tend to
`A` as `s → ∞`, then for `b > a` the energy of `u` over `[b, ∞) × [0, 1]` is
`A - A_H(u(b, ·))`. -/
theorem setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_hamiltonianAction_of_isIsotropic
    {J : ℝ × ℝ → AlmostComplexStructure V} (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁)
    (hH : ContDiff ℝ 1 (uncurry H)) (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ))
    (hu0 : ∀ s, a < s → u (s, 0) ∈ L₀) (hu1 : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hJ : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {b A : ℝ} (hb : a < b)
    (hA : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop (𝓝 A)) :
    ∫⁻ z in Ici b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (A - ω.hamiltonianAction H (fun t ↦ u (b, t))) := by
  have hRsub (n : ℕ) : Icc b (b + n) ×ˢ Icc (0 : ℝ) 1 ⊆ Ioi a ×ˢ Icc 0 1 :=
    Set.prod_mono (fun s h ↦ hb.trans_le h.1) le_rfl
  -- Exhaust the half-strip by the rectangles `[b, b + n] × [0, 1]`, on which the energy is the
  -- change of action.
  exact setLIntegral_Ici_prod_eq_ofReal_of_tendsto (fun n ↦
    setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub_of_isIsotropic
      (fun z hz ↦ hJ z (hRsub n hz)) hL₀ hL₁ hH (isOpen_Ioi.prod isOpen_univ) hu
      (le_add_of_nonneg_right n.cast_nonneg)
      ((hRsub n).trans (Set.prod_mono le_rfl (subset_univ _)))
      (fun s h ↦ hu0 s (hb.trans_le h.1)) (fun s h ↦ hu1 s (hb.trans_le h.1))
      fun z hz ↦ hfloer z (hRsub n hz)) hA

end Energy

end TauCeti.SymplecticForm
