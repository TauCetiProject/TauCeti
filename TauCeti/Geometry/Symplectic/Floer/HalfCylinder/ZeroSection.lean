/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Domain
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.CollarEnergy
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.ExactLagrangian
import TauCeti.Geometry.Symplectic.Liouville.Floer.NoEscape
import TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian
import TauCeti.Geometry.Symplectic.Manifold.FloerMaximumPrinciple
import TauCeti.Geometry.Symplectic.TameMetric
import TauCeti.MeasureTheory.Integral.Rectangle
import TauCeti.Topology.FiberBundle.Separation

/-!
# Floer half-cylinders in a cotangent bundle with boundary on the zero section

In the cotangent bundle `T*M`, with Liouville form `λ` and symplectic form `ω = -dλ`, let
`H : ℝ → T*M → ℝ` be a time-dependent Hamiltonian with Hamiltonian action

`A_H(γ) = ∫_γ λ - ∫₀¹ H(t, γ(t)) dt`.

The Viterbo map, from the symplectic homology of `T*M` to the homology of the free loop space of
`M`, is built from the half-cylinders `u : (-∞, b] × (ℝ ⧸ ℤ) → T*M` which solve the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0`, converge to a `1`-periodic orbit `x` of `H` as `s → -∞`, and
have their boundary loop `u(b, ·)` on the zero section. This file proves the bounds on such `u` that
depend only on `x`, `H` and `J`.

* **Confinement.** Let `M` be a closed Riemannian manifold. If for `‖p‖ > R`, with `R ≥ 1`, `H_t` is
  a function of `‖p‖` up to a constant depending on `t`, and `J` is tamed by `ω` and of contact
  type, then `‖p‖ ≤ R` along `u` as soon as this holds along `x`
  (`TauCeti.CotangentBundle.norm_snd_le_of_tendsto_halfCylinder_end`).
* **Energy.** `λ` vanishes on the zero section, so `E(u) = A_H(x) + ∫₀¹ H(t, u(b, t)) dt`
  (`TauCeti.CotangentBundle.setLIntegral_floerEnergyDensity_Iic_eq_of_boundary_snd_eq_zero`), and
  `E(u) ≤ A_H(x) + C` if `H ≤ C` on the zero section
  (`TauCeti.CotangentBundle.setLIntegral_floerEnergyDensity_Iic_le_of_boundary_snd_eq_zero`).
* **Action.** `-∫₀¹ H(t, u(b, t)) dt ≤ A_H(x)`
  (`TauCeti.CotangentBundle.neg_integral_boundary_le_of_boundary_snd_eq_zero`), with equality only
  if `u(s, t) = u(b, t)`
  (`TauCeti.CotangentBundle.apply_eq_apply_boundary_of_boundary_snd_eq_zero_of_le_neg_integral`).
* **Energy near the boundary.** Under the hypotheses for confinement, there are `C` and `μ > 0` such
  that the energy over the collar `[b - h, b] × [0, 1]` is at most `C h ^ μ (1 + |A_H(x)|)` for
  `0 < h ≤ 1` (`TauCeti.CotangentBundle.exists_forall_setIntegral_floerEnergyDensity_le_mul_rpow`).
  So energy does not concentrate along the boundary in families of half-cylinders.

As in `TauCeti.Geometry.Symplectic.Floer.HalfCylinder.ExactLagrangian`, a half-cylinder is given as
the restriction to `s ≤ b` of a `C²` map of the plane of period one in `t`.

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, 2015.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 4.
-/

public section

open Bundle Set MeasureTheory Function Filter
open scoped Manifold Topology

namespace TauCeti

namespace CotangentBundle

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] {H : ℝ → CotangentBundle I M → ℝ}
  {u : ℝ × ℝ → CotangentBundle I M} {x : ℝ → CotangentBundle I M} {b : ℝ}

/-! ### Confinement -/

section Confinement

variable [I.Boundaryless] [CompactSpace M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

/-- **Floer half-cylinders with boundary in `{‖p‖ ≤ R}` are confined to `{‖p‖ ≤ R}`.** Let `M` be a
closed Riemannian manifold, `R ≥ 1`, and `H` a time-dependent Hamiltonian on `T*M` which for
`‖p‖ > R` is `H_t(q, p) = φ(‖p‖) + d(t)` for a `C²` function `φ`, for instance linear in `‖p‖`. For
`z = (s, t)` with `s ≤ b`, let `J_z` be almost complex structures on `T*M` which for `‖p‖ > R` are
of contact type, `d‖p‖ ∘ J_z = λ`, and tamed by `ω = -dλ`. Let `u` be a `C²` map, `1`-periodic in
its second coordinate, solving the Floer equation `∂_s u + J_z (∂_t u - X_{H_t}(u)) = 0` for
`s < b`. If `‖p‖ ≤ R` along the boundary loop `u(b, ·)`, in particular if this loop lies on the zero
section, and the loops `u(s, ·)` converge to a loop `x` in `{‖p‖ ≤ R}` as `s → -∞`, then `‖p‖ ≤ R`
along `u` for all `s ≤ b`. -/
theorem norm_snd_le_of_tendsto_halfCylinder_end
    {J : ℝ × ℝ → SmoothAlmostComplexStructure (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)}
    {R : ℝ} (hR : 1 ≤ R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {d : ℝ → ℝ}
    (hK : ∀ t (y : CotangentBundle I M), R < ‖y.snd‖ → H t y = φ ‖y.snd‖ + d t)
    (hcontact : ∀ w (y : CotangentBundle I M), w.1 ≤ b → R < ‖y.snd‖ → ∀ v,
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun z : CotangentBundle I M ↦ ‖z.snd‖) y (J w y v) =
        (liouvilleForm I M).val y ![v])
    (htame : ∀ w (y : CotangentBundle I M), w.1 ≤ b → R < ‖y.snd‖ → ∀ v,
      0 ≤ (symplecticForm I M).eval₂ y v (J w y v))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfloer : ∀ z : ℝ × ℝ, z.1 < b →
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineReal +
        J z (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineImag -
          (symplecticForm I M).hamiltonianVectorField (H z.2) (u z)) = 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖(u (b, t)).snd‖ ≤ R) (hx : ∀ t ∈ Icc (0 : ℝ) 1, ‖(x t).snd‖ ≤ R)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto u (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (x t)))
    {z : ℝ × ℝ} (hz : z.1 ≤ b) : ‖(u z).snd‖ ≤ R := by
  have hZ := symplecticForm_interior_vectorBundleEulerField_eq_coe_neg (I := I) (M := M)
  have hW := isLiouvilleCompletion_codiscBundle (I := I) (M := M)
  -- The radial coordinate of `T*M` is `max 1 ‖p‖`.
  have hr (y : CotangentBundle I M) := liouvilleRadialCoordinate_codiscBundle (I := I) y
  have hlt {y : CotangentBundle I M}
      (hy : R < liouvilleRadialCoordinate (vectorBundleEulerField I) (codiscBundle I M) y) :
      R < ‖y.snd‖ := by
    rw [hr] at hy
    exact (lt_max_iff.1 hy).resolve_left hR.not_gt
  have hle {y : CotangentBundle I M} (hy : ‖y.snd‖ ≤ R) :
      liouvilleRadialCoordinate (vectorBundleEulerField I) (codiscBundle I M) y ≤ R := by
    rw [hr]
    exact max_le hR hy
  have hbper : Function.Periodic (fun t ↦ u (b, t)) 1 := fun t ↦ hper (b, t)
  -- Read `u` on the half-plane `ℜ w ≤ b` of `ℂ`.
  have hbound := hW.liouvilleRadialCoordinate_le_of_tendsto_halfCylinder_end_of_eq_comp hZ
    (J := fun w ↦ J (Complex.equivRealProdCLM w)) (u := u ∘ Complex.equivRealProdCLM)
    (K := fun w ↦ H w.im) (b := fun w ↦ d w.im) (σ := b) (p := x) hR hφ
    (fun w y _ hy ↦ ?_) (fun w y hw hy v ↦ ?_)
    (fun w y hw hy v ↦ htame _ y (by simpa using hw) (hlt hy) v)
    (fun w _ ↦ ?_) (hu.continuous.comp (by fun_prop)).continuousOn (fun w _ _ ↦ ?_)
    (fun w hw _ ↦ ?_) (fun w hw ↦ ?_) (fun t ht ↦ hle (hx t ht)) (fun t ht ↦ ?_)
    (z := Complex.equivRealProdCLM.symm z) (by simpa using hz)
  · rw [hr, comp_apply, ContinuousLinearEquiv.apply_symm_apply] at hbound
    exact (le_max_right _ _).trans hbound
  · -- The Hamiltonian is a function of the radial coordinate.
    rw [hK _ y (hlt hy), hr, max_eq_right (hR.trans (hlt hy).le)]
  · -- The radial coordinate agrees with `‖p‖` near `y`.
    have hev : liouvilleRadialCoordinate (vectorBundleEulerField I) (codiscBundle I M) =ᶠ[𝓝 y]
        fun q ↦ ‖q.snd‖ :=
      (hW.eventuallyEq_comp_liouvilleRadialCoordinate_of_lt
        (F := fun q : CotangentBundle I M ↦ ‖q.snd‖) (φ := id) hZ
        (fun q hq ↦ ((hr q).trans (max_eq_right (hR.trans (hlt hq).le))).symm) hy).symm
    rw [hev.mvfderiv_eq, hcontact _ y (by simpa using hw) (hlt hy)]
    simp
  · simpa using hper (Complex.equivRealProdCLM w)
  · exact (hu _).comp w Complex.equivRealProdCLM.contDiff.contMDiff.contMDiffAt
  · have hF := hfloer (Complex.equivRealProdCLM w) (by simpa using hw)
    rw [← SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hF
    have h := mfderiv_comp_equivRealProdCLM_I_eq hF
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h
    exact h
  · obtain ⟨t, ht, hut⟩ := hbper.exists_mem_Ico₀ one_pos w.im
    refine hle ?_
    have h : (u ∘ Complex.equivRealProdCLM) w = u (b, t) := by
      simpa [← hw] using hut
    rw [h]
    exact hb t (Ico_subset_Icc_self ht)
  · simpa [comp_def] using hlim t ht

end Confinement

/-! ### Energy and action -/

section Energy

omit [FiniteDimensional ℝ E] in
/-- A boundary loop in the zero section is the zero section along its projection to the base. -/
private theorem exists_loop_eq_zeroSection
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, (u (b, t)).snd = 0) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 c ∧ c 0 = c 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      u (b, t) = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (c t) := by
  refine ⟨fun t ↦ (u (b, t)).proj, (contMDiff_proj _).comp
    (hu.comp (contDiff_const.prodMk contDiff_id).contMDiff), ?_, fun t ht ↦ ?_⟩
  · simpa using congrArg TotalSpace.proj (hper (b, 0)).symm
  · exact congrArg (TotalSpace.mk (u (b, t)).proj) (hb t ht)

/-- **The energy identity of a Floer half-cylinder with boundary on the zero section.** Let `H` be a
`C¹` time-dependent Hamiltonian on `T*M`, with `M` finite-dimensional, and let `u` be a `C²` map,
`1`-periodic in its second coordinate, solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `(-∞, b] × [0, 1]` for almost complex structures `J z` tamed
by `ω = -dλ`. If the loops `u(s, ·)` converge in `C¹` to a loop `x` as `s → -∞` and the boundary
loop `u(b, ·)` lies on the zero section, then

`E(u) = ∫_x λ - ∫₀¹ H(t, x(t)) dt + ∫₀¹ H(t, u(b, t)) dt`. -/
theorem setLIntegral_floerEnergyDensity_Iic_eq_of_boundary_snd_eq_zero
    (hH : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, ((isSymplectic_symplecticForm (I := I)
      (M := M)).isNondegenerate.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineReal +
        J z (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineImag -
          (symplecticForm I M).hamiltonianVectorField (H z.2) (u z)) = 0)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun τ ↦ u (z.1, τ)) z.2⟩ :
        TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
      (atBot ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨x t, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x t⟩))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, (u (b, t)).snd = 0) :
    ∫⁻ z in Iic b ×ˢ Icc 0 1, ENNReal.ofReal ((symplecticForm I M).floerEnergyDensity
        (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal ((pathIntegral (liouvilleForm I M).val x 0 1 - ∫ t in 0..1, H t (x t)) +
        ∫ t in 0..1, H t (u (b, t))) := by
  obtain ⟨c, hc, hc₀₁, hbc⟩ := exists_loop_eq_zeroSection (hu.of_le one_le_two) hper hb
  have h := isSymplectic_symplecticForm.isNondegenerate
    |>.setLIntegral_floerEnergyDensity_Iic_eq_of_mpullback_eq mextDeriv_neg_liouvilleForm hH hu hper
      J hJ hfloer hlim (mdifferentiable_zeroSection ℝ _) contMDiff_const
      mpullback_zeroSection_neg_liouvilleForm hc hc₀₁ hbc
  rwa [NegMemClass.coe_neg, pathIntegral_neg, neg_neg] at h

/-- **A uniform energy bound for Floer half-cylinders with boundary on the zero section.** Under the
hypotheses of
`TauCeti.CotangentBundle.setLIntegral_floerEnergyDensity_Iic_eq_of_boundary_snd_eq_zero`, if
`H(t, q, 0) ≤ C` for all `t ∈ [0, 1]` and `q`, then the energy of `u` over the half-strip is at most
`∫_x λ - ∫₀¹ H(t, x(t)) dt + C`, which depends on `u` only through its asymptotic loop `x`. -/
theorem setLIntegral_floerEnergyDensity_Iic_le_of_boundary_snd_eq_zero
    (hH : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, ((isSymplectic_symplecticForm (I := I)
      (M := M)).isNondegenerate.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineReal +
        J z (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineImag -
          (symplecticForm I M).hamiltonianVectorField (H z.2) (u z)) = 0)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun τ ↦ u (z.1, τ)) z.2⟩ :
        TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
      (atBot ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨x t, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x t⟩))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, (u (b, t)).snd = 0)
    {C : ℝ} (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q,
      H t (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q) ≤ C) :
    ∫⁻ z in Iic b ×ˢ Icc 0 1, ENNReal.ofReal ((symplecticForm I M).floerEnergyDensity
        (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
      ENNReal.ofReal ((pathIntegral (liouvilleForm I M).val x 0 1 - ∫ t in 0..1, H t (x t)) +
        C) := by
  obtain ⟨c, hc, hc₀₁, hbc⟩ := exists_loop_eq_zeroSection (hu.of_le one_le_two) hper hb
  have h := isSymplectic_symplecticForm.isNondegenerate
    |>.setLIntegral_floerEnergyDensity_Iic_le_of_mpullback_eq mextDeriv_neg_liouvilleForm hH hu hper
      J hJ hfloer hlim (mdifferentiable_zeroSection ℝ _) contMDiff_const
      mpullback_zeroSection_neg_liouvilleForm hc hc₀₁ hbc hC
  rwa [NegMemClass.coe_neg, pathIntegral_neg, neg_neg] at h

/-- **The action estimate for Floer half-cylinders with boundary on the zero section.** Under the
hypotheses of
`TauCeti.CotangentBundle.setLIntegral_floerEnergyDensity_Iic_eq_of_boundary_snd_eq_zero`, the action
`-∫₀¹ H(t, u(b, t)) dt` of the boundary loop is at most the action
`∫_x λ - ∫₀¹ H(t, x(t)) dt` of the asymptotic loop. -/
theorem neg_integral_boundary_le_of_boundary_snd_eq_zero
    (hH : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, ((isSymplectic_symplecticForm (I := I)
      (M := M)).isNondegenerate.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineReal +
        J z (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineImag -
          (symplecticForm I M).hamiltonianVectorField (H z.2) (u z)) = 0)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun τ ↦ u (z.1, τ)) z.2⟩ :
        TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
      (atBot ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨x t, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x t⟩))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, (u (b, t)).snd = 0) :
    -∫ t in 0..1, H t (u (b, t)) ≤
      pathIntegral (liouvilleForm I M).val x 0 1 - ∫ t in 0..1, H t (x t) := by
  obtain ⟨c, hc, hc₀₁, hbc⟩ := exists_loop_eq_zeroSection (hu.of_le one_le_two) hper hb
  have h := isSymplectic_symplecticForm.isNondegenerate
    |>.neg_integral_boundary_le_of_mpullback_eq mextDeriv_neg_liouvilleForm hH hu hper
      J hJ hfloer hlim (mdifferentiable_zeroSection ℝ _) contMDiff_const
      mpullback_zeroSection_neg_liouvilleForm hc hc₀₁ hbc
  rwa [NegMemClass.coe_neg, pathIntegral_neg, neg_neg] at h

/-- **Floer half-cylinders of extremal action stay in the zero section.** Under the hypotheses of
`TauCeti.CotangentBundle.setLIntegral_floerEnergyDensity_Iic_eq_of_boundary_snd_eq_zero`, if the
action of the asymptotic loop `x` is at most the action `-∫₀¹ H(t, u(b, t)) dt` of the boundary
loop, so that the two are equal, then `u(s, t) = u(b, t)` on the half-strip. -/
theorem apply_eq_apply_boundary_of_boundary_snd_eq_zero_of_le_neg_integral
    (hH : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, ((isSymplectic_symplecticForm (I := I)
      (M := M)).isNondegenerate.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineReal +
        J z (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineImag -
          (symplecticForm I M).hamiltonianVectorField (H z.2) (u z)) = 0)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun τ ↦ u (z.1, τ)) z.2⟩ :
        TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
      (atBot ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨x t, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x t⟩))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, (u (b, t)).snd = 0)
    (hle : pathIntegral (liouvilleForm I M).val x 0 1 - ∫ t in 0..1, H t (x t) ≤
      -∫ t in 0..1, H t (u (b, t)))
    {s t : ℝ} (hs : s ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) : u (s, t) = u (b, t) := by
  obtain ⟨c, hc, hc₀₁, hbc⟩ := exists_loop_eq_zeroSection (hu.of_le one_le_two) hper hb
  exact isSymplectic_symplecticForm.isNondegenerate
    |>.apply_eq_apply_boundary_of_mpullback_eq_of_le_neg_integral mextDeriv_neg_liouvilleForm hH hu
      hper J hJ hfloer hlim (mdifferentiable_zeroSection ℝ _) contMDiff_const
      mpullback_zeroSection_neg_liouvilleForm hc hc₀₁ hbc
      (by rwa [NegMemClass.coe_neg, pathIntegral_neg, neg_neg]) hs ht

end Energy

/-! ### Energy near the boundary -/

section Collar

/-- The energy of the unit collar of a half-cylinder is at most the energy of the half-cylinder. -/
private theorem setIntegral_floerEnergyDensity_collar_le
    (hH : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 u)
    (hρ : ∀ z ∈ Iic b ×ˢ Icc 0 1,
      0 ≤ (symplecticForm I M).floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z)
    {A : ℝ} (hA : ∫⁻ z in Iic b ×ˢ Icc 0 1, ENNReal.ofReal ((symplecticForm I M).floerEnergyDensity
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤ ENNReal.ofReal A) :
    ∫ z in Icc (b - 1) b ×ˢ Icc 0 1,
      (symplecticForm I M).floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ max A 0 := by
  have hsub : Icc (b - 1) b ×ˢ Icc (0 : ℝ) 1 ⊆ Iic b ×ˢ Icc 0 1 :=
    prod_mono Icc_subset_Iic_self le_rfl
  have hρc := isSymplectic_symplecticForm.isNondegenerate.continuous_floerEnergyDensity_zero_left
    (Floer.contMDiff_uncurry_comp_snd hH) hu
  rw [← ENNReal.ofReal_le_ofReal_iff (le_max_right _ _),
    ofReal_integral_eq_lintegral_ofReal hρc.integrableOn_Icc_prod_Icc
    ((ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2
      (.of_forall fun z hz ↦ hρ z (hsub hz)))]
  exact ((lintegral_mono_set hsub).trans hA).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

omit [FiniteDimensional ℝ E] in
/-- A time-dependent Hamiltonian on `T*M`, for `M` compact, is bounded on the zero section for
`t ∈ [0, 1]`. -/
private theorem exists_forall_abs_apply_zeroSection_le [CompactSpace M]
    (hH : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ) 1 (uncurry H)) :
    ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q : M,
      |H t (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q)| ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (f := fun z : ℝ × M ↦ H z.1
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) z.2))
    (hH.continuous.comp (continuous_fst.prodMk
      ((contMDiff_zeroSection ℝ _ (n := 0) (IB := I)).continuous.comp
        continuous_snd))).continuousOn
  exact ⟨C, fun t ht q ↦ hC (t, q) ⟨ht, mem_univ _⟩⟩

variable [I.Boundaryless] [CompactSpace M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

/-- **Energy does not concentrate at the boundary of Floer half-cylinders with boundary on the zero
section.** Let `M` be a closed Riemannian manifold, and let `H` and `J` be as in
`TauCeti.CotangentBundle.norm_snd_le_of_tendsto_halfCylinder_end`: for `‖p‖ > R`, where `R ≥ 1`, the
`C¹` Hamiltonian is `H_t(q, p) = φ(‖p‖) + d(t)` and `J_t` is of contact type. Let `J_t` be tamed by
`ω = -dλ`, and continuous in `(t, y)` for `t ∈ [0, 1]`. There are constants `C` and `μ > 0`,
depending only on the metric, `R`, `H` and `J`, such that the energy of the collar
`[b - h, b] × [0, 1]`, for `0 < h ≤ 1`, is at most `C h ^ μ (1 + |A_H(x)|)` for every solution `u`
of the Floer equation on `(-∞, b] × (ℝ ⧸ ℤ)` with boundary loop `u(b, ·)` on the zero section whose
loops `u(s, ·)` converge in `C¹`, as `s → -∞`, to a loop `x` in `{‖p‖ ≤ R}` of action
`A_H(x) = ∫_x λ - ∫₀¹ H(t, x(t)) dt`. -/
theorem exists_forall_setIntegral_floerEnergyDensity_le_mul_rpow
    {J : ℝ → SmoothAlmostComplexStructure (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)}
    {R : ℝ} (hR : 1 ≤ R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {d : ℝ → ℝ}
    (hK : ∀ t (y : CotangentBundle I M), R < ‖y.snd‖ → H t y = φ ‖y.snd‖ + d t)
    (hcontact : ∀ t (y : CotangentBundle I M), R < ‖y.snd‖ → ∀ v,
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun z : CotangentBundle I M ↦ ‖z.snd‖) y (J t y v) =
        (liouvilleForm I M).val y ![v])
    (hH : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ) 1 (uncurry H))
    (hJ : ∀ y : CotangentBundle I M, ContinuousOn
      (Floer.almostComplexInChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) y
        fun t ↦ (J t).almostComplexStructureAt)
      (Icc 0 1 ×ˢ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) y).target))
    (hJt : ∀ t (y : CotangentBundle I M), ((isSymplectic_symplecticForm (I := I)
      (M := M)).isNondegenerate.symplecticFormAt y).Tames ((J t).almostComplexStructureAt y)) :
    ∃ C μ : ℝ, 0 < μ ∧ ∀ ⦃u : ℝ × ℝ → CotangentBundle I M⦄ ⦃x : ℝ → CotangentBundle I M⦄ ⦃b : ℝ⦄,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 2 u →
      (∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) →
      (∀ z : ℝ × ℝ, z.1 ≤ b →
        mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineReal +
          J z.2 (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineImag -
            (symplecticForm I M).hamiltonianVectorField (H z.2) (u z)) = 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, (u (b, t)).snd = 0) → (∀ t ∈ Icc (0 : ℝ) 1, ‖(x t).snd‖ ≤ R) →
      (∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
        (⟨u z, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun τ ↦ u (z.1, τ)) z.2⟩ :
          TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
        (atBot ×ˢ 𝓝[Icc 0 1] t)
        (𝓝 ⟨x t, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x t⟩)) →
      ∀ ⦃h : ℝ⦄, h ∈ Ioc 0 1 → ∫ z in Icc (b - h) b ×ˢ Icc 0 1,
          (symplecticForm I M).floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
        C * h ^ μ *
          (1 + |pathIntegral (liouvilleForm I M).val x 0 1 - ∫ t in 0..1, H t (x t)|) := by
  have hω := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  have hQ : IsCompact {y : CotangentBundle I M | ‖y.snd‖ ≤ R} := by
    have := IsContMDiffRiemannianBundle.of_le (IB := I) (F := E)
      (E := fun x : M ↦ TangentSpace I x) (zero_le (a := ((⊤ : ℕ∞) : WithTop ℕ∞)))
    simpa using isCompact_setOf_norm_snd_le_inter_preimage_proj (I := I) (isCompact_univ (X := M)) R
  obtain ⟨μ, hμ, hdecay⟩ := hω.exists_forall_setIntegral_floerEnergyDensity_le_rpow_mul
    mextDeriv_neg_liouvilleForm hQ hH hJ fun t _ ↦ hJt t
  obtain ⟨C, hC⟩ := exists_forall_abs_apply_zeroSection_le hH
  refine ⟨2 + C, μ, hμ, fun u x b hu hper hfl hb hx hlim h hh ↦ ?_⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (by simp) (u (b, 0)).proj)
  have hfl' (z : ℝ × ℝ) (hz : z.1 ≤ b) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineReal +
        (J z.2).almostComplexStructureAt (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineImag -
            (symplecticForm I M).hamiltonianVectorField (H z.2) (u z)) = 0 := by
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact hfl z hz
  have hE := setLIntegral_floerEnergyDensity_Iic_le_of_boundary_snd_eq_zero hH hu hper
    (fun z ↦ (J z.2).almostComplexStructureAt (u z)) (fun z _ ↦ hJt z.2 (u z))
    (fun z hz ↦ hfl' z hz.1) hlim hb (C := C)
    fun t ht q ↦ (le_abs_self _).trans (hC t ht q)
  have hE1 := setIntegral_floerEnergyDensity_collar_le hH (hu.of_le one_le_two)
    (fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) (hJt z.2 (u z))
      (hfl' z hz.1)) hE
  -- The half-cylinder stays in `{‖p‖ ≤ R}`.
  have hconf (z : ℝ × ℝ) (hz : z.1 ≤ b) : ‖(u z).snd‖ ≤ R :=
    norm_snd_le_of_tendsto_halfCylinder_end (J := fun z ↦ J z.2) hR hφ hK
      (fun w y _ ↦ hcontact w.2 y) (fun w y _ _ v ↦ by
        rw [← hω.symplecticFormAt_apply,
          ← SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
        exact SymplecticForm.Tames.symplecticForm_apply_apply_self_nonneg (hJt w.2 y) v)
      hu hper (fun z hz ↦ hfl z hz.le)
      (fun t ht ↦ ((ContinuousLinearMap.opNorm_zero_iff _).2 (hb t ht)).trans_le
        (zero_le_one.trans hR)) hx
      (fun t ht ↦ ((FiberBundle.continuous_proj _ _).tendsto _).comp (hlim t ht)) hz
  refine (hdecay hu hper (fun z hz ↦ hconf z hz.1.2) (fun z hz ↦ hfl' z hz.1.2) (fun t ht ↦ ?_)
    hh).trans ?_
  · ext v
    simp [hb t ht]
  · set A := pathIntegral (liouvilleForm I M).val x 0 1 - ∫ t in 0..1, H t (x t)
    have h1 : max (A + C) 0 ≤ |A| + C :=
      max_le (by linarith [le_abs_self A]) (by positivity)
    rw [mul_comm (2 + C), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh.1.le μ)
    nlinarith [abs_nonneg A]

end Collar

end CotangentBundle

end TauCeti
