/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Domain
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.ExactLagrangian
import TauCeti.Geometry.Symplectic.JHolomorphic.Line
import TauCeti.Geometry.Symplectic.Liouville.FloerNoEscape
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
  (`TauCeti.CotangentBundle.setLIntegral_Iic_floerEnergyDensity_eq_of_boundary_snd_eq_zero`), and
  `E(u) ≤ A_H(x) + C` if `H ≤ C` on the zero section
  (`TauCeti.CotangentBundle.setLIntegral_Iic_floerEnergyDensity_le_of_boundary_snd_eq_zero`).
* **Action.** `-∫₀¹ H(t, u(b, t)) dt ≤ A_H(x)`
  (`TauCeti.CotangentBundle.neg_integral_boundary_le_of_boundary_snd_eq_zero`), with equality only
  if `u(s, t) = u(b, t)`
  (`TauCeti.CotangentBundle.apply_eq_apply_boundary_of_boundary_snd_eq_zero`).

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

omit [FiniteDimensional ℝ E] in
/-- The Floer equation `∂_s u + J (∂_t u - X) = 0` on `ℝ × ℝ`, read in the complex coordinate as
`∂_t u = J ∂_s u + X`. -/
private theorem mfderiv_comp_equivRealProdCLM_I_eq
    {J : SmoothAlmostComplexStructure (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)} {w : ℂ}
    {X : (y : CotangentBundle I M) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) y}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u (Complex.equivRealProdCLM w))
    (hfloer : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u (Complex.equivRealProdCLM w)
        stdComplexLineReal + J (u (Complex.equivRealProdCLM w))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u (Complex.equivRealProdCLM w)
            stdComplexLineImag - X (u (Complex.equivRealProdCLM w))) = 0) :
    mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u ∘ Complex.equivRealProdCLM) w (Complex.I : ℂ) =
      J ((u ∘ Complex.equivRealProdCLM) w)
          (mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u ∘ Complex.equivRealProdCLM) w (1 : ℂ)) +
        X ((u ∘ Complex.equivRealProdCLM) w) := by
  have h := (hu.hasMFDerivAt.comp w
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasMFDerivAt).mfderiv
  -- The derivative of the composite applies the derivative of `u` to the image of the vector, by
  -- definition.
  have hd (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u ∘ Complex.equivRealProdCLM) w v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u (Complex.equivRealProdCLM w)
        (Complex.equivRealProdCLM v) := congrArg (fun L ↦ L v) h
  rw [hd, hd, equivRealProdCLM_one, equivRealProdCLM_I]
  set A := mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u (Complex.equivRealProdCLM w)
    stdComplexLineReal
  -- Apply `J` to the equation and use `J² = -1`.
  have h' := congrArg (J.almostComplexStructureAt (u (Complex.equivRealProdCLM w))) hfloer
  simp only [← J.almostComplexStructureAt_apply] at h' ⊢
  rw [map_add, AlmostComplexStructure.apply_apply, map_zero, ← sub_eq_add_neg, sub_eq_zero] at h'
  exact sub_eq_iff_eq_add.1 h'.symm

section Confinement

variable [I.Boundaryless] [CompactSpace M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

/-- **Floer half-cylinders with boundary in `{‖p‖ ≤ R}` are confined to `{‖p‖ ≤ R}`.** Let `M` be a
closed Riemannian manifold, `R ≥ 1`, and `H` a time-dependent Hamiltonian on `T*M` which for
`‖p‖ > R` is `H_t(q, p) = φ(‖p‖) + d(t)` for a `C²` function `φ`, for instance linear in `‖p‖`. Let
`J_z` be almost complex structures on `T*M` which for `‖p‖ > R` are of contact type,
`d‖p‖ ∘ J_z = λ`, and tamed by `ω = -dλ`. Let `u` be a `C²` map, `1`-periodic in its second
coordinate, solving the Floer equation `∂_s u + J_z (∂_t u - X_{H_t}(u)) = 0` for `s < b`. If
`‖p‖ ≤ R` along the boundary loop `u(b, ·)`, in particular if this loop lies on the zero section,
and the loops `u(s, ·)` converge to a loop `x` in `{‖p‖ ≤ R}` as `s → -∞`, then `‖p‖ ≤ R` along `u`
for all `s ≤ b`. -/
theorem norm_snd_le_of_tendsto_halfCylinder_end
    {J : ℝ × ℝ → SmoothAlmostComplexStructure (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)}
    {R : ℝ} (hR : 1 ≤ R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {d : ℝ → ℝ}
    (hK : ∀ t (y : CotangentBundle I M), R < ‖y.snd‖ → H t y = φ ‖y.snd‖ + d t)
    (hcontact : ∀ w (y : CotangentBundle I M), R < ‖y.snd‖ → ∀ v,
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun z : CotangentBundle I M ↦ ‖z.snd‖) y (J w y v) =
        (liouvilleForm I M).val y ![v])
    (htame : ∀ w (y : CotangentBundle I M), R < ‖y.snd‖ → ∀ v,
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
    (fun w y hy ↦ ?_) (fun w y hy v ↦ ?_) (fun w y hy v ↦ htame _ y (hlt hy) v)
    (fun w _ ↦ ?_) (hu.continuous.comp (by fun_prop)).continuousOn (fun w _ _ ↦ ?_)
    (fun w hw _ ↦ ?_) (fun w hw ↦ ?_) (fun t ht ↦ hle (hx t ht)) (fun t ht ↦ ?_)
    (z := Complex.equivRealProdCLM.symm z) (by simpa using hz)
  · rw [hr, comp_apply, ContinuousLinearEquiv.apply_symm_apply] at hbound
    exact (le_max_right _ _).trans hbound
  · -- The Hamiltonian is a function of the radial coordinate.
    rw [hK _ y (hlt hy), hr, max_eq_right (hR.trans (hlt hy).le)]
  · -- The radial coordinate agrees with `‖p‖` near `y`.
    have hev : liouvilleRadialCoordinate (vectorBundleEulerField I) (codiscBundle I M) =ᶠ[𝓝 y]
        fun z ↦ ‖z.snd‖ := Filter.mem_of_superset
      ((isOpen_lt continuous_const continuous_norm_snd).mem_nhds (hlt hy)) fun q hq ↦ by
        exact (hr q).trans (max_eq_right (hR.trans (le_of_lt hq)))
    rw [hev.mvfderiv_eq, hcontact _ y (hlt hy)]
    simp
  · simpa using hper (Complex.equivRealProdCLM w)
  · exact (hu _).comp w Complex.equivRealProdCLM.contDiff.contMDiff.contMDiffAt
  · exact mfderiv_comp_equivRealProdCLM_I_eq ((hu _).mdifferentiableAt two_ne_zero)
      (hfloer _ (by simpa using hw))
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
theorem setLIntegral_Iic_floerEnergyDensity_eq_of_boundary_snd_eq_zero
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
    |>.setLIntegral_Iic_floerEnergyDensity_eq_of_mpullback_eq mextDeriv_neg_liouvilleForm hH hu hper
      J hJ hfloer hlim (mdifferentiable_zeroSection ℝ _) contMDiff_const
      mpullback_zeroSection_neg_liouvilleForm hc hc₀₁ hbc
  rwa [NegMemClass.coe_neg, pathIntegral_neg, neg_neg] at h

/-- **A uniform energy bound for Floer half-cylinders with boundary on the zero section.** Under the
hypotheses of
`TauCeti.CotangentBundle.setLIntegral_Iic_floerEnergyDensity_eq_of_boundary_snd_eq_zero`, if
`H(t, q, 0) ≤ C` for all `t ∈ [0, 1]` and `q`, then the energy of `u` over the half-strip is at most
`∫_x λ - ∫₀¹ H(t, x(t)) dt + C`, which depends on `u` only through its asymptotic loop `x`. -/
theorem setLIntegral_Iic_floerEnergyDensity_le_of_boundary_snd_eq_zero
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
    |>.setLIntegral_Iic_floerEnergyDensity_le_of_mpullback_eq mextDeriv_neg_liouvilleForm hH hu hper
      J hJ hfloer hlim (mdifferentiable_zeroSection ℝ _) contMDiff_const
      mpullback_zeroSection_neg_liouvilleForm hc hc₀₁ hbc hC
  rwa [NegMemClass.coe_neg, pathIntegral_neg, neg_neg] at h

/-- **The action estimate for Floer half-cylinders with boundary on the zero section.** Under the
hypotheses of
`TauCeti.CotangentBundle.setLIntegral_Iic_floerEnergyDensity_eq_of_boundary_snd_eq_zero`, the action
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
`TauCeti.CotangentBundle.setLIntegral_Iic_floerEnergyDensity_eq_of_boundary_snd_eq_zero`, if the
action of the asymptotic loop `x` is at most the action `-∫₀¹ H(t, u(b, t)) dt` of the boundary
loop, so that the two are equal, then `u(s, t) = u(b, t)` on the half-strip. -/
theorem apply_eq_apply_boundary_of_boundary_snd_eq_zero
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
    |>.apply_eq_apply_boundary_of_mpullback_eq mextDeriv_neg_liouvilleForm hH hu hper
      J hJ hfloer hlim (mdifferentiable_zeroSection ℝ _) contMDiff_const
      mpullback_zeroSection_neg_liouvilleForm hc hc₀₁ hbc
      (by rwa [NegMemClass.coe_neg, pathIntegral_neg, neg_neg]) hs ht

end Energy

end CotangentBundle

end TauCeti
