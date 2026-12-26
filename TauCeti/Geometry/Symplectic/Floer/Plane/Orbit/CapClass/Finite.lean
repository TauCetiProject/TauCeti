/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.CapClass
import TauCeti.Geometry.Manifold.SmoothSingular.Sphere
import TauCeti.Geometry.Symplectic.Floer.Cap.Finite
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.Geometry.Symplectic.Floer.Plane.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.CompactCore
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Finitely many classes of Floer PSS planes below every area level

The unit of the pair-of-pants product and the Piunikhin–Salamon–Schwarz (PSS) maps count planes
`v` in a closed manifold `M` which solve the Floer equation `(dv - X_K)^{0,1} = 0` and whose end
loops converge to a loop `γ`, a one-periodic orbit. Such a plane is a cap of `γ`, with cap class `u`
(`TauCeti.Floer.PSSPlane.capClass`), and it is counted in the class `κ -ᵥ u` of the spherical period
group relative to a reference cap class `κ` of `γ`. This file proves the support property of these
counts.

* Planes of bounded energy have only finitely many cap classes
  (`TauCeti.SmoothTwoForm.IsNondegenerate.finite_range_capClass_of_floer`).
* When the symplectic form `ω` is closed, only finitely many classes `A = κ -ᵥ u` with
  `ε ω(A) < L` are represented, for every `L`, where `ε = ±1` is the sign of the end of the plane
  (`TauCeti.SmoothTwoForm.IsNondegenerate.finite_setOf_vsub_capClass_area_lt_of_floer`). On the
  negative plane, whose counts give the unit, `ε ω(κ -ᵥ u)` is the area of the opposite class
  `u -ᵥ κ`. So a coefficient function that vanishes on the classes without a solution has finite
  support below every level of `ε ω`.

The period group is not assumed to be discrete. If the areas of the spherical classes are dense in
`ℝ`, bounds on the area and the Chern number of a class need not restrict it to a finite set. The
proof uses the integrals of all closed two-forms `φ` on `M`, not only that of `ω`. The integrals of
`v^* φ` over the discs of the plane are bounded in terms of the energy
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_closedBall_le_of_floer`),
and they converge to `-ε` times the `φ`-area of the cap given by `v`
(`TauCeti.Floer.PSSPlane.tendsto_setIntegral_closedBall_area_capClass`). Only finitely many cap
classes have bounded areas for all closed two-forms
(`TauCeti.Floer.SphericalCapClass.finite_setOf_mk_of_forall_abs_area_le`).

The perturbation in the second statement is that of a PSS plane plus a perturbation supported in the
pole disc, as used to make the moduli spaces of planes regular; the energy bound is the cutoff
`exists_integral_le_endSign_mul_action_add_area_add_of_pssPlanePerturbation_add` in
`TauCeti.SmoothTwoForm.IsNondegenerate`. The planes are assumed to converge along their end in `C¹`,
in charts which may depend on the plane; for nondegenerate orbits this is a consequence of finite
energy
(`IsNondegenerate.exists_contDiff_forall_eventually_norm_sub_add_norm_fderiv_sub_le_endLoopMap` in
the namespace `TauCeti.SmoothTwoForm`).

These are the plane counterparts of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass.Finite`.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524, on the finiteness condition for Floer coefficients.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  planes of the PSS maps, their classes and their energy.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Proposition 4.1.5 (finiteness of the classes of bounded energy) and Chapter 12.
-/

public section

open Set Real Function MeasureTheory Filter CategoryTheory AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Topology _root_.Manifold

namespace TauCeti

open Floer Floer.PSSPlane

/-- **A plane converging along its end caps its asymptotic loop smoothly.** If the end loops of a
continuous plane `v` converge to `γ`, and converge in `C¹` through a chart `Φ` to a smooth periodic
`ξ`, then `γ = Φ⁻¹ ∘ ξ` is smooth, and it is null-homotopic since `v` caps it, so `γ` has a smooth
based cap. -/
private theorem Floer.PSSPlane.exists_isSmoothBasedCap {E HM V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {y : M} {γ : Path y y} {v : ℝ × ℝ → M} (p : PSSPlane) (hv : Continuous v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend : ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, p.endLoopMap v (s, t) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (p.endLoopMap v (s, t)) - ξ t‖ +
          ‖fderiv ℝ (Φ ∘ p.endLoopMap v) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) :
    ∃ w, IsSmoothBasedCap I γ w := by
  obtain ⟨Φ, ξ, hξ, hξp, hξΦ, hsrc, hconv⟩ := hend
  refine exists_isSmoothBasedCap_iff.2 ⟨RawCap.nonempty_iff.1 ⟨p.rawCap hv hγ⟩,
    fun t ↦ Φ.symm (ξ t), Φ.symm.contMDiffOn.comp_contMDiff hξ.contMDiff hξΦ,
    fun t ↦ by simp only [hξp t], fun t ↦ ?_⟩
  -- Along the end, `v` is `Φ⁻¹` of `Φ ∘ v`, which tends to `ξ`.
  have hΦ : Tendsto (fun s ↦ Φ (p.endLoopMap v (s, t))) atTop (𝓝 (ξ t)) :=
    Metric.tendsto_nhds.2 fun ε hε ↦ (hconv (ε / 2) (half_pos hε)).mono fun s hs ↦ by
      rw [dist_eq_norm]
      linarith [hs t, norm_nonneg (fderiv ℝ (Φ ∘ p.endLoopMap v) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t))]
  refine tendsto_nhds_unique (((Φ.symm.contMDiffOn.continuousOn.continuousAt
    (Φ.open_target.mem_nhds (hξΦ t))).tendsto.comp hΦ).congr' ?_)
    ((hγ t).comp (tendsto_id.prodMk tendsto_const_nhds))
  filter_upwards [hsrc] with s hs
  exact Φ.left_inv (hs t)

/-- **Bounded integrals bound the area of the cap of a plane.** If the integrals of `v^* φ` over the
discs of a plane `v` whose end loops converge to `γ` in `C¹` are at most `C`, then the area of the
raw cap of the plane for the closed two-form `φ` is at most `C` in absolute value. -/
private theorem Floer.PSSPlane.abs_area_rawCap_le {E HM V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM}
    [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {φ : RoughForm I M ℝ 2}
    {y : M} {γ : Path y y} {v : ℝ × ℝ → M} (p : PSSPlane) (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend : ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, p.endLoopMap v (s, t) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (p.endLoopMap v (s, t)) - ξ t‖ +
          ‖fderiv ℝ (Φ ∘ p.endLoopMap v) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (h : ∃ w, IsSmoothBasedCap I γ w) {C : ℝ}
    (hC : ∀ R, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
      φ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)]‖ ≤ C) :
    |RawCap.area φ h (p.rawCap hv.continuous hγ)| ≤ C := by
  obtain ⟨P, hP⟩ := exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom hφ hdφ
  obtain ⟨Φ, ξ, hξ, hξp, hξΦ, hsrc, hconv⟩ := hend
  have hlim := p.tendsto_setIntegral_closedBall_area_capClass (c := 0) hv hγ hξ hξp hξΦ hsrc hconv
    (hP y) h
  rw [capClass_def, SphericalCapClass.area_mk] at hlim
  have hle := le_of_tendsto hlim.norm (Eventually.of_forall hC)
  rwa [norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_endSign, one_mul] at hle

namespace SmoothTwoForm.IsNondegenerate

-- De Rham's theorem is available for model spaces in `Type`.
variable {E HM : Type} {V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {v : ι → ℝ × ℝ → M} {y : M} {γ : Path y y}

/-- **Floer PSS planes of bounded energy have finitely many cap classes.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `K_s` and `K_t` be the components of a `C¹`
perturbation datum on the plane, and `J(z, x)` almost complex structures tamed by `ω` and `C²` in
the charts of `M`. Suppose that beyond the height `T₀` of the end the datum is the perturbation of
the PSS plane `p` given by a `C³` Hamiltonian `H` of period one with isolated one-periodic orbits,
and the structure is `J_∞(t)`: for either sign of `p`, `J(ℓ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`,
where `ℓ` is the end lift of the positive plane in real coordinates. Let `v_i` be smooth solutions
of the Floer equation `(dv - X_K)^{0,1} = 0` of energy at most `E₀`, whose end loops converge to a
loop `γ`, in `C¹` through charts of `M`. Then the planes `v_i` have only finitely many cap
classes.

The homomorphisms `a` and `c` on `H₂(M; ℤ)` that define the cap classes are arbitrary; in
particular the periods of `a` may be dense, and `ω` need not be closed. -/
theorem finite_range_capClass_of_floer (hω : ω.IsNondegenerate) (p : PSSPlane)
    {Ks Kt : ℝ × ℝ → M → ℝ}
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hKsH : ∀ z, Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖ →
      Ks z = fun x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (hKtH : ∀ z, Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖ →
      Kt z = fun x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry H))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hv : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (v i))
    (hfloer : ∀ i z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v i z))
      (ω.perturbedMFDeriv Ks Kt (v i) z).toLinearMap)
    {E₀ : ℝ} (hE : ∀ i,
      ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (v i) z) ≤ ENNReal.ofReal E₀)
    (hγ : ∀ i, ∀ t : unitInterval,
      Tendsto (p.endLoopMap (v i)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, p.endLoopMap (v i) (s, t) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (p.endLoopMap (v i) (s, t)) - ξ t‖ +
          ‖fderiv ℝ (Φ ∘ p.endLoopMap (v i)) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) :
    (range fun i ↦ p.capClass a c (hv i).continuous (hγ i)).Finite := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [range_eq_empty]
    exact finite_empty
  -- The loop `γ` is smooth and capped by the planes.
  have h := p.exists_isSmoothBasedCap (hv i₀).continuous (hγ i₀) (hend i₀)
  -- Every closed two-form has bounded integrals over the discs of the solutions.
  have hsm (φ : closedForms I M 2) : IsSmoothForm I 1 (φ.val : RoughForm I M ℝ 2) :=
    φ.val.isSmoothForm.of_le (by simp)
  have hcl (φ : closedForms I M 2) : mextDeriv (φ.val : RoughForm I M ℝ 2) = 0 :=
    (mem_closedForms I _).mp φ.property
  choose C hC using fun φ : closedForms I M 2 ↦
    hω.exists_forall_norm_setIntegral_closedBall_le_of_floer p (hsm φ) (hcl φ) hKs hKt hKsH hKtH
      hJ hJt hH hHs hJe hiso E₀
  -- So the raw caps of the solutions have bounded areas for all closed two-forms.
  refine (SphericalCapClass.finite_setOf_mk_of_forall_abs_area_le h C).subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨_, (p.capClass_def a c (hv i).continuous (hγ i)).symm, fun φ ↦ p.abs_area_rawCap_le (hsm φ)
    (hcl φ) (hv i) (hγ i) (hend i) h (hC φ ((hv i).of_le (by simp)) (hfloer i) (hE i))⟩

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- **The energy identity on discs of a PSS plane with a core perturbation.** Let `K` be the
perturbation of the PSS plane `p` given by a period-one `C¹` Hamiltonian `H`, and `δ` a `C¹`
perturbation vanishing off a set `D` contained in a set `U` of the pole disc. For a `C¹` map `u`
whose curvature for `K + δ` is integrable and `R ≥ 1`, over the disc `D_R = {‖w‖ ≤ exp (2πR)}`,
which contains `D`, the energy of `u` for `K + δ` is its area, plus `ε β(R - 1)` times the integral
of `H` along the boundary circle, minus the integrated curvature of `K + δ`, as for `K`
(`IsNondegenerate.integral_floerEnergyDensity_pssPlanePerturbation_closedBall`). -/
private theorem setIntegral_closedBall_floerEnergyDensity_pssPlanePerturbation_add
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {δs δt : ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) {D U : Set (ℝ × ℝ)}
    (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π))
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hR' : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) z (u z))
    {R : ℝ} (hR : 1 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
        ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) u z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
          ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) +
        p.endSign * smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1,
          H t (u (Complex.equivRealProdCLM
            (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
          ω.hamiltonianCurvature
            (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
            (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) z
            (u z) := by
  have hDR : IsCompact
      (Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall (0 : ℂ) (Real.exp (2 * π * R))) :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  have hKs := contMDiff_uncurry_perturbation (p := p) hH hHs 1
  have hKt := contMDiff_uncurry_perturbation (p := p) hH hHs Complex.I
  have hKs' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry fun z x ↦
      p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x) := hKs.add hδs
  have hKt' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry fun z x ↦
      p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) := hKt.add hδt
  have hRK := ω.integrable_hamiltonianCurvature_pssPlanePerturbation (p := p) hH hHs hu.continuous
  -- Off the disc `D_R`, which contains `D`, the datum `K + δ` is `K`.
  have hoff (w : ℂ) {δ : ℝ × ℝ → M → ℝ} (hδ : ∀ z ∉ D, δ z = 0) :
      EqOn (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x w)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x w + δ z x)
        (univ \ Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R))) :=
    fun z hz ↦ funext fun x ↦ by
      have hzD : z ∉ D := fun h ↦ hz.2 (mem_closedBall_zero_iff.2 ((hcore z (hDU h)).trans
        (Real.exp_le_exp.2 (le_mul_of_one_le_right Real.two_pi_pos.le hR))))
      simp [hδ z hzD]
  -- So the energy plus the integrated curvature over `D_R` is the same for both data.
  have h := hω.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn isOpen_univ
    hu.contMDiffOn hKs.contMDiffOn hKt.contMDiffOn hKs'.contMDiffOn hKt'.contMDiffOn hDR
    (subset_univ _) (hoff 1 hs) (hoff Complex.I ht)
    (hω.integrableOn_floerEnergyDensity isOpen_univ hu.contMDiffOn hKs.contMDiffOn
      hKt.contMDiffOn hDR (subset_univ _) hRK.integrableOn) hRK.integrableOn
    (hω.integrableOn_floerEnergyDensity isOpen_univ hu.contMDiffOn hKs'.contMDiffOn
      hKt'.contMDiffOn hDR (subset_univ _) hR'.integrableOn) hR'.integrableOn
  have hK := hω.integral_floerEnergyDensity_pssPlanePerturbation_closedBall (p := p) hH hHs hu hR
  simp only [eval₂_mfderiv_stdComplexLine ω] at hK
  linarith

omit [I.Boundaryless] [T2Space M] in
/-- **Floer PSS planes of integrable area have integrable energy.** Let `K` be the perturbation of
the PSS plane `p` given by a period-one `C¹` Hamiltonian `H`, and `δ` a `C¹` perturbation vanishing
off a compact set `D` contained in an open set `U` of the pole disc. If `u` solves the Floer
equation `(du - X_{K + δ})^{0,1} = 0` for tamed structures and its area density is integrable, then
so is its energy density. Over a disc `D_R` containing `D`, the energy is the area, plus a boundary
term of `H` bounded by `sup |H|`, minus the integrated curvature, which is integrable
(`setIntegral_closedBall_floerEnergyDensity_pssPlanePerturbation_add`). -/
private theorem integrable_floerEnergyDensity_pssPlanePerturbation_add_of_floer
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {δs δt : ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) {D U : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π))
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hfloer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x)
        u z).toLinearMap)
    (hA : Integrable fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) :
    Integrable (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) u) := by
  -- The curvature of `K + δ`, the sum of those of `K` and `δ`, is integrable.
  have hR' : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) z (u z) :=
    ((ω.integrable_hamiltonianCurvature_pssPlanePerturbation (p := p) hH hHs hu.continuous).add
      (hω.integrable_hamiltonianCurvature_of_isCompact hδs hδt hD hs ht
        hu.continuous.continuousOn)).congr (Eventually.of_forall fun z ↦
        (ω.hamiltonianCurvature_add_of_eq_zero_on hD.isClosed hU hDU
          (fun _ ↦ perturbation_eq_zero_of_forall_norm_le hcore 1)
          (fun _ ↦ perturbation_eq_zero_of_forall_norm_le hcore Complex.I) hs ht z (u z)).symm)
  have hE (R : ℝ) := hω.integrableOn_floerEnergyDensity isOpen_univ hu.contMDiffOn
    (Ks := fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
    (Kt := fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x)
    ((contMDiff_uncurry_perturbation (p := p) hH hHs 1).add hδs).contMDiffOn
    ((contMDiff_uncurry_perturbation (p := p) hH hHs Complex.I).add hδt).contMDiffOn
    (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall (0 : ℂ) (Real.exp (2 * π * R)))) (subset_univ _) hR'.integrableOn
  obtain ⟨B, hB⟩ := hH.exists_bound_of_continuous_uncurry one_ne_zero hHs.continuous
  -- The energy over the discs `D_R` is bounded, and the discs exhaust the plane.
  refine (aecover_preimage_closedBall (μ := volume) (x₀ := (0 : ℂ))
    (r := fun R ↦ Real.exp (2 * π * R)) Complex.equivRealProdCLM.symm.continuous
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.two_pi_pos))
    ).integrable_of_integral_bounded_of_nonneg_ae
    ((∫ z, |ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]|) +
      B + ∫ z, |ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) z
        (u z)|) hE
    (.of_forall fun z ↦ floerEnergyDensity_nonneg hω (hJt z _) (hfloer z)) ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have h₁ := setIntegral_closedBall_floerEnergyDensity_pssPlanePerturbation_add hω p hH hHs hδs hδt
    hDU hcore hs ht hu hR' hR
  have habs {f : ℝ × ℝ → ℝ} (hf : Integrable f) :
      |∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)), f z| ≤
        ∫ z, |f z| :=
    abs_integral_le_integral_abs.trans
      (setIntegral_le_integral hf.abs (.of_forall fun _ ↦ abs_nonneg _))
  -- The boundary term is at most `sup |H|`.
  have h₄ (g : ℝ → M) : p.endSign * smoothTransition (R - 1) * (∫ t in (0 : ℝ)..1, H t (g t)) ≤
      B := by
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := B)
      (f := fun t ↦ H t (g t)) fun t _ ↦ hB t _
    rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hI
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_endSign, one_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans hI
  linarith [(abs_le.1 (habs hA)).2, (abs_le.1 (habs hR')).1,
    h₄ fun t ↦ u (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))]

/-- **Finitely many classes of Floer PSS planes below every area level.** Let `ω` be a closed
nondegenerate two-form on a closed manifold `M`, and `a` a homomorphism on `H₂(M; ℤ)` which is the
integral of `ω` on spherical classes at the base point of a loop `γ`. Let `K` be the
perturbation of the PSS plane `p` given by a `C³` Hamiltonian `H` of period one with isolated
one-periodic orbits, and `δ = δ_s ds + δ_t dt` a `C¹` perturbation vanishing off a compact set `D`
contained in an open set `U` of the pole disc `‖w‖ ≤ exp (2π)`. Let `J(z, x)` be almost complex
structures tamed by `ω`, `C²` in the charts of `M`, and equal to `J_∞(t)` beyond the height `T₀` of
the end: for either sign of `p`, `J(ℓ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `ℓ` is the end lift
of the positive plane in real coordinates. Let `v_i` be smooth solutions of the Floer equation
`(dv - X_{K + δ})^{0,1} = 0` with integrable area densities, whose end loops converge to
`γ` in `C¹` through charts of `M`, and let `κ` be a cap class of `γ`. Then for every `L` only
finitely many classes `A` in the spherical period group with `ε a(A) < L`, where `ε` is the sign of
the end of `p`, are represented by a solution, that is, of the form `A = κ -ᵥ u_i` for the cap class
`u_i` of `v_i`.

No bound on the energy is assumed, and the areas of the spherical classes may be dense in `ℝ`. For
coefficients `n(A)` that count solutions in the class `A` this says that only finitely many `A` with
`ε a(A) < L` have `n(A) ≠ 0`. -/
theorem finite_setOf_vsub_capClass_area_lt_of_floer
    {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0} (hω : ω.IsNondegenerate)
    (p : PSSPlane) (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry H))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    {δs δt : ℝ × ℝ → M → ℝ} (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) {D U : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π))
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hv : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (v i))
    (hfloer : ∀ i z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v i z))
      (ω.perturbedMFDeriv
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x)
        (v i) z).toLinearMap)
    (hA : ∀ i, Integrable fun z ↦ ω.val (v i z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (v i) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (v i) z (0, 1)])
    (hγ : ∀ i, ∀ t : unitInterval,
      Tendsto (p.endLoopMap (v i)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, p.endLoopMap (v i) (s, t) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (p.endLoopMap (v i) (s, t)) - ξ t‖ +
          ‖fderiv ℝ (Φ ∘ p.endLoopMap (v i)) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (κ : SphericalCapClass a c γ) (L : ℝ) :
    {A : SphericalPeriodGroup a c | (∃ i, κ -ᵥ p.capClass a c (hv i).continuous (hγ i) = A) ∧
      p.endSign * PeriodGroup.area _ _ A < L}.Finite := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact finite_empty.subset fun _ ⟨⟨i, _⟩, _⟩ ↦ isEmptyElim i
  have h := p.exists_isSmoothBasedCap (hv i₀).continuous (hγ i₀) (hend i₀)
  have hHs₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H) := hHs.of_le (by norm_num)
  obtain ⟨B, hB⟩ := hH.exists_bound_of_continuous_uncurry one_ne_zero hHs.continuous
  -- A solution whose class has `ε a(A) < L` has energy at most a constant.
  obtain ⟨C, -, hC⟩ :=
    hω.exists_integral_le_endSign_mul_action_add_area_add_of_pssPlanePerturbation_add (V := V)
      (c := c) (hσ := hσ) (hdσ := hdσ) (a := a) (p := p) (IN := 𝓘(ℝ)) (A := {(0 : ℝ)})
      (δs := fun _ ↦ δs) (δt := fun _ ↦ δt) hH hHs₁ hB
      (hδs.comp (contMDiff_fst.snd.prodMk contMDiff_snd))
      (hδt.comp (contMDiff_fst.snd.prodMk contMDiff_snd)) isCompact_singleton hD hU hDU hcore
      (fun _ _ ↦ hs) fun _ _ ↦ ht
  set A : ι → SphericalPeriodGroup a c := fun i ↦ κ -ᵥ p.capClass a c (hv i).continuous (hγ i)
  have hbound (i : {i // p.endSign * PeriodGroup.area _ _ (A i) < L}) :
      ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x)
        (v i) z) ≤
      ENNReal.ofReal (p.endSign * SphericalCapClass.action hσ hdσ ha H h κ + L + (B + C)) := by
    obtain ⟨i, hi⟩ := i
    obtain ⟨Φ, ξ, hξ, hξp, hξΦ, hsrc, hconv⟩ := hend i
    have hE := integrable_floerEnergyDensity_pssPlanePerturbation_add_of_floer hω p hH hHs₁ hδs
      hδt hD hU hDU hcore hs ht hJt ((hv i).of_le (by simp)) (hfloer i) (hA i)
    rw [← ofReal_integral_eq_lintegral_ofReal hE (.of_forall fun z ↦
      floerEnergyDensity_nonneg hω (hJt z _) (hfloer i z))]
    refine ENNReal.ofReal_le_ofReal ((hC 0 rfl y γ (v i) (hv i) (hγ i) Φ ξ hξ hξp hξΦ hsrc hconv ha
      h hE (hA i) κ).trans ?_)
    rw [mul_add]
    gcongr
  -- Off the pole disc the datum is that of the plane.
  have hoff {δ : ℝ × ℝ → M → ℝ} (hδ : ∀ z ∉ D, δ z = 0) (w : ℂ) (z : ℝ × ℝ)
      (hz : Real.exp (2 * π * max T₀ 1) < ‖Complex.equivRealProdCLM.symm z‖) :
      (fun x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x w + δ z x) =
        fun x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x w := by
    have hzD : z ∉ D := fun h ↦ (hz.trans_le (hcore z (hDU h))).not_ge
      (Real.exp_le_exp.2 (le_mul_of_one_le_right Real.two_pi_pos.le (le_max_right _ _)))
    simp [hδ z hzD]
  refine ((hω.finite_range_capClass_of_floer (V := V) (T₀ := max T₀ 1) (a := a) (c := c)
    (v := fun i : {i // p.endSign * PeriodGroup.area _ _ (A i) < L} ↦ v i)
    (Ks := fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
    (Kt := fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) p
    ((contMDiff_uncurry_perturbation (n := 1) hH hHs₁ 1).add hδs)
    ((contMDiff_uncurry_perturbation (n := 1) hH hHs₁ Complex.I).add hδt) (hoff hs 1)
    (hoff ht Complex.I) hJ hJt hH hHs (fun s t x hst ↦ hJe s t x ((le_max_left _ _).trans hst))
    hiso (fun i ↦ hv i) (fun i ↦ hfloer i) hbound (fun i ↦ hγ i) (fun i ↦ hend i)).image
      (κ -ᵥ ·)).subset ?_
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩

end SmoothTwoForm.IsNondegenerate

end TauCeti
