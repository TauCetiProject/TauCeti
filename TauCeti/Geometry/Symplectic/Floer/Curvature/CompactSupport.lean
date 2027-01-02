/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
public import TauCeti.Geometry.Manifold.ContMDiff.Prod
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Uniform curvature bounds for compactly supported perturbation families

A jointly `C¹` family of Hamiltonian one-forms with a common compact domain support has a
uniform integrated curvature bound on compact parameter and target windows. The bound holds
along arbitrary maps into the target window, without a measurability assumption on those maps.
It controls localized perturbations of Floer data without multiplying a bound by the length
of a cylindrical end.

The curvature includes both domain derivatives and the Poisson bracket. Joint `C¹` regularity
controls all three terms; a bound on the Hamiltonians alone would not suffice.

The results are stated for a finite-dimensional manifold target `M` with a nondegenerate two-form
`ω`, such as a closed symplectic manifold, and a parameter manifold `N`. There the Poisson bracket
of a jointly `C^(n+1)` family is jointly `C^n` in the parameter and the target point
(`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_poissonBracket_uncurry`). The statements for a
symplectic vector space target and a normed parameter space are their specializations to the
constant form `TauCeti.SymplecticForm.constSmooth`.

## Main results

* `SmoothTwoForm.IsNondegenerate.contMDiff_hamiltonianCurvature_family`: the curvature of a
  jointly `C^(n+1)` family is jointly `C^n` in the parameter, the domain point and the target
  point.
* `SmoothTwoForm.IsNondegenerate.continuous_hamiltonianCurvature`: the curvature of a single `C¹`
  one-form is jointly continuous in the domain point and the target point.
* `SmoothTwoForm.IsNondegenerate.continuousOn_hamiltonianCurvature_family`: the curvature of a
  family which is `C¹` over an open set of pairs of a parameter and a point of the domain is
  continuous there.
* `SmoothTwoForm.continuousAt_hamiltonianCurvature_zero_left_family`: for a family without `ds`
  component, the curvature is continuous wherever the family is `C¹`, for any two-form and any
  parameter manifold.
* `SmoothTwoForm.IsNondegenerate.continuousOn_hamiltonianCurvature_comp`: for a one-form which is
  `C¹` over an open set `U` of the domain, the curvature along a map continuous on `U` is
  continuous on `U`.
* `SymplecticForm.continuous_hamiltonianCurvature_family`: the curvature of a jointly `C¹`
  family with a symplectic vector space target is jointly continuous.
* `SmoothTwoForm.IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact`,
  `SymplecticForm.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact`: the
  uniform integrated curvature bound for a family with a common compact domain support.
* `SmoothTwoForm.IsNondegenerate.integrable_hamiltonianCurvature_of_isCompact`: the curvature of a
  single compactly supported `C¹` one-form is integrable along every map continuous on its support.
* `SmoothTwoForm.IsNondegenerate.integrable_floerEnergyDensity_iff_of_isCompact`,
  `SymplecticForm.integrable_floerEnergyDensity_iff_of_isCompact`: for a compactly supported `C¹`
  one-form, a `C¹` map has finite energy exactly when it has finite symplectic area.
* `SmoothTwoForm.IsNondegenerate.integrable_hamiltonianCurvature_of_eqOn`,
  `SmoothTwoForm.IsNondegenerate.integrable_floerEnergyDensity_of_eqOn`: changing a `C¹` one-form
  over a compact set preserves the integrability of the curvature and of the energy density.
* `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn`:
  such a change preserves the energy plus the integrated curvature over the plane.
* `SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_add_of_eq_zero_on`: a perturbation supported
  inside the zero region of a one-form adds its integrated curvature exactly.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1,
  for the curvature of Hamiltonian perturbations and its role in energy estimates.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {ω : SmoothTwoForm I M}

/-- For a nondegenerate two-form on a finite-dimensional manifold, the curvature of a jointly
`C^(n+1)` family of Hamiltonian one-forms is jointly `C^n` in the parameter, the domain point and
the target point, for `n ≤ ∞`. -/
theorem IsNondegenerate.contMDiff_hamiltonianCurvature_family (hω : ω.IsNondegenerate)
    {n : WithTop ℕ∞} (hn : n ≤ (⊤ : ℕ∞)) {Ks Kt : N → ℝ × ℝ → M → ℝ}
    (hKs : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (n + 1)
      (fun q : (N × (ℝ × ℝ)) × M ↦ Ks q.1.1 q.1.2 q.2))
    (hKt : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (n + 1)
      (fun q : (N × (ℝ × ℝ)) × M ↦ Kt q.1.1 q.1.2 q.2)) :
    ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) n (fun q : (N × (ℝ × ℝ)) × M ↦
      ω.hamiltonianCurvature (Ks q.1.1) (Kt q.1.1) q.1.2 q.2) := by
  have hD (K : N → ℝ × ℝ → M → ℝ)
      (hK : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (n + 1)
        (fun q : (N × (ℝ × ℝ)) × M ↦ K q.1.1 q.1.2 q.2)) (v : ℝ × ℝ) :
      ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) n
        (fun q : (N × (ℝ × ℝ)) × M ↦ fderiv ℝ (fun z ↦ K q.1.1 z q.2) q.1.2 v) := by
    -- Regard the target point as a further parameter, so that the domain is the vector-space
    -- factor whose derivative is taken.
    have hK' : ContMDiff ((J.prod I).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) (n + 1)
        (uncurry fun (p : N × M) (z : ℝ × ℝ) ↦ K p.1 z p.2) :=
      hK.comp ((contMDiff_fst.fst.prodMk contMDiff_snd).prodMk contMDiff_fst.snd)
    have hd : ContMDiff ((J.prod I).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ →L[ℝ] ℝ) n
        (fun p : (N × M) × (ℝ × ℝ) ↦ fderiv ℝ (fun z ↦ K p.1.1 z p.1.2) p.2) :=
      fun z ↦ hK'.contMDiffAt.fderiv_right le_rfl
    exact (hd.comp ((contMDiff_fst.fst.prodMk contMDiff_snd).prodMk
      contMDiff_fst.snd)).clm_apply contMDiff_const
  exact (((hD Kt hKt _).sub (hD Ks hKs _)).sub
    (hω.contMDiff_poissonBracket_uncurry hn (f := fun p : N × (ℝ × ℝ) ↦ Ks p.1 p.2)
      (g := fun p : N × (ℝ × ℝ) ↦ Kt p.1 p.2) hKs hKt)).congr fun _ ↦
    hamiltonianCurvature_def _ _ _ _ _

/-- For a nondegenerate two-form on a finite-dimensional manifold, the curvature of a jointly `C¹`
Hamiltonian one-form is jointly continuous in the domain point and the target point. -/
theorem IsNondegenerate.continuous_hamiltonianCurvature (hω : ω.IsNondegenerate)
    {Ks Kt : ℝ × ℝ → M → ℝ} (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt)) :
    Continuous fun r : (ℝ × ℝ) × M ↦ ω.hamiltonianCurvature Ks Kt r.1 r.2 := by
  -- Regard the one-form as a family which is constant in a real parameter.
  have h {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) :
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (0 + 1)
        (fun q : (ℝ × (ℝ × ℝ)) × M ↦ K q.1.2 q.2) := by
    rw [zero_add]
    exact hK.comp (contMDiff_fst.snd.prodMk contMDiff_snd)
  exact (hω.contMDiff_hamiltonianCurvature_family (n := 0) (by simp) (Ks := fun _ : ℝ ↦ Ks)
    (Kt := fun _ : ℝ ↦ Kt) (h hKs) (h hKt)).continuous.comp
      (((continuous_const (y := (0 : ℝ))).prodMk continuous_fst).prodMk continuous_snd)

/-- For a nondegenerate two-form on a finite-dimensional manifold and an open set `W` of pairs
`(p, z)` of a parameter and a point of the domain, the curvature of a family of Hamiltonian
one-forms which is `C¹` jointly at the points of `W × M` is continuous on `W × M`. -/
theorem IsNondegenerate.continuousOn_hamiltonianCurvature_family (hω : ω.IsNondegenerate)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
    (hKs : ∀ q ∈ W, ∀ x, ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (P × (ℝ × ℝ)) × M ↦ Ks r.1.1 r.1.2 r.2) (q, x))
    (hKt : ∀ q ∈ W, ∀ x, ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (P × (ℝ × ℝ)) × M ↦ Kt r.1.1 r.1.2 r.2) (q, x)) :
    ContinuousOn (fun r : (P × (ℝ × ℝ)) × M ↦
      ω.hamiltonianCurvature (Ks r.1.1) (Kt r.1.1) r.1.2 r.2) (W ×ˢ univ) := by
  rintro ⟨q₀, x₀⟩ ⟨hq₀, -⟩
  -- Multiply the family by a bump function which is `1` near `q₀` and supported in `W`. The
  -- product is `C¹` everywhere, so its curvature is continuous, and near `q₀` this is `R_K`.
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW q₀ hq₀
  let χ : ContDiffBump q₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχW : tsupport χ ⊆ W := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hrW
  have hcut (K : P → ℝ × ℝ → M → ℝ)
      (hK : ∀ q ∈ W, ∀ x, ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 r.1.2 r.2) (q, x)) :
      ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
        (fun r : (P × (ℝ × ℝ)) × M ↦ χ (r.1.1, r.1.2) * K r.1.1 r.1.2 r.2) :=
    ContMDiffOn.contMDiff_smul_fst_of_tsupport_subset (ψ := χ)
      (fun r hr ↦ (hK r.1 hr.1 r.2).contMDiffWithinAt) hW
      (χ.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffOn hχW
  have hc := (hω.contMDiff_hamiltonianCurvature_family (J := 𝓘(ℝ, P)) (n := 0) (by simp)
    (Ks := fun p z x ↦ χ (p, z) * Ks p z x) (Kt := fun p z x ↦ χ (p, z) * Kt p z x)
    (by simpa only [zero_add] using hcut Ks hKs)
    (by simpa only [zero_add] using hcut Kt hKt)).continuous
  refine (hc.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self χ.rIn_pos))] with q hq
  have hone : ∀ᶠ w in 𝓝 q.1.2, χ (q.1.1, w) = 1 :=
    (Continuous.prodMk_right q.1.1).continuousAt.eventually
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) fun w hw ↦
        χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw))
  exact congrFun (ω.hamiltonianCurvature_congr_of_eventuallyEq
    (hone.mono fun w hw ↦ by simp [hw]) (hone.mono fun w hw ↦ by simp [hw])) q.2

omit [FiniteDimensional ℝ E] in
/-- For a family of perturbations `K = K_t dt` without `ds` component, the curvature `∂ₛK_t` is
continuous at every point at which the family is `C¹` jointly in the parameter, the domain point and
the target point. Unlike the general case, this needs neither a nondegenerate two-form nor finite
dimensions. -/
theorem continuousAt_hamiltonianCurvature_zero_left_family {Kt : N → ℝ × ℝ → M → ℝ}
    {q : (N × (ℝ × ℝ)) × M}
    (hKt : ContMDiffAt ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦ Kt r.1.1 r.1.2 r.2) q) :
    ContinuousAt (fun r : (N × (ℝ × ℝ)) × M ↦
      ω.hamiltonianCurvature (fun _ _ ↦ 0) (Kt r.1.1) r.1.2 r.2) q := by
  simp only [hamiltonianCurvature_zero_left]
  -- Differentiate along the domain, with the parameter and the target point as parameters.
  have he : ContMDiff ((J.prod I).prod 𝓘(ℝ, ℝ × ℝ)) ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 1
      fun r : (N × M) × (ℝ × ℝ) ↦ ((r.1.1, r.2), r.1.2) :=
    (contMDiff_fst.fst.prodMk contMDiff_snd).prodMk contMDiff_fst.snd
  have hd := (hKt.comp ((q.1.1, q.2), q.1.2) (he _)).fderiv_right
    (g := fun (y : N × M) (w : ℝ × ℝ) ↦ Kt y.1 w y.2) (n := 0) (by simp)
  exact (hd.continuousAt.clm_apply continuousAt_const).comp
    (f := fun r : (N × (ℝ × ℝ)) × M ↦ ((r.1.1, r.2), r.1.2)) (by fun_prop)

/-- For a nondegenerate two-form on a finite-dimensional manifold and a Hamiltonian one-form which
is jointly `C¹` at every point of `U × M`, for an open set `U` of the domain, the curvature
evaluated along a map continuous on `U` is continuous on `U`. -/
theorem IsNondegenerate.continuousOn_hamiltonianCurvature_comp (hω : ω.IsNondegenerate)
    {Ks Kt : ℝ × ℝ → M → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hKs : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt) (z, x))
    {u : ℝ × ℝ → M} (hu : ContinuousOn u U) :
    ContinuousOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) U := by
  have hsnd : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) (𝓘(ℝ, ℝ × ℝ).prod I) 1
      fun r : (ℝ × (ℝ × ℝ)) × M ↦ (r.1.2, r.2) :=
    contMDiff_fst.snd.prodMk contMDiff_snd
  -- Regard the one-form as a family which does not depend on its parameter in `ℝ`.
  exact (hω.continuousOn_hamiltonianCurvature_family (P := ℝ) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt)
    (isOpen_univ.prod hU) (fun q hq x ↦ (hKs q.2 hq.2 x).comp (q, x) (hsnd (q, x)))
    (fun q hq x ↦ (hKt q.2 hq.2 x).comp (q, x) (hsnd (q, x)))).comp
      ((continuousOn_const (c := (0 : ℝ)).prodMk continuousOn_id).prodMk hu)
      fun _ hz ↦ ⟨⟨mem_univ _, hz⟩, mem_univ _⟩

/-- For a nondegenerate two-form on a finite-dimensional manifold, a jointly `C¹` family
supported in a common compact domain set has a finite integrated curvature bound, uniform over
compact parameter and target windows and over all maps into the target window. In particular the
bound is independent of any truncation of the domain. -/
theorem IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact
    (hω : ω.IsNondegenerate) {Ks Kt : N → ℝ × ℝ → M → ℝ}
    (hKs : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ Ks q.1.1 q.1.2 q.2))
    (hKt : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ Kt q.1.1 q.1.2 q.2))
    {A : Set N} {D : Set (ℝ × ℝ)} {Q : Set M}
    (hA : IsCompact A) (hD : IsCompact D) (hQ : IsCompact Q)
    (hs : ∀ p ∈ A, ∀ z ∉ D, Ks p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, Kt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ u : ℝ × ℝ → M, (∀ z ∈ D, u z ∈ Q) →
      ∫⁻ z, ‖ω.hamiltonianCurvature (Ks p) (Kt p) z (u z)‖ₑ ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB⟩ := ((hA.prod hD).prod hQ).exists_bound_of_continuousOn
    (hω.contMDiff_hamiltonianCurvature_family (n := 0) (by simp) (by simpa using hKs)
      (by simpa using hKt)).continuous.continuousOn
  refine ⟨max B 0 * volume.real D, mul_nonneg (le_max_right _ _) (measureReal_nonneg),
    fun p hp u hu ↦ ?_⟩
  calc
    ∫⁻ z, ‖ω.hamiltonianCurvature (Ks p) (Kt p) z (u z)‖ₑ
      = ∫⁻ z in D, ‖ω.hamiltonianCurvature (Ks p) (Kt p) z (u z)‖ₑ := by
        symm
        apply setLIntegral_eq_of_support_subset
        intro z hz
        by_contra hzD
        have h0 := ω.hamiltonianCurvature_eq_zero_of_notMem hD.isClosed
          (hs p hp) (ht p hp) hzD (u z)
        simp [h0] at hz
    _ ≤ ∫⁻ _ in D, ENNReal.ofReal (max B 0) := by
        apply setLIntegral_mono' hD.measurableSet
        intro z hz
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((hB ((p, z), u z) ⟨⟨hp, hz⟩, hu z hz⟩).trans
          (le_max_left _ _))
    _ = ENNReal.ofReal (max B 0 * volume.real D) := by
        rw [setLIntegral_const, ENNReal.ofReal_mul (le_max_right _ _),
          ofReal_measureReal hD.measure_lt_top.ne]

/-- For a nondegenerate two-form on a finite-dimensional manifold, the curvature of a jointly `C¹`
Hamiltonian one-form supported in a compact domain set `D` is integrable along every map which is
continuous on `D`. -/
theorem IsNondegenerate.integrable_hamiltonianCurvature_of_isCompact (hω : ω.IsNondegenerate)
    {Ks Kt : ℝ × ℝ → M → ℝ} (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt)) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hs : ∀ z ∉ D, Ks z = 0) (ht : ∀ z ∉ D, Kt z = 0) {u : ℝ × ℝ → M}
    (hu : ContinuousOn u D) :
    Integrable fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z) := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero
    (((hω.continuous_hamiltonianCurvature hKs hKt).comp_continuousOn (continuousOn_id.prodMk hu)
      (s := D) (f := fun z ↦ (z, u z))).integrableOn_compact hD) fun z hz ↦ ?_
  exact ω.hamiltonianCurvature_eq_zero_of_notMem hD.isClosed hs ht hz (u z)

/-- **Changing the perturbation inside a compact region preserves integrable curvature.** Let the
perturbation data `K = K_s ds + K_t dt` be `C¹` over an open set `U` of the domain, for a
nondegenerate two-form on a finite-dimensional manifold, and let `D ⊆ U` be compact. If `K` agrees
with `K'` at every point outside `D`, then along a map continuous on `U` the curvature of `K` is
integrable over the plane as soon as that of `K'` is: over `D` it is continuous, and off `D` it is
the curvature of `K'`. -/
theorem IsNondegenerate.integrable_hamiltonianCurvature_of_eqOn (hω : ω.IsNondegenerate)
    {Ks Kt Ks' Kt' : ℝ × ℝ → M → ℝ} {U D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hKs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt) (U ×ˢ univ))
    (hD : IsCompact D) (hDU : D ⊆ U) (hs : EqOn Ks Ks' Dᶜ) (ht : EqOn Kt Kt' Dᶜ)
    {u : ℝ × ℝ → M} (hu : ContinuousOn u U)
    (hR' : Integrable fun z ↦ ω.hamiltonianCurvature Ks' Kt' z (u z)) :
    Integrable fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z) := by
  have hUo := hU.prod (isOpen_univ (X := M))
  rw [← integrableOn_univ, ← union_compl_self D]
  refine .union (((hω.continuousOn_hamiltonianCurvature_comp hU
    (fun z hz x ↦ hKs.contMDiffAt (hUo.mem_nhds ⟨hz, mem_univ x⟩))
    (fun z hz x ↦ hKt.contMDiffAt (hUo.mem_nhds ⟨hz, mem_univ x⟩)) hu).mono
      hDU).integrableOn_compact hD)
    (hR'.integrableOn.congr_fun (fun z hz ↦ ?_) hD.measurableSet.compl)
  have hDz := hD.isClosed.isOpen_compl.mem_nhds hz
  exact congrFun (ω.hamiltonianCurvature_congr_of_eventuallyEq (eventually_of_mem hDz hs)
    (eventually_of_mem hDz ht)).symm (u z)

/-- **Changing the perturbation inside a compact region preserves finite energy.** Let `u` and the
perturbation data `K' = K'_s ds + K'_t dt` be `C¹` over an open set `U` of the domain, for a
nondegenerate two-form on a finite-dimensional manifold, and let `D ⊆ U` be compact. If `K'` agrees
with `K` at every point outside `D` and the energy density of `u` for `K` is integrable over the
plane, then so is the energy density of `u` for `K'`. -/
theorem IsNondegenerate.integrable_floerEnergyDensity_of_eqOn (hω : ω.IsNondegenerate)
    {Ks Kt Ks' Kt' : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M} {U D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hKs' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks') (U ×ˢ univ))
    (hKt' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt') (U ×ˢ univ))
    (hD : IsCompact D) (hDU : D ⊆ U) (hs : EqOn Ks Ks' Dᶜ) (ht : EqOn Kt Kt' Dᶜ)
    (hE : Integrable (ω.floerEnergyDensity Ks Kt u)) :
    Integrable (ω.floerEnergyDensity Ks' Kt' u) := by
  have hUo := hU.prod (isOpen_univ (X := M))
  -- Over `D` the curvature of `K'` is continuous, so the energy density of `K'` is integrable.
  have hR' := ((hω.continuousOn_hamiltonianCurvature_comp hU
    (fun z hz x ↦ hKs'.contMDiffAt (hUo.mem_nhds ⟨hz, mem_univ x⟩))
    (fun z hz x ↦ hKt'.contMDiffAt (hUo.mem_nhds ⟨hz, mem_univ x⟩)) hu.continuousOn).mono
      hDU).integrableOn_compact (μ := volume) hD
  rw [← integrableOn_univ, ← union_compl_self D]
  exact .union (hω.integrableOn_floerEnergyDensity hU hu hKs' hKt' hD hDU hR')
    (hE.integrableOn.congr_fun (fun z hz ↦
      ω.floerEnergyDensity_congr_perturbation u (hs hz) (ht hz)) hD.measurableSet.compl)

/-- **Finite energy is finite area for a compactly supported perturbation.** For a nondegenerate
two-form on a finite-dimensional manifold, a jointly `C¹` Hamiltonian one-form `K = K_s ds + K_t dt`
supported in a compact domain set `D`, and a `C¹` map `u` of the plane, the Floer energy density
of `u` is integrable exactly when its symplectic area density `ω(∂ₛu, ∂ₜu)` is. The area density is
the energy density of the zero one-form, so this is a case of
`SmoothTwoForm.IsNondegenerate.integrable_floerEnergyDensity_of_eqOn`. -/
theorem IsNondegenerate.integrable_floerEnergyDensity_iff_of_isCompact (hω : ω.IsNondegenerate)
    {Ks Kt : ℝ × ℝ → M → ℝ} (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt)) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hs : ∀ z ∉ D, Ks z = 0) (ht : ∀ z ∉ D, Kt z = 0) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) :
    Integrable (ω.floerEnergyDensity Ks Kt u) ↔
      Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) := by
  -- The area density is the energy density of the zero one-form, which agrees with `K` off `D`.
  have h0 : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry (0 : ℝ × ℝ → M → ℝ))
      (univ ×ˢ univ) := contMDiffOn_const
  have hs₀ : EqOn Ks 0 Dᶜ := hs
  have ht₀ : EqOn Kt 0 Dᶜ := ht
  have hA : ω.floerEnergyDensity 0 0 u = fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) :=
    funext fun _ ↦ ω.floerEnergyDensity_of_eq_zero u rfl rfl
  rw [← hA]
  exact ⟨hω.integrable_floerEnergyDensity_of_eqOn isOpen_univ hu.contMDiffOn h0 h0 hD
      (subset_univ D) hs₀ ht₀,
    hω.integrable_floerEnergyDensity_of_eqOn isOpen_univ hu.contMDiffOn hKs.contMDiffOn
      hKt.contMDiffOn hD (subset_univ D) hs₀.symm ht₀.symm⟩

/-- **Changing the perturbation inside a compact region, over the whole plane, for a manifold
target.** Let `u` and two perturbation data `K = K_s ds + K_t dt` and `K' = K'_s ds + K'_t dt` be
`C¹` over an open set `U` of the domain, for a nondegenerate two-form on a finite-dimensional
manifold, and let `D ⊆ U` be compact. If `K` and `K'` agree at every point outside `D`, and the
energy density and the curvature of `K` along `u` are integrable, then the energy plus the
integrated curvature over the plane is the same for both data:

`∫ E_K(u) + ∫ R_K(u) = ∫ E_{K'}(u) + ∫ R_{K'}(u)`.

Both densities for `K'` are then integrable as well
(`SmoothTwoForm.IsNondegenerate.integrable_floerEnergyDensity_of_eqOn` and
`SmoothTwoForm.IsNondegenerate.integrable_hamiltonianCurvature_of_eqOn`). Off `D` both densities
agree pointwise, and over `D` this is
`SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn`.
-/
theorem IsNondegenerate.integral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn
    (hω : ω.IsNondegenerate) {Ks Kt Ks' Kt' : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}
    {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hKs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt) (U ×ˢ univ))
    (hKs' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks') (U ×ˢ univ))
    (hKt' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt') (U ×ˢ univ))
    (hD : IsCompact D) (hDU : D ⊆ U) (hs : EqOn Ks Ks' Dᶜ) (ht : EqOn Kt Kt' Dᶜ)
    (hE : Integrable (ω.floerEnergyDensity Ks Kt u))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) :
    (∫ z, ω.floerEnergyDensity Ks Kt u z) + ∫ z, ω.hamiltonianCurvature Ks Kt z (u z) =
      (∫ z, ω.floerEnergyDensity Ks' Kt' u z) + ∫ z, ω.hamiltonianCurvature Ks' Kt' z (u z) := by
  have hDc : IsOpen Dᶜ := hD.isClosed.isOpen_compl
  have hE' := hω.integrable_floerEnergyDensity_of_eqOn hU hu hKs' hKt' hD hDU hs ht hE
  have hR' := hω.integrable_hamiltonianCurvature_of_eqOn hU hKs' hKt' hD hDU hs.symm ht.symm
    hu.continuousOn hR
  -- Off `D` the data agree near every point, so the energy densities and the curvatures agree.
  have hEc : ∫ z in Dᶜ, ω.floerEnergyDensity Ks Kt u z =
      ∫ z in Dᶜ, ω.floerEnergyDensity Ks' Kt' u z :=
    setIntegral_congr_fun hD.measurableSet.compl fun z hz ↦
      ω.floerEnergyDensity_congr_perturbation u (hs hz) (ht hz)
  have hRc : ∫ z in Dᶜ, ω.hamiltonianCurvature Ks Kt z (u z) =
      ∫ z in Dᶜ, ω.hamiltonianCurvature Ks' Kt' z (u z) :=
    setIntegral_congr_fun hD.measurableSet.compl fun z hz ↦ by
      rw [ω.hamiltonianCurvature_congr_of_eventuallyEq (eventually_of_mem (hDc.mem_nhds hz) hs)
        (eventually_of_mem (hDc.mem_nhds hz) ht)]
  linarith [integral_add_compl hD.measurableSet hE, integral_add_compl hD.measurableSet hR,
    integral_add_compl hD.measurableSet hE', integral_add_compl hD.measurableSet hR',
    hω.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn hU hu hKs hKt hKs' hKt'
      hD hDU (hs.mono fun _ hz ↦ hz.2) (ht.mono fun _ hz ↦ hz.2) hE.integrableOn hR.integrableOn
      hE'.integrableOn hR'.integrableOn]

omit [FiniteDimensional ℝ E] in
/-- Adding a perturbation `δ` supported in a closed set `D`, inside an open set `U` on which the
one-form `K` vanishes, adds the integrated curvatures exactly: along every map `u`, the integral
of `|R_(K + δ)(u)|` is the integral of `|R_K(u)|` plus the integral of `|R_δ(u)|`. -/
theorem lintegral_enorm_hamiltonianCurvature_add_of_eq_zero_on (ω : SmoothTwoForm I M)
    {Ks Kt δs δt : ℝ × ℝ → M → ℝ} {D U : Set (ℝ × ℝ)}
    (hD : IsClosed D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hKs : ∀ z ∈ U, Ks z = 0) (hKt : ∀ z ∈ U, Kt z = 0)
    (hδs : ∀ z ∉ D, δs z = 0) (hδt : ∀ z ∉ D, δt z = 0) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature (fun w y ↦ Ks w y + δs w y) (fun w y ↦ Kt w y + δt w y) z
        (u z)‖ₑ =
      (∫⁻ z, ‖ω.hamiltonianCurvature Ks Kt z (u z)‖ₑ) +
        ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ := by
  have hK {z : ℝ × ℝ} (hz : z ∈ D) (x : M) : ω.hamiltonianCurvature Ks Kt z x = 0 :=
    ω.hamiltonianCurvature_eq_zero_of_eventuallyEq_zero
      (eventually_of_mem (hU.mem_nhds (hDU hz)) hKs)
      (eventually_of_mem (hU.mem_nhds (hDU hz)) hKt) x
  have hδ {z : ℝ × ℝ} (hz : z ∉ D) (x : M) : ω.hamiltonianCurvature δs δt z x = 0 :=
    ω.hamiltonianCurvature_eq_zero_of_notMem hD hδs hδt hz x
  have heq (z : ℝ × ℝ) :=
    ω.hamiltonianCurvature_add_of_eq_zero_on hD hU hDU hKs hKt hδs hδt z (u z)
  -- Split each integral over the measurable support `D`: the map need not be measurable, so
  -- additivity for arbitrary sums of densities is not available. On `D` only `δ` contributes, and
  -- off `D` only `K`.
  rw [← lintegral_add_compl _ hD.measurableSet,
    ← lintegral_add_compl (fun z ↦ ‖ω.hamiltonianCurvature Ks Kt z (u z)‖ₑ) hD.measurableSet,
    ← lintegral_add_compl (fun z ↦ ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ) hD.measurableSet,
    setLIntegral_congr_fun hD.measurableSet (f := fun z ↦ ‖ω.hamiltonianCurvature Ks Kt z (u z)‖ₑ)
      (g := 0) fun z hz ↦ by simp [hK hz],
    setLIntegral_congr_fun hD.measurableSet.compl
      (f := fun z ↦ ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ) (g := 0) fun z hz ↦ by simp [hδ hz],
    setLIntegral_congr_fun hD.measurableSet fun z hz ↦ by rw [heq, hK hz, zero_add],
    setLIntegral_congr_fun hD.measurableSet.compl fun z hz ↦ by rw [heq, hδ hz, add_zero]]
  simp [add_comm]

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The curvature of a jointly `C¹` Hamiltonian family is continuous jointly in the external
parameter, domain point and target point. -/
theorem continuous_hamiltonianCurvature_family (ω : SymplecticForm V)
    {Ks Kt : P → ℝ × ℝ → V → ℝ}
    (hKs : ContDiff ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦ Ks q.1.1 q.1.2 q.2))
    (hKt : ContDiff ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦ Kt q.1.1 q.1.2 q.2)) :
    Continuous (fun q : (P × (ℝ × ℝ)) × V ↦
      ω.hamiltonianCurvature (Ks q.1.1) (Kt q.1.1) q.1.2 q.2) := by
  simpa only [univ_prod_univ, continuousOn_univ] using
    ω.continuousOn_hamiltonianCurvature_family isOpen_univ hKs.contDiffOn hKt.contDiffOn

/-- A jointly `C¹` family supported in a common compact domain set has a finite integrated
curvature bound, uniform over compact parameter and target windows and over all maps into the
target window. In particular the bound is independent of any truncation of the domain. -/
theorem exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact
    (ω : SymplecticForm V) {Ks Kt : P → ℝ × ℝ → V → ℝ}
    (hKs : ContDiff ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦ Ks q.1.1 q.1.2 q.2))
    (hKt : ContDiff ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦ Kt q.1.1 q.1.2 q.2))
    {A : Set P} {D : Set (ℝ × ℝ)} {Q : Set V}
    (hA : IsCompact A) (hD : IsCompact D) (hQ : IsCompact Q)
    (hs : ∀ p ∈ A, ∀ z ∉ D, Ks p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, Kt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ u : ℝ × ℝ → V, (∀ z ∈ D, u z ∈ Q) →
      ∫⁻ z, ‖ω.hamiltonianCurvature (Ks p) (Kt p) z (u z)‖ₑ ≤ ENNReal.ofReal C := by
  simpa using
    (isNondegenerate_constSmooth ω).exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact
      (contMDiff_prod_prod_modelWithCornersSelf_iff.2
        (contMDiff_prod_modelWithCornersSelf_iff.2 hKs.contMDiff))
      (contMDiff_prod_prod_modelWithCornersSelf_iff.2
        (contMDiff_prod_modelWithCornersSelf_iff.2 hKt.contMDiff)) hA hD hQ hs ht

/-- **Finite energy is finite area for a compactly supported perturbation, for a vector space
target.** For a jointly `C¹` Hamiltonian one-form `K = K_s ds + K_t dt` on a symplectic vector
space, supported in a compact domain set `D`, and a `C¹` map `u` of the plane, the Floer energy
density of `u` is integrable exactly when its symplectic area density `ω(∂ₛu, ∂ₜu)` is. This is
the case of the constant form `TauCeti.SymplecticForm.constSmooth`. -/
theorem integrable_floerEnergyDensity_iff_of_isCompact (ω : SymplecticForm V)
    {Ks Kt : ℝ × ℝ → V → ℝ} (hKs : ContDiff ℝ 1 (uncurry Ks)) (hKt : ContDiff ℝ 1 (uncurry Kt))
    {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hs : ∀ z ∉ D, Ks z = 0) (ht : ∀ z ∉ D, Kt z = 0)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) :
    Integrable (ω.floerEnergyDensity Ks Kt u) ↔
      Integrable fun z ↦ ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) := by
  have h := (isNondegenerate_constSmooth ω).integrable_floerEnergyDensity_iff_of_isCompact
    (contMDiff_prod_modelWithCornersSelf_iff.2 hKs.contMDiff)
    (contMDiff_prod_modelWithCornersSelf_iff.2 hKt.contMDiff) hD hs ht hu.contMDiff
  have hE : ω.constSmooth.floerEnergyDensity Ks Kt u = ω.floerEnergyDensity Ks Kt u :=
    funext (floerEnergyDensity_constSmooth ω Ks Kt u)
  simpa only [hE, eval₂_constSmooth_mfderiv_stdComplexLine] using h

end TauCeti.SymplecticForm
