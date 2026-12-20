/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.BoundaryValue.Strip
public import TauCeti.Analysis.Sobolev.Strip.Slicing.TrajectoryOperator
public import TauCeti.Geometry.Symplectic.JHolomorphic.StripSobolev
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.Lagrangian.CompatibleMetric
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Slicing `W^{1,2}` of the strip at transverse Lagrangian boundary conditions

Let `V` be a finite-dimensional real inner product space with a symplectic form `ω` and an almost
complex structure `J` compatible with it, `ω(v, J w) = ⟪v, w⟫`, and let `L₀` and `L₁` be transverse
Lagrangian subspaces. Slicing a section of the strip into the path of its slices is a continuous
linear map `TauCeti.StripSobolev.sliceH1L` from the Sobolev space `W^{1,2}_L(ℝ × [0, 1], V)` of
sections with boundary values in `L₀` and `L₁` to the space
`L²(ℝ, H1 L₀ L₁) ∩ W^{1,2}(ℝ, L²((0, 1], V))` of paths of paths, and it is bounded below
(`TauCeti.StripSobolev.norm_le_two_mul_norm_sliceH1L`). This file proves that it is onto
(`TauCeti.StripSobolev.surjective_sliceH1L`), so that slicing is an isomorphism of Banach spaces,
`TauCeti.StripSobolev.sliceH1Equiv (surjective_sliceH1L hg hL₀ hL₁ hL)`.

Surjectivity is read off from the Cauchy–Riemann operator `∂s + J ∂t`. Its Sobolev realization
`TauCeti.StripSobolev.cauchyRiemann` is an isomorphism at transverse Lagrangian boundary
conditions (`TauCeti.StripSobolev.isInvertible_cauchyRiemann`). Its trajectory realization
`u ↦ (ι ∘ u)' + J u'` is an isomorphism as well
(`TauCeti.PathSobolev.isInvertible_domainTrajectoryOperator_valueL`), since the boundary value
problem `w' = f`, `w 0 ∈ L₀`, `w 1 ∈ L₁` is uniquely solvable for transverse `L₀` and `L₁`
(`TauCeti.PathSobolev.isInvertible_boundaryValueOperator_zero`). Slicing intertwines the two
(`TauCeti.StripSobolev.sliceLpEquiv_comp_jetOperator_comp_subtypeL`). Given a path `u`, let `x` be
the section with `(∂s + J ∂t) x` the section whose slices are the trajectory operator of `u`; then
`u` and the path of slices of `x` have the same image under the injective trajectory operator, so
they agree.

**Strips between nondegenerate chords.** Since slicing is onto, the realization of
`∂s + J (∂t - S(s, t))` on `W^{1,2}_L(ℝ × [0, 1], V)` and the trajectory operator of the operators
`J (d/dt - S(s))` are Fredholm together, with the same index
(`TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator`,
`TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`). For a
continuous path `S` of coefficients converging to `J`-symmetric coefficients `S₋` and `S₊` whose
boundary value problems are uniquely solvable, which are the nondegenerate chords at the two ends
of a Floer strip, the trajectory operator is Fredholm with an index depending only on `S₋` and
`S₊` (`TauCeti.Analysis.ODE.BoundaryValue.Strip`). Hence the realization of
`∂s + J (∂t - S(s, t))` on `W^{1,2}_L(ℝ × [0, 1], V)` is Fredholm
(`TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_of_tendsto`), its index depends only on
the end chords (`TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_of_tendsto`), and it is
zero when every chord along the strip is nondegenerate
(`TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_zero_of_forall_isInvertible`). This is
the linearized Floer operator along a strip, read in a unitary trivialization in which the
boundary conditions are the constant transverse Lagrangian subspaces `L₀` and `L₁`.

This is the strip counterpart of the slicing isomorphism `TauCeti.CylinderSobolev.sliceH1Equiv` of
the cylinder and of the Fredholm theory of cylinder operators through paths of loops in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.PathOfLoops`. The surjectivity argument needs a model
operator which is an isomorphism in both realizations; here this is `∂s + J ∂t`, which requires
the boundary conditions to be transverse Lagrangian subspaces.

## Main results

* `TauCeti.StripSobolev.surjective_sliceH1L`: at transverse Lagrangian boundary conditions, every
  path in `L²(ℝ, H1 L₀ L₁) ∩ W^{1,2}(ℝ, L²((0, 1], V))` is the path of slices of a section of
  `W^{1,2}_L(ℝ × [0, 1], V)`.
* `TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_of_tendsto`,
  `TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_of_tendsto`: between nondegenerate
  chords, `∂s + J (∂t - S(s, t))` is Fredholm on `W^{1,2}`, with an index depending only on the
  chords.
* `TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_zero_of_forall_isInvertible`: a strip
  along nondegenerate chords has index zero.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547 (the linearized operator on strips with Lagrangian boundary conditions).
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33 (the Fredholm theory of `∂s + A(s)` over a common domain, and its
  application to Cauchy–Riemann operators on strips with Lagrangian boundary conditions).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace TauCeti.StripSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

/-- A finite-dimensional real inner product space is complete, as slicing needs. -/
local instance instCompleteSpaceStripSlice : CompleteSpace V := FiniteDimensional.completeSpace ℝ V

/-! ### The model operator `∂s + J ∂t` -/

/-- The trajectory realization `u ↦ (ι ∘ u)' + J u'` of the Cauchy–Riemann operator `∂s + J ∂t`
is an isomorphism at transverse Lagrangian boundary conditions. -/
private theorem isInvertible_domainTrajectoryOperator_zero (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁) :
    (WeakDerivStep.domainTrajectoryOperator (mu := volume) (Omega := ⊤) (p := 2)
      (PathSobolev.valueL L₀ L₁)
      (((LinearMap.toContinuousLinearMap J.toLinearMap).compLpL 2 μ₁).comp
        (PathSobolev.boundaryValueOperator L₀ L₁ 0))).IsInvertible :=
  PathSobolev.isInvertible_domainTrajectoryOperator_valueL
    (SymplecticForm.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg)
    J.isInvertible_toContinuousLinearMap
    (hL₀.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    (hL₁.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    ((Lp.coeFn_zero ..).mono fun t ht u v ↦ by rw [ht]; simp)
    (PathSobolev.isInvertible_boundaryValueOperator_zero hL (by
      have h₀ := hL₀.two_mul_finrank
      have h₁ := hL₁.two_mul_finrank
      omega))

/-- The coefficient field of `∂s + J (∂t - S(s, t))`, with `J` read as a bounded operator. -/
private theorem ae_ae_apply_eq_toContinuousLinearMap {S : ℝ → Lp (V →L[ℝ] V) ∞ μ₁}
    {M : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1)) :
    ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v =
      v.2.1 + LinearMap.toContinuousLinearMap J.toLinearMap (v.2.2 - S s t v.1) := by
  simpa using hM

/-! ### Slicing is onto -/

/-- **Slicing is onto** at transverse Lagrangian boundary conditions: for `J` compatible with `ω`
in the inner product and transverse Lagrangian subspaces `L₀` and `L₁`, every path
`u ∈ L²(ℝ, H1 L₀ L₁) ∩ W^{1,2}(ℝ, L²((0, 1], V))` is the path of slices of a section of
`W^{1,2}_L(ℝ × [0, 1], V)`. -/
theorem surjective_sliceH1L (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsLagrangian L₀)
    (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁) : Function.Surjective (sliceH1L L₀ L₁) := by
  intro u
  set Jc : V →L[ℝ] V := LinearMap.toContinuousLinearMap J.toLinearMap
  set A₀ : PathSobolev.H1 L₀ L₁ →L[ℝ] Lp V 2 μ₁ :=
    (Jc.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator L₀ L₁ 0)
  set T := WeakDerivStep.domainTrajectoryOperator (mu := volume) (Omega := ⊤) (p := 2)
    (PathSobolev.valueL L₀ L₁) A₀
  have hT : Function.Injective T := ((ContinuousLinearMap.isInvertible_iff_bijective (f := T)).1
    (isInvertible_domainTrajectoryOperator_zero hg hL₀ hL₁ hL)).1
  have hD : Function.Surjective (cauchyRiemann J L₀ L₁) :=
    ((ContinuousLinearMap.isInvertible_iff_bijective (f := cauchyRiemann J L₀ L₁)).1
      (isInvertible_cauchyRiemann hg hL₀ hL₁ hL)).2
  obtain ⟨x, hx⟩ := hD ((sliceLpEquiv (E := V) (p := 2) ENNReal.ofNat_ne_top).symm (T u))
  refine ⟨x, hT ?_⟩
  -- The trajectory operator of the path of slices of `x` is the path of slices of
  -- `(∂s + J ∂t) x`, that is the trajectory operator of `u`.
  have hM : ∀ᵐ _ : ℝ, ∀ᵐ t ∂μ₁, ∀ v : V × V × V,
      cauchyRiemannJetCoeff J v = v.2.1 + Jc (v.2.2 - (0 : Lp (V →L[ℝ] V) ∞ μ₁) t v.1) :=
    ae_of_all _ fun _ ↦ (Lp.coeFn_zero ..).mono fun t ht v ↦ by
      rw [ht]
      simp [Jc]
  have h := congrArg (fun f ↦ f x) (sliceLpEquiv_comp_jetOperator_comp_subtypeL
    (M := fun _ ↦ cauchyRiemannJetCoeff J) (S := fun _ ↦ 0)
    (memLp_top_const (cauchyRiemannJetCoeff J)) hM ((memLp_top_const (μ := μ₀) A₀).coeFn_toLp))
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, Submodule.subtypeL_apply] at h
  rw [WeakDerivStep.familyDomainTrajectoryOperator_toLp_const] at h
  rw [← h, ← cauchyRiemann_apply, hx, LinearIsometryEquiv.apply_symm_apply]

/-! ### Strips between nondegenerate chords -/

section Chords

variable {S : ℝ → Lp (V →L[ℝ] V) ∞ μ₁} {M : ℝ × ℝ → V × V × V →L[ℝ] V}

/-- The `L∞` class of the operators `J (d/dt - S(s))` along a continuous coefficient path with
limits at `±∞`. -/
private theorem memLp_compLpL_comp_boundaryValueOperator (hS : Continuous S)
    {Sbot Stop : Lp (V →L[ℝ] V) ∞ μ₁} (hbot : Tendsto S atBot (𝓝 Sbot))
    (htop : Tendsto S atTop (𝓝 Stop)) :
    MemLp (fun s ↦ ((LinearMap.toContinuousLinearMap J.toLinearMap).compLpL 2 μ₁).comp
      (PathSobolev.boundaryValueOperator L₀ L₁ (S s))) ∞ μ₀ :=
  have hc := PathSobolev.lipschitzWith_compLpL_comp_boundaryValueOperator (F₀ := L₀) (F₁ := L₁)
    (LinearMap.toContinuousLinearMap J.toLinearMap)
  (hc.continuous.comp hS).memLp_top_of_tendsto ((hc.continuous.tendsto Sbot).comp hbot)
    ((hc.continuous.tendsto Stop).comp htop) μ₀

/-- At transverse Lagrangian boundary conditions, the realization of `∂s + J (∂t - S(s, t))` on
`W^{1,2}_L(ℝ × [0, 1], V)` has the index of the trajectory operator of the operators
`J (d/dt - S(s))`, for a continuous coefficient path `S` with limits at `±∞`. -/
private theorem index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator_toLp
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁)
    (hL : Disjoint L₀ L₁) (hS : Continuous S) {Sbot Stop : Lp (V →L[ℝ] V) ∞ μ₁}
    (hbot : Tendsto S atBot (𝓝 Sbot)) (htop : Tendsto S atTop (𝓝 Stop))
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1)) :
    ((jetOperator 2 stripMeasure M).comp (H1 L₀ L₁).subtypeL).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL L₀ L₁)
        ((memLp_compLpL_comp_boundaryValueOperator (L₀ := L₀) (L₁ := L₁) (J := J) hS hbot
          htop).toLp _)).index :=
  index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator
    (surjective_sliceH1L hg hL₀ hL₁ hL) hMb (ae_ae_apply_eq_toContinuousLinearMap hM)
    (memLp_compLpL_comp_boundaryValueOperator hS hbot htop).coeFn_toLp

/-- **The strip operator between two nondegenerate chords is Fredholm** on `W^{1,2}`. Let `J` be
compatible with `ω` in the inner product, and let `L₀` and `L₁` be transverse Lagrangian
subspaces. Let `S(s)` be a continuous path of coefficients in `L∞((0, 1], V →L[ℝ] V)` converging
to `J`-symmetric coefficients `S₋` at `-∞` and `S₊` at `∞` whose boundary value problems
`w' - S± w = f`, `w 0 ∈ L₀`, `w 1 ∈ L₁` are uniquely solvable, and let `M` be an essentially
bounded coefficient field on jets which, on almost every slice, is the coefficient field of
`∂s + J (∂t - S(s, t))`. Then the realization of `∂s + J (∂t - S(s, t))` on
`W^{1,2}_L(ℝ × [0, 1], V)` is Fredholm. -/
theorem isFredholm_jetOperator_comp_subtypeL_of_tendsto (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁)
    (hS : Continuous S) {Sbot Stop : Lp (V →L[ℝ] V) ∞ μ₁} (hbot : Tendsto S atBot (𝓝 Sbot))
    (htop : Tendsto S atTop (𝓝 Stop))
    (hSymmbot : ∀ᵐ t ∂μ₁, ∀ u v : V, ⟪Sbot t u, J v⟫ = ⟪J u, Sbot t v⟫)
    (hSymmtop : ∀ᵐ t ∂μ₁, ∀ u v : V, ⟪Stop t u, J v⟫ = ⟪J u, Stop t v⟫)
    (hBbot : (PathSobolev.boundaryValueOperator L₀ L₁ Sbot).IsInvertible)
    (hBtop : (PathSobolev.boundaryValueOperator L₀ L₁ Stop).IsInvertible)
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1)) :
    ((jetOperator 2 stripMeasure M).comp (H1 L₀ L₁).subtypeL).IsFredholm := by
  have hm := memLp_compLpL_comp_boundaryValueOperator (L₀ := L₀) (L₁ := L₁) (J := J) hS hbot htop
  refine (isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator
    (surjective_sliceH1L hg hL₀ hL₁ hL) hMb (ae_ae_apply_eq_toContinuousLinearMap hM)
    hm.coeFn_toLp).2 ?_
  exact PathSobolev.isFredholm_familyDomainTrajectoryOperator_valueL
    (SymplecticForm.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg)
    J.isInvertible_toContinuousLinearMap
    (hL₀.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    (hL₁.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    hS hbot htop hSymmbot hSymmtop hBbot hBtop
    hm.coeFn_toLp

/-- **The index of a strip operator depends only on its end chords.** Under the hypotheses of
`TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_of_tendsto`, two continuous coefficient
paths `S` and `S'` with the same limits `S₋` at `-∞` and `S₊` at `∞` give realizations of
`∂s + J (∂t - S(s, t))` and `∂s + J (∂t - S'(s, t))` on `W^{1,2}_L(ℝ × [0, 1], V)` of the same
Fredholm index. -/
theorem index_jetOperator_comp_subtypeL_eq_of_tendsto (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁)
    {Sbot Stop : Lp (V →L[ℝ] V) ∞ μ₁}
    (hSymmbot : ∀ᵐ t ∂μ₁, ∀ u v : V, ⟪Sbot t u, J v⟫ = ⟪J u, Sbot t v⟫)
    (hSymmtop : ∀ᵐ t ∂μ₁, ∀ u v : V, ⟪Stop t u, J v⟫ = ⟪J u, Stop t v⟫)
    (hBbot : (PathSobolev.boundaryValueOperator L₀ L₁ Sbot).IsInvertible)
    (hBtop : (PathSobolev.boundaryValueOperator L₀ L₁ Stop).IsInvertible)
    (hS : Continuous S) (hbot : Tendsto S atBot (𝓝 Sbot)) (htop : Tendsto S atTop (𝓝 Stop))
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    {S' : ℝ → Lp (V →L[ℝ] V) ∞ μ₁} {M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hS' : Continuous S') (hbot' : Tendsto S' atBot (𝓝 Sbot))
    (htop' : Tendsto S' atTop (𝓝 Stop)) (hMb' : MemLp M' ∞ stripMeasure)
    (hM' : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M' (s, t) v = v.2.1 + J (v.2.2 - S' s t v.1)) :
    ((jetOperator 2 stripMeasure M).comp (H1 L₀ L₁).subtypeL).index =
      ((jetOperator 2 stripMeasure M').comp (H1 L₀ L₁).subtypeL).index := by
  have hm := memLp_compLpL_comp_boundaryValueOperator (L₀ := L₀) (L₁ := L₁) (J := J) hS hbot htop
  have hm' :=
    memLp_compLpL_comp_boundaryValueOperator (L₀ := L₀) (L₁ := L₁) (J := J) hS' hbot' htop'
  rw [index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator_toLp hg hL₀ hL₁ hL hS hbot
      htop hMb hM,
    index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator_toLp hg hL₀ hL₁ hL hS' hbot'
      htop' hMb' hM']
  exact PathSobolev.index_familyDomainTrajectoryOperator_valueL_eq
    (SymplecticForm.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg)
    J.isInvertible_toContinuousLinearMap
    (hL₀.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    (hL₁.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    hSymmbot hSymmtop hBbot hBtop hS hbot htop hS'
    hbot' htop' hm.coeFn_toLp hm'.coeFn_toLp

/-- **A strip along nondegenerate chords has index zero** on `W^{1,2}`. Under the hypotheses of
`TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_of_tendsto`, if moreover every
coefficient `S(s)` is `J`-symmetric with uniquely solvable boundary value problem, then the
realization of `∂s + J (∂t - S(s, t))` on `W^{1,2}_L(ℝ × [0, 1], V)` has index zero. -/
theorem index_jetOperator_comp_subtypeL_eq_zero_of_forall_isInvertible
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁)
    (hL : Disjoint L₀ L₁) (hS : Continuous S)
    (hSymm : ∀ s, ∀ᵐ t ∂μ₁, ∀ u v : V, ⟪S s t u, J v⟫ = ⟪J u, S s t v⟫)
    (hB : ∀ s, (PathSobolev.boundaryValueOperator L₀ L₁ (S s)).IsInvertible)
    {Sbot Stop : Lp (V →L[ℝ] V) ∞ μ₁} (hbot : Tendsto S atBot (𝓝 Sbot))
    (htop : Tendsto S atTop (𝓝 Stop))
    (hBbot : (PathSobolev.boundaryValueOperator L₀ L₁ Sbot).IsInvertible)
    (hBtop : (PathSobolev.boundaryValueOperator L₀ L₁ Stop).IsInvertible)
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1)) :
    ((jetOperator 2 stripMeasure M).comp (H1 L₀ L₁).subtypeL).index = 0 := by
  have hm := memLp_compLpL_comp_boundaryValueOperator (L₀ := L₀) (L₁ := L₁) (J := J) hS hbot htop
  rw [index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator_toLp hg hL₀ hL₁ hL hS hbot
    htop hMb hM]
  exact PathSobolev.index_familyDomainTrajectoryOperator_valueL_eq_zero_of_forall_isInvertible
    (SymplecticForm.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg)
    J.isInvertible_toContinuousLinearMap
    (hL₀.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    (hL₁.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    hS hSymm hB hbot htop hBbot hBtop hm.coeFn_toLp

end Chords

end TauCeti.StripSobolev
