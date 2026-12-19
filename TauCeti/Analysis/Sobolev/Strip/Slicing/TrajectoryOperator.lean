/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain
public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Strip.Slicing
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Strip operators as trajectory operators on paths of paths

Let `X` be a real Banach space, `F₀` and `F₁` two subspaces of `X`, `J : X → X` a bounded operator
and `S : ℝ → L∞((0, 1], X →L[ℝ] X)` a path of coefficients on the segment. The linear operator

`D ξ = ∂s ξ + J (∂t ξ - S(s, t) ξ)`,  `ξ(s, 0) ∈ F₀`, `ξ(s, 1) ∈ F₁`,

on the strip `ℝ × [0, 1]` has two realizations. On sections, it is the first-order operator
`TauCeti.jetOperator` of its coefficient field on jets, from the Sobolev space
`W^{1,2}_F(ℝ × [0, 1], X)` (`TauCeti.StripSobolev.H1 F₀ F₁`) to `L²(ℝ × [0, 1], X)`; for a
Lagrangian pair `F₀`, `F₁` and `J` compatible with the symplectic form, this is how the linearized
Floer operator along a strip reads in a unitary trivialization. On paths of paths, it is the
trajectory operator `u ↦ (ι ∘ u)' + A(s) u` of the operators `A(s) = J (d/dt - S(s))`, the
boundary value operators `TauCeti.PathSobolev.boundaryValueOperator F₀ F₁ (S s)` followed by `J`,
from `L²(ℝ, H1 F₀ F₁) ∩ W^{1,2}(ℝ, L²((0, 1], X))` to `L²(ℝ, L²((0, 1], X))`
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`, with `ι` the value map
`TauCeti.PathSobolev.valueL F₀ F₁`); this is the form of
`TauCeti.Analysis.ODE.BoundaryValue.Strip`, in which it is Fredholm between nondegenerate chords
and its index depends only on the end chords.

This file proves that slicing a section into the path of its slices
(`TauCeti.StripSobolev.sliceH1L`) intertwines the two realizations: the trajectory operator of the
path of slices of `x` is the path of slices of `D x`
(`TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L`). The slices of the `s`- and
`t`-derivatives of `x` are the derivatives of its path of slices
(`TauCeti.StripSobolev.ae_weakFDeriv_sliceH1L_apply_one`,
`TauCeti.StripSobolev.ae_derivL_prev_sliceH1L`), and the slices of `S(s, t) ξ` are the
multiplication operators of the coefficients `S(s)` applied to the slices of `ξ`. The coefficient
field of `D` enters only through its values on almost every slice, so `S(s)` may be any
essentially bounded coefficient, as in the boundary value problems of
`TauCeti.Analysis.ODE.BoundaryValue.Sobolev`.

This is the strip counterpart of the intertwining
`TauCeti.CylinderSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq` for cylinder operators and
paths of loops.

Slicing is injective with closed range (`TauCeti.StripSobolev.injective_sliceH1L`). Whenever it is
moreover onto, it is an isomorphism of Banach spaces (`TauCeti.StripSobolev.sliceH1Equiv`), and
the two realizations are then Fredholm together
(`TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator`)
with the same index
(`TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`). Slicing
is onto at transverse Lagrangian boundary conditions
(`TauCeti.StripSobolev.surjective_sliceH1L`, in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Slice`).

## Main definitions

* `TauCeti.StripSobolev.sliceH1Equiv`: slicing as an isomorphism of Banach spaces, when it is onto.

## Main results

* `TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L`: the trajectory operator of the
  path of slices of `x` is the path of slices of `D x`.
* `TauCeti.StripSobolev.sliceLpEquiv_comp_jetOperator_comp_subtypeL`: the same identity as an
  identity of bounded operators, `sliceLpEquiv ∘ D = T ∘ sliceH1L`.
* `TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator`,
  `TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`: when
  slicing is onto, the two realizations are Fredholm together, with the same index.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, §§3–5 (the operator `∂s + A(s)` on the common domain
  `W^{1,2}(ℝ, H) ∩ L²(ℝ, W)`, and its application to Cauchy–Riemann operators on the strip with
  Lagrangian boundary conditions).
* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547 (the linearized operator on strips with Lagrangian boundary conditions).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal

namespace TauCeti.StripSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {F₀ F₁ : Submodule ℝ X} {J : X →L[ℝ] X} {S : ℝ → Lp (X →L[ℝ] X) ∞ μ₁}
  {M : ℝ × ℝ → X × X × X →L[ℝ] X}

/-- **Slicing intertwines the strip operator with the trajectory operator.** Let `M` be an
essentially bounded coefficient field on jets which, on almost every slice `{s} × (0, 1]`, is the
coefficient field of `D = ∂s + J (∂t - S(s, t))`, and let `AL` be the `L∞` class of the operators
`A(s) = J (d/dt - S(s))` from `H1 F₀ F₁` to `L²((0, 1], X)`. For `x ∈ W^{1,2}_F(ℝ × [0, 1], X)`,
the trajectory operator `u ↦ (ι ∘ u)' + A(s) u` of the path of slices of `x` is the path of slices
of `D x`. -/
theorem familyDomainTrajectoryOperator_sliceH1L (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    {AL : Lp (PathSobolev.H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s)))
    (x : H1 F₀ F₁) :
    WeakDerivStep.familyDomainTrajectoryOperator (PathSobolev.valueL F₀ F₁) AL
        (sliceH1L F₀ F₁ x) =
      sliceLpEquiv ENNReal.ofNat_ne_top (jetOperator 2 stripMeasure M x) := by
  set y : Lp (X × X × X) 2 stripMeasure := (x : Lp (X × X × X) 2 stripMeasure)
  -- On almost every slice, `D x` is `ξ_s + J (ξ_t - S(s, t) ξ)`.
  have hD : ∀ᵐ s, ∀ᵐ t ∂μ₁, jetOperator 2 stripMeasure M y (s, t) = derivSL F₀ F₁ 2 x (s, t) +
      J (derivTL F₀ F₁ 2 x (s, t) - S s t (valueL F₀ F₁ 2 x (s, t))) := by
    filter_upwards [hM, ae_ae_of_ae_stripMeasure (coeFn_jetOperator hMb y),
      ae_ae_of_ae_stripMeasure (coeFn_valueL x), ae_ae_of_ae_stripMeasure (coeFn_derivSL x),
      ae_ae_of_ae_stripMeasure (coeFn_derivTL x)] with s hMs hDs hvs hss hts
    filter_upwards [hMs, hDs, hvs, hss, hts] with t hMt hDt hvt hst htt
    rw [hDt, hMt, hvt, hst, htt]
  refine Lp.ext ?_
  have hae {P : ℝ → Prop} (h : ∀ᵐ s, P s) : ∀ᵐ s ∂μ₀, P s := ae_restrict_of_ae h
  filter_upwards [WeakDerivStep.familyDomainTrajectoryOperator_apply_ae _ AL (sliceH1L F₀ F₁ x),
    hAL, hae hD, hae (ae_weakFDeriv_sliceH1L_apply_one x), hae (ae_derivL_prev_sliceH1L x),
    hae (ae_valueL_prev_sliceH1L x),
    hae (ae_ae_sliceLpₗᵢ_apply ENNReal.ofNat_ne_top (jetOperator 2 stripMeasure M y)),
    hae (ae_ae_sliceLpₗᵢ_apply ENNReal.ofNat_ne_top (derivSL F₀ F₁ 2 x)),
    hae (ae_ae_sliceLpₗᵢ_apply ENNReal.ofNat_ne_top (derivTL F₀ F₁ 2 x)),
    hae (ae_ae_sliceLpₗᵢ_apply ENNReal.ofNat_ne_top (valueL F₀ F₁ 2 x))]
    with s hT hA hDs hw hd hv hjs hss hts hvs
  rw [hT, hA, coeFn_sliceLpEquiv]
  simp only [ContinuousLinearMap.comp_apply, PathSobolev.boundaryValueOperator_apply, hw, hd, hv]
  -- Both sides are classes in `L²((0, 1], X)`; compare them at almost every `t`.
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (sliceLpₗᵢ ENNReal.ofNat_ne_top (derivSL F₀ F₁ 2 x) s)
      (J.compLpL 2 μ₁ (sliceLpₗᵢ ENNReal.ofNat_ne_top (derivTL F₀ F₁ 2 x) s -
        Lp.operatorMultiplication 2 (S s) (sliceLpₗᵢ ENNReal.ofNat_ne_top (valueL F₀ F₁ 2 x) s))),
    J.coeFn_compLpL (p := 2) (μ := μ₁)
      (sliceLpₗᵢ ENNReal.ofNat_ne_top (derivTL F₀ F₁ 2 x) s -
        Lp.operatorMultiplication 2 (S s) (sliceLpₗᵢ ENNReal.ofNat_ne_top (valueL F₀ F₁ 2 x) s)),
    Lp.coeFn_sub (sliceLpₗᵢ ENNReal.ofNat_ne_top (derivTL F₀ F₁ 2 x) s)
      (Lp.operatorMultiplication 2 (S s) (sliceLpₗᵢ ENNReal.ofNat_ne_top (valueL F₀ F₁ 2 x) s)),
    Lp.operatorMultiplication_ae (S s) (sliceLpₗᵢ ENNReal.ofNat_ne_top (valueL F₀ F₁ 2 x) s),
    hDs, hjs, hss, hts, hvs] with t h₁ h₂ h₃ h₄ hDt hjt hst htt hvt
  rw [h₁, Pi.add_apply, h₂, h₃, Pi.sub_apply, h₄, hjt, hDt, hst, htt, hvt]

/-- **Slicing conjugates the strip operator to the trajectory operator.** Under the hypotheses of
`TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L`, the realization `D` of
`∂s + J (∂t - S(s, t))` on `W^{1,2}_F(ℝ × [0, 1], X)` and the trajectory operator
`T : u ↦ (ι ∘ u)' + A(s) u` of the operators `A(s) = J (d/dt - S(s))` satisfy
`sliceLpEquiv ∘ D = T ∘ sliceH1L`. -/
theorem sliceLpEquiv_comp_jetOperator_comp_subtypeL (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    {AL : Lp (PathSobolev.H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s))) :
    ((sliceLpEquiv (E := X) (p := 2) ENNReal.ofNat_ne_top).toContinuousLinearEquiv :
        Lp X 2 stripMeasure →L[ℝ] Lp (Lp X 2 μ₁) 2 μ₀).comp
        ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL) =
      (WeakDerivStep.familyDomainTrajectoryOperator (PathSobolev.valueL F₀ F₁) AL).comp
        (sliceH1L F₀ F₁) :=
  ContinuousLinearMap.ext fun x ↦
    (familyDomainTrajectoryOperator_sliceH1L hMb hM hAL x).symm

/-- **Slicing as an isomorphism of Banach spaces.** When slicing is onto, it is an isomorphism
`W^{1,2}_F(ℝ × [0, 1], X) ≃ L²(ℝ, H1 F₀ F₁) ∩ W^{1,2}(ℝ, L²((0, 1], X))`, sending a section to the
path of its slices (`TauCeti.StripSobolev.sliceH1L`). Slicing is onto at transverse Lagrangian
boundary conditions (`TauCeti.StripSobolev.surjective_sliceH1L`). -/
def sliceH1Equiv (hsurj : Function.Surjective (sliceH1L F₀ F₁)) :
    H1 F₀ F₁ ≃L[ℝ] WeakDerivStep volume ⊤ 2 ((PathSobolev.valueL F₀ F₁).compLpL 2 μ₀) :=
  ContinuousLinearEquiv.ofBijective (sliceH1L F₀ F₁) (LinearMap.ker_eq_bot.2 injective_sliceH1L)
    (LinearMap.range_eq_top.2 hsurj)

/-- The isomorphism `TauCeti.StripSobolev.sliceH1Equiv` is the slicing map
`TauCeti.StripSobolev.sliceH1L`. -/
@[simp]
theorem coe_sliceH1Equiv (hsurj : Function.Surjective (sliceH1L F₀ F₁)) :
    (sliceH1Equiv hsurj : H1 F₀ F₁ →L[ℝ]
      WeakDerivStep volume ⊤ 2 ((PathSobolev.valueL F₀ F₁).compLpL 2 μ₀)) = sliceH1L F₀ F₁ :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- The isomorphism `TauCeti.StripSobolev.sliceH1Equiv` sends a section to the path of its
slices. -/
theorem sliceH1Equiv_apply (hsurj : Function.Surjective (sliceH1L F₀ F₁)) (x : H1 F₀ F₁) :
    sliceH1Equiv hsurj x = sliceH1L F₀ F₁ x :=
  DFunLike.congr_fun (coe_sliceH1Equiv hsurj) x

/-- **The strip operator and the trajectory operator are Fredholm together.** If slicing
`W^{1,2}_F(ℝ × [0, 1], X) → L²(ℝ, H1 F₀ F₁) ∩ W^{1,2}(ℝ, L²((0, 1], X))` is onto, then, under the
hypotheses of `TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L`, the realization of
`∂s + J (∂t - S(s, t))` on `W^{1,2}_F(ℝ × [0, 1], X)` is Fredholm exactly when the trajectory
operator `u ↦ (ι ∘ u)' + J (d/dt - S(s)) u` is. -/
theorem isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator
    (hsurj : Function.Surjective (sliceH1L F₀ F₁)) (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    {AL : Lp (PathSobolev.H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s))) :
    ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).IsFredholm ↔
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁)
        AL).IsFredholm :=
  ContinuousLinearMap.isFredholm_iff_of_comp_eq (sliceH1Equiv hsurj)
    (sliceLpEquiv (E := X) (p := 2) ENNReal.ofNat_ne_top).toContinuousLinearEquiv
    (by
      rw [coe_sliceH1Equiv]
      exact sliceLpEquiv_comp_jetOperator_comp_subtypeL hMb hM hAL)

/-- **The strip operator and the trajectory operator have the same index.** If slicing is onto,
then, under the hypotheses of `TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L`, the
realization of `∂s + J (∂t - S(s, t))` on `W^{1,2}_F(ℝ × [0, 1], X)` and the trajectory operator
`u ↦ (ι ∘ u)' + J (d/dt - S(s)) u` have the same index. -/
theorem index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator
    (hsurj : Function.Surjective (sliceH1L F₀ F₁)) (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    {AL : Lp (PathSobolev.H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s))) :
    ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁)
        AL).index := by
  -- Conjugate by slicing on the target and on the domain, which leaves the index unchanged.
  rw [← ContinuousLinearMap.index_equiv_comp
      ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL)
      (sliceLpEquiv (E := X) (p := 2) ENNReal.ofNat_ne_top).toContinuousLinearEquiv,
    ← ContinuousLinearMap.index_comp_equiv
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL)
      (sliceH1Equiv hsurj), coe_sliceH1Equiv]
  exact congrArg ContinuousLinearMap.index (sliceLpEquiv_comp_jetOperator_comp_subtypeL hMb hM hAL)

end TauCeti.StripSobolev
