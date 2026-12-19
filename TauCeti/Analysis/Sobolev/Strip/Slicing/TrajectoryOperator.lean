/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.BoundaryValue.Strip
public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Strip.Slicing
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Strip operators as trajectory operators on paths of paths

Let `X` be a real Banach space, `F₀` and `F₁` two subspaces of `X`, `J` an operator on `X` and
`S : ℝ → L∞((0, 1], X →L[ℝ] X)` a path of coefficients. The linear operator

`D ξ = ∂s ξ + J (∂t ξ - S(s, t) ξ)`, `ξ(s, 0) ∈ F₀`, `ξ(s, 1) ∈ F₁`,

on the strip `ℝ × [0, 1]` has two realizations. On sections, it is the first-order operator
`TauCeti.jetOperator` of its coefficient field on jets, from the Sobolev space
`W^{1,2}_F(ℝ × [0, 1], X)` (`TauCeti.StripSobolev.H1 F₀ F₁`) to `L²(ℝ × [0, 1], X)`; this is how
the linearized Floer operator along a strip with Lagrangian boundary conditions reads in a
trivialization. On paths of paths, it is the trajectory operator `u ↦ (ι ∘ u)' + A(s) u` of the
boundary value operators `A(s) = J (d/dt - S(s))`
(`TauCeti.PathSobolev.boundaryValueOperator`), from
`L²(ℝ, H1 F₀ F₁) ∩ W^{1,2}(ℝ, L²((0, 1], X))` to `L²(ℝ, L²((0, 1], X))`
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`, with `ι` the value map
`TauCeti.PathSobolev.valueL F₀ F₁`); in this form it is Fredholm between nondegenerate chords
(`TauCeti.PathSobolev.isFredholm_familyDomainTrajectoryOperator_valueL`), with an index depending
only on the two chords.

This file proves that slicing a section into the path of its slices
(`TauCeti.StripSobolev.sliceH1L`) intertwines the two realizations
(`TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L`): the slices of the `s`- and
`t`-derivatives are the derivatives of the path of slices, and the slices of `S(s, t) ξ` are the
coefficients `S(s)` applied to the slices of `ξ`. The coefficient field of `D` enters only through
its values on almost every slice, so `S(s)` may be any essentially bounded coefficient. As an
identity of bounded operators,
`sliceLpEquiv ∘ D = T ∘ sliceH1L` for the trajectory operator `T`
(`TauCeti.StripSobolev.sliceLpEquiv_comp_jetOperator_comp_subtypeL`).

Slicing is bounded below (`TauCeti.StripSobolev.norm_le_two_mul_norm_sliceH1L`) and the slicing of
the targets is an isometry, so `‖D x‖ = ‖T (sliceH1L x)‖`
(`TauCeti.StripSobolev.norm_jetOperator_comp_subtypeL_eq`) and properties of `T` that only
concern its kernel and its estimates from below pass to `D`:

* the kernel of `D` is the preimage under slicing of the kernel of `T`
  (`TauCeti.StripSobolev.ker_jetOperator_comp_subtypeL_eq_comap_sliceH1L`);
* a bound `‖u‖ ≤ C ‖T u‖` gives `‖x‖ ≤ 2 C ‖D x‖`
  (`TauCeti.StripSobolev.norm_le_two_mul_mul_norm_jetOperator_comp_subtypeL`);
* more generally, an estimate `‖u‖ ≤ C ‖T u‖ + ‖K u‖` with compact error `K` gives one for `D`
  (`TauCeti.StripSobolev.exists_compact_estimate_jetOperator_comp_subtypeL`). The operator `T` has
  such an estimate, with `K` a projection onto its kernel, as soon as it has finite-dimensional
  kernel and closed range (`ContinuousLinearMap.exists_compact_estimate_of_isClosed_range`), and
  then `D` has finite-dimensional kernel and closed range as well
  (`TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_comp_subtypeL_of_isClosed_range`,
  `TauCeti.StripSobolev.isClosed_range_jetOperator_comp_subtypeL_of_isClosed_range`).

Between two nondegenerate chords, for `J` invertible and skew-adjoint and `F₀`, `F₁` isotropic,
the realization `D` on `W^{1,2}_F(ℝ × [0, 1], X)` therefore has a finite-dimensional kernel and
a closed range
(`TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_comp_subtypeL_of_isInvertible`,
`TauCeti.StripSobolev.isClosed_range_jetOperator_comp_subtypeL_of_isInvertible`), and over a
single nondegenerate chord it is bounded below
(`TauCeti.StripSobolev.exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL_of_isInvertible`).
These are the semi-Fredholm halves of the Fredholm property.

Whenever slicing is moreover onto, it is an isomorphism of Banach spaces
(`TauCeti.StripSobolev.sliceH1Equiv`), and the two realizations are then Fredholm together
(`TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator`)
with the same index
(`TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`). Slicing
is onto at transverse Lagrangian boundary conditions (`TauCeti.StripSobolev.surjective_sliceH1L`,
in `TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Slice`).

## Main definitions

* `TauCeti.StripSobolev.sliceH1Equiv`: slicing as an isomorphism of Banach spaces, when it is onto.

## Main results

* `TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L`: the trajectory operator of the
  path of slices of `x` is the path of slices of `D x`.
* `TauCeti.StripSobolev.sliceLpEquiv_comp_jetOperator_comp_subtypeL`: `sliceLpEquiv ∘ D = T ∘
  sliceH1L`.
* `TauCeti.StripSobolev.ker_jetOperator_comp_subtypeL_eq_comap_sliceH1L`: `ker D` is the preimage
  of `ker T` under slicing.
* `TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator`,
  `TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`: when
  slicing is onto, the two realizations are Fredholm together, with the same index.
* `TauCeti.StripSobolev.exists_compact_estimate_jetOperator_comp_subtypeL`: a compact-error
  estimate for `T` gives one for `D`.
* `TauCeti.StripSobolev.isClosed_range_jetOperator_comp_subtypeL_of_isClosed_range`: `D` has closed
  range when `T` has closed range and finite-dimensional kernel.
* `TauCeti.StripSobolev.isClosed_range_jetOperator_comp_subtypeL_of_isInvertible`: the strip
  operator between two nondegenerate chords has closed range on `W^{1,2}_F(ℝ × [0, 1], X)`.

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
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.StripSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

section Banach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {F₀ F₁ : Submodule ℝ X} {J : X →L[ℝ] X} {S : ℝ → Lp (X →L[ℝ] X) ∞ μ₁}
  {M : ℝ × ℝ → X × X × X →L[ℝ] X} {AL : Lp (PathSobolev.H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀}

/-- **Slicing intertwines the strip operator with the trajectory operator.** Let `M` be an
essentially bounded coefficient field on jets which, on almost every slice `{s} × (0, 1]`, is the
coefficient field of `D = ∂s + J (∂t - S(s, t))`, and let `AL` be the `L∞` class of the operators
`A(s) = J (d/dt - S(s))` from `H1 F₀ F₁` to `L²((0, 1], X)`. For `x ∈ W^{1,2}_F(ℝ × [0, 1], X)`,
the trajectory operator `u ↦ (ι ∘ u)' + A(s) u` of the path of slices of `x` is the path of slices
of `D x`. -/
theorem familyDomainTrajectoryOperator_sliceH1L (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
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

/-- **Slicing conjugates the strip operator to the trajectory operator.** For the realization `D`
of `∂s + J (∂t - S(s, t))` on `W^{1,2}_F(ℝ × [0, 1], X)`, with essentially bounded coefficient
field `M`, and the trajectory operator `T : u ↦ (ι ∘ u)' + A(s) u` of the boundary value operators
`A(s) = J (d/dt - S(s))`, `sliceLpEquiv ∘ D = T ∘ sliceH1L`: the intertwining
`TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L` as an identity of bounded
operators. -/
theorem sliceLpEquiv_comp_jetOperator_comp_subtypeL (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s))) :
    (sliceLpEquiv (E := X) (p := 2)
        ENNReal.ofNat_ne_top).toLinearIsometry.toContinuousLinearMap.comp
        ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL) =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL).comp
        (sliceH1L F₀ F₁) :=
  ContinuousLinearMap.ext fun x ↦ (familyDomainTrajectoryOperator_sliceH1L hMb hM hAL x).symm

/-- **The kernel of the strip operator is the preimage of the kernel of the trajectory operator.**
A section `x ∈ W^{1,2}_F(ℝ × [0, 1], X)` solves `∂s ξ + J (∂t ξ - S(s, t) ξ) = 0` exactly when the
path of its slices solves the trajectory equation `(ι ∘ u)' + A(s) u = 0` of the boundary value
operators `A(s) = J (d/dt - S(s))`. -/
theorem ker_jetOperator_comp_subtypeL_eq_comap_sliceH1L (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s))) :
    ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).ker =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁)
        AL).ker.comap (sliceH1L F₀ F₁ : H1 F₀ F₁ →ₗ[ℝ] _) := by
  ext x
  have h := congrArg (fun f ↦ f x) (sliceLpEquiv_comp_jetOperator_comp_subtypeL hMb hM hAL)
  simp only [ContinuousLinearMap.comp_apply] at h
  simp only [LinearMap.mem_ker, Submodule.mem_comap, ContinuousLinearMap.coe_coe, ← h,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.map_eq_zero_iff]

/-- **Slicing preserves the norm of the strip operator.** For the realization `D` of
`∂s + J (∂t - S(s, t))` on `W^{1,2}_F(ℝ × [0, 1], X)` and the trajectory operator `T` of
`A(s) = J (d/dt - S(s))`, `‖D x‖ = ‖T (sliceH1L x)‖`, since `sliceLpEquiv` is an isometry. -/
theorem norm_jetOperator_comp_subtypeL_eq (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s)))
    (x : H1 F₀ F₁) :
    ‖(jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL x‖ =
      ‖WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL
        (sliceH1L F₀ F₁ x)‖ := by
  have h := congrArg (fun f ↦ ‖f x‖) (sliceLpEquiv_comp_jetOperator_comp_subtypeL hMb hM hAL)
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map] using h

/-- **A bound from below for the trajectory operator bounds the strip operator from below.** If the
trajectory operator `T` of `A(s) = J (d/dt - S(s))` satisfies `‖u‖ ≤ C ‖T u‖`, then the
realization `D` of `∂s + J (∂t - S(s, t))` on `W^{1,2}_F(ℝ × [0, 1], X)` satisfies
`‖x‖ ≤ 2 C ‖D x‖`. -/
theorem norm_le_two_mul_mul_norm_jetOperator_comp_subtypeL (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s)))
    {C : ℝ} (hC : ∀ u, ‖u‖ ≤ C *
      ‖WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL u‖)
    (x : H1 F₀ F₁) :
    ‖x‖ ≤ 2 * C * ‖(jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL x‖ := by
  rw [norm_jetOperator_comp_subtypeL_eq hMb hM hAL]
  linarith [norm_le_two_mul_norm_sliceH1L x, hC (sliceH1L F₀ F₁ x)]

/-- **A compact-error estimate passes from the trajectory operator to the strip operator.** If the
trajectory operator `T` of `A(s) = J (d/dt - S(s))` satisfies `‖u‖ ≤ C ‖T u‖ + ‖K u‖` with `K`
compact, then the realization `D` of `∂s + J (∂t - S(s, t))` on `W^{1,2}_F(ℝ × [0, 1], X)`
satisfies an estimate `‖x‖ ≤ C' ‖D x‖ + ‖K' x‖` with `K'` compact, namely with `C' = 2 C` and
`K' x = 2 K (sliceH1L x)`. -/
theorem exists_compact_estimate_jetOperator_comp_subtypeL {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℝ G] (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s)))
    {C : ℝ} {K : WeakDerivStep volume ⊤ 2 ((PathSobolev.valueL F₀ F₁).compLpL 2 μ₀) →L[ℝ] G}
    (hK : IsCompactOperator K)
    (hbound : ∀ u, ‖u‖ ≤ C *
      ‖WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL u‖ +
        ‖K u‖) :
    ∃ (C' : ℝ) (K' : H1 F₀ F₁ →L[ℝ] G), IsCompactOperator K' ∧
      ∀ x, ‖x‖ ≤ C' * ‖(jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL x‖ + ‖K' x‖ := by
  refine ⟨2 * C, (2 : ℝ) • K.comp (sliceH1L F₀ F₁), (hK.comp_clm (sliceH1L F₀ F₁)).smul (2 : ℝ),
    fun x ↦ ?_⟩
  rw [norm_jetOperator_comp_subtypeL_eq hMb hM hAL, smul_apply, ContinuousLinearMap.comp_apply,
    norm_smul, Real.norm_two]
  linarith [norm_le_two_mul_norm_sliceH1L x, hbound (sliceH1L F₀ F₁ x)]

/-- **A finite-dimensional kernel passes from the trajectory operator to the strip operator.** If
the trajectory operator of `A(s) = J (d/dt - S(s))` has finite-dimensional kernel and closed range,
the realization of `∂s + J (∂t - S(s, t))` on `W^{1,2}_F(ℝ × [0, 1], X)` has finite-dimensional
kernel. -/
theorem finiteDimensional_ker_jetOperator_comp_subtypeL_of_isClosed_range
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s)))
    [FiniteDimensional ℝ
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL).ker]
    (hT : IsClosed
      ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL).range :
        Set (Lp (Lp X 2 μ₁) 2 μ₀))) :
    FiniteDimensional ℝ ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).ker := by
  obtain ⟨C, P, hP, hbound⟩ := ContinuousLinearMap.exists_compact_estimate_of_isClosed_range _ hT
  obtain ⟨C', K', hK', hbound'⟩ :=
    exists_compact_estimate_jetOperator_comp_subtypeL hMb hM hAL hP hbound
  exact ContinuousLinearMap.finiteDimensional_ker_of_compact_estimate _ hK' hbound'

/-- **Closed range passes from the trajectory operator to the strip operator.** If the trajectory
operator of `A(s) = J (d/dt - S(s))` has finite-dimensional kernel and closed range, the
realization of `∂s + J (∂t - S(s, t))` on `W^{1,2}_F(ℝ × [0, 1], X)` has closed range. -/
theorem isClosed_range_jetOperator_comp_subtypeL_of_isClosed_range (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ (S s)))
    [FiniteDimensional ℝ
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL).ker]
    (hT : IsClosed
      ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL F₀ F₁) AL).range :
        Set (Lp (Lp X 2 μ₁) 2 μ₀))) :
    IsClosed (((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).range :
      Set (Lp X 2 stripMeasure)) := by
  obtain ⟨C, P, hP, hbound⟩ := ContinuousLinearMap.exists_compact_estimate_of_isClosed_range _ hT
  obtain ⟨C', K', hK', hbound'⟩ :=
    exists_compact_estimate_jetOperator_comp_subtypeL hMb hM hAL hP hbound
  exact ContinuousLinearMap.isClosed_range_of_compact_estimate _ hK' hbound'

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

end Banach

/-! ### Strips between nondegenerate chords -/

section Chord

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F₀ F₁ : Submodule ℝ X} {J : X →L[ℝ] X} {M : ℝ × ℝ → X × X × X →L[ℝ] X}

/-- **The strip operator between nondegenerate chords has finite-dimensional kernel.** Let `J` be
invertible and skew-adjoint, let `F₀` and `F₁` be isotropic for `⟪J ·, ·⟫`, and let `S(s)` be a
continuous path of coefficients converging to `J`-symmetric coefficients `S₋` and `S₊` at `∓∞`
whose boundary value problems are uniquely solvable. Then the realization of
`∂s + J (∂t - S(s, t))` on `W^{1,2}_F(ℝ × [0, 1], X)` has a finite-dimensional kernel. -/
theorem finiteDimensional_ker_jetOperator_comp_subtypeL_of_isInvertible [FiniteDimensional ℝ X]
    (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
    (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    {S : ℝ → Lp (X →L[ℝ] X) ∞ μ₁} (hS : Continuous S) {Sbot Stop : Lp (X →L[ℝ] X) ∞ μ₁}
    (hbot : Tendsto S atBot (nhds Sbot)) (htop : Tendsto S atTop (nhds Stop))
    (hSymmbot : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪Sbot t u, J v⟫ = ⟪J u, Sbot t v⟫)
    (hSymmtop : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪Stop t u, J v⟫ = ⟪J u, Stop t v⟫)
    (hBbot : (PathSobolev.boundaryValueOperator F₀ F₁ Sbot).IsInvertible)
    (hBtop : (PathSobolev.boundaryValueOperator F₀ F₁ Stop).IsInvertible)
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1)) :
    FiniteDimensional ℝ ((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).ker := by
  obtain ⟨AL, hAL⟩ := PathSobolev.exists_ae_eq_compLpL_comp_boundaryValueOperator (F₀ := F₀)
    (F₁ := F₁) J hS hbot htop
  have hT := PathSobolev.isFredholm_familyDomainTrajectoryOperator_valueL hJ hJinv hF₀ hF₁ hS hbot
    htop hSymmbot hSymmtop hBbot hBtop hAL
  have := hT.finite_ker
  exact finiteDimensional_ker_jetOperator_comp_subtypeL_of_isClosed_range hMb hM hAL
    hT.isClosed_range

/-- **The strip operator between nondegenerate chords has closed range.** Under the hypotheses of
`TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_comp_subtypeL_of_isInvertible`, the
realization of `∂s + J (∂t - S(s, t))` on `W^{1,2}_F(ℝ × [0, 1], X)` has closed range. -/
theorem isClosed_range_jetOperator_comp_subtypeL_of_isInvertible [FiniteDimensional ℝ X]
    (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
    (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    {S : ℝ → Lp (X →L[ℝ] X) ∞ μ₁} (hS : Continuous S) {Sbot Stop : Lp (X →L[ℝ] X) ∞ μ₁}
    (hbot : Tendsto S atBot (nhds Sbot)) (htop : Tendsto S atTop (nhds Stop))
    (hSymmbot : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪Sbot t u, J v⟫ = ⟪J u, Sbot t v⟫)
    (hSymmtop : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪Stop t u, J v⟫ = ⟪J u, Stop t v⟫)
    (hBbot : (PathSobolev.boundaryValueOperator F₀ F₁ Sbot).IsInvertible)
    (hBtop : (PathSobolev.boundaryValueOperator F₀ F₁ Stop).IsInvertible)
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1)) :
    IsClosed (((jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL).range :
      Set (Lp X 2 stripMeasure)) := by
  obtain ⟨AL, hAL⟩ := PathSobolev.exists_ae_eq_compLpL_comp_boundaryValueOperator (F₀ := F₀)
    (F₁ := F₁) J hS hbot htop
  have hT := PathSobolev.isFredholm_familyDomainTrajectoryOperator_valueL hJ hJinv hF₀ hF₁ hS hbot
    htop hSymmbot hSymmtop hBbot hBtop hAL
  have := hT.finite_ker
  exact isClosed_range_jetOperator_comp_subtypeL_of_isClosed_range hMb hM hAL hT.isClosed_range

/-- **The stationary strip operator over a nondegenerate chord is bounded below.** Let `J` be
invertible and skew-adjoint, let `F₀` and `F₁` be isotropic for `⟪J ·, ·⟫`, and let `S₀` be a
`J`-symmetric coefficient whose boundary value problem is uniquely solvable. Then the realization
`D` of `∂s + J (∂t - S₀(t))` on `W^{1,2}_F(ℝ × [0, 1], X)` satisfies `‖x‖ ≤ C ‖D x‖` for some
`C`. -/
theorem exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL_of_isInvertible [CompleteSpace X]
    (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
    (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    {S₀ : Lp (X →L[ℝ] X) ∞ μ₁} (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪S₀ t u, J v⟫ = ⟪J u, S₀ t v⟫)
    (hB : (PathSobolev.boundaryValueOperator F₀ F₁ S₀).IsInvertible)
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S₀ t v.1)) :
    ∃ C, ∀ x, ‖x‖ ≤ C * ‖(jetOperator 2 stripMeasure M).comp (H1 F₀ F₁).subtypeL x‖ := by
  set A₀ := (J.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator F₀ F₁ S₀)
  obtain ⟨e, he⟩ :=
    PathSobolev.isInvertible_domainTrajectoryOperator_valueL hJ hJinv hF₀ hF₁ hSymm hB
  have hAL := (memLp_top_const (μ := μ₀) A₀).coeFn_toLp
  have hT := WeakDerivStep.familyDomainTrajectoryOperator_of_ae_eq_const (p := 2)
    (PathSobolev.valueL F₀ F₁) hAL
  refine ⟨2 * ‖e.symm.toContinuousLinearMap‖,
    norm_le_two_mul_mul_norm_jetOperator_comp_subtypeL (S := fun _ ↦ S₀) hMb hM hAL fun u ↦ ?_⟩
  rw [hT, ← he]
  calc ‖u‖ = ‖e.symm.toContinuousLinearMap (e u)‖ := by simp
    _ ≤ _ := e.symm.toContinuousLinearMap.le_opNorm _

end Chord

end TauCeti.StripSobolev
