/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Sobolev
public import TauCeti.Analysis.Sobolev.Wkp.LinearIsometry
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Topology.Frontier

/-!
# The weak maximum principle for strong subsolutions in trace form

Let `Ω` be a bounded open subset of a finite-dimensional real inner product space `F` of
dimension `n`, and let `u ∈ W^{2,n}(Ω)` have a representative `ū` continuous on `closure Ω`. A
non-divergence-form operator `L u = tr (A ∘ D²u) + c u` with coefficients `A(x) : F → F` and
`c(x) ∈ ℝ` is written here without coordinates, as the trace of the composition of `A(x)` with the
weak Hessian `D²u(x)`; in an orthonormal basis it is `∑ᵢⱼ aʲⁱ ∂ᵢ∂ⱼu + c u`. This file proves the
**weak maximum principle** for strong subsolutions, `L u ≥ 0` almost everywhere: if `A(x)` is
positive definite, `⟪A(x) ξ, ξ⟫ > 0` for `ξ ≠ 0`, almost everywhere, then

* for `c = 0`, `ū ≤ m` on `Ω` whenever `ū ≤ m` on `frontier Ω`
  (`TauCeti.PDE.le_of_traceCLM_comp_iteratedGradient_nonneg_le_frontier`);
* for `c ≤ 0`, `ū ≤ m` on `Ω` whenever `ū ≤ m` on `frontier Ω` and `m ≥ 0`
  (`TauCeti.PDE.le_of_traceCLM_comp_iteratedGradient_add_mul_nonneg_le_frontier`).

Both principles hold under Gilbarg–Trudinger's weaker hypothesis
`u ∈ W^{2,n}_loc(Ω) ∩ C⁰(closure Ω)`: it suffices that every compact subset of `Ω` lie in an open
set `V` on which `ū` is the value of some `v ∈ W^{2,n}(V)` satisfying the differential inequality
there (`TauCeti.PDE.le_of_traceCLM_comp_iteratedGradient_nonneg_le_frontier_of_wkpLoc` and
`TauCeti.PDE.le_of_traceCLM_comp_iteratedGradient_add_mul_nonneg_le_frontier_of_wkpLoc`). This
form applies to strong solutions in `W^{2,p}(Ω)` with `p < n` that interior regularity places in
`W^{2,n}` away from the boundary.

For uniformly elliptic `A`, `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫`, the principle is quantitative: this is the
**Aleksandrov–Bakelman–Pucci estimate** in trace form. If `f ≤ tr (A ∘ D²u)` almost everywhere on
`Ω` and `ū ≤ m` on `frontier Ω`, then `ū ≤ m + diam Ω / (n λ |B(0, 1)|^{1/n}) ‖f⁻‖_{Lⁿ(Ω)}` on `Ω`
(`TauCeti.PDE.le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient`). The same holds
for `f ≤ tr (A ∘ D²u) + c u` with `c ≤ 0`, when `m ≥ 0`
(`TauCeti.PDE.le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_mul`). The
constant depends on the coefficients only through `λ`, which is what a priori estimates uniform in
the coefficients need.

The coefficients need no regularity, not even measurability, and `A(x)` need not be symmetric.
This is the uniqueness input for strong solutions of the Dirichlet problem: two solutions in
`W^{2,n}(Ω)` with the same continuous boundary values agree. The sign condition `c ≤ 0` cannot be
dropped: `u = sin x` on `(0, π)` solves `u'' + u = 0`, vanishes on the boundary and is positive
inside.

The same conclusions hold for operators with a drift, `L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`, when
`ū` is moreover `C¹` in `Ω` and `|b| / D*` lies in `Lⁿ(Ω)`, where `D* = (det S)^{1/n}` for the
symmetric part `S = (A + A†) / 2` of `A`
(`TauCeti.PDE.le_of_traceCLM_comp_iteratedGradient_add_inner_nonneg_le_frontier` and
`TauCeti.PDE.le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_nonneg_le_frontier`). This is
the hypothesis of Gilbarg–Trudinger, Theorem 9.1. Every `u ∈ W^{2,p}(Ω)` with `p > n` has a `C¹`
representative by Morrey's embedding, so the drift form applies to the strong solutions of
`W^{2,p}` Dirichlet problems with bounded drift. It also holds for `u ∈ W^{2,n}_loc(Ω)`, with `ū`
continuous on `closure Ω` and `C¹` in `Ω`
(`TauCeti.PDE.le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_nonneg_le_frontier_of_wkpLoc`),
which covers strong solutions in `W^{2,p}(Ω)` with `p ≤ n` that interior regularity places in
`W^{2,q}`, `q > n`, away from the boundary. A bounded drift `b` satisfies the integrability
hypothesis whenever `A` is uniformly elliptic, since then `det S ≥ λⁿ`
(`TauCeti.PDE.setLIntegral_ofReal_norm_pow_div_det_ne_top`).

With a bounded drift the principle is quantitative as well: this is the
**Aleksandrov–Bakelman–Pucci estimate with a drift**. Let `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` and `‖b(x)‖ ≤ β`
almost everywhere, with `ū` continuous on `closure Ω` and `C¹` in `Ω`. If
`f ≤ tr (A ∘ D²u) + ⟪b, ∇u⟫` almost everywhere on `Ω` and `ū ≤ m` on `frontier Ω`, then
`ū ≤ m + 2^{K + 1} diam Ω / λ ‖f⁻‖_{Lⁿ(Ω)}` on `Ω`, where
`K = 2 ((1 + β |Ω|^{1/n} / λ) / n)ⁿ / |B(0, 1)|`
(`TauCeti.PDE.le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_inner`; the
constant `2^{K + 1} diam Ω / λ` is `TauCeti.PDE.abpDriftConst`). The same
holds for `f ≤ tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u` with `c ≤ 0`, when `m ≥ 0`
(`TauCeti.PDE.le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_inner_add_mul`).
The constant depends on the coefficients only through `λ` and `β`, and on `Ω` only through its
diameter and its measure.

## The argument

The case `c = 0` is the Aleksandrov–Bakelman–Pucci estimate
`TauCeti.PDE.le_add_mul_eLpNorm_negPart_div_det_rpow_of_wkp` with right-hand side `0`, after
transporting `u` to `EuclideanSpace ℝ (Fin n)` along the coordinate isometry of an orthonormal
basis `(bᵢ)` (`TauCeti.Wkp.compLinearIsometryEquiv`). There the coefficient matrix is that of the
symmetric part `S = (A + A†) / 2` of `A` in this basis, which is positive definite. Since the weak
Hessian is self-adjoint almost everywhere (`TauCeti.Wkp.adjoint_iteratedGradient_one_ae_eq`),
`∑ᵢⱼ ⟪bᵢ, S bⱼ⟫ ⟪bᵢ, D²u bⱼ⟫ = tr (S ∘ D²u) = tr (A ∘ D²u)`.

For `c ≤ 0`, apply the case `c = 0` on the open set `{x ∈ Ω | ū x > m}`, where `ū > 0` and hence
`tr (A ∘ D²u) ≥ -c ū ≥ 0`, and whose frontier points satisfy `ū ≤ m`.

For the quantitative estimate, the Aleksandrov measure estimate
(`TauCeti.PDE.addHaar_ball_le_lintegral_abs_det_iteratedGradient`) bounds
`|B(0, (ū x - m) / diam Ω)|` by the integral of `|det D²u|` over the upper contact set, where `-D²u`
is positive. There the pointwise bound
(`TauCeti.PDE.abs_det_le_negPart_div_finrank_pow_div_det_symmPart`) and `det S ≥ λⁿ` give
`|det D²u| ≤ (f⁻ / (n λ))ⁿ`, so `|B(0, 1)| ((ū x - m) / diam Ω)ⁿ ≤ (‖f⁻‖_{Lⁿ} / (n λ))ⁿ`. A
zeroth-order term `c ≤ 0` is handled on the same superlevel set as above.

For `u ∈ W^{2,n}_loc(Ω)`, suppose that `ū x > m` and pick `m < m' < ū x`. The open set
`S = {y ∈ Ω | ū y > m'}` contains `x`, and its closure is a compact subset of `Ω`, since `ū ≤ m` on
`frontier Ω`. So `u ∈ W^{2,n}(S)`, and the `W^{2,n}` principle on `S`, whose frontier points satisfy
`ū ≤ m'`, gives `ū x ≤ m'`, which is absurd.

With a drift, suppose that `ū x > m` and let `R = (ū x - m) / diam Ω`. For `0 < r ≤ R` the
Aleksandrov measure estimate restricted to slopes of norm at most `r`
(`TauCeti.PDE.addHaar_ball_le_lintegral_abs_det_iteratedGradient_of_le`) bounds `|B(0, r)|` by the
integral of `|det D²u|` over the contact points whose supporting slope has norm at most `r`. Since
`ū` is differentiable, that slope is `∇ū`, which is the weak gradient almost everywhere. There
`tr (A ∘ D²u) ≥ -⟪b, ∇u⟫ ≥ -|b| r`, so the pointwise bound
(`TauCeti.PDE.abs_det_le_negPart_div_finrank_pow_div_det_symmPart`) gives
`|det D²u| ≤ (r / n)ⁿ |b|ⁿ / det S`, and it gives `0` where `∇u = 0`. Hence
`|B(0, 1)| ≤ n⁻ⁿ ∫ |b|ⁿ / det S` over the points where `0 < |∇u| ≤ r`. As `r → 0` these sets
decrease to the empty set, so the right side tends to `0`, which is absurd. In `W^{2,n}_loc`, the
superlevel-set reduction above applies to the drift form as well, since `|b|ⁿ / det S` is integrable
on every subset of `Ω`.

For the estimate with a drift, the same restricted measure estimate and pointwise bound give, for
`r ≤ R`, `|B(0, r)| ≤ ∫ ((f⁻ + β |∇u|) / (n λ))ⁿ` over the points of `Ω` where `|∇u| ≤ r`.
Gilbarg–Trudinger integrate the gradient image against a weight; here the radii are dyadic instead.
Let `μ = ‖f⁻‖_{Lⁿ} / λ` and suppose that `2ᴺ μ ≤ R`. Adding the estimates at the radii `2ᵏ μ`,
`k < N`, with the weights `(2ᵏ μ)⁻ⁿ` gives `N |B(0, 1)|` on the left. On the right, at a point where
`|∇u| = g`, only the radii `2ᵏ μ ≥ max g μ` contribute, and their weights form a geometric series,
so the integrand is at most `2 ((f⁻ / μ + β) / (n λ))ⁿ` whatever `N` is. Its integral is at most
`2 ((1 + β |Ω|^{1/n} / λ) / n)ⁿ` by Minkowski's inequality, so `N ≤ K`. Hence `R < 2^{K + 1} μ`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 9.1 and Lemma 9.3.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace

namespace TauCeti

namespace PDE

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ū : F → ℝ} {A : F → F →L[ℝ] F} {m : ℝ}

/-- **The weak maximum principle for strong subsolutions** (Gilbarg–Trudinger, Theorem 9.1 with
`b = 0`, `c = 0` and `f = 0`). Let `Ω` be a bounded open subset of a real inner product space of
dimension `n`, let `u ∈ W^{2,n}(Ω)` have a representative `ū` continuous on `closure Ω`, and let
`A(x)` be positive definite, `⟪A(x) ξ, ξ⟫ > 0` for `ξ ≠ 0`, for almost every `x ∈ Ω`. If
`tr (A ∘ D²u) ≥ 0` almost everywhere on `Ω` and `ū ≤ m` on `frontier Ω`, then `ū ≤ m` on `Ω`. -/
theorem le_of_traceCLM_comp_iteratedGradient_nonneg_le_frontier
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫)
    (hL : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x))
    (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) : ū x ≤ m := by
  -- Transport everything to `ℝⁿ` along the coordinates `e` of an orthonormal basis `b`.
  set b := stdOrthonormalBasis ℝ F
  set e := b.repr
  let Ω' : Opens (EuclideanSpace ℝ (Fin (finrank ℝ F))) :=
    ⟨e.symm ⁻¹' Ω, Ω.isOpen.preimage e.symm.continuous⟩
  have hUW : (Ω' : Set (EuclideanSpace ℝ (Fin (finrank ℝ F)))) = e.symm ⁻¹' Ω := rfl
  have he : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have he' := (he.restrict_preimage Ω.isOpen.measurableSet).quasiMeasurePreserving
  set u' := Wkp.compLinearIsometryEquiv he hUW 2 u
  set a : EuclideanSpace ℝ (Fin (finrank ℝ F)) →
      Matrix (Fin (finrank ℝ F)) (Fin (finrank ℝ F)) ℝ := fun y =>
    LinearMap.toMatrix b.toBasis b.toBasis
      (((2⁻¹ : ℝ) • (A (e.symm y) + (A (e.symm y)).adjoint) : F →L[ℝ] F) : F →ₗ[ℝ] F)
  have hsub : ∀ {P : EuclideanSpace ℝ (Fin (finrank ℝ F)) → Prop},
      (∀ᵐ y ∂volume.restrict (Ω' : Set _), P y) →
        ∀ᵐ y ∂volume.restrict (upperContactSet (ū ∘ e.symm) Ω'), P y := fun h =>
    ae_restrict_of_ae_restrict_of_subset (fun _ hy => (mem_upperContactSet.1 hy).1) h
  have hclosure : closure (Ω' : Set (EuclideanSpace ℝ (Fin (finrank ℝ F)))) =
      e.symm ⁻¹' closure Ω := (e.symm.toHomeomorph.preimage_closure _).symm
  have hfrontier : frontier (Ω' : Set (EuclideanSpace ℝ (Fin (finrank ℝ F)))) =
      e.symm ⁻¹' frontier Ω := (e.symm.toHomeomorph.preimage_frontier _).symm
  have key := le_add_mul_eLpNorm_negPart_div_det_rpow_of_wkp (Ω := Ω') (f := 0) (a := a)
    (m := m) (x := e x)
    (by rw [hUW, ← e.image_eq_preimage_symm]; exact e.lipschitzWith.isBounded_image hΩb)
    (by simpa using hp) u'
    (by rw [hclosure]; exact hcont.comp e.symm.continuous.continuousOn fun y hy => hy)
    ((Wkp.value_compLinearIsometryEquiv_ae he hUW 2 u).trans (he'.ae_eq_comp hū))
    (hsub (he'.ae (hA.mono fun y hy => ContinuousLinearMap.posDef_toMatrix_symmPart hy b)))
    (hsub ?_) (by simp) (fun z hz => hm _ (by rwa [hfrontier] at hz))
    (by
      rw [← SetLike.mem_coe, hUW, mem_preimage, LinearIsometryEquiv.symm_apply_apply]
      exact hx)
  · simpa using key
  -- The principal part in coordinates is `tr (A ∘ D²u) ≥ 0`.
  filter_upwards [he'.ae hL, he'.ae (Wkp.adjoint_iteratedGradient_one_ae_eq u),
    Wkp.iteratedGradient_compLinearIsometryEquiv_ae he hUW 1 u] with y hy hsym hD
  rw [Pi.zero_apply, hD]
  refine hy.trans_eq
    ((ContinuousLinearMap.sum_toMatrix_symmPart_mul_repr _ _ hsym b).symm.trans ?_)
  -- In coordinates the weak Hessian of `u'` is `e ∘ D²u ∘ e⁻¹`, with columns `e (D²u bⱼ)`.
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [LinearIsometryEquiv.iteratedGradientCongr_symm_succ_apply e.symm 0]
  congr 1
  rw [LinearIsometryEquiv.iteratedGradientCongr_zero, LinearIsometryEquiv.symm_symm]
  -- The composite `e ∘ D²u ∘ e⁻¹` applied to `eⱼ` unfolds to `e (D²u (e⁻¹ eⱼ))`.
  exact congrArg (fun v => (b.repr (Wkp.iteratedGradient 1 u (e.symm y) v)).ofLp i)
    (b.repr_symm_single j).symm

/-- The reduction of the weak maximum principles with `c ≤ 0` to `c = 0`: if `ū x > m ≥ 0` at
`x ∈ Ω`, then `x` lies in the open set `V = {y ∈ Ω | m < ū y} ⊆ Ω`, on whose frontier `ū ≤ m`, and
`c u ≤ 0` almost everywhere on `V`. -/
private theorem exists_le_and_mem_and_le_frontier_and_mul_value_nonpos
    (hcont : ContinuousOn ū (closure Ω)) {u : Wkp volume Ω p 2}
    (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū) {c : F → ℝ}
    (hc : ∀ᵐ x ∂volume.restrict Ω, c x ≤ 0) (hm0 : 0 ≤ m)
    (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) (hxm : m < ū x) :
    ∃ V : Opens F, V ≤ Ω ∧ x ∈ V ∧ (∀ z ∈ frontier (V : Set F), ū z ≤ m) ∧
      ∀ᵐ y ∂volume.restrict (V : Set F), c y * Wkp.value 2 u y ≤ 0 := by
  let V : Opens F := ⟨Ω ∩ ū ⁻¹' Ioi m,
    (hcont.mono subset_closure).isOpen_inter_preimage Ω.isOpen isOpen_Ioi⟩
  have hVΩ : V ≤ Ω := fun _ hy => hy.1
  refine ⟨V, hVΩ, ⟨hx, hxm⟩,
    fun z hz => le_of_mem_frontier_inter_preimage_Ioi Ω.isOpen (hcont.mono subset_closure) hm hz,
    ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hVΩ hc,
    ae_restrict_of_ae_restrict_of_subset hVΩ hū, ae_restrict_mem V.isOpen.measurableSet]
    with y hcy hūy hyV
  rw [hūy]
  exact mul_nonpos_of_nonpos_of_nonneg hcy (hm0.trans hyV.2.le)

/-- **The weak maximum principle for strong subsolutions with a zeroth-order term**
(Gilbarg–Trudinger, Theorem 9.1 with `b = 0` and `f = 0`). Let `Ω` be a bounded open subset of a
real inner product space of dimension `n`, let `u ∈ W^{2,n}(Ω)` have a representative `ū`
continuous on `closure Ω`, let `A(x)` be positive definite, `⟪A(x) ξ, ξ⟫ > 0` for `ξ ≠ 0`, and let
`c(x) ≤ 0`, for almost every `x ∈ Ω`. If `tr (A ∘ D²u) + c u ≥ 0` almost everywhere on `Ω` and
`ū ≤ m` on `frontier Ω` with `m ≥ 0`, then `ū ≤ m` on `Ω`. -/
theorem le_of_traceCLM_comp_iteratedGradient_add_mul_nonneg_le_frontier
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫) {c : F → ℝ}
    (hc : ∀ᵐ x ∂volume.restrict Ω, c x ≤ 0)
    (hL : ∀ᵐ x ∂volume.restrict Ω,
      0 ≤ traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x) + c x * Wkp.value 2 u x)
    (hm0 : 0 ≤ m) (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) : ū x ≤ m := by
  by_contra! hxm
  -- Apply the case `c = 0` on `V = {y ∈ Ω | m < ū y}`, where `c u ≤ 0`.
  obtain ⟨V, hVΩ, hxV, hVm, hcV⟩ :=
    exists_le_and_mem_and_le_frontier_and_mul_value_nonpos hcont hū hc hm0 hm hx hxm
  have hVsub {P : F → Prop} (h : ∀ᵐ y ∂volume.restrict Ω, P y) :
      ∀ᵐ y ∂volume.restrict (V : Set F), P y :=
    ae_restrict_of_ae_restrict_of_subset hVΩ h
  refine (le_of_traceCLM_comp_iteratedGradient_nonneg_le_frontier (hΩb.subset hVΩ) hp
    (Wkp.restrictL hVΩ 2 u) (hcont.mono (closure_mono hVΩ))
    ((Wkp.value_restrictL_ae hVΩ 2 u).trans (hVsub hū)) (hVsub hA) ?_ hVm hxV).not_gt hxm
  filter_upwards [hVsub hL, hcV, Wkp.iteratedGradient_restrictL_ae hVΩ 1 u] with y hy hcy hD
  rw [hD]
  linarith

/-- The superlevel-set reduction of the `W^{2,n}_loc` maximum principles below. Suppose that every
compact `K ⊆ Ω` lies in an open set `V` on which `ū` is the value of some `v ∈ W^{2,n}(V)` with
`P V v`. If `ū ≤ m'` on every open `S ⊆ Ω` with `ū ≤ m'` on `frontier S`, for every `m' ≥ m` and
every such `V ⊇ S` and `v`, then `ū ≤ m` on `frontier Ω` gives `ū ≤ m` on `Ω`. -/
private theorem le_of_forall_le_of_frontier_le_of_wkpLoc
    {P : (V : Opens F) → Wkp volume V p 2 → Prop}
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hcont : ContinuousOn ū (closure Ω))
    (hloc : ∀ K ⊆ (Ω : Set F), IsCompact K → ∃ (V : Opens F) (v : Wkp volume V p 2), K ⊆ V ∧
      (Wkp.value 2 v : F → ℝ) =ᵐ[volume.restrict V] ū ∧ P V v)
    (h : ∀ (S V : Opens F) (v : Wkp volume V p 2) (m' : ℝ), m ≤ m' → (S : Set F) ⊆ Ω →
      (hSV : S ≤ V) → (Wkp.value 2 v : F → ℝ) =ᵐ[volume.restrict V] ū → P V v →
      (∀ z ∈ frontier (S : Set F), ū z ≤ m') → ∀ y ∈ S, ū y ≤ m')
    (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) : ū x ≤ m := by
  by_contra! hxm
  -- Apply `h` on the superlevel set `S = {y ∈ Ω | m' < ū y}`, `m' = (m + ū x) / 2`, which has
  -- compact closure in `Ω`.
  have hm' : m < (m + ū x) / 2 := by linarith
  have hm'x : (m + ū x) / 2 < ū x := by linarith
  obtain ⟨S₀, hSo, hSΩ, hSsub, hxS, -, hSm⟩ := exists_isOpen_subset_pos_forall_frontier_le Ω.isOpen
    continuousOn_const hcont (fun z hz => (hm z hz).trans_lt hm') hx hm'x
  obtain ⟨V, v, hSV, hv, hP⟩ := hloc _ hSsub (hΩb.subset hSΩ).isCompact_closure
  exact (h ⟨S₀, hSo⟩ V v _ hm'.le hSΩ (fun y hy => hSV (subset_closure hy)) hv hP hSm x
    hxS).not_gt hm'x

/-- **The weak maximum principle for strong subsolutions in `W^{2,n}_loc`** (Gilbarg–Trudinger,
Theorem 9.1 with `b = 0`, `c = 0` and `f = 0`, for `u ∈ W^{2,n}_loc(Ω) ∩ C⁰(closure Ω)`). Let `Ω`
be a bounded open subset of a real inner product space of dimension `n`, let `ū` be continuous on
`closure Ω`, and let `A(x)` be positive definite, `⟪A(x) ξ, ξ⟫ > 0` for `ξ ≠ 0`, for almost every
`x ∈ Ω`. Suppose that every compact `K ⊆ Ω` lies in an open set `V` on which `ū` is the value of
some `v ∈ W^{2,n}(V)` with `tr (A ∘ D²v) ≥ 0` almost everywhere on `V`. If `ū ≤ m` on
`frontier Ω`, then `ū ≤ m` on `Ω`. -/
theorem le_of_traceCLM_comp_iteratedGradient_nonneg_le_frontier_of_wkpLoc
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F)
    (hcont : ContinuousOn ū (closure Ω))
    (hloc : ∀ K ⊆ (Ω : Set F), IsCompact K → ∃ (V : Opens F) (v : Wkp volume V p 2), K ⊆ V ∧
      (Wkp.value 2 v : F → ℝ) =ᵐ[volume.restrict V] ū ∧
      ∀ᵐ y ∂volume.restrict (V : Set F), 0 ≤ traceCLM ℝ F (A y ∘L Wkp.iteratedGradient 1 v y))
    (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫)
    (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) : ū x ≤ m := by
  -- Apply the `W^{2,n}` principle to the restriction of `v` to each superlevel set `S`.
  refine le_of_forall_le_of_frontier_le_of_wkpLoc hΩb hcont hloc
    (fun S V v m' _ hSΩ hSV hv hL hSm y hy => ?_) hm hx
  refine le_of_traceCLM_comp_iteratedGradient_nonneg_le_frontier (hΩb.subset hSΩ) hp
    (Wkp.restrictL hSV 2 v) (hcont.mono (closure_mono hSΩ))
    ((Wkp.value_restrictL_ae hSV 2 v).trans (ae_restrict_of_ae_restrict_of_subset hSV hv))
    (ae_restrict_of_ae_restrict_of_subset hSΩ hA) ?_ hSm hy
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSV hL,
    Wkp.iteratedGradient_restrictL_ae hSV 1 v] with y hy hD
  rwa [hD]

/-- **The weak maximum principle for strong subsolutions in `W^{2,n}_loc` with a zeroth-order
term** (Gilbarg–Trudinger, Theorem 9.1 with `b = 0` and `f = 0`, for
`u ∈ W^{2,n}_loc(Ω) ∩ C⁰(closure Ω)`). Let `Ω` be a bounded open subset of a real inner product
space of dimension `n`, let `ū` be continuous on `closure Ω`, let `A(x)` be positive definite and
`c(x) ≤ 0` for almost every `x ∈ Ω`. Suppose that every compact `K ⊆ Ω` lies in an open set `V` on
which `ū` is the value of some `v ∈ W^{2,n}(V)` with `tr (A ∘ D²v) + c v ≥ 0` almost everywhere on
`V`. If `ū ≤ m` on `frontier Ω` with `m ≥ 0`, then `ū ≤ m` on `Ω`. -/
theorem le_of_traceCLM_comp_iteratedGradient_add_mul_nonneg_le_frontier_of_wkpLoc
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F)
    (hcont : ContinuousOn ū (closure Ω)) {c : F → ℝ}
    (hloc : ∀ K ⊆ (Ω : Set F), IsCompact K → ∃ (V : Opens F) (v : Wkp volume V p 2), K ⊆ V ∧
      (Wkp.value 2 v : F → ℝ) =ᵐ[volume.restrict V] ū ∧
      ∀ᵐ y ∂volume.restrict (V : Set F),
        0 ≤ traceCLM ℝ F (A y ∘L Wkp.iteratedGradient 1 v y) + c y * Wkp.value 2 v y)
    (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫)
    (hc : ∀ᵐ x ∂volume.restrict Ω, c x ≤ 0)
    (hm0 : 0 ≤ m) (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) : ū x ≤ m := by
  -- Apply the `W^{2,n}` principle to the restriction of `v` to each superlevel set `S`.
  refine le_of_forall_le_of_frontier_le_of_wkpLoc hΩb hcont hloc
    (fun S V v m' hm' hSΩ hSV hv hL hSm y hy => ?_) hm hx
  refine le_of_traceCLM_comp_iteratedGradient_add_mul_nonneg_le_frontier (hΩb.subset hSΩ) hp
    (Wkp.restrictL hSV 2 v) (hcont.mono (closure_mono hSΩ))
    ((Wkp.value_restrictL_ae hSV 2 v).trans (ae_restrict_of_ae_restrict_of_subset hSV hv))
    (ae_restrict_of_ae_restrict_of_subset hSΩ hA) (ae_restrict_of_ae_restrict_of_subset hSΩ hc)
    ?_ (hm0.trans hm') hSm hy
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSV hL,
    Wkp.iteratedGradient_restrictL_ae hSV 1 v, Wkp.value_restrictL_ae hSV 2 v] with y hy hD hval
  rwa [hD, hval]

section Drift

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The exponent `p = n` of the maximum principles is at least `1`, so the dimension `n` is
positive. -/
private theorem one_le_finrank_of_eq (hp : p = finrank ℝ F) : 1 ≤ finrank ℝ F := by
  have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  rw [hp] at h1
  exact_mod_cast h1

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The set where a strongly measurable `G` is nonzero with `‖G‖ ≤ r` is measurable. -/
private theorem measurableSet_setOf_ne_zero_and_norm_le {G : F → F} (hG : StronglyMeasurable G)
    (r : ℝ) : MeasurableSet {y | G y ≠ 0 ∧ ‖G y‖ ≤ r} :=
  (hG.measurable (measurableSet_singleton 0)).compl.inter
    (measurableSet_le hG.measurable.norm measurable_const)

omit [MeasurableSpace F] [BorelSpace F] in
/-- **The pointwise bound by the elliptic operator, without coordinates.** If `-T` is a positive
operator on a real inner product space of dimension `n`, `A` is positive definite and
`c ≤ tr (A ∘ T)`, then `|det T| ≤ (c⁻ / n)ⁿ / det S` for the symmetric part `S = (A + A†) / 2` of
`A`. This is `TauCeti.PDE.abs_det_le_negPart_div_card_pow_div_det` read in an orthonormal basis. -/
theorem abs_det_le_negPart_div_finrank_pow_div_det_symmPart {T A : F →L[ℝ] F}
    (hT : (-T).IsPositive) (hA : ∀ ξ, ξ ≠ 0 → 0 < ⟪A ξ, ξ⟫) {c : ℝ}
    (hc : c ≤ traceCLM ℝ F (A ∘L T)) :
    |T.det| ≤ (c⁻ / finrank ℝ F) ^ finrank ℝ F / ((2⁻¹ : ℝ) • (A + A.adjoint)).det := by
  set b := stdOrthonormalBasis ℝ F
  set e := b.repr
  have hTsa : T.adjoint = T := by
    have h := hT.isSelfAdjoint
    rwa [ContinuousLinearMap.isSelfAdjoint_iff', map_neg, neg_inj] at h
  -- `T` in the coordinates of `b`.
  set T' : EuclideanSpace ℝ (Fin (finrank ℝ F)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) :=
    e.toLinearEquiv.toLinearMap ∘ₗ (T : F →ₗ[ℝ] F) ∘ₗ e.symm.toLinearEquiv.toLinearMap
  have hT' : (-T').IsPositive := by
    have hadj : LinearMap.adjoint e.toLinearEquiv.toLinearMap =
        e.symm.toLinearEquiv.toLinearMap := by
      ext x
      exact congrArg (fun L : EuclideanSpace ℝ (Fin (finrank ℝ F)) →L[ℝ] F => L x)
        e.adjoint_eq_symm
    have h := hT.toLinearMap.conj_adjoint e.toLinearEquiv.toLinearMap
    rw [hadj] at h
    simpa [T', LinearMap.comp_neg, LinearMap.neg_comp] using h
  have hcol (j : Fin (finrank ℝ F)) : T' (EuclideanSpace.single j 1) = b.repr (T (b j)) := by
    simp [T', e, b.repr_symm_single]
  have key := abs_det_le_negPart_div_card_pow_div_det hT'
    (ContinuousLinearMap.posDef_toMatrix_symmPart hA b) (c := c) (by
      simpa only [hcol] using
        hc.trans_eq (ContinuousLinearMap.sum_toMatrix_symmPart_mul_repr A T hTsa b).symm)
  have hdet : LinearMap.det T' = T.det := LinearMap.det_conj (T : F →ₗ[ℝ] F) e.toLinearEquiv
  rw [hdet, LinearMap.det_toMatrix, Fintype.card_fin] at key
  exact key

omit [MeasurableSpace F] [BorelSpace F] in
/-- The pointwise bound with a drift: if `-T` is positive, `A` is positive definite,
`tr (A ∘ T) + ⟪b, v⟫ ≥ 0` and `‖v‖ ≤ r`, then `|det T| ≤ (r / n)ⁿ |b|ⁿ / det S` for the symmetric
part `S` of `A`. For `v = 0` this is `det T = 0`, the case `r = 0`. -/
private theorem abs_det_le_div_finrank_pow_mul_norm_pow_div_det {T A : F →L[ℝ] F}
    (hT : (-T).IsPositive) (hA : ∀ ξ, ξ ≠ 0 → 0 < ⟪A ξ, ξ⟫) {b v : F} {r : ℝ}
    (hL : 0 ≤ traceCLM ℝ F (A ∘L T) + ⟪b, v⟫) (hv : ‖v‖ ≤ r) :
    |T.det| ≤ (r / finrank ℝ F) ^ finrank ℝ F *
      (‖b‖ ^ finrank ℝ F / ((2⁻¹ : ℝ) • (A + A.adjoint)).det) := by
  refine (abs_det_le_negPart_div_finrank_pow_div_det_symmPart hT hA (c := -⟪b, v⟫)
    (by linarith)).trans ?_
  have hc : (-⟪b, v⟫)⁻ ≤ ‖b‖ * r := by
    rw [negPart_neg]
    exact (sup_le (le_abs_self _) (abs_nonneg _)).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
  calc ((-⟪b, v⟫)⁻ / finrank ℝ F) ^ finrank ℝ F / _ ≤
        (‖b‖ * r / finrank ℝ F) ^ finrank ℝ F / ((2⁻¹ : ℝ) • (A + A.adjoint)).det :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right hc (by positivity)) _)
          (ContinuousLinearMap.det_two_inv_smul_add_adjoint_pos hA).le
    _ = _ := by ring

omit [MeasurableSpace F] [BorelSpace F] in
/-- The integrand of the Aleksandrov measure estimate with a drift: under the hypotheses of
`abs_det_le_div_finrank_pow_mul_norm_pow_div_det` in positive dimension, `|det T|` is at most
`(r / n)ⁿ |b|ⁿ / det S` where `v ≠ 0`, and it vanishes where `v = 0`. -/
private theorem ofReal_abs_det_le_indicator {T A : F →L[ℝ] F} (hn : finrank ℝ F ≠ 0)
    (hT : (-T).IsPositive) (hA : ∀ ξ, ξ ≠ 0 → 0 < ⟪A ξ, ξ⟫) {b v : F} {r : ℝ}
    (hL : 0 ≤ traceCLM ℝ F (A ∘L T) + ⟪b, v⟫) (hv : ‖v‖ ≤ r) :
    ENNReal.ofReal |T.det| ≤ {w : F | w ≠ 0}.indicator (fun _ => ENNReal.ofReal
      ((r / finrank ℝ F) ^ finrank ℝ F *
        (‖b‖ ^ finrank ℝ F / ((2⁻¹ : ℝ) • (A + A.adjoint)).det))) v := by
  by_cases hv0 : v = 0
  · -- Without slope the determinant vanishes: this is the bound with `r = 0`.
    have h0 := abs_det_le_div_finrank_pow_mul_norm_pow_div_det hT hA hL (r := 0) (by simp [hv0])
    rw [zero_div, zero_pow hn, zero_mul, abs_nonpos_iff] at h0
    simp [h0]
  rw [indicator_of_mem hv0]
  exact ENNReal.ofReal_le_ofReal (abs_det_le_div_finrank_pow_mul_norm_pow_div_det hT hA hL hv)

omit [MeasurableSpace F] [BorelSpace F] in
/-- For `ū` differentiable on an open set `Ω`, the points of `Ω` at which `ū` is touched from above
on `Ω` by an affine function with slope in `closedBall 0 r` are the contact points with
`‖∇ū‖ ≤ r`: there the supporting slope is the gradient. -/
private theorem setOf_forall_le_add_inner_subset_upperContactSet_inter (hdiff : ContDiffOn ℝ 1 ū Ω)
    (r : ℝ) :
    {y | y ∈ Ω ∧ ∃ q ∈ Metric.closedBall (0 : F) r, ∀ z ∈ Ω, ū z ≤ ū y + ⟪q, z - y⟫} ⊆
      upperContactSet ū Ω ∩ ∇ ū ⁻¹' Metric.closedBall 0 r := fun y ⟨hyΩ, q, hq, hsupp⟩ => by
  have hqy : q = ∇ ū y := eq_gradient_of_forall_le (Ω.isOpen.mem_nhds hyΩ)
    ((hdiff.differentiableOn one_ne_zero y hyΩ).differentiableAt (Ω.isOpen.mem_nhds hyΩ)) hsupp
  refine ⟨mem_upperContactSet.2 ⟨hyΩ, q, hsupp⟩, ?_⟩
  rwa [mem_preimage, ← hqy]

open Metric in
/-- The contact-set step of the measure estimates, for one radius: under the hypotheses of
`TauCeti.PDE.addHaar_ball_le_lintegral_abs_det_iteratedGradient_of_le` with `ū` of class `C¹` on
`Ω`, if `g` bounds `|det D²u|` a.e. on `Ω` wherever `|∇u| ≤ r` and `-D²u` is positive, then
`|B(0, r)| ≤ ∫_Ω g`. -/
private theorem volume_ball_le_setLIntegral_of_ofReal_abs_det_le
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    (hdiff : ContDiffOn ℝ 1 ū Ω) (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω)
    {r : ℝ} (hr : r ≤ (ū x - m) / diam (Ω : Set F)) {g : F → ℝ≥0∞}
    (hg : ∀ᵐ y ∂volume.restrict Ω, ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y‖ ≤ r →
      (-(Wkp.iteratedGradient 1 u y : F →L[ℝ] F)).IsPositive →
      ENNReal.ofReal |(Wkp.iteratedGradient 1 u y : F →L[ℝ] F).det| ≤ g y) :
    volume (ball (0 : F) r) ≤ ∫⁻ y in Ω, g y := by
  set G : F → F := fun y => Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y
  -- The weak gradient is the classical gradient of the `C¹` representative.
  have hG : G =ᵐ[volume.restrict Ω] ∇ ū := by
    simpa only [iteratedGradientChain_zero] using
      Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 u) (f := ū)
        (by simpa using hdiff) (by simpa only [Wkp.value_succ] using hū)
  -- The contact points with slope of norm at most `r` lie in the measurable set `T`.
  set T := upperContactSet ū Ω ∩ ∇ ū ⁻¹' closedBall 0 r
  have hTm : MeasurableSet T :=
    (measurableSet_upperContactSet Ω.isOpen hdiff).inter
      (measurable_gradient ū measurableSet_closedBall)
  have hTΩ : T ⊆ Ω := fun y hy => upperContactSet_subset hy.1
  refine (addHaar_ball_le_lintegral_abs_det_iteratedGradient_of_le hΩb hp u hcont hū hm hx
    hr).trans (((lintegral_mono_set
      (setOf_forall_le_add_inner_subset_upperContactSet_inter hdiff r)).trans
      (lintegral_mono_ae ?_)).trans (lintegral_mono_set hTΩ))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hTΩ hg,
    ae_restrict_of_ae_restrict_of_subset hTΩ hG, ae_restrict_mem hTm] with y hgy hGy hyT
  by_cases hpos : (-(Wkp.iteratedGradient 1 u y : F →L[ℝ] F)).IsPositive
  · rw [indicator_of_mem hpos]
    refine hgy ?_ hpos
    have := hyT.2
    rwa [mem_preimage, mem_closedBall_zero_iff, ← hGy] at this
  · rw [indicator_of_notMem hpos]
    exact zero_le

open Metric in
/-- The measure estimate with a drift, for one radius: under the hypotheses of
`TauCeti.PDE.le_of_traceCLM_comp_iteratedGradient_add_inner_nonneg_le_frontier`, for
`0 ≤ r ≤ (ū x - m) / diam Ω`, `|B(0, r)| ≤ (r / n)ⁿ ∫ |b|ⁿ / det S` over the points of `Ω` where
`∇u ≠ 0` and `|∇u| ≤ r`. -/
private theorem volume_ball_le_ofReal_mul_setLIntegral_of_add_inner_nonneg
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    (hdiff : ContDiffOn ℝ 1 ū Ω)
    (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫) {b : F → F}
    (hL : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x) +
      ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫)
    (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ (ū x - m) / diam (Ω : Set F)) :
    volume (ball (0 : F) r) ≤ ENNReal.ofReal ((r / finrank ℝ F) ^ finrank ℝ F) *
      ∫⁻ y in {y | Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y ≠ 0 ∧
        ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y‖ ≤ r},
        ENNReal.ofReal (‖b y‖ ^ finrank ℝ F / ((2⁻¹ : ℝ) • (A y + (A y).adjoint)).det)
        ∂volume.restrict Ω := by
  have hn : finrank ℝ F ≠ 0 := Nat.one_le_iff_ne_zero.1 (one_le_finrank_of_eq hp)
  set G : F → F := fun y => Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y
  set D := {y | G y ≠ 0 ∧ ‖G y‖ ≤ r}
  set h : F → ℝ≥0∞ := fun y => ENNReal.ofReal ((r / finrank ℝ F) ^ finrank ℝ F *
    (‖b y‖ ^ finrank ℝ F / ((2⁻¹ : ℝ) • (A y + (A y).adjoint)).det))
  have hGm : StronglyMeasurable G := Lp.stronglyMeasurable _
  have hDm : MeasurableSet D := measurableSet_setOf_ne_zero_and_norm_le hGm r
  calc _ ≤ ∫⁻ y in Ω, D.indicator h y :=
        volume_ball_le_setLIntegral_of_ofReal_abs_det_le hΩb hp u hcont hū hdiff hm hx hr (by
          filter_upwards [hA, hL] with y hAy hLy hGr hpos
          refine (ofReal_abs_det_le_indicator hn hpos hAy hLy hGr).trans_eq ?_
          by_cases hG0 : G y = 0
          · rw [indicator_of_notMem fun h : G y ≠ 0 => h hG0,
              indicator_of_notMem fun hy : y ∈ D => hy.1 hG0]
          · rw [indicator_of_mem hG0, indicator_of_mem (⟨hG0, hGr⟩ : y ∈ D)])
    _ = ∫⁻ y in D, h y ∂volume.restrict Ω := lintegral_indicator hDm _
    _ = _ := by
        simp_rw [h, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (r / finrank ℝ F) ^ finrank ℝ F)]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

open Topology in
/-- Under a finite integral `∫_Ω g`, the integrals of `g` over the sets where `G ≠ 0` and
`‖G‖ ≤ R / (k + 1)` tend to `0`: these sets decrease to the empty set. -/
private theorem tendsto_setLIntegral_setOf_ne_zero_and_norm_le {G : F → F}
    (hG : StronglyMeasurable G) {g : F → ℝ≥0∞} (hg : ∫⁻ y in Ω, g y ≠ ∞) {R : ℝ} (hR : 0 ≤ R) :
    Filter.Tendsto (fun k : ℕ => ∫⁻ y in {y | G y ≠ 0 ∧ ‖G y‖ ≤ R / (k + 1)}, g y
      ∂volume.restrict Ω) Filter.atTop (𝓝 0) := by
  set D : ℕ → Set F := fun k => {y | G y ≠ 0 ∧ ‖G y‖ ≤ R / (k + 1)}
  set ν := (volume.restrict (Ω : Set F)).withDensity g
  have hν (s : Set F) : ν s = ∫⁻ y in s, g y ∂volume.restrict Ω := withDensity_apply' _ s
  have hanti : Antitone D := fun i j hij y hy =>
    ⟨hy.1, hy.2.trans (div_le_div_of_nonneg_left hR (by positivity) (by gcongr))⟩
  have hinter : ⋂ k, D k = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
    rw [mem_iInter] at hy
    have hlim : Filter.Tendsto (fun k : ℕ => R / (k + 1)) Filter.atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat R).comp (Filter.tendsto_add_atTop_nat 1)).congr
        fun k => by simp
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (norm_pos_iff.2 (hy 0).1))).exists
    exact (hy k).2.not_gt hk
  have hfin : ν (D 0) ≠ ∞ :=
    ne_top_of_le_ne_top (by rwa [hν, Measure.restrict_univ]) (measure_mono (subset_univ _))
  have h := tendsto_measure_iInter_atTop (s := D)
    (fun k => (measurableSet_setOf_ne_zero_and_norm_le hG _).nullMeasurableSet) hanti
    ⟨0, hfin⟩
  rw [hinter, measure_empty] at h
  simpa only [Function.comp_def, hν] using h

open Filter Metric Topology in
/-- **The weak maximum principle for strong subsolutions with a drift** (Gilbarg–Trudinger,
Theorem 9.1 with `c = 0` and `f = 0`, for `C¹` functions). Let `Ω` be a bounded open subset of a
real inner product space of dimension `n`, and let `u ∈ W^{2,n}(Ω)` have a representative `ū`
continuous on `closure Ω` and `C¹` in `Ω`. Let `A(x)` be positive definite,
`⟪A(x) ξ, ξ⟫ > 0` for `ξ ≠ 0`, for almost every `x ∈ Ω`, with symmetric part
`S(x) = (A(x) + A(x)†) / 2`, and let the drift `b` satisfy `∫_Ω |b|ⁿ / det S < ∞`, that is
`|b| / D* ∈ Lⁿ(Ω)` for `D* = (det S)^{1/n}`. If `tr (A ∘ D²u) + ⟪b, ∇u⟫ ≥ 0` almost everywhere on
`Ω` and `ū ≤ m` on `frontier Ω`, then `ū ≤ m` on `Ω`. -/
theorem le_of_traceCLM_comp_iteratedGradient_add_inner_nonneg_le_frontier
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    (hdiff : ContDiffOn ℝ 1 ū Ω)
    (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫) {b : F → F}
    (hb : ∫⁻ x in Ω, ENNReal.ofReal (‖b x‖ ^ finrank ℝ F /
      ((2⁻¹ : ℝ) • (A x + (A x).adjoint)).det) ≠ ∞)
    (hL : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x) +
      ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫)
    (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) : ū x ≤ m := by
  by_contra! hxm
  set n := finrank ℝ F
  have hn : 1 ≤ n := one_le_finrank_of_eq hp
  have : Nontrivial F := Module.nontrivial_of_finrank_pos hn
  set I : ℕ → ℝ≥0∞ := fun k => ∫⁻ y in {y | Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y ≠ 0 ∧
    ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y‖ ≤ (ū x - m) / diam (Ω : Set F) / (k + 1)},
    ENNReal.ofReal (‖b y‖ ^ n / ((2⁻¹ : ℝ) • (A y + (A y).adjoint)).det) ∂volume.restrict Ω
  -- Along `r k = R / (k + 1) → 0`, `R = (ū x - m) / diam Ω`, the integrals `I k` of `|b|ⁿ / det S`
  -- over `{∇u ≠ 0, |∇u| ≤ r k}` tend to `0`, while `|B(0, 1)| ≤ n⁻ⁿ I k` for every `k`.
  have hR : 0 < (ū x - m) / diam (Ω : Set F) := div_pos (sub_pos.2 hxm)
    (diam_pos (infinite_of_mem_nhds x (Ω.isOpen.mem_nhds hx)).nontrivial hΩb)
  have hlim : Tendsto I atTop (𝓝 0) :=
    tendsto_setLIntegral_setOf_ne_zero_and_norm_le (Lp.stronglyMeasurable _) hb hR.le
  have hV (k : ℕ) : volume (ball (0 : F) 1) ≤ ENNReal.ofReal ((1 / n) ^ n) * I k := by
    have hr0 : 0 < (ū x - m) / diam (Ω : Set F) / (k + 1) := by positivity
    set r := (ū x - m) / diam (Ω : Set F) / (k + 1)
    have h := volume_ball_le_ofReal_mul_setLIntegral_of_add_inner_nonneg hΩb hp u hcont hū hdiff
      hA hL hm hx hr0.le (div_le_self hR.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]))
    -- Rescale: `(r / n)ⁿ = rⁿ (1 / n)ⁿ` and `|B(0, r)| = rⁿ |B(0, 1)|`, then cancel `rⁿ`.
    have hpow : ENNReal.ofReal ((r / n) ^ n) =
        ENNReal.ofReal (r ^ n) * ENNReal.ofReal ((1 / n) ^ n) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      ring_nf
    rw [Measure.addHaar_ball _ _ hr0.le, hpow, mul_assoc] at h
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top).1 h
  have h0 : volume (ball (0 : F) 1) ≤ 0 := by
    have := ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.ofReal_ne_top (r := (1 / n) ^ n)))
    rw [mul_zero] at this
    exact ge_of_tendsto this (Eventually.of_forall hV)
  exact (measure_ball_pos volume (0 : F) one_pos).ne' (le_antisymm h0 zero_le)

/-- **The weak maximum principle for strong subsolutions with a drift and a zeroth-order term**
(Gilbarg–Trudinger, Theorem 9.1 with `f = 0`, for `C¹` functions). Let `Ω` be a bounded open subset
of a real inner product space of dimension `n`, and let `u ∈ W^{2,n}(Ω)` have a representative `ū`
continuous on `closure Ω` and `C¹` in `Ω`. Let `A(x)` be positive definite, `⟪A(x) ξ, ξ⟫ > 0` for
`ξ ≠ 0`, and `c(x) ≤ 0`, for almost every `x ∈ Ω`, and let the drift `b` satisfy
`∫_Ω |b|ⁿ / det S < ∞` for the symmetric part `S = (A + A†) / 2` of `A`. If
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u ≥ 0` almost everywhere on `Ω` and `ū ≤ m` on `frontier Ω` with
`m ≥ 0`, then `ū ≤ m` on `Ω`. -/
theorem le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_nonneg_le_frontier
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    (hdiff : ContDiffOn ℝ 1 ū Ω)
    (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫) {b : F → F}
    (hb : ∫⁻ x in Ω, ENNReal.ofReal (‖b x‖ ^ finrank ℝ F /
      ((2⁻¹ : ℝ) • (A x + (A x).adjoint)).det) ≠ ∞) {c : F → ℝ}
    (hc : ∀ᵐ x ∂volume.restrict Ω, c x ≤ 0)
    (hL : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x) +
      ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫ + c x * Wkp.value 2 u x)
    (hm0 : 0 ≤ m) (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) : ū x ≤ m := by
  by_contra! hxm
  -- Apply the case `c = 0` on `V = {y ∈ Ω | m < ū y}`, where `c u ≤ 0`.
  obtain ⟨V, hVΩ, hxV, hVm, hcV⟩ :=
    exists_le_and_mem_and_le_frontier_and_mul_value_nonpos hcont hū hc hm0 hm hx hxm
  have hVsub {P : F → Prop} (h : ∀ᵐ y ∂volume.restrict Ω, P y) :
      ∀ᵐ y ∂volume.restrict (V : Set F), P y :=
    ae_restrict_of_ae_restrict_of_subset hVΩ h
  have hgrad : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (Wkp.restrictL hVΩ 2 u)) =ᵐ[volume.restrict
      (V : Set F)] Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
    rw [Wkp.lowerOrder_restrictL]
    exact Wkp.iteratedGradient_restrictL_ae hVΩ 0 _
  refine (le_of_traceCLM_comp_iteratedGradient_add_inner_nonneg_le_frontier (hΩb.subset hVΩ) hp
    (Wkp.restrictL hVΩ 2 u) (hcont.mono (closure_mono hVΩ))
    ((Wkp.value_restrictL_ae hVΩ 2 u).trans (hVsub hū)) (hdiff.mono hVΩ) (hVsub hA)
    (ne_top_of_le_ne_top hb (lintegral_mono_set hVΩ)) ?_ hVm hxV).not_gt hxm
  filter_upwards [hVsub hL, hcV, Wkp.iteratedGradient_restrictL_ae hVΩ 1 u, hgrad]
    with y hy hcy hD hG
  rw [hD, hG]
  linarith

/-- **The weak maximum principle for strong subsolutions in `W^{2,n}_loc` with a drift and a
zeroth-order term** (Gilbarg–Trudinger, Theorem 9.1 with `f = 0`, for
`u ∈ W^{2,n}_loc(Ω) ∩ C⁰(closure Ω)` with a representative `C¹` in `Ω`). Let `Ω` be a bounded open
subset of a real inner product space of dimension `n`, let `ū` be continuous on `closure Ω` and
`C¹` in `Ω`, let `A(x)` be positive definite and `c(x) ≤ 0` for almost every `x ∈ Ω`, and let the
drift `b` satisfy `∫_Ω |b|ⁿ / det S < ∞` for the symmetric part `S = (A + A†) / 2` of `A`. Suppose
that every compact `K ⊆ Ω` lies in an open set `V` on which `ū` is the value of some
`v ∈ W^{2,n}(V)` with `tr (A ∘ D²v) + ⟪b, ∇v⟫ + c v ≥ 0` almost everywhere on `V`. If `ū ≤ m` on
`frontier Ω` with `m ≥ 0`, then `ū ≤ m` on `Ω`. -/
theorem le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_nonneg_le_frontier_of_wkpLoc
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F)
    (hcont : ContinuousOn ū (closure Ω)) (hdiff : ContDiffOn ℝ 1 ū Ω) {b : F → F} {c : F → ℝ}
    (hloc : ∀ K ⊆ (Ω : Set F), IsCompact K → ∃ (V : Opens F) (v : Wkp volume V p 2), K ⊆ V ∧
      (Wkp.value 2 v : F → ℝ) =ᵐ[volume.restrict V] ū ∧
      ∀ᵐ y ∂volume.restrict (V : Set F),
        0 ≤ traceCLM ℝ F (A y ∘L Wkp.iteratedGradient 1 v y) +
          ⟪b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫ + c y * Wkp.value 2 v y)
    (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫)
    (hb : ∫⁻ x in Ω, ENNReal.ofReal (‖b x‖ ^ finrank ℝ F /
      ((2⁻¹ : ℝ) • (A x + (A x).adjoint)).det) ≠ ∞)
    (hc : ∀ᵐ x ∂volume.restrict Ω, c x ≤ 0)
    (hm0 : 0 ≤ m) (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) : ū x ≤ m := by
  -- Apply the `W^{2,n}` principle to the restriction of `v` to each superlevel set `S`.
  refine le_of_forall_le_of_frontier_le_of_wkpLoc hΩb hcont hloc
    (fun S V v m' hm' hSΩ hSV hv hL hSm y hy => ?_) hm hx
  have hgrad : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (Wkp.restrictL hSV 2 v)) =ᵐ[volume.restrict
      (S : Set F)] Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) := by
    rw [Wkp.lowerOrder_restrictL]
    exact Wkp.iteratedGradient_restrictL_ae hSV 0 _
  refine le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_nonneg_le_frontier
    (hΩb.subset hSΩ) hp (Wkp.restrictL hSV 2 v) (hcont.mono (closure_mono hSΩ))
    ((Wkp.value_restrictL_ae hSV 2 v).trans (ae_restrict_of_ae_restrict_of_subset hSV hv))
    (hdiff.mono hSΩ) (ae_restrict_of_ae_restrict_of_subset hSΩ hA)
    (ne_top_of_le_ne_top hb (lintegral_mono_set hSΩ))
    (ae_restrict_of_ae_restrict_of_subset hSΩ hc) ?_ (hm0.trans hm') hSm hy
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSV hL,
    Wkp.iteratedGradient_restrictL_ae hSV 1 v, hgrad, Wkp.value_restrictL_ae hSV 2 v]
    with y hy hD hG hval
  rwa [hD, hG, hval]

omit [BorelSpace F] in
/-- **Bounded drifts satisfy the integrability hypothesis of the drift maximum principles.** If
`λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` for every `ξ`, `λ > 0`, and `‖b(x)‖ ≤ β` for almost every `x` in a set `s` of
finite measure, then `∫_s |b|ⁿ / det S < ∞` for the symmetric part `S = (A + A†) / 2` of `A`, since
`det S ≥ λⁿ`. -/
theorem setLIntegral_ofReal_norm_pow_div_det_ne_top {μ : Measure F} {s : Set F} (hs : μ s ≠ ∞)
    {lam : ℝ} (hlam : 0 < lam) (hell : ∀ᵐ x ∂μ.restrict s, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    {b : F → F} {β : ℝ} (hbβ : ∀ᵐ x ∂μ.restrict s, ‖b x‖ ≤ β) :
    ∫⁻ x in s, ENNReal.ofReal (‖b x‖ ^ finrank ℝ F /
      ((2⁻¹ : ℝ) • (A x + (A x).adjoint)).det) ∂μ ≠ ∞ := by
  -- `|b|ⁿ / det S ≤ βⁿ / λⁿ` almost everywhere on `s`.
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae (g := fun _ =>
    ENNReal.ofReal (β ^ finrank ℝ F / lam ^ finrank ℝ F)) ?_)
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs
  filter_upwards [hbβ, hell] with x hx hxA
  have hdet := ContinuousLinearMap.pow_finrank_le_det_two_inv_smul_add_adjoint hlam.le hxA
  exact ENNReal.ofReal_le_ofReal (div_le_div₀ (pow_nonneg ((norm_nonneg _).trans hx) _)
    (pow_le_pow_left₀ (norm_nonneg _) hx _) (pow_pos hlam _) hdet)

end Drift

section Estimate

open Metric

omit [MeasurableSpace F] [BorelSpace F] in
/-- The pointwise bound with a bounded drift: if `-T` is positive, `λ ‖ξ‖² ≤ ⟪A ξ, ξ⟫` with
`λ > 0`, `‖b‖ ≤ β` and `c ≤ tr (A ∘ T) + ⟪b, v⟫`, then `|det T| ≤ ((c⁻ + β ‖v‖) / (n λ))ⁿ`. -/
private theorem abs_det_le_negPart_add_mul_norm_div_pow {T A : F →L[ℝ] F}
    (hT : (-T).IsPositive) {lam : ℝ} (hlam : 0 < lam) (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫)
    {b v : F} {β c : ℝ} (hb : ‖b‖ ≤ β) (hc : c ≤ traceCLM ℝ F (A ∘L T) + ⟪b, v⟫) :
    |T.det| ≤ ((c⁻ + β * ‖v‖) / (finrank ℝ F * lam)) ^ finrank ℝ F := by
  have hbv : |⟪b, v⟫| ≤ β * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hneg : (c - ⟪b, v⟫)⁻ ≤ c⁻ + β * ‖v‖ := by
    rw [negPart_def]
    exact sup_le (by linarith [neg_le_negPart c, le_abs_self ⟪b, v⟫])
      (by linarith [negPart_nonneg c, abs_nonneg ⟪b, v⟫])
  refine (abs_det_le_negPart_div_finrank_pow_div_det_symmPart hT
    (fun ξ hξ => (mul_pos hlam (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le (hA ξ))
    (c := c - ⟪b, v⟫) (by linarith)).trans ?_
  calc _ ≤ ((c - ⟪b, v⟫)⁻ / finrank ℝ F) ^ finrank ℝ F / lam ^ finrank ℝ F :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hlam _)
          (ContinuousLinearMap.pow_finrank_le_det_two_inv_smul_add_adjoint hlam.le hA)
    _ ≤ ((c⁻ + β * ‖v‖) / finrank ℝ F) ^ finrank ℝ F / lam ^ finrank ℝ F := by
        gcongr
    _ = _ := by rw [← div_pow, div_div]

/-- The measure step of the Aleksandrov–Bakelman–Pucci estimate for uniformly elliptic operators:
if `λ ‖ξ‖² ≤ ⟪A ξ, ξ⟫`, `f ≤ tr (A ∘ D²u)` almost everywhere on `Ω` and `ū ≤ m` on
`frontier Ω`, then `|B(0, (ū x - m) / diam Ω)| ≤ ∫_Ω (f⁻ / (n λ))ⁿ = (‖f⁻‖_{Lⁿ(Ω)} / (n λ))ⁿ`. -/
private theorem volume_ball_le_ofReal_eLpNorm_negPart_div_pow
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    {lam : ℝ} (hlam : 0 < lam) (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    {f : F → ℝ} (hf : eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω) ≠ ∞)
    (hL : ∀ᵐ x ∂volume.restrict Ω, f x ≤ traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x))
    (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) :
    volume (ball (0 : F) ((ū x - m) / diam (Ω : Set F))) ≤ ENNReal.ofReal
      (((eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω)).toReal /
        (finrank ℝ F * lam)) ^ finrank ℝ F) := by
  set n := finrank ℝ F
  have hn : 1 ≤ n := one_le_finrank_of_eq hp
  have hΓΩ : upperContactSet ū Ω ⊆ Ω := upperContactSet_subset
  refine (addHaar_ball_le_lintegral_abs_det_iteratedGradient hΩb hp u hcont hū hm hx).trans
    (((lintegral_mono_ae (g := fun y => ENNReal.ofReal ((f y)⁻ / (n * lam)) ^ n) ?_).trans
      (lintegral_mono_set hΓΩ)).trans_eq ?_)
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hΓΩ hA,
      ae_restrict_of_ae_restrict_of_subset hΓΩ hL] with y hAy hLy
    by_cases hpos : (-(Wkp.iteratedGradient 1 u y : F →L[ℝ] F)).IsPositive
    · rw [indicator_of_mem hpos, ← ENNReal.ofReal_pow (by positivity)]
      -- `|det D²u| ≤ (f⁻ / (n λ))ⁿ`: the pointwise bound with the drift `b = 0`.
      exact ENNReal.ofReal_le_ofReal ((abs_det_le_negPart_add_mul_norm_div_pow hpos hlam hAy
        (b := 0) (v := 0) (β := 0) (c := f y) norm_zero.le
        (by rwa [inner_zero_left, add_zero])).trans_eq (by rw [norm_zero, mul_zero, add_zero]))
    · rw [indicator_of_notMem hpos]
      exact zero_le
  -- `∫_Ω (f⁻ / (n λ))ⁿ = ‖f⁻ / (n λ)‖ⁿ_{Lⁿ(Ω)}`.
  have hg : eLpNorm ((n * lam)⁻¹ • fun y => (f y)⁻) n (volume.restrict Ω) = ENNReal.ofReal
      ((eLpNorm (fun y => (f y)⁻) n (volume.restrict Ω)).toReal / (n * lam)) := by
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity), div_eq_inv_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hf]
  rw [ENNReal.ofReal_pow (by positivity), ← hg, ← lintegral_enorm_pow_eq_eLpNorm_pow (by omega)
    ((aestronglyMeasurable_of_eLpNorm_ne_top hf).const_smul _)]
  refine lintegral_congr fun y => ?_
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, Real.eNorm_of_nonneg (by positivity)]

/-- **The Aleksandrov–Bakelman–Pucci estimate for uniformly elliptic operators in trace form**
(Gilbarg–Trudinger, Theorem 9.1 with `b = 0` and `c = 0`). Let `Ω` be a bounded open subset of a
real inner product space of dimension `n`, and let `u ∈ W^{2,n}(Ω)` have a representative `ū`
continuous on `closure Ω`. Let `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` for almost every `x ∈ Ω`, with `λ > 0`, and
let `f⁻ ∈ Lⁿ(Ω)`. If `f ≤ tr (A ∘ D²u)` almost everywhere on `Ω` and `ū ≤ m` on `frontier Ω`, then
for every `x ∈ Ω`

`ū x ≤ m + diam Ω / (n λ |B(0, 1)|^{1/n}) ‖f⁻‖_{Lⁿ(Ω)}`.

The constant depends on the coefficients only through the ellipticity constant `λ`: nothing else is
assumed of `A`, not even measurability, and `A` need not be symmetric. -/
theorem le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    {lam : ℝ} (hlam : 0 < lam) (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    {f : F → ℝ} (hf : eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω) ≠ ∞)
    (hL : ∀ᵐ x ∂volume.restrict Ω, f x ≤ traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x))
    (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) :
    ū x ≤ m + diam (Ω : Set F) / (finrank ℝ F * lam *
        (volume (ball (0 : F) 1)).toReal ^ (finrank ℝ F : ℝ)⁻¹) *
      (eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω)).toReal := by
  set n := finrank ℝ F
  set N := (eLpNorm (fun y => (f y)⁻) n (volume.restrict Ω)).toReal
  have hn : 1 ≤ n := one_le_finrank_of_eq hp
  have : Nontrivial F := Module.nontrivial_of_finrank_pos hn
  rcases le_or_gt (ū x) m with hxm | hxm
  · exact hxm.trans (le_add_of_nonneg_right (by positivity))
  have hdiam : 0 < diam (Ω : Set F) :=
    diam_pos (infinite_of_mem_nhds x (Ω.isOpen.mem_nhds hx)).nontrivial hΩb
  set R := (ū x - m) / diam (Ω : Set F)
  have hR : 0 < R := div_pos (sub_pos.2 hxm) hdiam
  set ω := (volume (ball (0 : F) 1)).toReal
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  -- `Rⁿ |B(0, 1)| ≤ (‖f⁻‖_{Lⁿ} / (n λ))ⁿ`, so `R |B(0, 1)|^{1/n} ≤ ‖f⁻‖_{Lⁿ} / (n λ)`.
  have hball :=
    volume_ball_le_ofReal_eLpNorm_negPart_div_pow hΩb hp u hcont hū hlam hA hf hL hm hx
  rw [Measure.addHaar_ball _ _ hR.le, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hball
  have hRω : R * ω ^ (n : ℝ)⁻¹ ≤ N / (n * lam) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : n ≠ 0)).1 ?_
    rwa [mul_pow, Real.rpow_inv_natCast_pow hω.le (by omega)]
  -- `ū x - m = R diam Ω ≤ diam Ω ‖f⁻‖_{Lⁿ} / (n λ |B(0, 1)|^{1/n})`.
  have hle : R ≤ N / (n * lam * ω ^ (n : ℝ)⁻¹) := by
    rw [le_div_iff₀ (by positivity)]
    calc R * (n * lam * ω ^ (n : ℝ)⁻¹) = R * ω ^ (n : ℝ)⁻¹ * (n * lam) := by ring
      _ ≤ N / (n * lam) * (n * lam) := by gcongr
      _ = N := div_mul_cancel₀ _ (by positivity)
  calc ū x = m + R * diam (Ω : Set F) := by
        rw [div_mul_cancel₀ _ hdiam.ne']
        ring
    _ ≤ m + N / (n * lam * ω ^ (n : ℝ)⁻¹) * diam (Ω : Set F) := by gcongr
    _ = _ := by ring

/-- **The Aleksandrov–Bakelman–Pucci estimate for uniformly elliptic operators in trace form, with
a zeroth-order term** (Gilbarg–Trudinger, Theorem 9.1 with `b = 0`). Let `Ω` be a bounded open
subset of a real inner product space of dimension `n`, and let `u ∈ W^{2,n}(Ω)` have a
representative `ū` continuous on `closure Ω`. Let `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` and `c(x) ≤ 0` for
almost every `x ∈ Ω`, with `λ > 0`, and let `f⁻ ∈ Lⁿ(Ω)`. If `f ≤ tr (A ∘ D²u) + c u` almost
everywhere on `Ω` and `ū ≤ m` on `frontier Ω` with `m ≥ 0`, then for every `x ∈ Ω`

`ū x ≤ m + diam Ω / (n λ |B(0, 1)|^{1/n}) ‖f⁻‖_{Lⁿ(Ω)}`.

The constant depends on the coefficients only through the ellipticity constant `λ`: nothing else is
assumed of `A` and `c`, not even measurability, and `A` need not be symmetric. -/
theorem le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_mul
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    {lam : ℝ} (hlam : 0 < lam) (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    {c : F → ℝ} (hc : ∀ᵐ x ∂volume.restrict Ω, c x ≤ 0) {f : F → ℝ}
    (hf : eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω) ≠ ∞)
    (hL : ∀ᵐ x ∂volume.restrict Ω,
      f x ≤ traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x) + c x * Wkp.value 2 u x)
    (hm0 : 0 ≤ m) (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) :
    ū x ≤ m + diam (Ω : Set F) / (finrank ℝ F * lam *
        (volume (ball (0 : F) 1)).toReal ^ (finrank ℝ F : ℝ)⁻¹) *
      (eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω)).toReal := by
  have hn : 1 ≤ finrank ℝ F := one_le_finrank_of_eq hp
  have : Nontrivial F := Module.nontrivial_of_finrank_pos hn
  rcases le_or_gt (ū x) m with hxm | hxm
  · exact hxm.trans (le_add_of_nonneg_right (by positivity))
  -- Apply the case `c = 0` on `V = {y ∈ Ω | m < ū y}`, where `c u ≤ 0`.
  obtain ⟨V, hVΩ, hxV, hVm, hcV⟩ :=
    exists_le_and_mem_and_le_frontier_and_mul_value_nonpos hcont hū hc hm0 hm hx hxm
  have hVsub {P : F → Prop} (h : ∀ᵐ y ∂volume.restrict Ω, P y) :
      ∀ᵐ y ∂volume.restrict (V : Set F), P y :=
    ae_restrict_of_ae_restrict_of_subset hVΩ h
  have hNV : eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict (V : Set F)) ≤
      eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hVΩ le_rfl)
  have key := le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient (hΩb.subset hVΩ) hp
    (Wkp.restrictL hVΩ 2 u) (hcont.mono (closure_mono hVΩ))
    ((Wkp.value_restrictL_ae hVΩ 2 u).trans (hVsub hū)) hlam (hVsub hA)
    (ne_top_of_le_ne_top hf hNV) (by
      filter_upwards [hVsub hL, hcV, Wkp.iteratedGradient_restrictL_ae hVΩ 1 u] with y hy hcy hD
      rw [hD]
      linarith) hVm hxV
  -- The diameter and the norm only grow from `V` to `Ω`.
  refine key.trans (add_le_add_right (mul_le_mul (div_le_div_of_nonneg_right
    (diam_mono hVΩ hΩb) (by positivity)) (ENNReal.toReal_mono hf hNV) ENNReal.toReal_nonneg
    (by positivity)) _)

end Estimate

section DriftEstimate

open Metric

/-- The constant `2^{K + 1} diam s / λ` of the Aleksandrov–Bakelman–Pucci estimate with a drift
`‖b‖ ≤ β` on `s ⊆ F`, where `K = 2 ((1 + β |s|^{1/n} / λ) / n)ⁿ / |B(0, 1)|` and `n` is the
dimension of `F`
(`TauCeti.PDE.le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_inner`). -/
def abpDriftConst (s : Set F) (lam β : ℝ) : ℝ :=
  2 ^ (2 * ((1 + β * (volume s).toReal ^ (finrank ℝ F : ℝ)⁻¹ / lam) / finrank ℝ F) ^ finrank ℝ F /
    (volume (ball (0 : F) 1)).toReal + 1) * diam s / lam

theorem abpDriftConst_def (s : Set F) (lam β : ℝ) :
    abpDriftConst s lam β = 2 ^ (2 * ((1 + β * (volume s).toReal ^ (finrank ℝ F : ℝ)⁻¹ / lam) /
      finrank ℝ F) ^ finrank ℝ F / (volume (ball (0 : F) 1)).toReal + 1) * diam s / lam := (rfl)

theorem abpDriftConst_nonneg (s : Set F) {lam : ℝ} (hlam : 0 ≤ lam) (β : ℝ) :
    0 ≤ abpDriftConst s lam β :=
  div_nonneg (mul_nonneg (by positivity) diam_nonneg) hlam

/-- The drift ABP constant grows with the (bounded) set. -/
theorem abpDriftConst_mono_set {s t : Set F} (hst : s ⊆ t) (ht : Bornology.IsBounded t)
    {lam : ℝ} (hlam : 0 ≤ lam) {β : ℝ} (hβ : 0 ≤ β) :
    abpDriftConst s lam β ≤ abpDriftConst t lam β := by
  have hvol : (volume s).toReal ≤ (volume t).toReal :=
    ENNReal.toReal_mono ht.measure_lt_top.ne (measure_mono hst)
  rw [abpDriftConst_def, abpDriftConst_def]
  gcongr
  · exact one_le_two
  · exact diam_mono hst ht

/-- The drift ABP constant grows with the drift bound. -/
theorem abpDriftConst_mono {s : Set F} {lam : ℝ} (hlam : 0 ≤ lam) {β β' : ℝ} (hβ : 0 ≤ β)
    (hββ' : β ≤ β') : abpDriftConst s lam β ≤ abpDriftConst s lam β' := by
  rw [abpDriftConst_def, abpDriftConst_def]
  gcongr
  exact one_le_two

/-- The geometric sum behind the dyadic weights of the drift estimate: for `x ≥ 0` and `n ≠ 0`,
the terms `(x / 2ᵏ)ⁿ` with `x ≤ 2ᵏ`, `k < N`, add up to at most `2 min x 1`. -/
private theorem sum_range_ite_div_pow_le {n : ℕ} (hn : n ≠ 0) :
    ∀ (N : ℕ) {x : ℝ}, 0 ≤ x →
      ∑ k ∈ Finset.range N, (if x ≤ 2 ^ k then (x / 2 ^ k) ^ n else 0) ≤ 2 * min x 1
  | 0, x, hx => by simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | N + 1, x, hx => by
    rw [Finset.sum_range_succ']
    have ih := sum_range_ite_div_pow_le hn N (x := x / 2) (by positivity)
    have hterm (k : ℕ) : (if x ≤ 2 ^ (k + 1) then (x / 2 ^ (k + 1)) ^ n else 0) =
        if x / 2 ≤ 2 ^ k then (x / 2 / 2 ^ k) ^ n else 0 := by
      have h1 : x ≤ 2 ^ (k + 1) ↔ x / 2 ≤ 2 ^ k := by rw [div_le_iff₀ two_pos, pow_succ]
      have h2 : x / 2 ^ (k + 1) = x / 2 / 2 ^ k := by rw [div_div, pow_succ, mul_comm]
      rw [h2]
      exact if_congr h1 rfl rfl
    simp only [hterm, pow_zero, div_one]
    split_ifs with hx1
    · have hxn : x ^ n ≤ x := pow_le_of_le_one hx hx1 hn
      rw [min_eq_left hx1]
      rw [min_eq_left (by linarith)] at ih
      linarith
    · rw [min_eq_right (not_le.1 hx1).le]
      linarith [min_le_right (x / 2) 1]

/-- The dyadic weights of the drift estimate at one point. Let `μ > 0`, and let `a, g, β ≥ 0` and
`D > 0`. Summing `((a + β g) / D)ⁿ / (2ᵏ μ)ⁿ` over the radii `2ᵏ μ ≥ g`, `k < N`, gives at most
`2 ((a / μ + β) / D)ⁿ`, independently of `N` and `g`. -/
private theorem sum_range_ite_div_pow_le_two_mul {μ : ℝ} (hμ : 0 < μ) {a g β D : ℝ} (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hβ : 0 ≤ β) (hD : 0 < D) {n : ℕ} (hn : n ≠ 0) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        (if g ≤ 2 ^ k * μ then ((a + β * g) / D) ^ n / (2 ^ k * μ) ^ n else 0) ≤
      2 * ((a / μ + β) / D) ^ n := by
  set M := max g μ
  have hM : 0 < M := lt_max_of_lt_right hμ
  have hx : 0 ≤ M / μ := by positivity
  have haM : a + β * g ≤ (a / μ + β) * M := by
    have h1 : a ≤ a / μ * M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) ha
    nlinarith [le_max_left g μ]
  calc _ ≤ ∑ k ∈ Finset.range N, ((a / μ + β) / D) ^ n *
        (if M / μ ≤ 2 ^ k then (M / μ / 2 ^ k) ^ n else 0) := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs with h1 h2 h2
        · rw [← div_pow, ← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [show (a / μ + β) / D * (M / μ / 2 ^ k) = (a / μ + β) * M / D / (2 ^ k * μ) by
            field_simp]
          gcongr
        · exact absurd ((div_le_iff₀ hμ).2 (max_le h1 (le_mul_of_one_le_left hμ.le
            (one_le_pow₀ one_le_two)))) h2
        · positivity
        · simp
    _ = ((a / μ + β) / D) ^ n * ∑ k ∈ Finset.range N,
        (if M / μ ≤ 2 ^ k then (M / μ / 2 ^ k) ^ n else 0) := (Finset.mul_sum ..).symm
    _ ≤ ((a / μ + β) / D) ^ n * (2 * min (M / μ) 1) :=
        mul_le_mul_of_nonneg_left (sum_range_ite_div_pow_le hn N hx) (by positivity)
    _ ≤ 2 * ((a / μ + β) / D) ^ n := by
        have := min_le_right (M / μ) 1
        have : 0 ≤ ((a / μ + β) / D) ^ n := by positivity
        nlinarith

/-- The dyadic weights of the drift estimate at one point, in `ℝ≥0∞`: the form of
`sum_range_ite_div_pow_le_two_mul` in which the weighted measure estimates are added. -/
private theorem sum_range_ofReal_inv_mul_ite_le {μ : ℝ} (hμ : 0 < μ) {a g β D : ℝ} (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hβ : 0 ≤ β) (hD : 0 < D) {n : ℕ} (hn : n ≠ 0) (N : ℕ) :
    ∑ k ∈ Finset.range N, ENNReal.ofReal (((2 ^ k * μ) ^ n)⁻¹) *
        (if g ≤ 2 ^ k * μ then ENNReal.ofReal (((a + β * g) / D) ^ n) else 0) ≤
      2 * ENNReal.ofReal (((a / μ + β) / D) ^ n) := by
  have hsum : ∑ k ∈ Finset.range N, ENNReal.ofReal (((2 ^ k * μ) ^ n)⁻¹) *
        (if g ≤ 2 ^ k * μ then ENNReal.ofReal (((a + β * g) / D) ^ n) else 0) =
      ENNReal.ofReal (∑ k ∈ Finset.range N,
        if g ≤ 2 ^ k * μ then ((a + β * g) / D) ^ n / (2 ^ k * μ) ^ n else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by split_ifs <;> positivity]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
    · simp
  rw [hsum, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (sum_range_ite_div_pow_le_two_mul hμ ha hg hβ hD hn N)

/-- The measure step of the Aleksandrov–Bakelman–Pucci estimate with a bounded drift, for one
radius. Under the hypotheses of
`TauCeti.PDE.le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_inner`, for
`r ≤ (ū x - m) / diam Ω`, `|B(0, r)| ≤ ∫ ((f⁻ + β |∇u|) / (n λ))ⁿ` over the points of `Ω` where
`|∇u| ≤ r`. -/
private theorem volume_ball_le_setLIntegral_indicator_of_le_add_inner
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    (hdiff : ContDiffOn ℝ 1 ū Ω) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫) {b : F → F} {β : ℝ}
    (hbβ : ∀ᵐ x ∂volume.restrict Ω, ‖b x‖ ≤ β) {f : F → ℝ}
    (hL : ∀ᵐ x ∂volume.restrict Ω, f x ≤ traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x) +
      ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫)
    (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) {r : ℝ}
    (hr : r ≤ (ū x - m) / diam (Ω : Set F)) :
    volume (ball (0 : F) r) ≤ ∫⁻ y in Ω,
      {y | ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y‖ ≤ r}.indicator (fun y => ENNReal.ofReal
        ((((f y)⁻ + β * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y‖) /
          (finrank ℝ F * lam)) ^ finrank ℝ F)) y := by
  set G : F → F := fun y => Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y
  refine volume_ball_le_setLIntegral_of_ofReal_abs_det_le hΩb hp u hcont hū hdiff hm hx hr ?_
  filter_upwards [hA, hL, hbβ] with y hAy hLy hby hGr hpos
  rw [indicator_of_mem (s := {y | ‖G y‖ ≤ r}) (mem_ofPred_eq.mpr hGr)]
  exact ENNReal.ofReal_le_ofReal (abs_det_le_negPart_add_mul_norm_div_pow hpos hlam hAy hby hLy)

/-- The dyadic form of the measure step. Under the hypotheses of
`volume_ball_le_setLIntegral_indicator_of_le_add_inner`, let `μ > 0` and
`2ᴺ μ ≤ (ū x - m) / diam Ω`. Weighting the measure estimates at the radii `2ᵏ μ`, `k < N`, by
`(2ᵏ μ)⁻ⁿ` and adding them gives `N |B(0, 1)| ≤ 2 ∫_Ω ((f⁻ / μ + β) / (n λ))ⁿ`. -/
private theorem natCast_mul_volume_ball_le_of_le_add_inner [Nontrivial F]
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    (hdiff : ContDiffOn ℝ 1 ū Ω) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫) {b : F → F} {β : ℝ}
    (hβ : 0 ≤ β) (hbβ : ∀ᵐ x ∂volume.restrict Ω, ‖b x‖ ≤ β) {f : F → ℝ}
    (hf : AEStronglyMeasurable (fun y => (f y)⁻) (volume.restrict Ω))
    (hL : ∀ᵐ x ∂volume.restrict Ω, f x ≤ traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x) +
      ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫)
    (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) {μ : ℝ} (hμ : 0 < μ)
    {N : ℕ} (hN : 2 ^ N * μ ≤ (ū x - m) / diam (Ω : Set F)) :
    (N : ℝ≥0∞) * volume (ball (0 : F) 1) ≤
      2 * ∫⁻ y in Ω, ENNReal.ofReal ((((f y)⁻ / μ + β) / (finrank ℝ F * lam)) ^ finrank ℝ F) := by
  set n := finrank ℝ F
  set G : F → F := fun y => Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y
  have hGm : StronglyMeasurable G := Lp.stronglyMeasurable _
  set ρ : ℕ → ℝ := fun k => 2 ^ k * μ
  have hρ (k : ℕ) : 0 < ρ k := by positivity
  set h : ℕ → F → ℝ≥0∞ := fun k => {y | ‖G y‖ ≤ ρ k}.indicator fun y =>
    ENNReal.ofReal ((((f y)⁻ + β * ‖G y‖) / (n * lam)) ^ n)
  -- At each radius `ρ k ≤ R`, `|B(0, 1)| ≤ (ρ k)⁻ⁿ ∫_Ω h k`.
  have hk (k : ℕ) (hkN : k ∈ Finset.range N) :
      volume (ball (0 : F) 1) ≤ ENNReal.ofReal ((ρ k ^ n)⁻¹) * ∫⁻ y in Ω, h k y := by
    have hball := volume_ball_le_setLIntegral_indicator_of_le_add_inner hΩb hp u hcont hū hdiff
      hlam hA hbβ hL hm hx (r := ρ k) ((mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (Finset.mem_range.1 hkN).le) hμ.le).trans hN)
    rw [Measure.addHaar_ball _ _ (hρ k).le] at hball
    calc volume (ball (0 : F) 1) = ENNReal.ofReal ((ρ k ^ n)⁻¹) *
          (ENNReal.ofReal (ρ k ^ n) * volume (ball (0 : F) 1)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            inv_mul_cancel₀ (pow_pos (hρ k) n).ne', ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  -- Add the weighted estimates and bound the weights pointwise.
  have hh : AEMeasurable (fun y => ENNReal.ofReal ((((f y)⁻ + β * ‖G y‖) / (n * lam)) ^ n))
      (volume.restrict Ω) :=
    (((hf.aemeasurable.add (hGm.measurable.norm.const_mul β).aemeasurable).div_const _).pow_const
      _).ennreal_ofReal
  have hmeas (k : ℕ) : AEMeasurable (fun y => ENNReal.ofReal ((ρ k ^ n)⁻¹) * h k y)
      (volume.restrict Ω) :=
    (hh.indicator (measurableSet_le hGm.measurable.norm measurable_const)).const_mul _
  calc (N : ℝ≥0∞) * volume (ball (0 : F) 1) = ∑ _ ∈ Finset.range N, volume (ball (0 : F) 1) := by
        simp
    _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal ((ρ k ^ n)⁻¹) * ∫⁻ y in Ω, h k y :=
        Finset.sum_le_sum hk
    _ = ∫⁻ y in Ω, ∑ k ∈ Finset.range N, ENNReal.ofReal ((ρ k ^ n)⁻¹) * h k y := by
        rw [lintegral_finsetSum' _ fun k _ => hmeas k]
        exact Finset.sum_congr rfl fun k _ =>
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ y in Ω, 2 * ENNReal.ofReal ((((f y)⁻ / μ + β) / (n * lam)) ^ n) :=
        lintegral_mono fun y => by
          simpa only [h, ρ, indicator_apply, mem_ofPred_eq] using sum_range_ofReal_inv_mul_ite_le hμ
            (negPart_nonneg (f y)) (norm_nonneg (G y)) hβ
            (mul_pos (Nat.cast_pos.2 finrank_pos) hlam) finrank_pos.ne' N
    _ = _ := lintegral_const_mul' _ _ (by simp)

/-- The integral bound of the drift estimate: for `μ > 0` and `β ≥ 0`, Minkowski's inequality gives
`∫_Ω ((f⁻ / μ + β) / (n λ))ⁿ ≤ ((‖f⁻‖_{Lⁿ(Ω)} / μ + β |Ω|^{1/n}) / (n λ))ⁿ`. -/
private theorem setLIntegral_ofReal_div_pow_le (hΩb : Bornology.IsBounded (Ω : Set F))
    (hΩ0 : volume (Ω : Set F) ≠ 0) {n : ℕ} (hn : n ≠ 0) {f : F → ℝ}
    (hf : eLpNorm (fun y => (f y)⁻) n (volume.restrict Ω) ≠ ∞) {μ β lam : ℝ} (hμ : 0 < μ)
    (hβ : 0 ≤ β) (hlam : 0 < lam) :
    ∫⁻ y in Ω, ENNReal.ofReal ((((f y)⁻ / μ + β) / (n * lam)) ^ n) ≤
      ENNReal.ofReal ((((eLpNorm (fun y => (f y)⁻) n (volume.restrict Ω)).toReal / μ +
        β * (volume (Ω : Set F)).toReal ^ (n : ℝ)⁻¹) / (n * lam)) ^ n) := by
  have hfm : AEStronglyMeasurable (fun y => (f y)⁻) (volume.restrict Ω) :=
    aestronglyMeasurable_of_eLpNorm_ne_top hf
  have hh : AEStronglyMeasurable (fun y => (f y)⁻ / μ + β) (volume.restrict Ω) :=
    (hfm.aemeasurable.div_const μ).aestronglyMeasurable.add aestronglyMeasurable_const
  -- `‖f⁻ / μ‖_{Lⁿ(Ω)} = ‖f⁻‖_{Lⁿ(Ω)} / μ`.
  have hdiv : eLpNorm (fun y => (f y)⁻ / μ) n (volume.restrict Ω) =
      ENNReal.ofReal ((eLpNorm (fun y => (f y)⁻) n (volume.restrict Ω)).toReal / μ) := by
    have hsmul : (fun y => (f y)⁻ / μ) = μ⁻¹ • fun y => (f y)⁻ := by
      ext y
      simp [div_eq_inv_mul]
    rw [hsmul, eLpNorm_const_smul, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hμ.le),
      ENNReal.ofReal_toReal hf, Real.eNorm_eq_ofReal (inv_nonneg.2 hμ.le)]
  -- `‖β‖_{Lⁿ(Ω)} = β |Ω|^{1/n}`.
  have hconst : eLpNorm (fun _ : F => β) n (volume.restrict Ω) =
      ENNReal.ofReal (β * (volume (Ω : Set F)).toReal ^ (n : ℝ)⁻¹) := by
    rw [eLpNorm_const _ (by exact_mod_cast hn) (Measure.restrict_eq_zero.not.2 hΩ0),
      ENNReal.ofReal_mul hβ, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hΩb.measure_lt_top.ne]
    simp [Real.eNorm_eq_ofReal hβ]
  -- Minkowski's inequality: `‖f⁻ / μ + β‖_{Lⁿ(Ω)} ≤ ‖f⁻‖_{Lⁿ(Ω)} / μ + β |Ω|^{1/n}`.
  have hadd : eLpNorm (fun y => (f y)⁻ / μ + β) n (volume.restrict Ω) ≤
      ENNReal.ofReal ((eLpNorm (fun y => (f y)⁻) n (volume.restrict Ω)).toReal / μ +
        β * (volume (Ω : Set F)).toReal ^ (n : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ← hdiv, ← hconst]
    exact eLpNorm_add_le (f := fun y => (f y)⁻ / μ) (g := fun _ => β)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
  calc ∫⁻ y in Ω, ENNReal.ofReal ((((f y)⁻ / μ + β) / (n * lam)) ^ n) =
        ∫⁻ y in Ω, ‖((f y)⁻ / μ + β) / (n * lam)‖ₑ ^ n := by
        refine lintegral_congr fun y => ?_
        rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_pow (by positivity)]
    _ = eLpNorm (fun y => ((f y)⁻ / μ + β) / (n * lam)) n (volume.restrict Ω) ^ n :=
        lintegral_enorm_pow_eq_eLpNorm_pow hn (hh.aemeasurable.div_const _).aestronglyMeasurable
    _ ≤ _ := by
        rw [ENNReal.ofReal_pow (by positivity)]
        gcongr
        have hsmul : (fun y => ((f y)⁻ / μ + β) / (n * lam)) =
            (n * lam)⁻¹ • fun y => (f y)⁻ / μ + β := by
          ext y
          simp [div_eq_inv_mul]
        rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity),
          div_eq_inv_mul _ (_ * _), ENNReal.ofReal_mul (by positivity)]
        gcongr

/-- The dyadic count of the drift estimate. Under the hypotheses of
`TauCeti.PDE.le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_inner`, with
`‖f⁻‖_{Lⁿ(Ω)} > 0`, if `2ᴺ ‖f⁻‖_{Lⁿ(Ω)} / λ ≤ (ū x - m) / diam Ω` then
`N ≤ K = 2 ((1 + β |Ω|^{1/n} / λ) / n)ⁿ / |B(0, 1)|`. -/
private theorem natCast_le_of_le_add_inner [Nontrivial F]
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    (hdiff : ContDiffOn ℝ 1 ū Ω) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫) {b : F → F} {β : ℝ}
    (hβ : 0 ≤ β) (hbβ : ∀ᵐ x ∂volume.restrict Ω, ‖b x‖ ≤ β) {f : F → ℝ}
    (hf : eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω) ≠ ∞)
    (hNf : 0 < (eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω)).toReal)
    (hL : ∀ᵐ x ∂volume.restrict Ω, f x ≤ traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x) +
      ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫)
    (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) {N : ℕ}
    (hN : 2 ^ N * ((eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω)).toReal / lam) ≤
      (ū x - m) / diam (Ω : Set F)) :
    (N : ℝ) ≤ 2 * ((1 + β * (volume (Ω : Set F)).toReal ^ (finrank ℝ F : ℝ)⁻¹ / lam) /
      finrank ℝ F) ^ finrank ℝ F / (volume (ball (0 : F) 1)).toReal := by
  set n := finrank ℝ F
  set Nf := (eLpNorm (fun y => (f y)⁻) n (volume.restrict Ω)).toReal
  set V := (volume (Ω : Set F)).toReal
  have hω : 0 < (volume (ball (0 : F) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have h := (natCast_mul_volume_ball_le_of_le_add_inner hΩb hp u hcont hū hdiff hlam hA hβ hbβ
    (f := f) (aestronglyMeasurable_of_eLpNorm_ne_top hf) hL hm hx (div_pos hNf hlam) hN).trans
    (mul_le_mul_right (setLIntegral_ofReal_div_pow_le hΩb (Ω.isOpen.measure_ne_zero volume ⟨x, hx⟩)
      (n := n) finrank_pos.ne' hf (div_pos hNf hlam) hβ hlam) 2)
  -- With `μ = ‖f⁻‖_{Lⁿ} / λ`, `(‖f⁻‖_{Lⁿ} / μ + β |Ω|^{1/n}) / (n λ) = (1 + β |Ω|^{1/n} / λ) / n`.
  have heq : (Nf / (Nf / lam) + β * V ^ (n : ℝ)⁻¹) / (n * lam) =
      (1 + β * V ^ (n : ℝ)⁻¹ / lam) / n := by
    field_simp
  rw [heq] at h
  -- Both sides are finite, so the bound passes to `ℝ`.
  have hreal := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ((1 + β * V ^ (n : ℝ)⁻¹ / lam) / n) ^ n)] at hreal
  rw [le_div_iff₀ hω]
  linarith

/-- **The Aleksandrov–Bakelman–Pucci estimate with a drift, for uniformly elliptic operators in
trace form** (Gilbarg–Trudinger, Theorem 9.1 with `c = 0`). Let `Ω` be a bounded open subset of a
real inner product space of dimension `n`, and let `u ∈ W^{2,n}(Ω)` have a representative `ū`
continuous on `closure Ω` and `C¹` in `Ω`. Let `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` and `‖b(x)‖ ≤ β` for almost
every `x ∈ Ω`, with `λ > 0`, and let `f⁻ ∈ Lⁿ(Ω)`. If `f ≤ tr (A ∘ D²u) + ⟪b, ∇u⟫` almost
everywhere on `Ω` and `ū ≤ m` on `frontier Ω`, then for every `x ∈ Ω`

`ū x ≤ m + 2^{K + 1} diam Ω / λ ‖f⁻‖_{Lⁿ(Ω)}`, where
`K = 2 ((1 + β |Ω|^{1/n} / λ) / n)ⁿ / |B(0, 1)|`; the constant `2^{K + 1} diam Ω / λ` is
`TauCeti.PDE.abpDriftConst Ω λ β`.

The constant depends on the coefficients only through `λ` and `β`, and on `Ω` only through its
diameter and its measure: nothing else is assumed of `A` and `b`, not even measurability, and `A`
need not be symmetric. -/
theorem le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_inner
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    (hdiff : ContDiffOn ℝ 1 ū Ω) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫) {b : F → F} {β : ℝ}
    (hbβ : ∀ᵐ x ∂volume.restrict Ω, ‖b x‖ ≤ β) {f : F → ℝ}
    (hf : eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω) ≠ ∞)
    (hL : ∀ᵐ x ∂volume.restrict Ω, f x ≤ traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x) +
      ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫)
    (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) :
    ū x ≤ m + abpDriftConst (Ω : Set F) lam β *
      (eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω)).toReal := by
  rw [abpDriftConst_def]
  set n := finrank ℝ F
  have hn : n ≠ 0 := Nat.one_le_iff_ne_zero.1 (one_le_finrank_of_eq hp)
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  set Nf := (eLpNorm (fun y => (f y)⁻) n (volume.restrict Ω)).toReal
  have hβ : 0 ≤ β := nonneg_of_ae_restrict_norm_le
    (Ω.isOpen.measure_ne_zero volume ⟨x, hx⟩) hbβ
  set K := 2 * ((1 + β * (volume (Ω : Set F)).toReal ^ (n : ℝ)⁻¹ / lam) / n) ^ n /
    (volume (ball (0 : F) 1)).toReal
  have hK : 0 ≤ K := by positivity
  rcases le_or_gt (ū x) m with hxm | hxm
  · exact hxm.trans (le_add_of_nonneg_right (by positivity))
  rcases (ENNReal.toReal_nonneg : 0 ≤ Nf).eq_or_lt with hN0 | hNpos
  · -- For `f⁻ = 0` this is the weak maximum principle with a drift.
    have hf0 := (eLpNorm_eq_zero_iff (by exact_mod_cast hn)).1
      (((ENNReal.toReal_eq_zero_iff _).1 hN0.symm).resolve_right hf)
    refine absurd (le_of_traceCLM_comp_iteratedGradient_add_inner_nonneg_le_frontier hΩb hp u hcont
      hū hdiff (hA.mono fun y hy ξ hξ => (mul_pos hlam (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le
        (hy ξ)) (setLIntegral_ofReal_norm_pow_div_det_ne_top hΩb.measure_lt_top.ne hlam hA hbβ)
      ?_ hm hx) hxm.not_ge
    filter_upwards [hL, hf0] with y hy hy0
    linarith [negPart_eq_zero.1 hy0]
  have hdiam : 0 < diam (Ω : Set F) :=
    diam_pos (infinite_of_mem_nhds x (Ω.isOpen.mem_nhds hx)).nontrivial hΩb
  -- The dyadic count `N ≤ K` fails for `N = ⌊K⌋ + 1`, so `(ū x - m) / diam Ω < 2^{K + 1} Nf / λ`.
  have hlt : (ū x - m) / diam (Ω : Set F) < 2 ^ (⌊K⌋₊ + 1) * (Nf / lam) := by
    refine lt_of_not_ge fun h => (Nat.lt_floor_add_one K).not_ge ?_
    exact_mod_cast natCast_le_of_le_add_inner hΩb hp u hcont hū hdiff hlam hA hβ hbβ hf hNpos hL
      hm hx h
  have hpow : (2 : ℝ) ^ (⌊K⌋₊ + 1) ≤ 2 ^ (K + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith [Nat.floor_le hK])
  calc ū x = m + (ū x - m) / diam (Ω : Set F) * diam (Ω : Set F) := by
        rw [div_mul_cancel₀ _ hdiam.ne']
        ring
    _ ≤ m + 2 ^ (K + 1) * (Nf / lam) * diam (Ω : Set F) := by
        gcongr
        exact hlt.le.trans (mul_le_mul_of_nonneg_right hpow (div_pos hNpos hlam).le)
    _ = _ := by ring

/-- **The Aleksandrov–Bakelman–Pucci estimate with a drift and a zeroth-order term, for uniformly
elliptic operators in trace form** (Gilbarg–Trudinger, Theorem 9.1). Let `Ω` be a bounded open
subset of a real inner product space of dimension `n`, and let `u ∈ W^{2,n}(Ω)` have a
representative `ū` continuous on `closure Ω` and `C¹` in `Ω`. Let `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫`,
`‖b(x)‖ ≤ β` and `c(x) ≤ 0` for almost every `x ∈ Ω`, with `λ > 0`, and let `f⁻ ∈ Lⁿ(Ω)`. If
`f ≤ tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u` almost everywhere on `Ω` and `ū ≤ m` on `frontier Ω` with
`m ≥ 0`, then for every `x ∈ Ω`

`ū x ≤ m + 2^{K + 1} diam Ω / λ ‖f⁻‖_{Lⁿ(Ω)}`, where
`K = 2 ((1 + β |Ω|^{1/n} / λ) / n)ⁿ / |B(0, 1)|`; the constant `2^{K + 1} diam Ω / λ` is
`TauCeti.PDE.abpDriftConst Ω λ β`.

The constant depends on the coefficients only through `λ` and `β`: nothing else is assumed of `A`,
`b` and `c`, not even measurability, and `A` need not be symmetric. -/
theorem le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_inner_add_mul
    (hΩb : Bornology.IsBounded (Ω : Set F)) (hp : p = finrank ℝ F) (u : Wkp volume Ω p 2)
    (hcont : ContinuousOn ū (closure Ω)) (hū : Wkp.value 2 u =ᵐ[volume.restrict Ω] ū)
    (hdiff : ContDiffOn ℝ 1 ū Ω) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫) {b : F → F} {β : ℝ}
    (hbβ : ∀ᵐ x ∂volume.restrict Ω, ‖b x‖ ≤ β) {c : F → ℝ}
    (hc : ∀ᵐ x ∂volume.restrict Ω, c x ≤ 0) {f : F → ℝ}
    (hf : eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω) ≠ ∞)
    (hL : ∀ᵐ x ∂volume.restrict Ω, f x ≤ traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x) +
      ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫ + c x * Wkp.value 2 u x)
    (hm0 : 0 ≤ m) (hm : ∀ z ∈ frontier (Ω : Set F), ū z ≤ m) {x : F} (hx : x ∈ Ω) :
    ū x ≤ m + abpDriftConst (Ω : Set F) lam β *
      (eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω)).toReal := by
  rcases le_or_gt (ū x) m with hxm | hxm
  · exact hxm.trans (le_add_of_nonneg_right
      (mul_nonneg (abpDriftConst_nonneg _ hlam.le β) ENNReal.toReal_nonneg))
  have hβ : 0 ≤ β := nonneg_of_ae_restrict_norm_le
    (Ω.isOpen.measure_ne_zero volume ⟨x, hx⟩) hbβ
  -- Apply the case `c = 0` on `V = {y ∈ Ω | m < ū y}`, where `c u ≤ 0`.
  obtain ⟨V, hVΩ, hxV, hVm, hcV⟩ :=
    exists_le_and_mem_and_le_frontier_and_mul_value_nonpos hcont hū hc hm0 hm hx hxm
  have hVsub {P : F → Prop} (h : ∀ᵐ y ∂volume.restrict Ω, P y) :
      ∀ᵐ y ∂volume.restrict (V : Set F), P y :=
    ae_restrict_of_ae_restrict_of_subset hVΩ h
  have hgrad : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (Wkp.restrictL hVΩ 2 u)) =ᵐ[volume.restrict
      (V : Set F)] Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
    rw [Wkp.lowerOrder_restrictL]
    exact Wkp.iteratedGradient_restrictL_ae hVΩ 0 _
  have hNV : eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict (V : Set F)) ≤
      eLpNorm (fun y => (f y)⁻) (finrank ℝ F) (volume.restrict Ω) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hVΩ le_rfl)
  have key := le_add_mul_eLpNorm_negPart_of_le_traceCLM_comp_iteratedGradient_add_inner
    (hΩb.subset hVΩ) hp (Wkp.restrictL hVΩ 2 u) (hcont.mono (closure_mono hVΩ))
    ((Wkp.value_restrictL_ae hVΩ 2 u).trans (hVsub hū)) (hdiff.mono hVΩ) hlam (hVsub hA)
    (hVsub hbβ) (ne_top_of_le_ne_top hf hNV) (by
      filter_upwards [hVsub hL, hcV, Wkp.iteratedGradient_restrictL_ae hVΩ 1 u, hgrad]
        with y hy hcy hD hG
      rw [hD, hG]
      linarith) hVm hxV
  -- The constant and the norm only grow from `V` to `Ω`.
  exact key.trans (add_le_add_right (mul_le_mul (abpDriftConst_mono_set hVΩ hΩb hlam.le hβ)
    (ENNReal.toReal_mono hf hNV) ENNReal.toReal_nonneg (abpDriftConst_nonneg _ hlam.le β)) _)

end DriftEstimate

end PDE

end TauCeti
