/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedAction.Basic

/-!
# The energy of a pair of pants at its capped asymptotic orbits

Let `K` be the pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation` built from
bounded period-one `C¹` Hamiltonians `H_q` on the three ends of `S = ℂ ∖ {0, 1}`, and let `u` be a
map of `S` into a finite-dimensional manifold `M` with a nondegenerate two-form `ω`, such as a
closed symplectic manifold. Write `ℓ_{q,R}(t) = u(φ_q(±R + i t))` for the loop of `u` along the
circle at height `R` of the end `q`, and suppose that these loops converge pointwise to loops
`x_q` as `R → ∞`, the asymptotic orbits of `u`.

On the truncation `S_R`, the Floer energy of `u` is given by the capped actions of the loops
`ℓ_{q,R}`, each capped by a disc `D_q` of its loop at height `0` followed by `u` along the end
annulus between the heights `0` and `R`
(`integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_eq_cappedLoopAction` in
`TauCeti.SmoothTwoForm.IsNondegenerate`). This file passes to the limit `R → ∞` on each end
separately, so that the energy over the whole of `S` is given by capped actions of the asymptotic
orbits themselves.

**The capped action at an asymptotic orbit.** For a two-form `ω`, a Hamiltonian `H`, an end `q`,
a map `D` of the plane ending at the loop of `u` at height `0` of `q` and a loop `x`, the
**asymptotic capped action** (`TauCeti.Floer.asymptoticCappedAction`) is

`A_H(x, D ⋆ u|_q) = ∫ D^*ω ± ∫_{S_q} u^*ω + ∫₀¹ H(t, x(t)) dt`,

where `S_q` is the part of `S` beyond the height `0` on the end `q` and the sign is `+` on the
inputs `0`, `1` and `-` on the output `∞`. It is the capped action of `x` capped by `D` followed by
`u` along the whole end, oriented as the end: the area of the cap is that of `D` plus that of
the half-infinite cylinder of `u` along the end, and the Hamiltonian term is taken at `x`.

* **Convergence.** If the area density `u^*ω` is integrable over `S` and the loops `ℓ_{q,R}`
  converge pointwise to `x`, then the capped actions `A_H(ℓ_{q,R}, D ⋆ u|_{[0, R]})` of the loops
  at height `R`, capped by `D` followed by `u` along the end annulus between the heights `0` and
  `R`, converge to the asymptotic capped action
  (`TauCeti.Floer.tendsto_cappedLoopAction_asymptoticCappedAction`). The area term converges since
  the parts of the truncations `S_R` beyond the height `0` on the end `q` exhaust `S_q`
  (`TauCeti.Floer.tendsto_setIntegral_preimage_truncation_inter`,
  `TauCeti.Floer.tendsto_rectangleIntegral_rectangleTrans_comp_endAnnulusChart`), and the
  Hamiltonian term by dominated convergence.
* **The energy identity at the asymptotic orbits.** Let `D₀` and `D₁` be discs of the input loops
  at height `0` sharing their seam, and cap the output by the disc
  `TauCeti.Floer.pairOfPantsGluedDisc D₀ D₁ u` glued from them along `u`. If the energy density
  and the area density of `u` are integrable over `S`, then

  `∫_S E = A_{H_0}(x_0, D₀ ⋆ u|_0) + A_{H_1}(x_1, D₁ ⋆ u|_1) - A_{H_∞}(x_∞, D ⋆ u|_∞)
    - ∫_S R_K(u)`

  (`integral_floerEnergyDensity_pairOfPantsPerturbation_eq_asymptoticCappedAction` in
  `TauCeti.SmoothTwoForm.IsNondegenerate`). This is the capped energy identity
  `E = A_{H_1}(x_1, D_1) + A_{H_2}(x_2, D_2) - A_{H_0}(x_0, D_0) + ω(A) - ∫ R_K(u)` of a pair of
  pants, for the caps of the asymptotic orbits obtained by following `u` along the ends: the cap
  of the output is the one glued from the caps of the inputs along `u`, so the class `A` of `u`
  relative to these caps is zero.
* **The lower bound.** For a solution of the Floer equation with almost complex structures tamed
  by `ω` and `|H_q| ≤ B_q`, the energy is nonnegative and the curvature term is at most
  `B₀ + B₁ + B_∞`, so the combination of asymptotic capped actions is at least
  `-(B₀ + B₁ + B_∞)`
  (`neg_sum_le_asymptoticCappedAction_of_isComplexLinearMap` in
  `TauCeti.SmoothTwoForm.IsNondegenerate`): the action of the output, capped by the cap glued from
  the caps of the inputs, is at most the sum of the capped actions of the inputs plus
  `B₀ + B₁ + B_∞`. This is the action filtration bound behind the support of the coefficients of
  the pair-of-pants product.

The caps of the asymptotic orbits here are half-infinite: the cap classes of the orbits that they
determine are not constructed in this file.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the energy of the pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  energy identity of perturbed pseudoholomorphic curves.
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
open scoped Topology

namespace TauCeti

namespace Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- The **asymptotic capped action** of a loop `x` at the end `q` of the pair of pants, capped by a
map `D` of the plane followed by `u` along the whole end:

`∫ D^*ω ± ∫_{S_q} u^*ω + ∫₀¹ H(t, x(t)) dt`,

where `S_q` is the part of `S` beyond the height `0` on the end `q` and the sign is that of the
end. It is meant for a disc `D` of the loop of `u` at height `0` of the end and the asymptotic
orbit `x` of `u` along that end, and it is then the limit of the capped actions of the loops of
`u` at height `R` (`TauCeti.Floer.tendsto_cappedLoopAction_asymptoticCappedAction`). -/
noncomputable def asymptoticCappedAction (ω : RoughForm I M ℝ 2) (H : ℝ → M → ℝ) (u : ℝ × ℝ → M)
    (q : Puncture) (D : ℝ × ℝ → M) (x : ℝ → M) : ℝ :=
  rectangleIntegral ω D (0, 0) (1, 1) +
    q.endSign * (∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord q z).1},
      ω (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) +
    ∫ t in (0 : ℝ)..1, H t (x t)

theorem asymptoticCappedAction_def (ω : RoughForm I M ℝ 2) (H : ℝ → M → ℝ) (u : ℝ × ℝ → M)
    (q : Puncture) (D : ℝ × ℝ → M) (x : ℝ → M) :
    asymptoticCappedAction ω H u q D x =
      rectangleIntegral ω D (0, 0) (1, 1) +
        q.endSign * (∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord q z).1},
          ω (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) +
        ∫ t in (0 : ℝ)..1, H t (x t) :=
  (rfl)

variable [IsManifold I 1 M]

/-- **A disc carried out along a whole end.** Let `u` be a map of the pair of pants which is `C¹`
on `S`, with `u^*φ` integrable over `S` for a continuous two-form `φ`, and let `D` be a `C¹` map of
the plane ending at `s = 1` at the loop of `u` along the circle at height `0` of the end `q`. As
`R → ∞`, the integral of `φ` over `D` followed by `u` along the end annulus between the heights
`0` and `R` converges to the integral over `D` plus `±` the integral of `u^*φ` over the part of `S`
beyond the height `0` on the end `q`, with the sign of the end. -/
theorem tendsto_rectangleIntegral_rectangleTrans_comp_endAnnulusChart {φ : RoughForm I M ℝ 2}
    (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ φ (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    (q : Puncture) {D : ℝ × ℝ → M} (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h : ∀ t, D (1, t) = u (endChart q (0, t))) :
    Tendsto (fun R : ℝ ↦
        rectangleIntegral φ (rectangleTrans D (u ∘ endAnnulusChart q 0 R)) (0, 0) (1, 1)) atTop
      (𝓝 (rectangleIntegral φ D (0, 0) (1, 1) +
        q.endSign * ∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord q z).1},
          φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])) := by
  refine (((tendsto_setIntegral_preimage_truncation_inter hA
    (measurableSet_lt measurable_const (measurable_positiveEndCoord q).fst)).const_mul
      q.endSign).const_add _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [rectangleIntegral_rectangleTrans_comp_endAnnulusChart hφ hu q hD h hR, smul_eq_mul]

/-- **The capped end actions converge to the asymptotic capped action.** Let `u` be a map of the
pair of pants which is `C¹` on `S`, with `u^*ω` integrable over `S` for a continuous two-form `ω`,
let `H` be a bounded continuous Hamiltonian, and let `D` be a `C¹` map of the plane ending at
`s = 1` at the loop of `u` along the circle at height `0` of the end `q`. If the loops
`t ↦ u(φ_q(±R + i t))` of `u` along the circles at height `R` of the end converge pointwise to a
loop `x` as `R → ∞`, then their capped actions, each capped by `D` followed by `u` along the end
annulus between the heights `0` and `R`, converge to the asymptotic capped action of `x`. -/
theorem tendsto_cappedLoopAction_asymptoticCappedAction {ω : RoughForm I M ℝ 2}
    (hω : IsSmoothForm I 0 ω) {H : ℝ → M → ℝ} (hHc : Continuous (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    (q : Puncture) {D : ℝ × ℝ → M} (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h : ∀ t, D (1, t) = u (endChart q (0, t))) {x : ℝ → M}
    (hx : ∀ t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x t))) :
    Tendsto (fun R : ℝ ↦ cappedLoopAction ω H (fun t ↦ u (endChart q (q.endSign * R, t)))
        (rectangleTrans D (u ∘ endAnnulusChart q 0 R))) atTop
      (𝓝 (asymptoticCappedAction ω H u q D x)) := by
  simp only [cappedLoopAction_def, asymptoticCappedAction_def]
  refine (tendsto_rectangleIntegral_rectangleTrans_comp_endAnnulusChart hω hu hA q hD h).add ?_
  -- The end loops in the global coordinate `z = s + i t` of `ℂ`.
  simpa only [endChart_apply, Complex.equivRealProdCLM_symm_apply] using
    tendsto_intervalIntegral_endLoop (H := fun _ ↦ H) (fun _ ↦ hHc) (fun _ ↦ hB) hu.continuousOn
      (q := q) (by simpa only [endChart_apply, Complex.equivRealProdCLM_symm_apply] using hx)

end Floer

namespace SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}
  {H : Puncture → ℝ → M → ℝ}

/-- **The energy identity of a pair of pants at its capped asymptotic orbits.** Let `K` be the
pair-of-pants perturbation built from bounded period-one `C¹` Hamiltonians `H_q` on a
finite-dimensional manifold with a nondegenerate two-form `ω`, and let `u` be a map of the pair of
pants which is `C¹` on `S`, whose Floer energy density and symplectic area density are integrable
over `S`, and whose loops `t ↦ u(φ_q(±R + i t))` along the circles of the end `q` converge
pointwise to loops `x_q` as `R → ∞`. Let `D₀` and `D₁` be `C¹` maps of the plane which end at
`s = 1` at the loops of `u` along the input ends `0` and `1` at height `0` and share their seam.
Then the energy of `u` is the asymptotic capped actions of the inputs `x₀`, `x₁`, capped by `D₀` and
`D₁` followed by `u` along their ends, minus that of the output `x_∞`, capped by the disc glued
from `D₀` and `D₁` along `u` followed by `u` along the output end, minus the integrated
curvature. -/
theorem integral_floerEnergyDensity_pairOfPantsPerturbation_eq_asymptoticCappedAction
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x q t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      asymptoticCappedAction ω.val (H Puncture.zero) u Puncture.zero D₀ (x Puncture.zero) +
        asymptoticCappedAction ω.val (H Puncture.one) u Puncture.one D₁ (x Puncture.one) -
        asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
          (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  have hA' : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal := by
    simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using hA
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  have hend (q : Puncture) {D : ℝ × ℝ → M} (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
      (h : ∀ t, D (1, t) = u (endChart q (0, t))) :=
    tendsto_cappedLoopAction_asymptoticCappedAction hω₀ (hHs q).continuous (hB q) hu hA' q hD h
      (hx q)
  -- The three capped end actions at height `R` converge to the asymptotic capped actions, and
  -- their combination to the energy plus the integrated curvature.
  have hlim := ((hend Puncture.zero hD₀ h₀).add (hend Puncture.one hD₁ h₁)).sub
    (hend Puncture.inf (contMDiff_pairOfPantsGluedDisc hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁)
      (pairOfPantsGluedDisc_mk_one D₀ D₁ u))
  simp only [Puncture.endSign_zero, Puncture.endSign_one, Puncture.endSign_inf, one_mul,
    neg_one_mul] at hlim
  rw [eq_sub_iff_add_eq]
  exact tendsto_nhds_unique
    (hω.tendsto_signedSum_cappedLoopAction_pairOfPantsPerturbation hH hHs hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁
      hE)
    hlim

/-- **The capped asymptotic actions of a Floer pair of pants are bounded below.** Under the
hypotheses of
`IsNondegenerate.integral_floerEnergyDensity_pairOfPantsPerturbation_eq_asymptoticCappedAction`,
let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on `S` for almost complex structures
`J z` on the tangent spaces `T_{u(z)} M` tamed by the two-form. Since the energy is nonnegative and
the integrated curvature is at most `B₀ + B₁ + B_∞` in absolute value, the asymptotic capped
actions of the inputs minus that of the output, capped by the disc glued from the input caps along
`u`, is at least `-(B₀ + B₁ + B_∞)`. -/
theorem neg_sum_le_asymptoticCappedAction_of_isComplexLinearMap
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x q t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    -∑ q, B q ≤
      asymptoticCappedAction ω.val (H Puncture.zero) u Puncture.zero D₀ (x Puncture.zero) +
        asymptoticCappedAction ω.val (H Puncture.one) u Puncture.one D₁ (x Puncture.one) -
        asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
          (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) := by
  have hpos := setIntegral_nonneg (μ := volume) isOpen_thricePuncturedSphereReal.measurableSet
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  have hcurv := abs_le.1
    (abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_le ω hH hHs hB u
      thricePuncturedSphereReal)
  rw [hω.integral_floerEnergyDensity_pairOfPantsPerturbation_eq_asymptoticCappedAction hH hHs hB hu
    hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hx hE hA] at hpos
  linarith [hcurv.1]

end SmoothTwoForm.IsNondegenerate

end TauCeti
