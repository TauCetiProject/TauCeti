/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedAction

/-!
# The energy of a pair of pants at its capped asymptotic orbits

Let `K` be a perturbation datum on the pair of pants `S = ℂ ∖ {0, 1}` which is `C¹` on `S × M`
and equal to `H_q(t) dt` beyond some height `T₀` on each of the three ends, for bounded
period-one Hamiltonians `H_q`, such as the pair-of-pants perturbation
`TauCeti.Floer.pairOfPantsPerturbation`, the same perturbation with continuation necks
`TauCeti.Floer.pairOfPantsContinuationPerturbation`, or their sums with compactly supported
variations in the core of `S`. Let `u` be a map of `S` into a finite-dimensional manifold `M` with
a nondegenerate two-form `ω`, such as a closed symplectic manifold. Write
`ℓ_{q,R}(t) = u(φ_q(±R + i t))` for the loop of `u` along the circle at height `R` of the end `q`,
and suppose that these loops converge pointwise to loops `x_q` as `R → ∞`, the asymptotic orbits
of `u`. This file writes the energy identity of `u` over the whole of `S` through capped actions
of the asymptotic orbits themselves, and deduces the action bounds behind the support of the
coefficients of the pair-of-pants product and the energy cutoff of its moduli spaces.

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
* **The area through the caps.** Let `D₀` and `D₁` be discs of the input loops at height `0`
  sharing their seam, and cap the output by the disc `TauCeti.Floer.pairOfPantsGluedDisc D₀ D₁ u`
  glued from them along `u`. If `u^*φ` is integrable over `S` for a continuous two-form `φ`, then

  `∫_S u^*φ = φ(D₀) + φ(D₁) - φ(D₀ ⋆ u ⋆ D₁) + ∑ q, ∫_{S_q} u^*φ`

  (`TauCeti.Floer.setIntegral_eq_rectangleIntegral_pairOfPantsGluedDisc`), the limit of the area
  of the glued cap at height `R`
  (`TauCeti.Floer.rectangleIntegral_rectangleTrans_pairOfPantsGluedDisc_comp_endAnnulusChart`).
* **The energy identity at the asymptotic orbits.** If the energy density, the area density and
  the curvature term of `u` are integrable over `S`, then

  `∫_S E = A_{H_0}(x_0, D₀ ⋆ u|_0) + A_{H_1}(x_1, D₁ ⋆ u|_1) - A_{H_∞}(x_∞, D ⋆ u|_∞)
    - ∫_S R_K(u)`

  (`integral_floerEnergyDensity_eq_asymptoticCappedAction_of_eq_smul_endAngularForm` in
  `TauCeti.SmoothTwoForm.IsNondegenerate`), where `D` is the disc glued from `D₀` and `D₁` along
  `u`. This is the capped energy identity
  `E = A_{H_1}(x_1, D_1) + A_{H_2}(x_2, D_2) - A_{H_0}(x_0, D_0) + ω(A) - ∫ R_K(u)` of a pair of
  pants, for the caps of the asymptotic orbits obtained by following `u` along the ends: the cap
  of the output is the one glued from the caps of the inputs along `u`, so the class `A` of `u`
  relative to these caps is zero. It follows from the energy identity
  `∫_S E = ∫_S u^*ω + ∑ q, ±∫₀¹ H_q(t, x_q(t)) dt - ∫_S R_K(u)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_of_eq_smul_endAngularForm`)
  and the area through the caps.
* **The action bound and the energy cutoff.** Let `u` solve the Floer equation with almost complex
  structures tamed by `ω`, with `|∫_S R_K(u)| ≤ C`. Its energy density is nonnegative, and so
  integrable by the energy identity; no integrability of the energy needs to be assumed, and:
  - the combination of asymptotic capped actions is at least `-C`
    (`neg_le_asymptoticCappedAction_of_isComplexLinearMap_of_eq_smul_endAngularForm`): the action
    of the output, capped by the cap glued from the caps of the inputs, is at most the sum of the
    capped actions of the inputs plus `C`. This is the action filtration bound behind the support
    of the coefficients of the pair-of-pants product;
  - the energy is at most that combination plus `C`
    (`integral_floerEnergyDensity_le_asymptoticCappedAction_add_of_eq_smul_endAngularForm`): an
    upper bound on the capped actions bounds the energy, the energy cutoff behind the
    compactness of the moduli spaces contributing below a given action level.

  For the pair-of-pants perturbation with `|H_q| ≤ B_q` the curvature term is at most
  `B₀ + B₁ + B_∞` in absolute value
  (`neg_sum_le_asymptoticCappedAction_of_isComplexLinearMap`,
  `integral_floerEnergyDensity_pairOfPantsPerturbation_le_asymptoticCappedAction_add`), and for
  the pair of pants with continuation necks from `G_q` to `H_q`, with `|G_q|, |H_q| ≤ B_q` and
  `|H_q - G_q| ≤ D_q`, it is at most `∑ q, (B_q + D_q)`, whatever the neck positions
  (`neg_sum_le_asymptoticCappedAction_of_pairOfPantsContinuationPerturbation`,
  `integral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le_asymptoticCappedAction_add`).
  The theorems for these two data are in `TauCeti.SmoothTwoForm.IsNondegenerate`.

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


/-- **The area of a pair of pants through caps carried out along its ends.** Let `u` be a map of
the pair of pants which is `C¹` on `S`, with `u^*φ` integrable over `S` for a continuous two-form
`φ`, and let `D₀` and `D₁` be `C¹` maps of the plane which end at `s = 1` at the loops of `u` along
the input ends `0` and `1` at height `0` and share their seam. Then the integral of `u^*φ` over
`S` is the integral of `φ` over `D₀` and over `D₁`, minus that over the disc glued from them along
`u`, plus the integrals of `u^*φ` over the parts of `S` beyond the height `0` on the three ends. -/
theorem setIntegral_eq_rectangleIntegral_pairOfPantsGluedDisc {φ : RoughForm I M ℝ 2}
    (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ φ (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {D₀ D₁ : ℝ × ℝ → M} (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀)
    (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) :
    ∫ z in thricePuncturedSphereReal,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      rectangleIntegral φ D₀ (0, 0) (1, 1) + rectangleIntegral φ D₁ (0, 0) (1, 1) -
        rectangleIntegral φ (pairOfPantsGluedDisc D₀ D₁ u) (0, 0) (1, 1) +
        ∑ q, ∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord q z).1},
          φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  -- Both sides are limits of the area over the truncation `S_R`, which is the area of the input
  -- caps carried out to height `R` minus that of the glued cap carried out to height `R`.
  have hlim := ((tendsto_rectangleIntegral_rectangleTrans_comp_endAnnulusChart hφ hu hA
    Puncture.zero hD₀ h₀).add (tendsto_rectangleIntegral_rectangleTrans_comp_endAnnulusChart hφ hu
      hA Puncture.one hD₁ h₁)).sub (tendsto_rectangleIntegral_rectangleTrans_comp_endAnnulusChart
        hφ hu hA Puncture.inf (contMDiff_pairOfPantsGluedDisc hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁)
        (pairOfPantsGluedDisc_mk_one D₀ D₁ u))
  refine (tendsto_nhds_unique (tendsto_setIntegral_truncation hA) (hlim.congr' ?_)).trans ?_
  · filter_upwards [eventually_ge_atTop 0] with R hR
    rw [rectangleIntegral_rectangleTrans_pairOfPantsGluedDisc_comp_endAnnulusChart hφ hu hD₀ hD₁
      h₀₁ h₁₀ h₀ h₁ hR]
    ring
  · simp only [Puncture.sum_univ, Puncture.endSign_zero, Puncture.endSign_one,
      Puncture.endSign_inf]
    ring

end Floer

namespace SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}

/-! ### Data which are cylindrical on the ends -/

omit [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] in
/-- The integrals of bounded continuous Hamiltonians along the end loops of `u` converge to their
integrals along the asymptotic orbits. -/
private theorem tendsto_intervalIntegral_endChart {H : Puncture → ℝ → M → ℝ}
    (hHc : ∀ q, Continuous (uncurry (H q))) {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {u : ℝ × ℝ → M} (hu : ContinuousOn u thricePuncturedSphereReal) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x q t)))
    (q : Puncture) :
    Tendsto (fun σ ↦ ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * σ, t)))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, H q t (x q t))) := by
  simpa only [endChart_apply, Complex.equivRealProdCLM_symm_apply] using
    tendsto_intervalIntegral_endLoop hHc hB hu (q := q)
      (by simpa only [endChart_apply, Complex.equivRealProdCLM_symm_apply] using hx q)

/-- **The energy identity at the capped asymptotic orbits, for data cylindrical on the ends.** Let
`ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, and let `K` be a perturbation
datum on `S` which is `C¹` on `S × M` and equal to `H_q(t) dt` beyond the height `T₀` on each end
`q`, for bounded continuous period-one Hamiltonians `H_q`. Let `u` be a map of the pair of pants
which is `C¹` on `S`, whose Floer energy density, symplectic area density and curvature term are
integrable over `S`, and whose loops `t ↦ u(φ_q(±R + i t))` along the circles of the end `q`
converge pointwise to loops `x_q` as `R → ∞`. Let `D₀` and `D₁` be `C¹` maps of the plane which
end at `s = 1` at the loops of `u` along the input ends `0` and `1` at height `0` and share their
seam. Then the energy of `u` is the asymptotic capped actions of the inputs `x₀`, `x₁`, capped by
`D₀` and `D₁` followed by `u` along their ends, minus that of the output `x_∞`, capped by the disc
glued from `D₀` and `D₁` along `u` followed by `u` along the output end, minus the integrated
curvature. -/
theorem integral_floerEnergyDensity_eq_asymptoticCappedAction_of_eq_smul_endAngularForm
    (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHc : ∀ q, Continuous (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x q t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      asymptoticCappedAction ω.val (H Puncture.zero) u Puncture.zero D₀ (x Puncture.zero) +
        asymptoticCappedAction ω.val (H Puncture.one) u Puncture.one D₁ (x Puncture.one) -
        asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
          (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  -- The complement of `S` is null, so integrals over `S` are integrals over the plane.
  have hS : volume.restrict thricePuncturedSphereReal = volume :=
    Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal
  have hA' : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal := by
    simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using hA
  have harea := setIntegral_eq_rectangleIntegral_pairOfPantsGluedDisc
    (ω.isSmoothForm.of_le (by simp)) hu hA' hD₀ hD₁ h₀₁ h₁₀ h₀ h₁
  rw [IntegrableOn, hS] at hE hA hR
  rw [hS] at harea
  -- The energy is the area plus the Hamiltonian terms at the asymptotic orbits minus the
  -- curvature, and the area is that of the caps carried out along the ends.
  rw [hS, hω.integral_floerEnergyDensity_of_eq_smul_endAngularForm hK hKH hH hu hE hA hR
    (tendsto_intervalIntegral_endChart hHc hB hu.continuousOn hx)]
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag]
  rw [harea]
  simp only [asymptoticCappedAction_def, Puncture.sum_univ, Puncture.endSign_zero,
    Puncture.endSign_one, Puncture.endSign_inf]
  ring

/-- The energy density of a Floer solution for tamed almost complex structures, along a datum
cylindrical on the ends, is integrable over `S`. -/
private theorem integrableOn_floerEnergyDensity_of_isComplexLinearMap (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHc : ∀ q, Continuous (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x q t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal :=
  (hω.integrable_floerEnergyDensity_of_eq_smul_endAngularForm hK hKH hH hu
    (fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz))
    (by rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal]
      at hA)
    (by rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal]
      at hR)
    (tendsto_intervalIntegral_endChart hHc hB hu.continuousOn hx)).integrableOn

/-- **The capped asymptotic actions of a Floer pair of pants are bounded below, for data
cylindrical on the ends.** Under the hypotheses of
`IsNondegenerate.integral_floerEnergyDensity_eq_asymptoticCappedAction_of_eq_smul_endAngularForm`,
without integrability of the energy density, let `u` solve the Floer equation
`(du - X_K)^{0,1} = 0` on `S` for almost complex structures `J z` on the tangent spaces
`T_{u(z)} M` tamed by the two-form, with integrated curvature at most `C` in absolute value. Then
the asymptotic capped actions of the inputs minus that of the output, capped by the disc glued
from the input caps along `u`, is at least `-C`. -/
theorem neg_le_asymptoticCappedAction_of_isComplexLinearMap_of_eq_smul_endAngularForm
    (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHc : ∀ q, Continuous (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x q t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal)
    {C : ℝ} (hC : |∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ C)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) :
    -C ≤
      asymptoticCappedAction ω.val (H Puncture.zero) u Puncture.zero D₀ (x Puncture.zero) +
        asymptoticCappedAction ω.val (H Puncture.one) u Puncture.one D₁ (x Puncture.one) -
        asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
          (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) := by
  have hpos := setIntegral_nonneg (μ := volume) isOpen_thricePuncturedSphereReal.measurableSet
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  rw [hω.integral_floerEnergyDensity_eq_asymptoticCappedAction_of_eq_smul_endAngularForm hK hKH
    hH hHc hB hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hx
    (integrableOn_floerEnergyDensity_of_isComplexLinearMap hω hK hKH hH hHc hB hu hx hA hR hJ
      hfloer) hA hR] at hpos
  linarith [(abs_le.1 hC).1]

/-- **The energy cutoff of a Floer pair of pants, for data cylindrical on the ends.** Under the
hypotheses of
`IsNondegenerate.neg_le_asymptoticCappedAction_of_isComplexLinearMap_of_eq_smul_endAngularForm`,
the energy of the Floer solution `u` is at most the asymptotic capped actions of the inputs minus
that of the output, capped by the disc glued from the input caps along `u`, plus `C`. So an upper
bound on the capped actions bounds the energy. -/
theorem integral_floerEnergyDensity_le_asymptoticCappedAction_add_of_eq_smul_endAngularForm
    (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHc : ∀ q, Continuous (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x q t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal)
    {C : ℝ} (hC : |∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ C)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z ≤
      asymptoticCappedAction ω.val (H Puncture.zero) u Puncture.zero D₀ (x Puncture.zero) +
        asymptoticCappedAction ω.val (H Puncture.one) u Puncture.one D₁ (x Puncture.one) -
        asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
          (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) + C := by
  rw [hω.integral_floerEnergyDensity_eq_asymptoticCappedAction_of_eq_smul_endAngularForm hK hKH
    hH hHc hB hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hx
    (integrableOn_floerEnergyDensity_of_isComplexLinearMap hω hK hKH hH hHc hB hu hx hA hR hJ
      hfloer) hA hR]
  linarith [(abs_le.1 hC).1]

/-! ### The pair-of-pants perturbation -/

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
          z (u z) :=
  hω.integral_floerEnergyDensity_eq_asymptoticCappedAction_of_eq_smul_endAngularForm
    (fun w x ↦ contMDiffAt_pairOfPantsPerturbation hH hHs w x)
    (fun _ _ x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) hH
    (fun q ↦ (hHs q).continuous) hB hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hx hE hA
    (integrableOn_hamiltonianCurvature_pairOfPantsPerturbation ω hH hHs hu.continuousOn)

/-- **The capped asymptotic actions of a Floer pair of pants are bounded below.** Under the
hypotheses of
`IsNondegenerate.integral_floerEnergyDensity_pairOfPantsPerturbation_eq_asymptoticCappedAction`,
without integrability of the energy density, let `u` solve the Floer equation
`(du - X_K)^{0,1} = 0` on `S` for almost complex structures `J z` on the tangent spaces
`T_{u(z)} M` tamed by the two-form. Since the energy is nonnegative and the integrated curvature is
at most `B₀ + B₁ + B_∞` in absolute value, the asymptotic capped actions of the inputs minus that of
the output, capped by the disc glued from the input caps along `u`, is at least
`-(B₀ + B₁ + B_∞)`. -/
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
          (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) :=
  hω.neg_le_asymptoticCappedAction_of_isComplexLinearMap_of_eq_smul_endAngularForm
    (fun w x ↦ contMDiffAt_pairOfPantsPerturbation hH hHs w x)
    (fun _ _ x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) hH
    (fun q ↦ (hHs q).continuous) hB hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hx hA
    (integrableOn_hamiltonianCurvature_pairOfPantsPerturbation ω hH hHs hu.continuousOn)
    (abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_le ω hH hHs hB u _) hJ hfloer

/-- **The energy cutoff of a Floer pair of pants.** Under the hypotheses of
`IsNondegenerate.neg_sum_le_asymptoticCappedAction_of_isComplexLinearMap`, the energy of the Floer
solution `u` is at most the asymptotic capped actions of the inputs minus that of the output,
capped by the disc glued from the input caps along `u`, plus `B₀ + B₁ + B_∞`. -/
theorem integral_floerEnergyDensity_pairOfPantsPerturbation_le_asymptoticCappedAction_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x q t)))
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
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z ≤
      asymptoticCappedAction ω.val (H Puncture.zero) u Puncture.zero D₀ (x Puncture.zero) +
        asymptoticCappedAction ω.val (H Puncture.one) u Puncture.one D₁ (x Puncture.one) -
        asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
          (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) + ∑ q, B q :=
  hω.integral_floerEnergyDensity_le_asymptoticCappedAction_add_of_eq_smul_endAngularForm
    (fun w x ↦ contMDiffAt_pairOfPantsPerturbation hH hHs w x)
    (fun _ _ x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) hH
    (fun q ↦ (hHs q).continuous) hB hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hx hA
    (integrableOn_hamiltonianCurvature_pairOfPantsPerturbation ω hH hHs hu.continuousOn)
    (abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_le ω hH hHs hB u _) hJ hfloer

/-! ### The pair-of-pants perturbation with continuation necks -/

/-- **The capped asymptotic actions of a Floer pair of pants with continuation necks are bounded
below.** Let `K` be the pair-of-pants perturbation with continuation necks at the positions `L_q`
from period-one `C¹` Hamiltonians `G_q` to `H_q` on a finite-dimensional manifold with a
nondegenerate two-form `ω`, with `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ D_q`. Let `u` be a map of
the pair of pants which is `C¹` on `S`, with integrable symplectic area density over `S`, whose
loops along the circles of the end `q` converge pointwise to loops `x_q`, and which solves the
Floer equation `(du - X_K)^{0,1} = 0` on `S` for almost complex structures tamed by the two-form.
Let `D₀` and `D₁` be `C¹` maps of the plane which end at `s = 1` at the loops of `u` along the
input ends `0` and `1` at height `0` and share their seam. Then the asymptotic capped actions of
the outer Hamiltonians at the inputs minus that at the output, capped by the disc glued from the
input caps along `u`, is at least `-∑ q, (B_q + D_q)`, whatever the neck positions. -/
theorem neg_sum_le_asymptoticCappedAction_of_pairOfPantsContinuationPerturbation
    (hω : ω.IsNondegenerate) {G : Puncture → ℝ → M → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B D : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q) (L : Puncture → ℝ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x q t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    -∑ q, (B q + D q) ≤
      asymptoticCappedAction ω.val (H Puncture.zero) u Puncture.zero D₀ (x Puncture.zero) +
        asymptoticCappedAction ω.val (H Puncture.one) u Puncture.one D₁ (x Puncture.one) -
        asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
          (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) :=
  hω.neg_le_asymptoticCappedAction_of_isComplexLinearMap_of_eq_smul_endAngularForm
    (fun w x ↦ contMDiffAt_pairOfPantsContinuationPerturbation_prod hG hH hGs hHs L w x)
    (fun _ _ x hw ↦ pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le hw x) hH
    (fun q ↦ (hHs q).continuous) hHB hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hx hA
    (ω.integrableOn_hamiltonianCurvature_pairOfPantsContinuationPerturbation hG hH hGs hHs L
      hu.continuousOn)
    (ω.abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le hG hH hGs hHs
      hGB hHB hD L u _) hJ hfloer

/-- **The energy cutoff of a Floer pair of pants with continuation necks.** Under the hypotheses
of `IsNondegenerate.neg_sum_le_asymptoticCappedAction_of_pairOfPantsContinuationPerturbation`, the
energy of the Floer solution `u` is at most the asymptotic capped actions of the outer
Hamiltonians at the inputs minus that at the output, capped by the disc glued from the input caps
along `u`, plus `∑ q, (B_q + D_q)`, whatever the neck positions. -/
theorem
    integral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le_asymptoticCappedAction_add
    (hω : ω.IsNondegenerate) {G : Puncture → ℝ → M → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B D : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q) (L : Puncture → ℝ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x q t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦
            pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z ≤
      asymptoticCappedAction ω.val (H Puncture.zero) u Puncture.zero D₀ (x Puncture.zero) +
        asymptoticCappedAction ω.val (H Puncture.one) u Puncture.one D₁ (x Puncture.one) -
        asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
          (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) + ∑ q, (B q + D q) :=
  hω.integral_floerEnergyDensity_le_asymptoticCappedAction_add_of_eq_smul_endAngularForm
    (fun w x ↦ contMDiffAt_pairOfPantsContinuationPerturbation_prod hG hH hGs hHs L w x)
    (fun _ _ x hw ↦ pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le hw x) hH
    (fun q ↦ (hHs q).continuous) hHB hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hx hA
    (ω.integrableOn_hamiltonianCurvature_pairOfPantsContinuationPerturbation hG hH hGs hHs L
      hu.continuousOn)
    (ω.abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le hG hH hGs hHs
      hGB hHB hD L u _) hJ hfloer

end SmoothTwoForm.IsNondegenerate

end TauCeti
