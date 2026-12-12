/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Fredholm.LevelSet.Parametric
public import TauCeti.Analysis.Normed.Group.Lipschitz
public import TauCeti.Analysis.ODE.TrajectoryOperator.Section
import TauCeti.Analysis.Calculus.FDeriv.ParametricSum
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Topology.Algebra.Equicontinuity
import TauCeti.Topology.ContinuousMap.Bounded.Normed

/-!
# The parametric trajectory section over finitely many vector-field variations

Let `V : ℝ → F → F` be a time-dependent vector field on a real Banach space `F`, `γ : ℝ → F` a
reference path with bounded range, and `Y₁, …, Y_N` finitely many further time-dependent vector
fields, the **variations**. For a parameter `l ∈ ℝᴺ` the perturbed field is
`V_l = V + ∑ lᵢ Yᵢ`. The transversality theory of trajectories does not study the trajectories of
a single field but of the whole family `V_l`: their union over `l` is the universal moduli space,
and its projection to the parameter space is the Fredholm map to which the Sard–Smale theorem
applies.

Around `γ` the family is the map

`(ξ, l) ↦ ξ' - (V_l s (γ + ξ) - V s γ) = (ξ' - (V s (γ + ξ) - V s γ)) - ∑ lᵢ Yᵢ s (γ + ξ)`

from `W^{1,p}(ℝ, F) × ℝᴺ` to `Lᵖ(ℝ, F)`, `1 ≤ p < ∞`. Its first part is the time-dependent
trajectory section `TauCeti.WeakDerivStep.boundedTimeDependentTrajectorySection` of `V` around
`γ`; this file adds the second. The fields are jointly continuous and Lipschitz on every closed
ball around `0`, with constants independent of time, as for
`TauCeti.WeakDerivStep.boundedTimeDependentTrajectorySection`.

Time dependence of the variations is what the transversality arguments need. A variation
localized near a point of a trajectory, read in charts that move along a reference path, is
time-dependent; so are the perturbations of the negative gradient equation supported in a finite
time window, as on the edges of the flow trees of the Morse cup product.

* **The variation term.** `TauCeti.WeakDerivStep.trajectoryVariationTerm` is the map
  `ξ ↦ (s ↦ -Y s (γ s + ξ s))` from `W^{1,p}(ℝ, F)` to `Lᵖ(ℝ, F)`, where `ξ` is read through its
  continuous representative. When `s ↦ Y s (γ s)` lies in `Lᵖ`, it is given by this formula
  (`TauCeti.WeakDerivStep.trajectoryVariationTerm_apply_ae`), and it differs from the trajectory
  section of `Y` by the derivative `ξ ↦ ξ'` and the constant class of `s ↦ Y s (γ s)`
  (`TauCeti.WeakDerivStep.trajectoryVariationTerm_eq`). So it is as regular as that section
  (`TauCeti.WeakDerivStep.contDiff_trajectoryVariationTerm`). When the variation is supported
  in a finite time window, or away from the ends of `γ`, `s ↦ Y s (γ s)` has compact support.
* **The parametric trajectory section.**
  `TauCeti.WeakDerivStep.parametricTimeDependentTrajectorySection` is `(ξ, l) ↦ S(ξ) + ∑ lᵢ Nᵢ(ξ)`
  on `W^{1,p}(ℝ, F) × (ι → ℝ)`, with `S` the trajectory section of `V` and `Nᵢ` the variation term
  of `Yᵢ`. Pointwise it is `ξ' - (V_l s (γ + ξ) - V s γ)`
  (`TauCeti.WeakDerivStep.parametricTimeDependentTrajectorySection_apply_ae`). It is the trajectory
  section of `V_l` shifted by the change `-∑ lᵢ Yᵢ s (γ s)` of the residual of the reference path
  (`TauCeti.WeakDerivStep.parametricTimeDependentTrajectorySection_eq`), so its level sets are the
  trajectories of the perturbed fields
  (`TauCeti.WeakDerivStep.parametricTimeDependentTrajectorySection_eq_iff_isIntegralCurve`): when
  `γ` is an integral curve of `V`, `(ξ, l)` is a zero exactly when `γ + ξ` is an integral curve of
  `V_l` (`TauCeti.WeakDerivStep.parametricTimeDependentTrajectorySection_eq_zero_iff`). These zeros
  form the universal moduli space near `γ`.
* **Regularity and linearization.** With the derivatives of the fields bundled into bounded
  continuous families `V' : F → (ℝ →ᵇ (F →L[ℝ] F))`, uniformly `Cⁿ` on closed balls, the
  parametric section is `C^{n+1}`
  (`TauCeti.WeakDerivStep.contDiff_parametricTimeDependentTrajectorySection`). Its strict derivative
  at `(ξ₀, l₀)` is `(ξ, μ) ↦ ξ' + A ξ + ∑ μᵢ Nᵢ(ξ₀)`, where `A s = -(DV + ∑ l₀ᵢ DYᵢ) s (γ s + ξ₀ s)`
  is minus the derivative of `V_{l₀}` along the path
  (`TauCeti.WeakDerivStep.hasStrictFDerivAt_parametricTimeDependentTrajectorySection`): the first
  component is the linearized operator of the perturbed equation at `γ + ξ₀`, and at `(0, 0)` the
  second is `μ ↦ -∑ μᵢ Yᵢ s (γ s)`, the universal linearization in the direction of the
  variations. So the derivative at `(0, 0)` is onto exactly when the range of the linearized
  operator and the classes of the `s ↦ Yᵢ s (γ s)` together span `Lᵖ`
  (`TauCeti.WeakDerivStep.surjective_fderiv_parametricTimeDependentTrajectorySection_zero_iff`).
* **Local parametric transversality.** Let `γ` be an integral curve of `V` along which the
  linearized operator `D_γ ξ = ξ' - DV(γ) ξ` is Fredholm, and suppose that its range and the
  classes of the `s ↦ Yᵢ s (γ s)` span `Lᵖ`. If the derivatives of the fields are uniformly `Cⁿ`
  on closed balls, so that the section is `C^{n+1}`, and `n + 1` is above Smale's threshold
  `max (index D_γ, 0)`, then near `(0, 0)` the parameters `l` carrying a trajectory `γ + ξ` of
  `V_l` whose linearized operator is not onto form a nowhere dense set
  (`exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_of_uniformContDiffOn`, in
  the namespace `TauCeti.WeakDerivStep`). This is the local Sard–Smale theorem
  `TauCeti.exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl` for the parametric
  section.

**Fields independent of time.** On a proper space (for instance a finite-dimensional one), a
locally Lipschitz field `V : F → F` with variations `Yᵢ : F → F` gives the parametric trajectory
section `TauCeti.WeakDerivStep.parametricTrajectorySection`, the case of the constant families
(`TauCeti.WeakDerivStep.parametricTimeDependentTrajectorySection_const`). Its properties are read
off from the time-dependent ones, with the regularity of the fields stated as `ContDiff`: the
derivatives of a `C^{n+1}` field are uniformly `Cⁿ` on the compact closed balls. In particular
`TauCeti.WeakDerivStep.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator` is
local parametric transversality for `Cⁿ` fields with `n > max (index D_γ, 0)`.

The construction is that of the parametric Floer section
`TauCeti.SymplecticForm.parametricFloerSection` over finitely many Hamiltonian variations, for the
ordinary differential equation `u' = V(u)` in place of the Floer equation. For gradient fields
`V = -∇f` and potential variations `Yᵢ = -∇hᵢ`, the perturbed fields are the negative gradients of
`f + ∑ lᵢ hᵢ`; this case is `TauCeti.Analysis.Calculus.Morse.MorseSmale.ParametricSection`.

## Main definitions

* `TauCeti.WeakDerivStep.trajectoryVariationTerm`: the map `ξ ↦ (s ↦ -Y s (γ s + ξ s))`.
* `TauCeti.WeakDerivStep.parametricTimeDependentTrajectorySection`: the map
  `(ξ, l) ↦ ξ' - (V_l s (γ + ξ) - V s γ)`.
* `TauCeti.WeakDerivStep.parametricTrajectorySection`: its case of fields independent of time.

## Main results

* `TauCeti.WeakDerivStep.parametricTimeDependentTrajectorySection_eq_iff_isIntegralCurve` and
  `TauCeti.WeakDerivStep.parametricTimeDependentTrajectorySection_eq_zero_iff`: its level sets are
  the trajectories of the perturbed fields.
* `TauCeti.WeakDerivStep.contDiff_parametricTimeDependentTrajectorySection`: it is `C^{n+1}` when
  the derivatives of the fields are uniformly `Cⁿ` on closed balls.
* `TauCeti.WeakDerivStep.hasStrictFDerivAt_parametricTimeDependentTrajectorySection` and
  `TauCeti.WeakDerivStep.fderiv_parametricTimeDependentTrajectorySection`: its derivative is the
  linearized operator of the perturbed equation together with the variation terms;
  `TauCeti.WeakDerivStep.hasStrictFDerivAt_parametricTimeDependentTrajectorySection_mk` at a fixed
  parameter.
* `TauCeti.WeakDerivStep.surjective_fderiv_parametricTimeDependentTrajectorySection_zero_iff`: its
  derivative at `(0, 0)` is onto exactly when the variations span the cokernel of the linearized
  operator.
* `exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_of_uniformContDiffOn`, in
  the namespace `TauCeti.WeakDerivStep`: local parametric transversality for the trajectories near
  `γ` of time-dependent fields.
* `TauCeti.WeakDerivStep.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator`: the
  same for `Cⁿ` fields independent of time.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics **111**, Birkhäuser, 1993, Chapter 2
  (the trajectory section on Sobolev paths and transversality of its universal version).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.2 and Appendix A.3 (the universal moduli space
  and parametric transversality).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  Atlantis Studies in Dynamical Systems 6, Atlantis Press/Springer, 2018 (transversality of
  negative gradient flows under time-dependent perturbations).
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology ZeroAtInfty

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] {γ : ℝ → F}

/-! ### The variation term -/

section VariationTerm

variable {Y : ℝ → F → F}

open scoped Classical in
/-- **The variation term** of a time-dependent vector field `Y` around a reference path `γ`: the
map from `W^{1,p}(ℝ, F)` to `Lᵖ(ℝ, F)` sending `ξ` to the class of `s ↦ -Y s (γ s + ξ s)`, with `ξ`
read through its continuous representative. Up to the constant class of `s ↦ Y s (γ s)`, it is the
change of the trajectory section at `ξ` when the field `V` is replaced by `V + Y`
(`TauCeti.WeakDerivStep.parametricTimeDependentTrajectorySection_eq`). A variation independent of
time is the constant family `fun _ ↦ Y`. The expression lies in `Lᵖ` under the hypotheses of
`TauCeti.WeakDerivStep.trajectoryVariationTerm_apply_ae`; when it does not, the value is `0`. -/
def trajectoryVariationTerm (Y : ℝ → F → F) (γ : ℝ → F) (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  if h : MemLp (fun t ↦ -Y t (γ t + toZeroAtInfty (F := F) hp ξ t)) p
      (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) then h.toLp _ else 0

/-- For a jointly continuous time-dependent field `Y`, Lipschitz on every closed ball around `0`
uniformly in time, with `s ↦ Y s (γ s)` in `Lᵖ`, along a reference path `γ` with bounded range,
`s ↦ -Y s (γ s + ξ s)` lies in `Lᵖ` for every Sobolev path `ξ`: its difference with
`s ↦ -Y s (γ s)` is bounded by a multiple of `‖ξ s‖`. -/
private theorem memLp_neg_apply_add_toZeroAtInfty (hp : p ≠ ∞)
    (hY : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (Y t) (closedBall 0 R))
    (hYc : Continuous (uncurry Y)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ))
    (hYγ : MemLp (fun t ↦ Y t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    MemLp (fun t ↦ -Y t (γ t + toZeroAtInfty (F := F) hp ξ t)) p
      (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  ((memLp_apply_add_toZeroAtInfty_sub_of_isBounded_range hp hY hYc hγ hb ξ).add hYγ).neg.ae_eq
    (.of_forall fun t ↦ by simp)

/-- The pointwise formula for the variation term: for a jointly continuous time-dependent field
`Y`, Lipschitz on every closed ball around `0` uniformly in time, with `s ↦ Y s (γ s)` in `Lᵖ`,
along a reference path `γ` with bounded range, the variation term at `ξ` is almost everywhere
`s ↦ -Y s (γ s + ξ s)`. -/
theorem trajectoryVariationTerm_apply_ae (hp : p ≠ ∞)
    (hY : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (Y t) (closedBall 0 R))
    (hYc : Continuous (uncurry Y)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ))
    (hYγ : MemLp (fun t ↦ Y t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    trajectoryVariationTerm Y γ hp ξ =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ -Y t (γ t + toZeroAtInfty (F := F) hp ξ t) := by
  have h := memLp_neg_apply_add_toZeroAtInfty hp hY hYc hγ hb hYγ ξ
  simp only [trajectoryVariationTerm, h, ↓reduceDIte]
  exact h.coeFn_toLp

/-- The variation term at the reference path is the class of `s ↦ -Y s (γ s)`. -/
theorem trajectoryVariationTerm_zero (hp : p ≠ ∞)
    (hY : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (Y t) (closedBall 0 R))
    (hYc : Continuous (uncurry Y)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ))
    (hYγ : MemLp (fun t ↦ Y t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) :
    trajectoryVariationTerm Y γ hp 0 = -hYγ.toLp _ := by
  refine Lp.ext ?_
  filter_upwards [trajectoryVariationTerm_apply_ae hp hY hYc hγ hb hYγ 0,
    Lp.coeFn_neg (hYγ.toLp _), hYγ.coeFn_toLp] with t h₁ h₂ h₃
  rw [h₁, h₂, Pi.neg_apply, h₃]
  simp

/-- **The variation term is the trajectory section of `Y` up to affine terms.** For a jointly
continuous time-dependent field `Y`, Lipschitz on every closed ball around `0` uniformly in time,
with `s ↦ Y s (γ s)` in `Lᵖ`, along a reference path `γ` with bounded range, the variation term
`ξ ↦ -Y s (γ + ξ)` is the trajectory section `ξ ↦ ξ' - (Y s (γ + ξ) - Y s γ)` of `Y`, minus the
derivative `ξ ↦ ξ'` (the trajectory operator with coefficient `0`), minus the class of
`s ↦ Y s (γ s)`. -/
theorem trajectoryVariationTerm_eq (hp : p ≠ ∞)
    (hY : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (Y t) (closedBall 0 R))
    (hYc : Continuous (uncurry Y)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ))
    (hYγ : MemLp (fun t ↦ Y t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    trajectoryVariationTerm Y γ hp ξ =
      boundedTimeDependentTrajectorySection Y γ hY hYc hγ hb hp ξ - trajectoryOperator 0 ξ -
        hYγ.toLp _ := by
  refine Lp.ext ?_
  filter_upwards [trajectoryVariationTerm_apply_ae hp hY hYc hγ hb hYγ ξ,
    Lp.coeFn_sub (boundedTimeDependentTrajectorySection Y γ hY hYc hγ hb hp ξ -
      trajectoryOperator 0 ξ) (hYγ.toLp _),
    Lp.coeFn_sub (boundedTimeDependentTrajectorySection Y γ hY hYc hγ hb hp ξ)
      (trajectoryOperator 0 ξ),
    boundedTimeDependentTrajectorySection_apply_ae hY hYc hγ hb hp ξ,
    trajectoryOperator_apply_ae 0 ξ,
    Lp.coeFn_zero (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)), hYγ.coeFn_toLp]
    with t h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₂, Pi.sub_apply, h₃, Pi.sub_apply, h₄, h₅, h₆, h₇]
  simp

/-- The variation term is continuous. -/
@[fun_prop]
theorem continuous_trajectoryVariationTerm (hp : p ≠ ∞)
    (hY : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (Y t) (closedBall 0 R))
    (hYc : Continuous (uncurry Y)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ))
    (hYγ : MemLp (fun t ↦ Y t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) :
    Continuous (trajectoryVariationTerm Y γ hp) := by
  rw [funext (trajectoryVariationTerm_eq hp hY hYc hγ hb hYγ)]
  exact ((continuous_boundedTimeDependentTrajectorySection hY hYc hγ hb hp).sub
    (trajectoryOperator 0).continuous).sub continuous_const

/-- **The variation term is strictly differentiable.** If each `Y t` has derivative `Y' t x` at
every point `x`, with the family `Y'` uniformly equicontinuous on every closed ball around `0`,
then at every Sobolev path `ξ₀` the variation term is strictly differentiable, with derivative
`ξ ↦ A ξ` for `A s = -Y' s (γ s + ξ₀ s)`, written as the difference of the trajectory operators
with coefficients `A` and `0`. -/
theorem hasStrictFDerivAt_trajectoryVariationTerm (hp : p ≠ ∞)
    (hY : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (Y t) (closedBall 0 R))
    (hYc : Continuous (uncurry Y)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ))
    (hYγ : MemLp (fun t ↦ Y t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    {Y' : ℝ → F → F →L[ℝ] F} (hY' : ∀ t x, HasFDerivAt (Y t) (Y' t x) x)
    (hY'e : ∀ R, UniformEquicontinuousOn Y' (closedBall 0 R))
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ -Y' t (γ t + toZeroAtInfty (F := F) hp ξ₀ t)) :
    HasStrictFDerivAt (trajectoryVariationTerm Y γ hp)
      (trajectoryOperator AL - trajectoryOperator 0) ξ₀ := by
  have hD : HasStrictFDerivAt (trajectoryOperator (F := F) (p := p) (mu := volume) (Omega := ⊤) 0)
      (trajectoryOperator 0) ξ₀ :=
    ContinuousLinearMap.hasStrictFDerivAt _
  rw [funext (trajectoryVariationTerm_eq hp hY hYc hγ hb hYγ)]
  exact ((hasStrictFDerivAt_boundedTimeDependentTrajectorySection hY hYc hγ hb hp hY' hY'e
    hAL).sub hD).sub_const _

/-- **The variation term is `C^{n+1}`.** Let `γ` be continuous with bounded range, and let the
derivatives of the maps `Y t` be bundled into bounded continuous families
`Y' : F → (ℝ →ᵇ (F →L[ℝ] F))`, uniformly `Cⁿ` (`TauCeti.UniformContDiffOn`) on every closed ball
around `0`. Then the variation term is `C^{n+1}`. -/
theorem contDiff_trajectoryVariationTerm (hp : p ≠ ∞)
    (hY : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (Y t) (closedBall 0 R))
    (hYc : Continuous (uncurry Y)) (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ))
    (hYγ : MemLp (fun t ↦ Y t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) {n : ℕ}
    {Y' : F → ℝ →ᵇ (F →L[ℝ] F)} (hY' : ∀ t x, HasFDerivAt (Y t) (Y' x t) x)
    (hY'n : ∀ R, UniformContDiffOn ℝ n Y' (closedBall 0 R)) :
    ContDiff ℝ (n + 1) (trajectoryVariationTerm Y γ hp) := by
  have hD : ContDiff ℝ (n + 1)
      (trajectoryOperator (F := F) (p := p) (mu := volume) (Omega := ⊤) 0) :=
    ContinuousLinearMap.contDiff _
  rw [funext (trajectoryVariationTerm_eq hp hY hYc hγ.aestronglyMeasurable hb hYγ)]
  exact ((contDiff_boundedTimeDependentTrajectorySection hY hYc hγ hb hp hY' hY'n).sub hD).sub
    contDiff_const

end VariationTerm

/-! ### The parametric trajectory section of time-dependent fields -/

section TimeDependent

variable {V : ℝ → F → F} {Y : ι → ℝ → F → F}

omit [CompleteSpace F] in
/-- The perturbed field `V + ∑ lᵢ Yᵢ` is Lipschitz on every closed ball around `0`, uniformly in
time, when `V` and the `Yᵢ` are. -/
private theorem exists_lipschitzOnWith_closedBall_add_sum_smul
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hY : ∀ i R, ∃ K, ∀ t, LipschitzOnWith K (Y i t) (closedBall 0 R)) (l : ι → ℝ) (R : ℝ) :
    ∃ K, ∀ t, LipschitzOnWith K (fun x ↦ V t x + ∑ i, l i • Y i t x) (closedBall 0 R) := by
  obtain ⟨K, hK⟩ := hV R
  choose L hL using fun i ↦ hY i R
  exact ⟨K + ∑ i, ‖l i‖₊ * L i, fun t ↦ lipschitzOnWith_iff_restrict.2 <|
    (lipschitzOnWith_iff_restrict.1 (hK t)).add <| LipschitzWith.fun_sum fun i _ ↦
      (lipschitzWith_smul (l i)).comp (lipschitzOnWith_iff_restrict.1 (hL i t))⟩

omit [CompleteSpace F] in
/-- The perturbed field `V + ∑ lᵢ Yᵢ` is jointly continuous when `V` and the `Yᵢ` are. -/
private theorem continuous_uncurry_add_sum_smul (hVc : Continuous (uncurry V))
    (hYc : ∀ i, Continuous (uncurry (Y i))) (l : ι → ℝ) :
    Continuous (uncurry fun t x ↦ V t x + ∑ i, l i • Y i t x) :=
  hVc.add (continuous_finsetSum _ fun i _ ↦ (hYc i).const_smul (l i))

/-- **The parametric time-dependent trajectory section** of a field `V` and finitely many
variations `Yᵢ`, jointly continuous and Lipschitz on every closed ball around `0` uniformly in
time, around a reference path `γ` with bounded range: the map
`(ξ, l) ↦ ξ' - (V s (γ + ξ) - V s γ) - ∑ lᵢ Yᵢ s (γ + ξ)` from `W^{1,p}(ℝ, F) × (ι → ℝ)` to
`Lᵖ(ℝ, F)`, the trajectory section of `V` plus the variation terms weighted by the parameters.
When `γ` is an integral curve of `V`, its zeros are the pairs `(ξ, l)` for which `γ + ξ` is an
integral curve of `V + ∑ lᵢ Yᵢ`
(`TauCeti.WeakDerivStep.parametricTimeDependentTrajectorySection_eq_zero_iff`): it describes the
universal moduli space of the family near `γ`. -/
def parametricTimeDependentTrajectorySection (V : ℝ → F → F) (Y : ι → ℝ → F → F) (γ : ℝ → F)
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (y : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) × (ι → ℝ)) :
    Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp y.1 +
    ∑ i, y.2 i • trajectoryVariationTerm (Y i) γ hp y.1

/-- The parametric time-dependent trajectory section is the trajectory section of `V` plus the
variation terms weighted by the parameters. -/
theorem parametricTimeDependentTrajectorySection_def
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    parametricTimeDependentTrajectorySection V Y γ hV hVc hγ hb hp = fun y ↦
      boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp y.1 +
        ∑ i, y.2 i • trajectoryVariationTerm (Y i) γ hp y.1 :=
  (rfl)

/-- At the parameter `0` the parametric time-dependent trajectory section is the trajectory section
of `V`. -/
@[simp]
theorem parametricTimeDependentTrajectorySection_mk_zero
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    parametricTimeDependentTrajectorySection V Y γ hV hVc hγ hb hp (ξ, 0) =
      boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp ξ := by
  simp [parametricTimeDependentTrajectorySection_def]

/-- The parametric time-dependent trajectory section vanishes at `(0, 0)`. -/
@[simp]
theorem parametricTimeDependentTrajectorySection_zero
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    parametricTimeDependentTrajectorySection V Y γ hV hVc hγ hb hp 0 = 0 :=
  (parametricTimeDependentTrajectorySection_mk_zero hV hVc hγ hb hp 0).trans
    (boundedTimeDependentTrajectorySection_zero ..)

/-- **The pointwise formula of the parametric time-dependent trajectory section.** For variations
`Yᵢ`, jointly continuous and Lipschitz on every closed ball around `0` uniformly in time, with
`s ↦ Yᵢ s (γ s)` in `Lᵖ`, at `(ξ, l)` the parametric section is almost everywhere
`s ↦ ξ' s - (V s (γ s + ξ s) + ∑ lᵢ Yᵢ s (γ s + ξ s) - V s (γ s))`, with `ξ` read through its
continuous representative. -/
theorem parametricTimeDependentTrajectorySection_apply_ae
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i R, ∃ K, ∀ t, LipschitzOnWith K (Y i t) (closedBall 0 R))
    (hYc : ∀ i, Continuous (uncurry (Y i)))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (y : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) × (ι → ℝ)) :
    parametricTimeDependentTrajectorySection V Y γ hV hVc hγ hb hp y
      =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ weakFDeriv _ y.1 t 1 - (V t (γ t + toZeroAtInfty (F := F) hp y.1 t) +
        ∑ i, y.2 i • Y i t (γ t + toZeroAtInfty (F := F) hp y.1 t) - V t (γ t)) := by
  have hN : ∀ᵐ t ∂(volume.restrict ((⊤ : Opens ℝ) : Set ℝ)), ∀ i,
      (y.2 i • trajectoryVariationTerm (Y i) γ hp y.1 :
        Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) t =
      -(y.2 i • Y i t (γ t + toZeroAtInfty (F := F) hp y.1 t)) := by
    refine ae_all_iff.2 fun i ↦ ?_
    filter_upwards [Lp.coeFn_smul (y.2 i) (trajectoryVariationTerm (Y i) γ hp y.1),
      trajectoryVariationTerm_apply_ae hp (hY i) (hYc i) hγ hb (hYγ i) y.1] with t h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_neg]
  filter_upwards [boundedTimeDependentTrajectorySection_apply_ae hV hVc hγ hb hp y.1,
    Lp.coeFn_add (boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp y.1)
      (∑ i, y.2 i • trajectoryVariationTerm (Y i) γ hp y.1),
    Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ y.2 i • trajectoryVariationTerm (Y i) γ hp y.1, hN]
    with t h₁ h₂ h₃ h₄
  rw [parametricTimeDependentTrajectorySection_def, h₂, Pi.add_apply, h₁, h₃]
  simp only [h₄, Finset.sum_neg_distrib]
  abel

/-- **The parametric time-dependent trajectory section is a shifted trajectory section.** For
variations `Yᵢ`, jointly continuous and Lipschitz on every closed ball around `0` uniformly in
time, with `s ↦ Yᵢ s (γ s)` in `Lᵖ`, at `(ξ, l)` the parametric section is the trajectory section
of the perturbed field `V_l = V + ∑ lᵢ Yᵢ` at `ξ`, minus the classes `∑ lᵢ Yᵢ s (γ s)` by which the
residual `V_l s (γ s) - γ' s` of the reference path differs from `V s (γ s) - γ' s`. The hypotheses
`hVl` and `hVlc` on `V_l` follow from those on `V` and the `Yᵢ`. -/
theorem parametricTimeDependentTrajectorySection_eq
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i R, ∃ K, ∀ t, LipschitzOnWith K (Y i t) (closedBall 0 R))
    (hYc : ∀ i, Continuous (uncurry (Y i)))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))))
    (l : ι → ℝ)
    (hVl : ∀ R, ∃ K, ∀ t,
      LipschitzOnWith K (fun x ↦ V t x + ∑ i, l i • Y i t x) (closedBall 0 R))
    (hVlc : Continuous (uncurry fun t x ↦ V t x + ∑ i, l i • Y i t x)) :
    parametricTimeDependentTrajectorySection V Y γ hV hVc hγ hb hp (ξ, l) =
      boundedTimeDependentTrajectorySection (fun t x ↦ V t x + ∑ i, l i • Y i t x) γ hVl hVlc
        hγ hb hp ξ - ∑ i, l i • (hYγ i).toLp _ := by
  refine Lp.ext ?_
  filter_upwards [parametricTimeDependentTrajectorySection_apply_ae hV hVc hγ hb hp hY hYc hYγ
      (ξ, l),
    boundedTimeDependentTrajectorySection_apply_ae hVl hVlc hγ hb hp ξ,
    Lp.coeFn_sub _ (∑ i, l i • (hYγ i).toLp _), Lp.coeFn_finsetSum_smul_toLp hYγ l]
    with t h₁ h₂ h₃ h₄
  rw [h₁, h₃, Pi.sub_apply, h₂, h₄]
  abel

/-- **Level sets of the parametric time-dependent trajectory section are trajectories of the
perturbed fields.** Let `γ` be a reference path with bounded range and continuous derivative
`γ'`, let the variations `Yᵢ` be jointly continuous and Lipschitz on every closed ball around `0`
uniformly in time, with `s ↦ Yᵢ s (γ s)` in `Lᵖ`, and let `c` be the class of the residual
`s ↦ V s (γ s) - γ' s`. Then `(ξ, l)` is mapped to `c` exactly when `γ + ξ`, with `ξ` read through
its continuous representative, is an integral curve of `V + ∑ lᵢ Yᵢ`. -/
theorem parametricTimeDependentTrajectorySection_eq_iff_isIntegralCurve
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i R, ∃ K, ∀ t, LipschitzOnWith K (Y i t) (closedBall 0 R))
    (hYc : ∀ i, Continuous (uncurry (Y i)))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    {γ' : ℝ → F} (hγ' : ∀ t, HasDerivAt γ (γ' t) t) (hγ'c : Continuous γ')
    {c : Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hc : c =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦ V t (γ t) - γ' t)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))))
    (l : ι → ℝ) :
    parametricTimeDependentTrajectorySection V Y γ hV hVc hγ hb hp (ξ, l) = c ↔
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ))
        fun t x ↦ V t x + ∑ i, l i • Y i t x := by
  -- The shifted level `c + ∑ lᵢ Yᵢ ∘ γ` is the class of the residual of `γ` for `V_l`.
  have hc' : c + ∑ i, l i • (hYγ i).toLp _ =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ (V t (γ t) + ∑ i, l i • Y i t (γ t)) - γ' t := by
    filter_upwards [Lp.coeFn_add c (∑ i, l i • (hYγ i).toLp _), hc,
      Lp.coeFn_finsetSum_smul_toLp hYγ l] with t h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃]
    abel
  rw [parametricTimeDependentTrajectorySection_eq hV hVc hγ hb hp hY hYc hYγ ξ l
    (exists_lipschitzOnWith_closedBall_add_sum_smul hV hY l)
    (continuous_uncurry_add_sum_smul hVc hYc l), sub_eq_iff_eq_add,
    boundedTimeDependentTrajectorySection_eq_iff_isIntegralCurve _ _ hγ hb hp hγ' hγ'c hc']

/-- **Zeros of the parametric time-dependent trajectory section are trajectories of the perturbed
fields.** Let `γ` be an integral curve of `V` with bounded range, and let the variations `Yᵢ` be
jointly continuous and Lipschitz on every closed ball around `0` uniformly in time, with
`s ↦ Yᵢ s (γ s)` in `Lᵖ`. Then `(ξ, l)` is a zero of the parametric section exactly when `γ + ξ`,
with `ξ` read through its continuous representative, is an integral curve of `V + ∑ lᵢ Yᵢ`. -/
theorem parametricTimeDependentTrajectorySection_eq_zero_iff
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i R, ∃ K, ∀ t, LipschitzOnWith K (Y i t) (closedBall 0 R))
    (hYc : ∀ i, Continuous (uncurry (Y i)))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hγV : IsIntegralCurve γ V)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))))
    (l : ι → ℝ) :
    parametricTimeDependentTrajectorySection V Y γ hV hVc hγ hb hp (ξ, l) = 0 ↔
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ))
        fun t x ↦ V t x + ∑ i, l i • Y i t x :=
  parametricTimeDependentTrajectorySection_eq_iff_isIntegralCurve hV hVc hγ hb hp hY hYc hYγ
    (γ' := fun t ↦ V t (γ t)) hγV (hVc.comp (continuous_id.prodMk hγV.continuous))
    (by filter_upwards [Lp.coeFn_zero F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))] with t ht
        rw [ht, Pi.zero_apply, sub_self]) ξ l

/-- The parametric time-dependent trajectory section is continuous. -/
@[fun_prop]
theorem continuous_parametricTimeDependentTrajectorySection
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i R, ∃ K, ∀ t, LipschitzOnWith K (Y i t) (closedBall 0 R))
    (hYc : ∀ i, Continuous (uncurry (Y i)))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) :
    Continuous (parametricTimeDependentTrajectorySection V Y γ hV hVc hγ hb hp) := by
  rw [parametricTimeDependentTrajectorySection_def]
  exact ((contDiff_zero (𝕜 := ℝ)).2 (continuous_boundedTimeDependentTrajectorySection hV hVc hγ hb
    hp)).add_sum_smul_snd (fun i ↦ contDiff_zero.2 <|
      continuous_trajectoryVariationTerm hp (hY i) (hYc i) hγ hb (hYγ i)) |>.continuous

/-- **The parametric time-dependent trajectory section is `C^{n+1}`.** Let the reference path `γ`
be continuous with bounded range, let the variations `Yᵢ` be jointly continuous and Lipschitz on
every closed ball around `0` uniformly in time, with `s ↦ Yᵢ s (γ s)` in `Lᵖ`, and let the
derivatives of `V` and of the `Yᵢ` be bundled into bounded continuous families
`V', Yᵢ' : F → (ℝ →ᵇ (F →L[ℝ] F))`, uniformly `Cⁿ` (`TauCeti.UniformContDiffOn`) on every closed
ball around `0`. Then the parametric section is `C^{n+1}`. -/
theorem contDiff_parametricTimeDependentTrajectorySection
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ))
    (hp : p ≠ ∞) (hY : ∀ i R, ∃ K, ∀ t, LipschitzOnWith K (Y i t) (closedBall 0 R))
    (hYc : ∀ i, Continuous (uncurry (Y i)))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    {n : ℕ} {V' : F → ℝ →ᵇ (F →L[ℝ] F)} (hV' : ∀ t x, HasFDerivAt (V t) (V' x t) x)
    (hV'n : ∀ R, UniformContDiffOn ℝ n V' (closedBall 0 R))
    {Y' : ι → F → ℝ →ᵇ (F →L[ℝ] F)} (hY' : ∀ i t x, HasFDerivAt (Y i t) (Y' i x t) x)
    (hY'n : ∀ i R, UniformContDiffOn ℝ n (Y' i) (closedBall 0 R)) :
    ContDiff ℝ (n + 1)
      (parametricTimeDependentTrajectorySection V Y γ hV hVc hγ.aestronglyMeasurable hb hp) := by
  rw [parametricTimeDependentTrajectorySection_def]
  exact (contDiff_boundedTimeDependentTrajectorySection hV hVc hγ hb hp hV' hV'n).add_sum_smul_snd
    fun i ↦ contDiff_trajectoryVariationTerm hp (hY i) (hYc i) hγ hb (hYγ i) (hY' i) (hY'n i)

/-- **The linearization at a fixed parameter.** Let the variations `Yᵢ` be jointly continuous and
Lipschitz on every closed ball around `0` uniformly in time, with `s ↦ Yᵢ s (γ s)` in `Lᵖ`, and let
`V t` and `Yᵢ t` have derivatives `V' t x` and `Yᵢ' t x` at every point `x`, with the families
`V'` and `Yᵢ'` uniformly equicontinuous on every closed ball around `0`. At a fixed parameter `l₀`
the parametric section `ξ ↦ S(ξ, l₀)` is strictly differentiable at `ξ₀`, with derivative the
linearized operator `ξ ↦ ξ' + A ξ` of the trajectory equation of `V + ∑ l₀ᵢ Yᵢ` at `γ + ξ₀`, where
`A s = -(V' s + ∑ l₀ᵢ Yᵢ' s) (γ s + ξ₀ s)`. -/
theorem hasStrictFDerivAt_parametricTimeDependentTrajectorySection_mk
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i R, ∃ K, ∀ t, LipschitzOnWith K (Y i t) (closedBall 0 R))
    (hYc : ∀ i, Continuous (uncurry (Y i)))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    {V' : ℝ → F → F →L[ℝ] F} (hV' : ∀ t x, HasFDerivAt (V t) (V' t x) x)
    (hV'e : ∀ R, UniformEquicontinuousOn V' (closedBall 0 R))
    {Y' : ι → ℝ → F → F →L[ℝ] F} (hY' : ∀ i t x, HasFDerivAt (Y i t) (Y' i t x) x)
    (hY'e : ∀ i R, UniformEquicontinuousOn (Y' i) (closedBall 0 R))
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {l₀ : ι → ℝ} {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦
      -(V' t (γ t + toZeroAtInfty (F := F) hp ξ₀ t) +
        ∑ i, l₀ i • Y' i t (γ t + toZeroAtInfty (F := F) hp ξ₀ t))) :
    HasStrictFDerivAt
      (fun ξ ↦ parametricTimeDependentTrajectorySection V Y γ hV hVc hγ hb hp (ξ, l₀))
      (trajectoryOperator AL) ξ₀ := by
  -- At the parameter `l₀`, the section is the trajectory section of `V_{l₀}` up to a constant.
  rw [funext fun ξ ↦ parametricTimeDependentTrajectorySection_eq hV hVc hγ hb hp hY hYc hYγ ξ l₀
    (exists_lipschitzOnWith_closedBall_add_sum_smul hV hY l₀)
    (continuous_uncurry_add_sum_smul hVc hYc l₀)]
  exact (hasStrictFDerivAt_boundedTimeDependentTrajectorySection _ _ hγ hb hp
    (V' := fun t x ↦ V' t x + ∑ i, l₀ i • Y' i t x)
    (fun t x ↦ (hV' t x).add (HasFDerivAt.fun_sum fun i _ ↦ (hY' i t x).const_smul (l₀ i)))
    (fun R ↦ (hV'e R).add (uniformEquicontinuousOn_finsetSum _ fun i _ ↦
      (hY'e i R).const_smul (l₀ i))) hAL).sub_const _

/-- **The linearization of the parametric time-dependent trajectory section.** Let the reference
path `γ` be continuous with bounded range, let the variations `Yᵢ` be jointly continuous and
Lipschitz on every closed ball around `0` uniformly in time, with `s ↦ Yᵢ s (γ s)` in `Lᵖ`, and
let the derivatives of `V` and of the `Yᵢ` be bundled into bounded continuous families
`V', Yᵢ' : F → (ℝ →ᵇ (F →L[ℝ] F))`, uniformly continuous on every closed ball around `0`. Then at
`(ξ₀, l₀)` the parametric section is strictly differentiable, with derivative
`(ξ, μ) ↦ ξ' + A ξ + ∑ μᵢ Nᵢ(ξ₀)`, where `A s = -(V' + ∑ l₀ᵢ Yᵢ') (γ s + ξ₀ s) s` and `Nᵢ` is the
variation term of `Yᵢ`. Its first component is the linearized operator of the trajectory equation
of `V + ∑ l₀ᵢ Yᵢ` at `γ + ξ₀`. -/
theorem hasStrictFDerivAt_parametricTimeDependentTrajectorySection
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ))
    (hp : p ≠ ∞) (hY : ∀ i R, ∃ K, ∀ t, LipschitzOnWith K (Y i t) (closedBall 0 R))
    (hYc : ∀ i, Continuous (uncurry (Y i)))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    {V' : F → ℝ →ᵇ (F →L[ℝ] F)} (hV' : ∀ t x, HasFDerivAt (V t) (V' x t) x)
    (hV'u : ∀ R, UniformContinuousOn V' (closedBall 0 R))
    {Y' : ι → F → ℝ →ᵇ (F →L[ℝ] F)} (hY' : ∀ i t x, HasFDerivAt (Y i t) (Y' i x t) x)
    (hY'u : ∀ i R, UniformContinuousOn (Y' i) (closedBall 0 R))
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {l₀ : ι → ℝ} {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦
      -(V' (γ t + toZeroAtInfty (F := F) hp ξ₀ t) t +
        ∑ i, l₀ i • Y' i (γ t + toZeroAtInfty (F := F) hp ξ₀ t) t)) :
    HasStrictFDerivAt
      (parametricTimeDependentTrajectorySection V Y γ hV hVc hγ.aestronglyMeasurable hb hp)
      ((trajectoryOperator AL).coprod (Fintype.linearCombination ℝ
        fun i ↦ trajectoryVariationTerm (Y i) γ hp ξ₀).toContinuousLinearMap) (ξ₀, l₀) := by
  -- Uniformly continuous derivatives make the section and the variation terms `C¹`.
  have hS := (contDiff_boundedTimeDependentTrajectorySection hV hVc hγ hb hp hV'
    fun R ↦ uniformContDiffOn_zero_iff.2 (hV'u R)).contDiffAt (x := ξ₀)
    |>.hasStrictFDerivAt_fderiv (by simp)
  have hN (i : ι) := (contDiff_trajectoryVariationTerm hp (hY i) (hYc i) hγ hb (hYγ i) (hY' i)
    fun R ↦ uniformContDiffOn_zero_iff.2 (hY'u i R)).contDiffAt (x := ξ₀)
    |>.hasStrictFDerivAt_fderiv (by simp)
  -- In the path direction, the derivative is the linearized operator at the parameter `l₀`.
  have hD : fderiv ℝ (boundedTimeDependentTrajectorySection V γ hV hVc hγ.aestronglyMeasurable hb
      hp) ξ₀ + ∑ i, l₀ i • fderiv ℝ (trajectoryVariationTerm (Y i) γ hp) ξ₀ =
      trajectoryOperator AL :=
    (hS.add (HasStrictFDerivAt.fun_sum fun i _ ↦ (hN i).const_smul (l₀ i))).hasFDerivAt.unique
      (hasStrictFDerivAt_parametricTimeDependentTrajectorySection_mk hV hVc
        hγ.aestronglyMeasurable hb hp hY hYc hYγ (V' := fun t x ↦ V' x t) hV'
        (fun R ↦ BoundedContinuousFunction.uniformEquicontinuousOn_of_uniformContinuousOn
          (fun _ _ ↦ rfl) (hV'u R)) (Y' := fun i t x ↦ Y' i x t) hY'
        (fun i R ↦ BoundedContinuousFunction.uniformEquicontinuousOn_of_uniformContinuousOn
          (fun _ _ ↦ rfl) (hY'u i R)) hAL).hasFDerivAt
  rw [← hD, parametricTimeDependentTrajectorySection_def]
  exact hS.add_sum_smul_snd l₀ hN

/-- The Fréchet derivative of the parametric time-dependent trajectory section, under the
hypotheses of `TauCeti.WeakDerivStep.hasStrictFDerivAt_parametricTimeDependentTrajectorySection`. -/
theorem fderiv_parametricTimeDependentTrajectorySection
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ))
    (hp : p ≠ ∞) (hY : ∀ i R, ∃ K, ∀ t, LipschitzOnWith K (Y i t) (closedBall 0 R))
    (hYc : ∀ i, Continuous (uncurry (Y i)))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    {V' : F → ℝ →ᵇ (F →L[ℝ] F)} (hV' : ∀ t x, HasFDerivAt (V t) (V' x t) x)
    (hV'u : ∀ R, UniformContinuousOn V' (closedBall 0 R))
    {Y' : ι → F → ℝ →ᵇ (F →L[ℝ] F)} (hY' : ∀ i t x, HasFDerivAt (Y i t) (Y' i x t) x)
    (hY'u : ∀ i R, UniformContinuousOn (Y' i) (closedBall 0 R))
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {l₀ : ι → ℝ} {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦
      -(V' (γ t + toZeroAtInfty (F := F) hp ξ₀ t) t +
        ∑ i, l₀ i • Y' i (γ t + toZeroAtInfty (F := F) hp ξ₀ t) t)) :
    fderiv ℝ (parametricTimeDependentTrajectorySection V Y γ hV hVc hγ.aestronglyMeasurable hb hp)
        (ξ₀, l₀) =
      (trajectoryOperator AL).coprod (Fintype.linearCombination ℝ
        fun i ↦ trajectoryVariationTerm (Y i) γ hp ξ₀).toContinuousLinearMap :=
  (hasStrictFDerivAt_parametricTimeDependentTrajectorySection hV hVc hγ hb hp hY hYc hYγ hV' hV'u
    hY' hY'u hAL).hasFDerivAt.fderiv

/-- **The universal linearization at the reference path.** Under the hypotheses of
`TauCeti.WeakDerivStep.hasStrictFDerivAt_parametricTimeDependentTrajectorySection`, let `AL` be the
class of `s ↦ -V' (γ s) s`. The derivative `(ξ, μ) ↦ ξ' + AL ξ - ∑ μᵢ Yᵢ s (γ s)` of the parametric
section at `(0, 0)` is onto exactly when the range of the linearized operator `ξ ↦ ξ' + AL ξ` and
the classes of the `s ↦ Yᵢ s (γ s)` together span `Lᵖ`. -/
theorem surjective_fderiv_parametricTimeDependentTrajectorySection_zero_iff
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ))
    (hp : p ≠ ∞) (hY : ∀ i R, ∃ K, ∀ t, LipschitzOnWith K (Y i t) (closedBall 0 R))
    (hYc : ∀ i, Continuous (uncurry (Y i)))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    {V' : F → ℝ →ᵇ (F →L[ℝ] F)} (hV' : ∀ t x, HasFDerivAt (V t) (V' x t) x)
    (hV'u : ∀ R, UniformContinuousOn V' (closedBall 0 R))
    {Y' : ι → F → ℝ →ᵇ (F →L[ℝ] F)} (hY' : ∀ i t x, HasFDerivAt (Y i t) (Y' i x t) x)
    (hY'u : ∀ i R, UniformContinuousOn (Y' i) (closedBall 0 R))
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦ -V' (γ t) t) :
    Surjective (fderiv ℝ
        (parametricTimeDependentTrajectorySection V Y γ hV hVc hγ.aestronglyMeasurable hb hp) 0) ↔
      (trajectoryOperator (p := p) AL).range ⊔
        Submodule.span ℝ (range fun i ↦ (hYγ i).toLp _) = ⊤ := by
  rw [← Prod.mk_zero_zero, fderiv_parametricTimeDependentTrajectorySection hV hVc hγ hb hp hY hYc
    hYγ hV' hV'u hY' hY'u (AL := AL) (by filter_upwards [hAL] with t ht; simp [ht])]
  -- The variation terms at `0` are the classes of the `s ↦ -Yᵢ s (γ s)`.
  have hN : (fun i ↦ trajectoryVariationTerm (Y i) γ hp 0) = fun i ↦ -(hYγ i).toLp _ :=
    funext fun i ↦
      trajectoryVariationTerm_zero hp (hY i) (hYc i) hγ.aestronglyMeasurable hb (hYγ i)
  have hrange : ((trajectoryOperator AL).coprod (Fintype.linearCombination ℝ
      fun i ↦ trajectoryVariationTerm (Y i) γ hp 0).toContinuousLinearMap).range =
      (trajectoryOperator (p := p) AL).range ⊔
        Submodule.span ℝ (range fun i ↦ (hYγ i).toLp _) := by
    rw [ContinuousLinearMap.range_coprod, hN, LinearMap.coe_toContinuousLinearMap,
      Fintype.range_linearCombination, ← Set.neg_range, Submodule.span_neg]
  rw [← hrange]
  exact LinearMap.range_eq_top.symm

/-- **Local parametric transversality for trajectories of time-dependent fields.** Let `γ` be a
continuous integral curve of `V` with bounded range, and let `Yᵢ` be finitely many variations,
with `V` and the `Yᵢ` jointly continuous and Lipschitz on every closed ball around `0` uniformly in
time, and `s ↦ Yᵢ s (γ s)` in `Lᵖ`. Let the derivatives of `V` and of the `Yᵢ`, bundled into
bounded continuous families `V', Yᵢ' : F → (ℝ →ᵇ (F →L[ℝ] F))`, be uniformly `Cⁿ` on every closed
ball around `0`, so that the parametric section is `C^{n+1}`. Suppose that the linearized operator
`D_γ ξ = ξ' - V' (γ s) s ξ` is Fredholm, that its range and the classes of the `s ↦ Yᵢ s (γ s)`
together span `Lᵖ`, and that `n + 1` exceeds the index of `D_γ` and `0` (Smale's threshold). Then
there are a neighbourhood `Q` of `(0, 0)` in `W^{1,p}(ℝ, F) × (ι → ℝ)` and a nowhere dense set `B`
of parameters such that, for every `(ξ, l) ∈ Q` with `l ∉ B` for which `γ + ξ` is an integral curve
of `V + ∑ lᵢ Yᵢ`, the linearized operator of that equation at `γ + ξ` is onto. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_of_uniformContDiffOn
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (uncurry V)) (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ))
    (hp : p ≠ ∞) (hγV : IsIntegralCurve γ V)
    (hY : ∀ i R, ∃ K, ∀ t, LipschitzOnWith K (Y i t) (closedBall 0 R))
    (hYc : ∀ i, Continuous (uncurry (Y i)))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i t (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    {n : ℕ} {V' : F → ℝ →ᵇ (F →L[ℝ] F)} (hV' : ∀ t x, HasFDerivAt (V t) (V' x t) x)
    (hV'n : ∀ R, UniformContDiffOn ℝ n V' (closedBall 0 R))
    {Y' : ι → F → ℝ →ᵇ (F →L[ℝ] F)} (hY' : ∀ i t x, HasFDerivAt (Y i t) (Y' i x t) x)
    (hY'n : ∀ i R, UniformContDiffOn ℝ n (Y' i) (closedBall 0 R))
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦ -V' (γ t) t)
    (hFred : (trajectoryOperator (p := p) AL).IsFredholm)
    (hspan : (trajectoryOperator (p := p) AL).range ⊔
      Submodule.span ℝ (range fun i ↦ (hYγ i).toLp _) = ⊤)
    (hindex : (trajectoryOperator (p := p) AL).index.toNat ≤ n) :
    ∃ Q ∈ 𝓝 ((0 : WeakDerivStep volume ⊤ p
        (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))),
        (0 : ι → ℝ)),
      ∃ B : Set (ι → ℝ), IsNowhereDense B ∧ ∀ ξ l, (ξ, l) ∈ Q → l ∉ B →
        IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ))
          (fun t x ↦ V t x + ∑ i, l i • Y i t x) →
        ∀ A : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
          A =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] (fun t ↦
            -(V' (γ t + toZeroAtInfty (F := F) hp ξ t) t +
              ∑ i, l i • Y' i (γ t + toZeroAtInfty (F := F) hp ξ t) t)) →
          Surjective (trajectoryOperator (p := p) A) := by
  have hV'u (R : ℝ) := (hV'n R).uniformContinuousOn
  have hY'u (i : ι) (R : ℝ) := (hY'n i R).uniformContinuousOn
  set S := parametricTimeDependentTrajectorySection V Y γ hV hVc hγ.aestronglyMeasurable hb hp
  -- At `(0, 0)` the fixed-parameter derivative is `D_γ`, and the total derivative is onto.
  have hinl₀ : (fderiv ℝ S 0).comp (ContinuousLinearMap.inl ℝ _ (ι → ℝ)) =
      trajectoryOperator AL := by
    rw [← Prod.mk_zero_zero, fderiv_parametricTimeDependentTrajectorySection hV hVc hγ hb hp hY
      hYc hYγ hV' hV'u hY' hY'u (AL := AL) (by filter_upwards [hAL] with t ht; simp [ht]),
      ContinuousLinearMap.coprod_comp_inl]
  obtain ⟨Q, hQ, B, hB, hQB⟩ := exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl
    (f := S) (c := 0) ⟨0, parametricTimeDependentTrajectorySection_zero ..⟩
    ((contDiff_parametricTimeDependentTrajectorySection hV hVc hγ hb hp hY hYc hYγ hV' hV'n hY'
      hY'n).contDiffAt)
    (by rw [hinl₀]; exact hFred)
    ((surjective_fderiv_parametricTimeDependentTrajectorySection_zero_iff hV hVc hγ hb hp hY hYc
      hYγ hV' hV'u hY' hY'u hAL).2 hspan)
    (by rw [hinl₀]; exact_mod_cast Nat.succ_le_succ hindex)
  -- Shrink to a neighbourhood in the product, and read the derivative at each solution.
  obtain ⟨U, hU, hUQ⟩ := mem_nhds_subtype _ _ _ |>.1 hQ
  refine ⟨U, hU, B, hB, fun ξ l hξl hl hint A hA ↦ ?_⟩
  have hz : S (ξ, l) = 0 :=
    (parametricTimeDependentTrajectorySection_eq_zero_iff hV hVc hγ.aestronglyMeasurable hb hp hY
      hYc hYγ hγV ξ l).2 hint
  by_contra hns
  refine hl (hQB ⟨(ξ, l), hz⟩ (hUQ hξl) ?_)
  rwa [fderiv_parametricTimeDependentTrajectorySection hV hVc hγ hb hp hY hYc hYγ hV' hV'u hY'
    hY'u hA, ContinuousLinearMap.coprod_comp_inl]

end TimeDependent

/-! ### Fields independent of time -/

section Autonomous

variable [ProperSpace F] {V : F → F} {Y : ι → F → F}

omit [CompleteSpace F] [ProperSpace F] in
/-- At each point `x`, a `C¹` field `W` has derivative `fderiv ℝ W x`, read at any time `t` in
its derivative bundled as a family of bounded continuous functions constant in time. -/
private theorem hasFDerivAt_constCLM_fderiv {W : F → F} (hW : ContDiff ℝ 1 W) (t : ℝ) (x : F) :
    HasFDerivAt W (BoundedContinuousFunction.constCLM ℝ ℝ (fderiv ℝ W x) t) x := by
  simpa using (hW.differentiable one_ne_zero x).hasFDerivAt

omit [CompleteSpace F] in
/-- On a proper space, the derivative of a `C^{m+1}` field, bundled as a family of bounded
continuous functions constant in time, is uniformly `Cᵐ` on every closed ball. -/
private theorem uniformContDiffOn_constCLM_fderiv {W : F → F} {m : ℕ}
    (hW : ContDiff ℝ (m + 1) W) (R : ℝ) :
    UniformContDiffOn ℝ m
      (fun x ↦ BoundedContinuousFunction.constCLM ℝ ℝ (fderiv ℝ W x) : F → ℝ →ᵇ (F →L[ℝ] F))
      (closedBall 0 R) :=
  ((hW.fderiv_right le_rfl).contDiffOn.uniformContDiffOn univ_mem
    (isCompact_closedBall 0 R)).continuousLinearMap_comp _

/-- **The parametric trajectory section** of a locally Lipschitz field `V` and finitely many
variations `Yᵢ`, independent of time, on a proper space, around a reference path `γ` with bounded
range: the map `(ξ, l) ↦ ξ' - (V (γ + ξ) - V γ) - ∑ lᵢ Yᵢ (γ + ξ)` from
`W^{1,p}(ℝ, F) × (ι → ℝ)` to `Lᵖ(ℝ, F)`, the trajectory section of `V` plus the variation terms
weighted by the parameters. It is the parametric time-dependent trajectory section of the constant
families (`TauCeti.WeakDerivStep.parametricTimeDependentTrajectorySection_const`). When `γ` is an
integral curve of `V`, its zeros are the pairs `(ξ, l)` for which `γ + ξ` is an integral curve of
`V + ∑ lᵢ Yᵢ` (`TauCeti.WeakDerivStep.parametricTrajectorySection_eq_zero_iff`): it describes the
universal moduli space of the family near `γ`. -/
def parametricTrajectorySection (V : F → F) (Y : ι → F → F) (γ : ℝ → F)
    (hV : LocallyLipschitz V) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (y : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) × (ι → ℝ)) :
    Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  boundedTrajectorySection V γ hV hγ hb hp y.1 +
    ∑ i, y.2 i • trajectoryVariationTerm (fun _ ↦ Y i) γ hp y.1

/-- The parametric trajectory section is the trajectory section of `V` plus the variation terms
weighted by the parameters. -/
theorem parametricTrajectorySection_def (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    parametricTrajectorySection V Y γ hV hγ hb hp = fun y ↦
      boundedTrajectorySection V γ hV hγ hb hp y.1 +
        ∑ i, y.2 i • trajectoryVariationTerm (fun _ ↦ Y i) γ hp y.1 :=
  (rfl)

/-- For a field and variations independent of time, the parametric time-dependent trajectory
section is the parametric trajectory section
`TauCeti.WeakDerivStep.parametricTrajectorySection`. -/
@[simp]
theorem parametricTimeDependentTrajectorySection_const (hV : LocallyLipschitz V)
    (hV' : ∀ R, ∃ K, ∀ _ : ℝ, LipschitzOnWith K V (closedBall 0 R))
    (hVc : Continuous (uncurry fun _ : ℝ ↦ V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    parametricTimeDependentTrajectorySection (fun _ ↦ V) (fun i _ ↦ Y i) γ hV' hVc hγ hb hp =
      parametricTrajectorySection V Y γ hV hγ hb hp := by
  rw [parametricTimeDependentTrajectorySection_def, parametricTrajectorySection_def,
    boundedTimeDependentTrajectorySection_const hV]

/-- The parametric trajectory section, written as the parametric time-dependent trajectory section
of the constant families, through which its properties are derived. -/
private theorem parametricTrajectorySection_eq_parametricTimeDependentTrajectorySection
    (hV : LocallyLipschitz V) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    parametricTrajectorySection V Y γ hV hγ hb hp =
      parametricTimeDependentTrajectorySection (fun _ ↦ V) (fun i _ ↦ Y i) γ
        (exists_lipschitzOnWith_closedBall_of_locallyLipschitz hV)
        (hV.continuous.comp continuous_snd) hγ hb hp :=
  (parametricTimeDependentTrajectorySection_const hV _ _ hγ hb hp).symm

/-- At the parameter `0` the parametric trajectory section is the trajectory section of `V`. -/
@[simp]
theorem parametricTrajectorySection_mk_zero (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    parametricTrajectorySection V Y γ hV hγ hb hp (ξ, 0) =
      boundedTrajectorySection V γ hV hγ hb hp ξ := by
  simp [parametricTrajectorySection_def]

/-- The parametric trajectory section vanishes at `(0, 0)`. -/
@[simp]
theorem parametricTrajectorySection_zero (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    parametricTrajectorySection V Y γ hV hγ hb hp 0 = 0 :=
  (parametricTrajectorySection_mk_zero hV hγ hb hp 0).trans (boundedTrajectorySection_zero ..)

/-- **The pointwise formula of the parametric trajectory section.** For locally Lipschitz
variations `Yᵢ` with `Yᵢ ∘ γ` in `Lᵖ`, at `(ξ, l)` the parametric trajectory section is almost
everywhere `ξ' - (V (γ + ξ) + ∑ lᵢ Yᵢ (γ + ξ) - V γ)`, with `ξ` read through its continuous
representative. -/
theorem parametricTrajectorySection_apply_ae (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i, LocallyLipschitz (Y i))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (y : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) × (ι → ℝ)) :
    parametricTrajectorySection V Y γ hV hγ hb hp y =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ weakFDeriv _ y.1 t 1 - (V (γ t + toZeroAtInfty (F := F) hp y.1 t) +
        ∑ i, y.2 i • Y i (γ t + toZeroAtInfty (F := F) hp y.1 t) - V (γ t)) := by
  rw [parametricTrajectorySection_eq_parametricTimeDependentTrajectorySection]
  exact parametricTimeDependentTrajectorySection_apply_ae
    (V := fun _ ↦ V) (Y := fun i _ ↦ Y i)
    _ _ hγ hb hp
    (fun i ↦ exists_lipschitzOnWith_closedBall_of_locallyLipschitz (hY i))
    (fun i ↦ (hY i).continuous.comp continuous_snd) hYγ y

/-- **The parametric trajectory section is a shifted trajectory section.** For locally Lipschitz
variations `Yᵢ` with `Yᵢ ∘ γ` in `Lᵖ`, at `(ξ, l)` the parametric trajectory section is the
trajectory section of the perturbed field `V_l = V + ∑ lᵢ Yᵢ` at `ξ`, minus the classes
`∑ lᵢ Yᵢ ∘ γ` by which the residual `V_l γ - γ'` of the reference path differs from `V γ - γ'`. -/
theorem parametricTrajectorySection_eq (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i, LocallyLipschitz (Y i))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))))
    (l : ι → ℝ) :
    parametricTrajectorySection V Y γ hV hγ hb hp (ξ, l) =
      boundedTrajectorySection (fun x ↦ V x + ∑ i, l i • Y i x) γ
        (hV.add (.fun_sum fun i _ ↦ (lipschitzWith_smul (l i)).locallyLipschitz.comp (hY i)))
        hγ hb hp ξ - ∑ i, l i • (hYγ i).toLp _ := by
  refine Lp.ext ?_
  filter_upwards [parametricTrajectorySection_apply_ae hV hγ hb hp hY hYγ (ξ, l),
    boundedTrajectorySection_apply_ae _ hγ hb hp ξ, Lp.coeFn_sub _ (∑ i, l i • (hYγ i).toLp _),
    Lp.coeFn_finsetSum_smul_toLp hYγ l] with t h₁ h₂ h₃ h₄
  rw [h₁, h₃, Pi.sub_apply, h₂, h₄]
  abel

/-- **Level sets of the parametric trajectory section are trajectories of the perturbed fields.**
Let `γ` be a reference path with bounded range and continuous derivative `γ'`, let the variations
`Yᵢ` be locally Lipschitz with `Yᵢ ∘ γ` in `Lᵖ`, and let `c` be the class of the residual
`V γ - γ'` in `Lᵖ`. Then `(ξ, l)` is mapped to `c` exactly when `γ + ξ`, with `ξ` read through its
continuous representative, is an integral curve of `V + ∑ lᵢ Yᵢ`. -/
theorem parametricTrajectorySection_eq_iff_isIntegralCurve (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i, LocallyLipschitz (Y i))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    {γ' : ℝ → F} (hγ' : ∀ t, HasDerivAt γ (γ' t) t) (hγ'c : Continuous γ')
    {c : Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hc : c =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦ V (γ t) - γ' t)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))))
    (l : ι → ℝ) :
    parametricTrajectorySection V Y γ hV hγ hb hp (ξ, l) = c ↔
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ))
        fun _ x ↦ V x + ∑ i, l i • Y i x := by
  rw [parametricTrajectorySection_eq_parametricTimeDependentTrajectorySection]
  exact parametricTimeDependentTrajectorySection_eq_iff_isIntegralCurve
    (V := fun _ ↦ V) (Y := fun i _ ↦ Y i)
    _ _ hγ hb hp
    (fun i ↦ exists_lipschitzOnWith_closedBall_of_locallyLipschitz (hY i))
    (fun i ↦ (hY i).continuous.comp continuous_snd) hYγ hγ' hγ'c hc ξ l

/-- **Zeros of the parametric trajectory section are trajectories of the perturbed fields.** Let
`γ` be an integral curve of `V` with bounded range, and let the variations `Yᵢ` be locally
Lipschitz with `Yᵢ ∘ γ` in `Lᵖ`. Then `(ξ, l)` is a zero of the parametric trajectory section
exactly when `γ + ξ`, with `ξ` read through its continuous representative, is an integral curve of
`V + ∑ lᵢ Yᵢ`. -/
theorem parametricTrajectorySection_eq_zero_iff (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i, LocallyLipschitz (Y i))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hγV : IsIntegralCurve γ fun _ ↦ V)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))))
    (l : ι → ℝ) :
    parametricTrajectorySection V Y γ hV hγ hb hp (ξ, l) = 0 ↔
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ))
        fun _ x ↦ V x + ∑ i, l i • Y i x := by
  rw [parametricTrajectorySection_eq_parametricTimeDependentTrajectorySection]
  exact parametricTimeDependentTrajectorySection_eq_zero_iff
    (V := fun _ ↦ V) (Y := fun i _ ↦ Y i)
    _ _ hγ hb hp
    (fun i ↦ exists_lipschitzOnWith_closedBall_of_locallyLipschitz (hY i))
    (fun i ↦ (hY i).continuous.comp continuous_snd) hYγ hγV ξ l

/-- **The parametric trajectory section is `Cⁿ`** when the field `V` and the variations `Yᵢ` are
locally Lipschitz and `Cⁿ`, the `Yᵢ ∘ γ` lie in `Lᵖ`, and the reference path `γ` is continuous with
bounded range. -/
theorem contDiff_parametricTrajectorySection (hV : LocallyLipschitz V) (hγ : Continuous γ)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) (hY : ∀ i, LocallyLipschitz (Y i))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) {n : ℕ∞}
    (hVn : ContDiff ℝ n V) (hYn : ∀ i, ContDiff ℝ n (Y i)) :
    ContDiff ℝ n (parametricTrajectorySection V Y γ hV hγ.aestronglyMeasurable hb hp) := by
  -- Continuity holds for locally Lipschitz fields. For `m + 1 ≤ n`, the derivatives of the
  -- fields, bundled as families constant in time, are uniformly `Cᵐ` on the closed balls.
  rw [parametricTrajectorySection_eq_parametricTimeDependentTrajectorySection]
  refine contDiff_iff_forall_nat_le.2 fun m hm ↦ ?_
  rcases m with _ | m
  · exact contDiff_zero.2 (continuous_parametricTimeDependentTrajectorySection (V := fun _ ↦ V)
      (Y := fun i _ ↦ Y i) _ _ _ hb hp
      (fun i ↦ exists_lipschitzOnWith_closedBall_of_locallyLipschitz (hY i))
      (fun i ↦ (hY i).continuous.comp continuous_snd) hYγ)
  have hVm : ContDiff ℝ (m + 1) V := hVn.of_le (by exact_mod_cast hm)
  have hYm (i : ι) : ContDiff ℝ (m + 1) (Y i) := (hYn i).of_le (by exact_mod_cast hm)
  exact contDiff_parametricTimeDependentTrajectorySection
    (V := fun _ ↦ V) (Y := fun i _ ↦ Y i)
    _ _ hγ hb hp (fun i ↦ exists_lipschitzOnWith_closedBall_of_locallyLipschitz (hY i))
    (fun i ↦ (hY i).continuous.comp continuous_snd) hYγ
    (hasFDerivAt_constCLM_fderiv (hVm.of_le (by simp))) (uniformContDiffOn_constCLM_fderiv hVm)
    (fun i ↦ hasFDerivAt_constCLM_fderiv ((hYm i).of_le (by simp)))
    fun i ↦ uniformContDiffOn_constCLM_fderiv (hYm i)

/-- **The linearization at a fixed parameter.** Let `V` and the variations `Yᵢ` be `C¹`, with the
`Yᵢ ∘ γ` in `Lᵖ`, and let the reference path `γ` have bounded range. At a fixed parameter `l₀` the
parametric trajectory section `ξ ↦ S(ξ, l₀)` is strictly differentiable at `ξ₀`, with derivative
the linearized operator `ξ ↦ ξ' + A ξ` of the trajectory equation of `V + ∑ l₀ᵢ Yᵢ` at `γ + ξ₀`,
where `A = -(DV + ∑ l₀ᵢ DYᵢ)(γ + ξ₀)`. -/
theorem hasStrictFDerivAt_parametricTrajectorySection_mk (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hYγ : ∀ i, MemLp (fun t ↦ Y i (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hV₁ : ContDiff ℝ 1 V) (hY₁ : ∀ i, ContDiff ℝ 1 (Y i))
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {l₀ : ι → ℝ} {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦
      -(fderiv ℝ V (γ t + toZeroAtInfty (F := F) hp ξ₀ t) +
        ∑ i, l₀ i • fderiv ℝ (Y i) (γ t + toZeroAtInfty (F := F) hp ξ₀ t))) :
    HasStrictFDerivAt (fun ξ ↦ parametricTrajectorySection V Y γ hV hγ hb hp (ξ, l₀))
      (trajectoryOperator AL) ξ₀ := by
  -- The derivatives are uniformly continuous on the compact closed balls, uniformly in time since
  -- they do not depend on time.
  have hY (i : ι) : LocallyLipschitz (Y i) := (hY₁ i).locallyLipschitz
  have he {W : F → F} (hW : ContDiff ℝ 1 W) (R : ℝ) :
      UniformEquicontinuousOn (fun (_ : ℝ) x ↦ fderiv ℝ W x) (closedBall 0 R) :=
    BoundedContinuousFunction.uniformEquicontinuousOn_of_uniformContinuousOn
      (F := fun x ↦ BoundedContinuousFunction.constCLM ℝ ℝ (fderiv ℝ W x)) (fun _ _ ↦ by simp)
      (uniformContDiffOn_constCLM_fderiv (m := 0) (by simpa using hW) R).uniformContinuousOn
  rw [parametricTrajectorySection_eq_parametricTimeDependentTrajectorySection]
  exact hasStrictFDerivAt_parametricTimeDependentTrajectorySection_mk
    (V := fun _ ↦ V) (Y := fun i _ ↦ Y i)
    _ _ hγ hb hp
    (fun i ↦ exists_lipschitzOnWith_closedBall_of_locallyLipschitz (hY i))
    (fun i ↦ (hY i).continuous.comp continuous_snd) hYγ
    (fun _ x ↦ (hV₁.differentiable one_ne_zero x).hasFDerivAt) (he hV₁)
    (fun i _ x ↦ ((hY₁ i).differentiable one_ne_zero x).hasFDerivAt) (fun i ↦ he (hY₁ i)) hAL

/-- **The linearization of the parametric trajectory section.** Let `V` and the variations `Yᵢ` be
`C¹`, with the `Yᵢ ∘ γ` in `Lᵖ`, and let the reference path `γ` be continuous with bounded range.
Then at `(ξ₀, l₀)` the parametric trajectory section is strictly differentiable, with derivative
`(ξ, μ) ↦ ξ' + A ξ + ∑ μᵢ Nᵢ(ξ₀)`, where `A = -(DV + ∑ l₀ᵢ DYᵢ)(γ + ξ₀)` and `Nᵢ` is the variation
term of `Yᵢ`. Its first component is the linearized operator of the trajectory equation of
`V + ∑ l₀ᵢ Yᵢ` at `γ + ξ₀`. -/
theorem hasStrictFDerivAt_parametricTrajectorySection (hV : LocallyLipschitz V)
    (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hYγ : ∀ i, MemLp (fun t ↦ Y i (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hV₁ : ContDiff ℝ 1 V) (hY₁ : ∀ i, ContDiff ℝ 1 (Y i))
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {l₀ : ι → ℝ} {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦
      -(fderiv ℝ V (γ t + toZeroAtInfty (F := F) hp ξ₀ t) +
        ∑ i, l₀ i • fderiv ℝ (Y i) (γ t + toZeroAtInfty (F := F) hp ξ₀ t))) :
    HasStrictFDerivAt (parametricTrajectorySection V Y γ hV hγ.aestronglyMeasurable hb hp)
      ((trajectoryOperator AL).coprod (Fintype.linearCombination ℝ
        fun i ↦ trajectoryVariationTerm (fun _ ↦ Y i) γ hp ξ₀).toContinuousLinearMap)
      (ξ₀, l₀) := by
  have hY (i : ι) : LocallyLipschitz (Y i) := (hY₁ i).locallyLipschitz
  rw [parametricTrajectorySection_eq_parametricTimeDependentTrajectorySection]
  exact hasStrictFDerivAt_parametricTimeDependentTrajectorySection
    (V := fun _ ↦ V) (Y := fun i _ ↦ Y i)
    _ _ hγ hb hp
    (fun i ↦ exists_lipschitzOnWith_closedBall_of_locallyLipschitz (hY i))
    (fun i ↦ (hY i).continuous.comp continuous_snd) hYγ (hasFDerivAt_constCLM_fderiv hV₁)
    (fun R ↦
      (uniformContDiffOn_constCLM_fderiv (m := 0) (by simpa using hV₁) R).uniformContinuousOn)
    (fun i ↦ hasFDerivAt_constCLM_fderiv (hY₁ i))
    (fun i R ↦
      (uniformContDiffOn_constCLM_fderiv (m := 0) (by simpa using hY₁ i) R).uniformContinuousOn)
    (by filter_upwards [hAL] with t ht; simpa using ht)

/-- The Fréchet derivative of the parametric trajectory section, under the hypotheses of
`TauCeti.WeakDerivStep.hasStrictFDerivAt_parametricTrajectorySection`. -/
theorem fderiv_parametricTrajectorySection (hV : LocallyLipschitz V)
    (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hYγ : ∀ i, MemLp (fun t ↦ Y i (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hV₁ : ContDiff ℝ 1 V) (hY₁ : ∀ i, ContDiff ℝ 1 (Y i))
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {l₀ : ι → ℝ} {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦
      -(fderiv ℝ V (γ t + toZeroAtInfty (F := F) hp ξ₀ t) +
        ∑ i, l₀ i • fderiv ℝ (Y i) (γ t + toZeroAtInfty (F := F) hp ξ₀ t))) :
    fderiv ℝ (parametricTrajectorySection V Y γ hV hγ.aestronglyMeasurable hb hp) (ξ₀, l₀) =
      (trajectoryOperator AL).coprod (Fintype.linearCombination ℝ
        fun i ↦ trajectoryVariationTerm (fun _ ↦ Y i) γ hp ξ₀).toContinuousLinearMap :=
  (hasStrictFDerivAt_parametricTrajectorySection hV hγ hb hp hYγ hV₁ hY₁ hAL).hasFDerivAt.fderiv

/-- **The universal linearization at the reference path.** Let `γ` be continuous with bounded
range, let `V` and the variations `Yᵢ` be `C¹` with the `Yᵢ ∘ γ` in `Lᵖ`, and let `AL` be the class
of `-DV(γ)`. The derivative `(ξ, μ) ↦ ξ' + AL ξ - ∑ μᵢ Yᵢ ∘ γ` of the parametric trajectory section
at `(0, 0)` is onto exactly when the range of the linearized operator `ξ ↦ ξ' + AL ξ` and the
classes of the `Yᵢ ∘ γ` together span `Lᵖ`. -/
theorem surjective_fderiv_parametricTrajectorySection_zero_iff (hV : LocallyLipschitz V)
    (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hYγ : ∀ i, MemLp (fun t ↦ Y i (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hV₁ : ContDiff ℝ 1 V) (hY₁ : ∀ i, ContDiff ℝ 1 (Y i))
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦ -fderiv ℝ V (γ t)) :
    Surjective (fderiv ℝ (parametricTrajectorySection V Y γ hV hγ.aestronglyMeasurable hb hp) 0) ↔
      (trajectoryOperator (p := p) AL).range ⊔
        Submodule.span ℝ (range fun i ↦ (hYγ i).toLp _) = ⊤ := by
  have hY (i : ι) : LocallyLipschitz (Y i) := (hY₁ i).locallyLipschitz
  rw [parametricTrajectorySection_eq_parametricTimeDependentTrajectorySection]
  exact surjective_fderiv_parametricTimeDependentTrajectorySection_zero_iff
    (V := fun _ ↦ V) (Y := fun i _ ↦ Y i)
    _ _ hγ hb hp
    (fun i ↦ exists_lipschitzOnWith_closedBall_of_locallyLipschitz (hY i))
    (fun i ↦ (hY i).continuous.comp continuous_snd) hYγ (hasFDerivAt_constCLM_fderiv hV₁)
    (fun R ↦
      (uniformContDiffOn_constCLM_fderiv (m := 0) (by simpa using hV₁) R).uniformContinuousOn)
    (fun i ↦ hasFDerivAt_constCLM_fderiv (hY₁ i))
    (fun i R ↦
      (uniformContDiffOn_constCLM_fderiv (m := 0) (by simpa using hY₁ i) R).uniformContinuousOn)
    (by filter_upwards [hAL] with t ht; simpa using ht)

/-- **Local parametric transversality for trajectories.** Let `γ` be an integral curve of a
`Cⁿ` field `V` with bounded range, and let `Yᵢ` be finitely many `Cⁿ` variations with the `Yᵢ ∘ γ`
in `Lᵖ`. Suppose that the linearized operator
`D_γ ξ = ξ' - DV(γ) ξ` is Fredholm, that its range and the classes of the `Yᵢ ∘ γ` together span
`Lᵖ`, and that `n` exceeds the index of `D_γ` and `0` (Smale's threshold). Then there are a
neighbourhood `Q` of `(0, 0)` in `W^{1,p}(ℝ, F) × (ι → ℝ)` and a nowhere dense set `B` of parameters
such that, for every `(ξ, l) ∈ Q` with `l ∉ B` for which `γ + ξ` is an integral curve of
`V + ∑ lᵢ Yᵢ`, the linearized operator of that equation at `γ + ξ` is onto. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator
    (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hγV : IsIntegralCurve γ fun _ ↦ V)
    (hYγ : ∀ i, MemLp (fun t ↦ Y i (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    {n : ℕ∞} (hVn : ContDiff ℝ n V) (hYn : ∀ i, ContDiff ℝ n (Y i))
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦ -fderiv ℝ V (γ t))
    (hFred : (trajectoryOperator (p := p) AL).IsFredholm)
    (hspan : (trajectoryOperator (p := p) AL).range ⊔
      Submodule.span ℝ (range fun i ↦ (hYγ i).toLp _) = ⊤)
    (hindex : (trajectoryOperator (p := p) AL).index.toNat + 1 ≤ n) :
    ∃ Q ∈ 𝓝 ((0 : WeakDerivStep volume ⊤ p
        (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))),
        (0 : ι → ℝ)),
      ∃ B : Set (ι → ℝ), IsNowhereDense B ∧ ∀ ξ l, (ξ, l) ∈ Q → l ∉ B →
        IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ))
          (fun _ x ↦ V x + ∑ i, l i • Y i x) →
        ∀ A : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
          A =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] (fun t ↦
            -(fderiv ℝ V (γ t + toZeroAtInfty (F := F) hp ξ t) +
              ∑ i, l i • fderiv ℝ (Y i) (γ t + toZeroAtInfty (F := F) hp ξ t))) →
          Surjective (trajectoryOperator (p := p) A) := by
  -- Apply the time-dependent theorem to the constant families, with `m` the index of `D_γ`: the
  -- fields are `C^{m+1}`, so their derivatives are uniformly `Cᵐ` on the closed balls.
  set m := (trajectoryOperator (p := p) AL).index.toNat
  have hVm : ContDiff ℝ (m + 1) V := hVn.of_le (by exact_mod_cast hindex)
  have hYm (i : ι) : ContDiff ℝ (m + 1) (Y i) := (hYn i).of_le (by exact_mod_cast hindex)
  have hV : LocallyLipschitz V := (hVm.of_le (by simp)).locallyLipschitz
  have hY (i : ι) : LocallyLipschitz (Y i) := ((hYm i).of_le (by simp)).locallyLipschitz
  obtain ⟨Q, hQ, B, hB, hQB⟩ :=
    exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_of_uniformContDiffOn
      (V := fun _ ↦ V) (Y := fun i _ ↦ Y i)
      (exists_lipschitzOnWith_closedBall_of_locallyLipschitz hV)
      (hV.continuous.comp continuous_snd) hγ hb hp hγV
      (fun i ↦ exists_lipschitzOnWith_closedBall_of_locallyLipschitz (hY i))
      (fun i ↦ (hY i).continuous.comp continuous_snd) hYγ
      (hasFDerivAt_constCLM_fderiv (hVm.of_le (by simp))) (uniformContDiffOn_constCLM_fderiv hVm)
      (fun i ↦ hasFDerivAt_constCLM_fderiv ((hYm i).of_le (by simp)))
      (fun i ↦ uniformContDiffOn_constCLM_fderiv (hYm i))
      (by filter_upwards [hAL] with t ht; simpa using ht) hFred hspan le_rfl
  exact ⟨Q, hQ, B, hB, fun ξ l hξl hl hint A hA ↦
    hQB ξ l hξl hl hint A (by filter_upwards [hA] with t ht; simpa using ht)⟩

end Autonomous

end TauCeti.WeakDerivStep
