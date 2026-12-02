/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Fredholm.LevelSet.Parametric
public import TauCeti.Analysis.ODE.TrajectoryOperator.Section

/-!
# The parametric trajectory section over finitely many vector-field variations

Let `V` be a locally Lipschitz vector field on a proper real Banach space `F` (for instance a
finite-dimensional one), `γ : ℝ → F` a reference path with bounded range, and `Y₁, …, Y_N`
finitely many further vector fields, the **variations**. For a parameter `l ∈ ℝᴺ` the perturbed
field is `V_l = V + ∑ lᵢ Yᵢ`. The transversality theory of trajectories does not study the
trajectories of a single field but of the whole family `V_l`: their union over `l` is the
universal moduli space, and its projection to the parameter space is the Fredholm map to which the
Sard–Smale theorem applies.

Around `γ` the family is the map

`(ξ, l) ↦ ξ' - (V_l (γ + ξ) - V γ) = (ξ' - (V (γ + ξ) - V γ)) - ∑ lᵢ Yᵢ (γ + ξ)`

from `W^{1,p}(ℝ, F) × ℝᴺ` to `Lᵖ(ℝ, F)`, `1 ≤ p < ∞`. Its first part is the trajectory section
`TauCeti.WeakDerivStep.boundedTrajectorySection` of `V` around `γ`; this file adds the second.

* **The variation term.** `TauCeti.WeakDerivStep.trajectoryVariationTerm` is the map
  `ξ ↦ -Y (γ + ξ)` from `W^{1,p}(ℝ, F)` to `Lᵖ(ℝ, F)`, where `ξ` is read through its continuous
  representative. When `Y` is locally Lipschitz and `Y ∘ γ` lies in `Lᵖ`, it is given by this
  formula (`TauCeti.WeakDerivStep.trajectoryVariationTerm_apply_ae`), and it differs from the
  trajectory section of `Y` by the derivative `ξ ↦ ξ'` and the constant class of `Y ∘ γ`
  (`TauCeti.WeakDerivStep.trajectoryVariationTerm_eq`). So it is `Cⁿ` when `Y` is
  (`TauCeti.WeakDerivStep.contDiff_trajectoryVariationTerm`). When the variation is supported away
  from the ends of `γ`, as in the applications, `Y ∘ γ` has compact support.
* **The parametric trajectory section.**
  `TauCeti.WeakDerivStep.parametricTrajectorySection` is `(ξ, l) ↦ S(ξ) + ∑ lᵢ Nᵢ(ξ)` on
  `W^{1,p}(ℝ, F) × (ι → ℝ)`, with `S` the trajectory section of `V` and `Nᵢ` the variation term of
  `Yᵢ`. Pointwise it is `ξ' - (V_l (γ + ξ) - V γ)`
  (`TauCeti.WeakDerivStep.parametricTrajectorySection_apply_ae`). It is the trajectory section of
  `V_l` shifted by the change `-∑ lᵢ Yᵢ ∘ γ` of the residual of the reference path
  (`TauCeti.WeakDerivStep.parametricTrajectorySection_eq`), so its level sets are the
  trajectories of the perturbed fields
  (`TauCeti.WeakDerivStep.parametricTrajectorySection_eq_iff_isIntegralCurve`): when `γ` is an
  integral curve of `V`, `(ξ, l)` is a zero exactly when `γ + ξ` is an integral curve of `V_l`
  (`TauCeti.WeakDerivStep.parametricTrajectorySection_eq_zero_iff`). These zeros form the universal
  moduli space near `γ`.
* **Regularity and linearization.** The parametric section is `Cⁿ` when `V` and the `Yᵢ` are
  (`TauCeti.WeakDerivStep.contDiff_parametricTrajectorySection`). For `C¹` fields its strict
  derivative at `(ξ₀, l₀)` is `(ξ, μ) ↦ ξ' + A ξ + ∑ μᵢ Nᵢ(ξ₀)`, where
  `A = -(DV + ∑ l₀ᵢ DYᵢ)(γ + ξ₀)` is minus the derivative of `V_{l₀}` along the path
  (`TauCeti.WeakDerivStep.hasStrictFDerivAt_parametricTrajectorySection`): the first component is
  the linearized operator of the perturbed equation at `γ + ξ₀`, the trajectory operator
  `TauCeti.WeakDerivStep.trajectoryOperator`, and at `(0, 0)` the second is
  `μ ↦ -∑ μᵢ Yᵢ ∘ γ`, the universal linearization in the direction of the variations. So the
  derivative at `(0, 0)` is onto exactly when the range of the linearized operator and the classes
  of the `Yᵢ ∘ γ` together span `Lᵖ`
  (`TauCeti.WeakDerivStep.surjective_fderiv_parametricTrajectorySection_zero_iff`).
* **Local parametric transversality.** Let `γ` be an integral curve of `V` along which the
  linearized operator `D_γ ξ = ξ' - DV(γ) ξ` is Fredholm, and suppose that its range and the
  classes of the `Yᵢ ∘ γ` span `Lᵖ`, so that the universal linearization is onto. If `V` and the
  `Yᵢ` are `Cᵏ` for Smale's threshold `k > max (index D_γ, 0)`, then near `(0, 0)` the parameters
  `l` carrying a trajectory `γ + ξ` of `V_l` whose linearized operator is not onto form a nowhere
  dense set (`exists_mem_nhds_isNowhereDense_not_surjective_parametricTrajectorySection`, in the
  namespace `TauCeti.WeakDerivStep`). This is the local Sard–Smale theorem
  `TauCeti.exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl` for the parametric
  section.

The construction is that of the parametric Floer section
`TauCeti.SymplecticForm.parametricFloerSection` over finitely many Hamiltonian variations, for the
ordinary differential equation `u' = V(u)` in place of the Floer equation. For gradient fields
`V = -∇f` and potential variations `Yᵢ = -∇hᵢ`, the perturbed fields are the negative gradients of
`f + ∑ lᵢ hᵢ`; this case is `TauCeti.Analysis.Calculus.Morse.MorseSmale.ParametricSection`.

## Main definitions

* `TauCeti.WeakDerivStep.trajectoryVariationTerm`: the map `ξ ↦ -Y (γ + ξ)`.
* `TauCeti.WeakDerivStep.parametricTrajectorySection`: the map `(ξ, l) ↦ ξ' - (V_l (γ + ξ) - V γ)`.

## Main results

* `TauCeti.WeakDerivStep.parametricTrajectorySection_eq_iff_isIntegralCurve` and
  `TauCeti.WeakDerivStep.parametricTrajectorySection_eq_zero_iff`: its level sets are the
  trajectories of the perturbed fields.
* `TauCeti.WeakDerivStep.contDiff_parametricTrajectorySection`: it is as regular as the fields.
* `TauCeti.WeakDerivStep.hasStrictFDerivAt_parametricTrajectorySection` and
  `TauCeti.WeakDerivStep.fderiv_parametricTrajectorySection`: its derivative is the linearized
  operator of the perturbed equation together with the variation terms;
  `TauCeti.WeakDerivStep.hasStrictFDerivAt_parametricTrajectorySection_mk` at a fixed parameter.
* `TauCeti.WeakDerivStep.surjective_fderiv_parametricTrajectorySection_zero_iff`: its derivative
  at `(0, 0)` is onto exactly when the variations span the cokernel of the linearized operator.
* `TauCeti.WeakDerivStep.exists_mem_nhds_isNowhereDense_not_surjective_parametricTrajectorySection`:
  local parametric transversality for the trajectories near `γ`.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics **111**, Birkhäuser, 1993, Chapter 2
  (the trajectory section on Sobolev paths and transversality of its universal version).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.2 and Appendix A.3 (the universal moduli space
  and parametric transversality).
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology ZeroAtInfty

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [ProperSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] {V Y : F → F} {γ : ℝ → F}

/-! ### The variation term -/

section VariationTerm

open scoped Classical in
/-- **The variation term** of a vector field `Y` around a reference path `γ`: the map from
`W^{1,p}(ℝ, F)` to `Lᵖ(ℝ, F)` sending `ξ` to the class of `-Y (γ + ξ)`, with `ξ` read through its
continuous representative. It is the change of the trajectory section at `ξ` when the field `V` is
replaced by `V + Y`. The expression lies in `Lᵖ` under the hypotheses of
`TauCeti.WeakDerivStep.trajectoryVariationTerm_apply_ae`; when it does not, the value is `0`. -/
def trajectoryVariationTerm (Y : F → F) (γ : ℝ → F) (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  if h : MemLp (fun t ↦ -Y (γ t + toZeroAtInfty (F := F) hp ξ t)) p
      (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) then h.toLp _ else 0

/-- For a locally Lipschitz field `Y` with `Y ∘ γ` in `Lᵖ`, along a reference path `γ` with bounded
range, `-Y (γ + ξ)` lies in `Lᵖ` for every Sobolev path `ξ`: its difference with `-Y ∘ γ` is
bounded by a multiple of `‖ξ‖`. -/
private theorem memLp_neg_comp_add_toZeroAtInfty (hp : p ≠ ∞) (hY : LocallyLipschitz Y)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ))
    (hYγ : MemLp (fun t ↦ Y (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    MemLp (fun t ↦ -Y (γ t + toZeroAtInfty (F := F) hp ξ t)) p
      (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  ((memLp_comp_add_toZeroAtInfty_sub_of_locallyLipschitz hp hY hγ hb ξ).add hYγ).neg.ae_eq
    (.of_forall fun t ↦ by simp)

/-- The pointwise formula for the variation term: for a locally Lipschitz field `Y` with `Y ∘ γ` in
`Lᵖ`, along a reference path `γ` with bounded range, the variation term at `ξ` is almost everywhere
`-Y (γ + ξ)`. -/
theorem trajectoryVariationTerm_apply_ae (hp : p ≠ ∞) (hY : LocallyLipschitz Y)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ))
    (hYγ : MemLp (fun t ↦ Y (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    trajectoryVariationTerm Y γ hp ξ =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ -Y (γ t + toZeroAtInfty (F := F) hp ξ t) := by
  have h := memLp_neg_comp_add_toZeroAtInfty hp hY hγ hb hYγ ξ
  simp only [trajectoryVariationTerm, h, ↓reduceDIte]
  exact h.coeFn_toLp

/-- The variation term at the reference path is the class of `-Y ∘ γ`. -/
theorem trajectoryVariationTerm_zero (hp : p ≠ ∞) (hY : LocallyLipschitz Y)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ))
    (hYγ : MemLp (fun t ↦ Y (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) :
    trajectoryVariationTerm Y γ hp 0 = -hYγ.toLp _ := by
  refine Lp.ext ?_
  filter_upwards [trajectoryVariationTerm_apply_ae hp hY hγ hb hYγ 0,
    Lp.coeFn_neg (hYγ.toLp _), hYγ.coeFn_toLp] with t h₁ h₂ h₃
  rw [h₁, h₂, Pi.neg_apply, h₃]
  simp

/-- **The variation term is the trajectory section of `Y` up to affine terms.** For a locally
Lipschitz field `Y` with `Y ∘ γ` in `Lᵖ`, along a reference path `γ` with bounded range, the
variation term `ξ ↦ -Y (γ + ξ)` is the trajectory section `ξ ↦ ξ' - (Y (γ + ξ) - Y γ)` of `Y`,
minus the derivative `ξ ↦ ξ'` (the trajectory operator with coefficient `0`), minus the class of
`Y ∘ γ`. -/
theorem trajectoryVariationTerm_eq (hp : p ≠ ∞) (hY : LocallyLipschitz Y)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ))
    (hYγ : MemLp (fun t ↦ Y (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    trajectoryVariationTerm Y γ hp ξ =
      boundedTrajectorySection Y γ hY hγ hb hp ξ - trajectoryOperator 0 ξ - hYγ.toLp _ := by
  refine Lp.ext ?_
  filter_upwards [trajectoryVariationTerm_apply_ae hp hY hγ hb hYγ ξ,
    Lp.coeFn_sub (boundedTrajectorySection Y γ hY hγ hb hp ξ - trajectoryOperator 0 ξ)
      (hYγ.toLp _),
    Lp.coeFn_sub (boundedTrajectorySection Y γ hY hγ hb hp ξ) (trajectoryOperator 0 ξ),
    boundedTrajectorySection_apply_ae hY hγ hb hp ξ, trajectoryOperator_apply_ae 0 ξ,
    Lp.coeFn_zero (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)), hYγ.coeFn_toLp]
    with t h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₂, Pi.sub_apply, h₃, Pi.sub_apply, h₄, h₅, h₆, h₇]
  simp

/-- **The variation term is strictly differentiable.** If `Y` has a continuous derivative `Y'`,
then at every Sobolev path `ξ₀` the variation term is strictly differentiable, with derivative
`ξ ↦ A ξ` for `A = -Y' (γ + ξ₀)`, written as the difference of the trajectory operators with
coefficients `A` and `0`. -/
theorem hasStrictFDerivAt_trajectoryVariationTerm (hp : p ≠ ∞) (hY : LocallyLipschitz Y)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ))
    (hYγ : MemLp (fun t ↦ Y (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    {Y' : F → F →L[ℝ] F} (hY' : ∀ x, HasFDerivAt Y (Y' x) x) (hY'c : Continuous Y')
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ -Y' (γ t + toZeroAtInfty (F := F) hp ξ₀ t)) :
    HasStrictFDerivAt (trajectoryVariationTerm Y γ hp)
      (trajectoryOperator AL - trajectoryOperator 0) ξ₀ := by
  have hD : HasStrictFDerivAt (trajectoryOperator (F := F) (p := p) (mu := volume) (Omega := ⊤) 0)
      (trajectoryOperator 0) ξ₀ :=
    ContinuousLinearMap.hasStrictFDerivAt _
  rw [funext (trajectoryVariationTerm_eq hp hY hγ hb hYγ)]
  exact ((hasStrictFDerivAt_boundedTrajectorySection hY hγ hb hp hY' hY'c hAL).sub hD).sub_const _

/-- **The variation term of a `Cⁿ` field is `Cⁿ`.** For a locally Lipschitz `Cⁿ` field `Y` with
`Y ∘ γ` in `Lᵖ`, along a continuous reference path `γ` with bounded range, the variation term is
`Cⁿ`. -/
theorem contDiff_trajectoryVariationTerm (hp : p ≠ ∞) (hY : LocallyLipschitz Y)
    (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ))
    (hYγ : MemLp (fun t ↦ Y (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) {n : ℕ∞}
    (hYn : ContDiff ℝ n Y) : ContDiff ℝ n (trajectoryVariationTerm Y γ hp) := by
  have hS := contDiff_boundedTrajectorySection hY hγ hb hp hYn
  have hD : ContDiff ℝ n (trajectoryOperator (F := F) (p := p) (mu := volume) (Omega := ⊤) 0) :=
    ContinuousLinearMap.contDiff _
  have h := (hS.sub hD).sub (contDiff_const (c := hYγ.toLp _))
  convert h using 1
  exact funext fun ξ ↦ trajectoryVariationTerm_eq hp hY hγ.aestronglyMeasurable hb hYγ ξ

end VariationTerm

/-! ### The parametric trajectory section -/

section Parametric

/-- **The parametric trajectory section** of a locally Lipschitz field `V` and finitely many
variations `Yᵢ`, around a reference path `γ` with bounded range: the map
`(ξ, l) ↦ ξ' - (V (γ + ξ) - V γ) - ∑ lᵢ Yᵢ (γ + ξ)` from `W^{1,p}(ℝ, F) × (ι → ℝ)` to
`Lᵖ(ℝ, F)`, the trajectory section of `V` plus the variation terms weighted by the parameters.
When `γ` is an integral curve of `V`, its zeros are the pairs `(ξ, l)` for which `γ + ξ` is an
integral curve of `V + ∑ lᵢ Yᵢ` (`TauCeti.WeakDerivStep.parametricTrajectorySection_eq_zero_iff`):
it describes the universal moduli space of the family near `γ`. -/
def parametricTrajectorySection (V : F → F) (Y : ι → F → F) (γ : ℝ → F)
    (hV : LocallyLipschitz V) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (y : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) × (ι → ℝ)) :
    Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  boundedTrajectorySection V γ hV hγ hb hp y.1 +
    ∑ i, y.2 i • trajectoryVariationTerm (Y i) γ hp y.1

variable {Y : ι → F → F}

/-- The parametric trajectory section is the trajectory section of `V` plus the variation terms
weighted by the parameters. -/
theorem parametricTrajectorySection_def (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    parametricTrajectorySection V Y γ hV hγ hb hp = fun y ↦
      boundedTrajectorySection V γ hV hγ hb hp y.1 +
        ∑ i, y.2 i • trajectoryVariationTerm (Y i) γ hp y.1 :=
  (rfl)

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
  have hN : ∀ᵐ t ∂(volume.restrict ((⊤ : Opens ℝ) : Set ℝ)), ∀ i,
      (y.2 i • trajectoryVariationTerm (Y i) γ hp y.1 :
        Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) t =
      -(y.2 i • Y i (γ t + toZeroAtInfty (F := F) hp y.1 t)) := by
    refine ae_all_iff.2 fun i ↦ ?_
    filter_upwards [Lp.coeFn_smul (y.2 i) (trajectoryVariationTerm (Y i) γ hp y.1),
      trajectoryVariationTerm_apply_ae hp (hY i) hγ hb (hYγ i) y.1] with t h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_neg]
  filter_upwards [boundedTrajectorySection_apply_ae hV hγ hb hp y.1,
    Lp.coeFn_add (boundedTrajectorySection V γ hV hγ hb hp y.1)
      (∑ i, y.2 i • trajectoryVariationTerm (Y i) γ hp y.1),
    Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ y.2 i • trajectoryVariationTerm (Y i) γ hp y.1, hN]
    with t h₁ h₂ h₃ h₄
  rw [parametricTrajectorySection_def, h₂, Pi.add_apply, h₁, h₃]
  simp only [h₄, Finset.sum_neg_distrib]
  abel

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
    (l : ι → ℝ) (hVl : LocallyLipschitz fun x ↦ V x + ∑ i, l i • Y i x) :
    parametricTrajectorySection V Y γ hV hγ hb hp (ξ, l) =
      boundedTrajectorySection (fun x ↦ V x + ∑ i, l i • Y i x) γ hVl hγ hb hp ξ -
        ∑ i, l i • (hYγ i).toLp _ := by
  have hS : ∀ᵐ t ∂(volume.restrict ((⊤ : Opens ℝ) : Set ℝ)), ∀ i,
      (l i • (hYγ i).toLp _ : Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) t =
        l i • Y i (γ t) := by
    refine ae_all_iff.2 fun i ↦ ?_
    filter_upwards [Lp.coeFn_smul (l i) ((hYγ i).toLp _), (hYγ i).coeFn_toLp] with t h₁ h₂
    rw [h₁, Pi.smul_apply, h₂]
  refine Lp.ext ?_
  filter_upwards [parametricTrajectorySection_apply_ae hV hγ hb hp hY hYγ (ξ, l),
    boundedTrajectorySection_apply_ae hVl hγ hb hp ξ,
    Lp.coeFn_sub (boundedTrajectorySection (fun x ↦ V x + ∑ i, l i • Y i x) γ hVl hγ hb hp ξ)
      (∑ i, l i • (hYγ i).toLp _),
    Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ l i • (hYγ i).toLp _, hS] with t h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₃, Pi.sub_apply, h₂, h₄]
  simp only [h₅]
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
  -- The shifted level `c + ∑ lᵢ Yᵢ ∘ γ` is the class of the residual of `γ` for `V_l`.
  have hc' : c + ∑ i, l i • (hYγ i).toLp _ =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ (V (γ t) + ∑ i, l i • Y i (γ t)) - γ' t := by
    have hS : ∀ᵐ t ∂(volume.restrict ((⊤ : Opens ℝ) : Set ℝ)), ∀ i,
        (l i • (hYγ i).toLp _ : Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) t =
          l i • Y i (γ t) := by
      refine ae_all_iff.2 fun i ↦ ?_
      filter_upwards [Lp.coeFn_smul (l i) ((hYγ i).toLp _), (hYγ i).coeFn_toLp] with t h₁ h₂
      rw [h₁, Pi.smul_apply, h₂]
    filter_upwards [Lp.coeFn_add c (∑ i, l i • (hYγ i).toLp _), hc,
      Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ l i • (hYγ i).toLp _, hS] with t h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, h₃]
    simp only [h₄]
    abel
  -- The perturbed field `V_l` is locally Lipschitz, as a finite sum of such fields.
  have hs (s : Finset ι) : LocallyLipschitz fun x ↦ ∑ i ∈ s, l i • Y i x := by
    induction s using Finset.cons_induction with
    | empty => simpa using LocallyLipschitz.const (0 : F)
    | cons i s hi ih =>
      simpa only [Finset.sum_cons, Function.comp_def] using
        ((lipschitzWith_smul (l i)).locallyLipschitz.comp (hY i)).add ih
  rw [parametricTrajectorySection_eq hV hγ hb hp hY hYγ ξ l (hV.add (hs Finset.univ)),
    sub_eq_iff_eq_add,
    boundedTrajectorySection_eq_iff_isIntegralCurve _ hγ hb hp hγ' hγ'c hc']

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
        fun _ x ↦ V x + ∑ i, l i • Y i x :=
  parametricTrajectorySection_eq_iff_isIntegralCurve hV hγ hb hp hY hYγ (γ' := fun t ↦ V (γ t))
    hγV (hV.continuous.comp hγV.continuous)
    (by filter_upwards [Lp.coeFn_zero F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))] with t ht
        rw [ht, Pi.zero_apply, sub_self]) ξ l

/-- **The parametric trajectory section is `Cⁿ`** when the field `V` and the variations `Yᵢ` are
locally Lipschitz and `Cⁿ`, the `Yᵢ ∘ γ` lie in `Lᵖ`, and the reference path `γ` is continuous with
bounded range. -/
theorem contDiff_parametricTrajectorySection (hV : LocallyLipschitz V) (hγ : Continuous γ)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) (hY : ∀ i, LocallyLipschitz (Y i))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) {n : ℕ∞}
    (hVn : ContDiff ℝ n V) (hYn : ∀ i, ContDiff ℝ n (Y i)) :
    ContDiff ℝ n (parametricTrajectorySection V Y γ hV hγ.aestronglyMeasurable hb hp) := by
  rw [parametricTrajectorySection_def]
  exact ((contDiff_boundedTrajectorySection hV hγ hb hp hVn).comp contDiff_fst).add
    (ContDiff.sum fun i _ ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ _ (ι → ℝ))).contDiff.fun_smul
        ((contDiff_trajectoryVariationTerm hp (hY i) hγ hb (hYγ i) (hYn i)).comp contDiff_fst))

/-- **The linearization at a fixed parameter.** Let `V` and the variations `Yᵢ` be `C¹`, with the
`Yᵢ ∘ γ` in `Lᵖ`, and let the reference path `γ` have bounded range. At a fixed parameter `l₀` the
parametric trajectory section `ξ ↦ S(ξ, l₀)` is strictly differentiable at `ξ₀`, with derivative
the linearized operator `ξ ↦ ξ' + A ξ` of the trajectory equation of `V + ∑ l₀ᵢ Yᵢ` at `γ + ξ₀`,
where `A = -(DV + ∑ l₀ᵢ DYᵢ)(γ + ξ₀)`. -/
theorem hasStrictFDerivAt_parametricTrajectorySection_mk (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i, LocallyLipschitz (Y i))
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
  -- At the parameter `l₀`, the section is the trajectory section of `V_{l₀}` up to a constant.
  have hVl : LocallyLipschitz fun x ↦ V x + ∑ i, l₀ i • Y i x :=
    (hV₁.add (ContDiff.sum fun i _ ↦ contDiff_const.smul (hY₁ i))).locallyLipschitz
  have hd (x : F) : HasFDerivAt (fun x ↦ V x + ∑ i, l₀ i • Y i x)
      (fderiv ℝ V x + ∑ i, l₀ i • fderiv ℝ (Y i) x) x :=
    (hV₁.differentiable one_ne_zero x).hasFDerivAt.add
      (HasFDerivAt.fun_sum fun i _ ↦
        ((hY₁ i).differentiable one_ne_zero x).hasFDerivAt.const_smul (l₀ i))
  have hdc : Continuous fun x ↦ fderiv ℝ V x + ∑ i, l₀ i • fderiv ℝ (Y i) x := by
    have := hV₁.continuous_fderiv one_ne_zero
    have := fun i ↦ (hY₁ i).continuous_fderiv one_ne_zero
    fun_prop
  have h := (hasStrictFDerivAt_boundedTrajectorySection hVl hγ hb hp hd hdc (ξ₀ := ξ₀)
    (by filter_upwards [hAL] with t ht; rw [ht])).sub_const (∑ i, l₀ i • (hYγ i).toLp _)
  rwa [← funext fun ξ ↦ parametricTrajectorySection_eq hV hγ hb hp hY hYγ ξ l₀ hVl] at h

/-- **The linearization of the parametric trajectory section.** Let `V` and the variations `Yᵢ` be
`C¹`, with the `Yᵢ ∘ γ` in `Lᵖ`, and let the reference path `γ` be continuous with bounded range.
Then at `(ξ₀, l₀)` the parametric trajectory section is strictly differentiable, with derivative
`(ξ, μ) ↦ ξ' + A ξ + ∑ μᵢ Nᵢ(ξ₀)`, where `A = -(DV + ∑ l₀ᵢ DYᵢ)(γ + ξ₀)` and `Nᵢ` is the variation
term of `Yᵢ`. Its first component is the linearized operator of the trajectory equation of
`V + ∑ l₀ᵢ Yᵢ` at `γ + ξ₀`. -/
theorem hasStrictFDerivAt_parametricTrajectorySection (hV : LocallyLipschitz V)
    (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i, LocallyLipschitz (Y i))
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
        fun i ↦ trajectoryVariationTerm (Y i) γ hp ξ₀).toContinuousLinearMap) (ξ₀, l₀) := by
  set S := parametricTrajectorySection V Y γ hV hγ.aestronglyMeasurable hb hp
  set D := fderiv ℝ S (ξ₀, l₀)
  have hS : HasStrictFDerivAt S D (ξ₀, l₀) :=
    (contDiff_parametricTrajectorySection hV hγ hb hp hY hYγ hV₁ hY₁).contDiffAt
      |>.hasStrictFDerivAt_fderiv one_ne_zero
  -- The derivative is determined by its two partial derivatives.
  suffices hD : D = (trajectoryOperator AL).coprod (Fintype.linearCombination ℝ
      fun i ↦ trajectoryVariationTerm (Y i) γ hp ξ₀).toContinuousLinearMap by
    rwa [← hD]
  rw [← ContinuousLinearMap.coprod_comp_inl_inr D]
  congr 1
  · have h := hS.hasFDerivAt.comp ξ₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) ξ₀ l₀)
    exact h.unique (hasStrictFDerivAt_parametricTrajectorySection_mk hV hγ.aestronglyMeasurable
      hb hp hY hYγ hV₁ hY₁ hAL).hasFDerivAt
  · -- In the parameter direction, `S` is affine.
    have h₁ : HasFDerivAt (fun l ↦ S (ξ₀, l)) (Fintype.linearCombination ℝ
        fun i ↦ trajectoryVariationTerm (Y i) γ hp ξ₀).toContinuousLinearMap l₀ := by
      have h := ((Fintype.linearCombination ℝ fun i ↦
        trajectoryVariationTerm (Y i) γ hp ξ₀).toContinuousLinearMap.hasFDerivAt
          (x := l₀)).const_add (boundedTrajectorySection V γ hV hγ.aestronglyMeasurable hb hp ξ₀)
      convert h using 2
      simp [S, parametricTrajectorySection_def, Fintype.linearCombination_apply]
    have h := hS.hasFDerivAt.comp l₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) ξ₀ l₀)
    exact h.unique h₁

/-- The Fréchet derivative of the parametric trajectory section, under the hypotheses of
`TauCeti.WeakDerivStep.hasStrictFDerivAt_parametricTrajectorySection`. -/
theorem fderiv_parametricTrajectorySection (hV : LocallyLipschitz V)
    (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i, LocallyLipschitz (Y i))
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
        fun i ↦ trajectoryVariationTerm (Y i) γ hp ξ₀).toContinuousLinearMap :=
  (hasStrictFDerivAt_parametricTrajectorySection hV hγ hb hp hY hYγ hV₁ hY₁ hAL).hasFDerivAt.fderiv

/-- **The universal linearization at the reference path.** Let `γ` be continuous with bounded
range, let `V` and the variations `Yᵢ` be `C¹` with the `Yᵢ ∘ γ` in `Lᵖ`, and let `AL` be the class
of `-DV(γ)`. The derivative `(ξ, μ) ↦ ξ' + AL ξ - ∑ μᵢ Yᵢ ∘ γ` of the parametric trajectory section
at `(0, 0)` is onto exactly when the range of the linearized operator `ξ ↦ ξ' + AL ξ` and the
classes of the `Yᵢ ∘ γ` together span `Lᵖ`. -/
theorem surjective_fderiv_parametricTrajectorySection_zero_iff (hV : LocallyLipschitz V)
    (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hY : ∀ i, LocallyLipschitz (Y i))
    (hYγ : ∀ i, MemLp (fun t ↦ Y i (γ t)) p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hV₁ : ContDiff ℝ 1 V) (hY₁ : ∀ i, ContDiff ℝ 1 (Y i))
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦ -fderiv ℝ V (γ t)) :
    Surjective (fderiv ℝ (parametricTrajectorySection V Y γ hV hγ.aestronglyMeasurable hb hp) 0) ↔
      (trajectoryOperator (p := p) AL).range ⊔
        Submodule.span ℝ (range fun i ↦ (hYγ i).toLp _) = ⊤ := by
  rw [← Prod.mk_zero_zero, fderiv_parametricTrajectorySection hV hγ hb hp hY hYγ hV₁ hY₁ (AL := AL)
    (by filter_upwards [hAL] with t ht; simp [ht])]
  -- The variation terms at `0` are the classes of the `-Yᵢ ∘ γ`.
  have hN : (fun i ↦ trajectoryVariationTerm (Y i) γ hp 0) = fun i ↦ -(hYγ i).toLp _ :=
    funext fun i ↦ trajectoryVariationTerm_zero hp (hY i) hγ.aestronglyMeasurable hb (hYγ i)
  have hrange : ((trajectoryOperator AL).coprod (Fintype.linearCombination ℝ
      fun i ↦ trajectoryVariationTerm (Y i) γ hp 0).toContinuousLinearMap).range =
      (trajectoryOperator (p := p) AL).range ⊔
        Submodule.span ℝ (range fun i ↦ (hYγ i).toLp _) := by
    rw [ContinuousLinearMap.range_coprod, hN, LinearMap.coe_toContinuousLinearMap,
      Fintype.range_linearCombination, ← Set.neg_range, Submodule.span_neg]
  rw [← hrange]
  exact LinearMap.range_eq_top.symm

/-- **Local parametric transversality for trajectories.** Let `γ` be an integral curve of a
locally Lipschitz `Cⁿ` field `V` with bounded range, and let `Yᵢ` be finitely many locally
Lipschitz `Cⁿ` variations with the `Yᵢ ∘ γ` in `Lᵖ`. Suppose that the linearized operator
`D_γ ξ = ξ' - DV(γ) ξ` is Fredholm, that its range and the classes of the `Yᵢ ∘ γ` together span
`Lᵖ`, and that `n` exceeds the index of `D_γ` and `0` (Smale's threshold). Then there are a
neighbourhood `Q` of `(0, 0)` in `W^{1,p}(ℝ, F) × (ι → ℝ)` and a nowhere dense set `B` of parameters
such that, for every `(ξ, l) ∈ Q` with `l ∉ B` for which `γ + ξ` is an integral curve of
`V + ∑ lᵢ Yᵢ`, the linearized operator of that equation at `γ + ξ` is onto. -/
theorem exists_mem_nhds_isNowhereDense_not_surjective_parametricTrajectorySection
    (hV : LocallyLipschitz V) (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ))
    (hp : p ≠ ∞) (hγV : IsIntegralCurve γ fun _ ↦ V) (hY : ∀ i, LocallyLipschitz (Y i))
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
  set S := parametricTrajectorySection V Y γ hV hγ.aestronglyMeasurable hb hp
  have hn : (1 : ℕ∞) ≤ n := le_add_self.trans hindex
  have hV₁ : ContDiff ℝ 1 V := hVn.of_le (by exact_mod_cast hn)
  have hY₁ (i : ι) : ContDiff ℝ 1 (Y i) := (hYn i).of_le (by exact_mod_cast hn)
  -- At `(0, 0)` the fixed-parameter derivative is `D_γ`, and the total derivative is onto.
  have hinl₀ : (fderiv ℝ S 0).comp (ContinuousLinearMap.inl ℝ _ (ι → ℝ)) =
      trajectoryOperator AL := by
    rw [← Prod.mk_zero_zero, fderiv_parametricTrajectorySection hV hγ hb hp hY hYγ hV₁ hY₁
      (AL := AL) (by filter_upwards [hAL] with t ht; simp [ht]),
      ContinuousLinearMap.coprod_comp_inl]
  obtain ⟨Q, hQ, B, hB, hQB⟩ := exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl
    (f := S) (c := 0) (n := n) ⟨0, parametricTrajectorySection_zero ..⟩
    ((contDiff_parametricTrajectorySection hV hγ hb hp hY hYγ hVn hYn).contDiffAt)
    (by rw [hinl₀]; exact hFred)
    ((surjective_fderiv_parametricTrajectorySection_zero_iff hV hγ hb hp hY hYγ hV₁ hY₁ hAL).2
      hspan)
    (by rw [hinl₀]; exact_mod_cast hindex)
  -- Shrink to a neighbourhood in the product, and read the derivative at each solution.
  obtain ⟨U, hU, hUQ⟩ := mem_nhds_subtype _ _ _ |>.1 hQ
  refine ⟨U, hU, B, hB, fun ξ l hξl hl hint A hA ↦ ?_⟩
  have hz : S (ξ, l) = 0 :=
    (parametricTrajectorySection_eq_zero_iff hV hγ.aestronglyMeasurable hb hp hY hYγ hγV ξ l).2
      hint
  by_contra hns
  refine hl (hQB ⟨(ξ, l), hz⟩ (hUQ hξl) ?_)
  rwa [fderiv_parametricTrajectorySection hV hγ hb hp hY hYγ hV₁ hY₁ hA,
    ContinuousLinearMap.coprod_comp_inl]

end Parametric

end TauCeti.WeakDerivStep
