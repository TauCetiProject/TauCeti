/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Levels
public import TauCeti.Topology.Instances.AddCircle.Coe
public import TauCeti.Topology.PathSpace.Moore.Level
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.FirstVariation

/-!
# The Moore path of a Floer cylinder, parametrized by the action

Let `ω` be a nondegenerate weakly exact two-form on a Hausdorff boundaryless manifold `M` modelled
on a finite-dimensional space, `H` a `C¹` time-dependent Hamiltonian and `u : ℝ × ℝ → M` a `C²`
Floer cylinder, `1`-periodic in `t`, solving `∂_s u + J_t (∂_t u - X_{H_t}(u)) = 0` for an
`s`-independent family `J_t` of almost complex structures tamed by `ω`, one loop of which has a cap.
Its loops `u(s, ·)` form a continuous path `s ↦ u(s, ·)` in the free loop space
`C(AddCircle 1, M)` (`TauCeti.AddCircle.liftCurry`). Suppose that `u` is not stationary, that the
actions of its loops tend to `L₀` as `s → -∞` and to `L₁` as `s → ∞`, and that its loops tend to
loops `x₀` and `x₁` in the free loop space, as they do for a Floer trajectory from the orbit `x₀`
to the orbit `x₁`.

Along a nonstationary Floer cylinder the action is strictly monotone
(`TauCeti.SmoothTwoForm.IsNondegenerate.strictMono_contractibleLoopAction_iff`) and continuous, so
minus the action is a level function in the sense of `TauCeti.MoorePath.ofLevel`. Parametrizing the
path of loops by the values of the action gives the **Moore path of the Floer cylinder**
(`TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath`), a Moore path in the free loop space from
`x₀` to `x₁` whose point at the time `A_H(u(s, ·)) - L₀` is the loop `u(s, ·)`. This is the
evaluation of Barraud and Cornea under which a Floer trajectory, parametrized by the action,
becomes a path in the free loop space; it is the Floer counterpart of the Moore path of a Morse
trajectory parametrized by the values of the Morse function.

* Its length is `L₁ - L₀`, which is the energy of the cylinder
  (`TauCeti.SmoothTwoForm.IsNondegenerate.coe_length_floerMoorePath`).
* It is characterized by its length and its points on the levels of the action
  (`TauCeti.SmoothTwoForm.IsNondegenerate.eq_floerMoorePath`). So it does not see how the cylinder
  is parametrized: a translate `(s, t) ↦ u(s + c, t)` has the same loops on the same levels of the
  action, hence the same Moore path
  (`TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath_comp_add_right`). The general form of this
  is `TauCeti.MoorePath.ofLevel_comp`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath`: the Moore path in the free loop space of a
  nonstationary Floer cylinder, parametrized by the action.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `length_floerMoorePath`, `source_floerMoorePath`, `target_floerMoorePath`: it has length
  `L₁ - L₀` and runs from `x₀` to `x₁`.
* `floerMoorePath_apply_sub`: its point at the time `A_H(u(s, ·)) - L₀` is the loop `u(s, ·)`.
* `coe_length_floerMoorePath`: its length is the energy of the cylinder.
* `eq_floerMoorePath`: a Moore path with this length and these points is the Moore path of the
  cylinder.
* `floerMoorePath_comp_add_right`: a translate of the cylinder in `s` has the same Moore path.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722 (Floer trajectories as paths parametrized by the action).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.3 (the evaluation maps of the Floer
  moduli spaces).
-/

public section

noncomputable section

open Filter Function Set MeasureTheory
open scoped Manifold Topology NNReal ENNReal

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] {ω : SmoothTwoForm I M}
  {H : ℝ → M → ℝ} {u : ℝ × ℝ → M} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {L₀ L₁ : ℝ} {x₀ x₁ : C(AddCircle (1 : ℝ), M)}

variable (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
  (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
  (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
  (hJ : ∀ α, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
    (univ ×ˢ (extChartAt I α).target))
  (hX : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
    (univ ×ˢ (extChartAt I α).target))
  (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
  (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
  (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) (hns : ∃ s t, u (s, t) ≠ u (0, t))
  (h₀ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L₀))
  (h₁ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L₁))
  (hx₀ : Tendsto (AddCircle.liftCurry u hu.continuous hper) atBot (𝓝 x₀))
  (hx₁ : Tendsto (AddCircle.liftCurry u hu.continuous hper) atTop (𝓝 x₁))

/-- **The Moore path of a Floer cylinder, parametrized by the action.** For a nonstationary Floer
cylinder `u` whose loops tend to `x₀` as `s → -∞` and to `x₁` as `s → ∞` in the free loop space,
and whose actions tend to `L₀` and `L₁`, this is the Moore path of length `L₁ - L₀` from `x₀` to
`x₁` in the free loop space whose point at the time `A_H(u(s, ·)) - L₀` is the loop `u(s, ·)`. -/
def IsNondegenerate.floerMoorePath : MoorePath C(AddCircle (1 : ℝ), M) :=
  MoorePath.ofLevel (AddCircle.liftCurry u hu.continuous hper).continuous
    ((hω.strictMono_contractibleLoopAction_iff hωe hH hJt hJ hX hu hper hfl hcap).2 hns).neg
    (hω.differentiable_contractibleLoopAction hωe hH hu (fun z ↦ hper z.1 z.2) hcap).continuous.neg
    h₀.neg h₁.neg hx₀ hx₁

/-- The Moore path of a Floer cylinder is the Moore path of its loops parametrized by the values of
minus the action, `TauCeti.MoorePath.ofLevel`. -/
theorem IsNondegenerate.floerMoorePath_def
    (hA : StrictMono fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t))
    (hAc : Continuous fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) :
    hω.floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁ =
      MoorePath.ofLevel (AddCircle.liftCurry u hu.continuous hper).continuous hA.neg hAc.neg h₀.neg
        h₁.neg hx₀ hx₁ :=
  (rfl)

@[simp]
theorem IsNondegenerate.length_floerMoorePath :
    (hω.floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁).length =
      (L₁ - L₀).toNNReal := by
  rw [floerMoorePath, MoorePath.length_ofLevel, neg_sub_neg]

/-- The Moore path of a Floer cylinder starts at the limit of its loops at `-∞`. -/
@[simp]
theorem IsNondegenerate.source_floerMoorePath :
    (hω.floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁).source = x₀ :=
  MoorePath.source_ofLevel ..

/-- The Moore path of a Floer cylinder ends at the limit of its loops at `+∞`. -/
@[simp]
theorem IsNondegenerate.target_floerMoorePath :
    (hω.floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁).target = x₁ :=
  MoorePath.target_ofLevel ..

/-- The point of the Moore path of a Floer cylinder at the time `A_H(u(s, ·)) - L₀` is the loop
`u(s, ·)`. -/
@[simp]
theorem IsNondegenerate.floerMoorePath_apply_sub (s : ℝ) :
    hω.floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁
        ((contractibleLoopAction ω.val H fun t ↦ u (s, t)) - L₀).toNNReal =
      AddCircle.liftCurry u hu.continuous hper s := by
  rw [← neg_sub_neg L₀]
  exact MoorePath.ofLevel_apply_sub ..

/-- **The length of the Moore path of a Floer cylinder is its energy**: the integral of the Floer
energy density over the strip `ℝ × [0, 1]`. -/
theorem IsNondegenerate.coe_length_floerMoorePath :
    ((hω.floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁).length : ℝ≥0∞) =
      ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) := by
  rw [hω.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction hωe hH hu
    (fun z ↦ hper z.1 z.2) (fun z ↦ J z.2 (u z)) (fun _ _ ↦ hJt _ _)
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hfl z)) hcap h₀ h₁,
    length_floerMoorePath, ENNReal.ofNNReal_toNNReal]

/-- **The Moore path of a Floer cylinder is characterized by its length and its points on the
levels of the action.** A Moore path in the free loop space of length `L₁ - L₀` whose point at the
time `A_H(u(s, ·)) - L₀` is the loop `u(s, ·)` for every `s` is the Moore path of `u`. -/
theorem IsNondegenerate.eq_floerMoorePath {p : MoorePath C(AddCircle (1 : ℝ), M)}
    (hlen : p.length = (L₁ - L₀).toNNReal)
    (hp : ∀ s, p ((contractibleLoopAction ω.val H fun t ↦ u (s, t)) - L₀).toNNReal =
      AddCircle.liftCurry u hu.continuous hper s) :
    p = hω.floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁ :=
  MoorePath.eq_ofLevel _ _ _ _ _ _ _ (by rw [hlen, neg_sub_neg]) fun s ↦ by
    rw [neg_sub_neg]
    exact hp s

/-- **The Moore path of a Floer cylinder does not depend on its parametrization in `s`.** The
translate `(s, t) ↦ u(s + c, t)` of a Floer cylinder has the same Moore path as `u`, for any proofs
of the hypotheses of `TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath` for the translate. -/
theorem IsNondegenerate.floerMoorePath_comp_add_right (c : ℝ)
    (hu' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 fun z ↦ u (z + (c, 0)))
    (hper' : ∀ s t, u ((s, t + 1) + (c, 0)) = u ((s, t) + (c, 0)))
    (hfl' : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u (z + (c, 0))))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (c, 0))) z).toLinearMap)
    (hcap' : ∃ s w, IsCap I w fun t ↦ u ((s, t) + (c, 0)))
    (hns' : ∃ s t, u ((s, t) + (c, 0)) ≠ u ((0, t) + (c, 0)))
    (h₀' : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u ((s, t) + (c, 0))) atBot
      (𝓝 L₀))
    (h₁' : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u ((s, t) + (c, 0))) atTop
      (𝓝 L₁))
    (hx₀' : Tendsto (AddCircle.liftCurry _ hu'.continuous hper') atBot (𝓝 x₀))
    (hx₁' : Tendsto (AddCircle.liftCurry _ hu'.continuous hper') atTop (𝓝 x₁)) :
    hω.floerMoorePath hωe hH hJt hJ hX hu' hper' hfl' hcap' hns' h₀' h₁' hx₀' hx₁' =
      hω.floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁ := by
  refine hω.eq_floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁
    (length_floerMoorePath ..) fun s ↦ ?_
  -- The loop of `u` at `s` is the loop of the translate at `s - c`.
  have hloop : (fun t ↦ u ((s - c, t) + (c, 0))) = fun t ↦ u (s, t) :=
    funext fun t ↦ by rw [Prod.mk_add_mk, sub_add_cancel, add_zero]
  have h := hω.floerMoorePath_apply_sub hωe hH hJt hJ hX hu' hper' hfl' hcap' hns' h₀' h₁' hx₀'
    hx₁' (s - c)
  rw [hloop] at h
  rw [h]
  ext x
  induction x using QuotientAddGroup.induction_on
  simp only [AddCircle.liftCurry_apply_coe, Prod.mk_add_mk, sub_add_cancel, add_zero]

end TauCeti.SmoothTwoForm
