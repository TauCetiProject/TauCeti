/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.BarraudCornea
public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.MoorePath
public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Manifold
public import TauCeti.Topology.Instances.AddCircle.Coe.Const

/-!
# The Moore path of a time-independent Floer cylinder

Let `ω` be a nondegenerate weakly exact two-form on a manifold `M` and `H` an autonomous
Hamiltonian. A Floer cylinder that does not depend on `t`, `u(s, t) = γ(s)`, is a gradient line of
`H` (`TauCeti.SmoothTwoForm.IsNondegenerate.isMIntegralCurve_mgradient_iff`). Its loops
`u(s, ·)` are the constant loops at the points `γ(s)`, whose action is `-H(γ(s))`
(`TauCeti.IsWeaklyExact.contractibleLoopAction_const`). So the Moore path of the cylinder in the
free loop space, parametrized by the action
(`TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath`), is the Moore path of `γ` in `M`,
parametrized by the values of `-H`, mapped into the free loop space by the constant-loop inclusion
`i_M : M → 𝓛M`, `x ↦ (t ↦ x)`
(`TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath_eq_map_ofLevel`).

For a Morse function `f` with an adapted pseudo-gradient `V`, take `H = -f`. A trajectory of `V`
from `p` to `r` through `y` is a gradient line of `H` when `V` is the gradient of `-f` for the
metric `ω(·, J ·)` along it, and the Moore path of the time-independent cylinder
`(s, t) ↦ φ_s(y)` is then the Moore path of the Morse trajectory, parametrized by the values of `f`
(`TauCeti.IsAdaptedPseudoGradient.morseLevelPath`), mapped by `i_M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath_eq_map_morseLevelPath`). The hypotheses
of `TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath` hold for such a cylinder: it is smooth
(`TauCeti.IsAdaptedPseudoGradient.contMDiff_flow_comp_fst`), solves the Floer equation
(`TauCeti.IsAdaptedPseudoGradient.isComplexLinearMap_perturbedMFDeriv_flow_comp_fst`), its loops
have constant caps and are not all equal, and their actions
(`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction_const`) and the loops themselves
(`AddCircle.tendsto_liftCurry_comp_fst`) converge to those of the constant loops at `p` and `r`
(`TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath_flow_eq_map_morseLevelPath`).

Evaluated in loops through a map `Θ` of the free loop space that sends the constant loops at the
critical points to one point, the Floer Moore path of the cylinder is therefore the evaluation of
the Morse trajectory into loops through `θ = Θ ∘ i_M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.map_floerMoorePath_eq_toMoorePath_morseLoopEvaluation`).
That evaluation is the one from which the Barraud–Cornea cocycle of `f` is built
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`). When `Θ ∘ i_M = i_M ∘ θ₀` for a map
`θ₀ : M → M` collapsing the critical points, as for `Θ = 𝓛θ₀`, the cocycle for `Θ ∘ i_M` is the
image under `C_*(Ω i_M)` of the cocycle for `θ₀`, by its naturality in the target of the evaluation
(`TauCeti.IsAdaptedPseudoGradient.map_loopChainMap_barraudCorneaCocycle`). This is the
trajectory-level content of the comparison of Barraud, Damian, Humilière and Oancea between the
Floer cocycle of a `C²`-small autonomous Hamiltonian `H` and the Morse cocycle of `-H`, pushed
forward along the constant-loop inclusion. That every Floer cylinder of such a Hamiltonian is
time-independent is not proved here.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath_eq_map_ofLevel`: the Moore path of a
  time-independent Floer cylinder `(s, t) ↦ γ(s)` of an autonomous `H` is the Moore path of `γ`
  parametrized by the values of `-H`, mapped into the constant loops.
* `TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction_const`: along a curve tending to `x`, the
  actions of the constant loops of an autonomous Hamiltonian tend to that of the constant loop at
  `x`.
* `TauCeti.IsAdaptedPseudoGradient.contMDiff_flow_comp_fst`,
  `TauCeti.IsAdaptedPseudoGradient.isComplexLinearMap_perturbedMFDeriv_flow_comp_fst`,
  `TauCeti.IsAdaptedPseudoGradient.exists_flow_ne`: the time-independent cylinder of a Morse
  trajectory is smooth, solves the Floer equation of `-f` and is not stationary.
* `TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath_eq_map_morseLevelPath`: for `H = -f`, the
  Floer Moore path of the time-independent cylinder of a Morse trajectory is its Morse Moore path
  mapped into the constant loops.
* `TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath_flow_eq_map_morseLevelPath`: the same, with
  every hypothesis on the cylinder discharged.
* `TauCeti.SmoothTwoForm.IsNondegenerate.map_floerMoorePath_eq_toMoorePath_morseLoopEvaluation`:
  evaluated in loops through `Θ`, it is the Morse evaluation into loops through `Θ ∘ i_M`.

## References

* A. Floer, *Witten's complex and infinite dimensional Morse theory*, J. Differential Geom.
  **30** (1989), 207–221 (time-independent solutions of the Floer equation).
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722 (trajectories as paths parametrized by the action).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.3 (the evaluation maps of the Floer
  moduli spaces) and Theorem 3.37 (the comparison with the Morse complex for a small
  Hamiltonian).
-/

public section

open Bundle Filter Function Set
open scoped Manifold Topology RealInnerProductSpace

namespace TauCeti

/-! ### Constant loops of an autonomous Hamiltonian -/

section ConstantLoop

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M] {ω : RoughForm I M ℝ 2}
  {H₀ : M → ℝ}

/-- For a weakly exact form, the action of the constant loop at `x` for the autonomous Hamiltonian
`H₀` is `-H₀ x`. -/
private theorem IsWeaklyExact.contractibleLoopAction_const_autonomous (hωe : IsWeaklyExact ω)
    (x : M) : contractibleLoopAction ω (fun _ ↦ H₀) (fun _ ↦ x) = -H₀ x := by
  rw [hωe.contractibleLoopAction_const, intervalIntegral.integral_const, sub_zero, one_smul]

/-- **The actions of constant loops along a convergent curve.** For a weakly exact form and an
autonomous Hamiltonian `H₀` continuous at `x`, if `γ` tends to `x` along a filter `l`, the actions
of the constant loops at the points `γ s` tend to the action `-H₀ x` of the constant loop at `x`. -/
theorem IsWeaklyExact.tendsto_contractibleLoopAction_const {α : Type*} {l : Filter α}
    {γ : α → M} {x : M} (hωe : IsWeaklyExact ω) (hH₀ : ContinuousAt H₀ x)
    (hγ : Tendsto γ l (𝓝 x)) :
    Tendsto (fun s ↦ contractibleLoopAction ω (fun _ ↦ H₀) fun _ ↦ γ s) l (𝓝 (-H₀ x)) := by
  simp only [hωe.contractibleLoopAction_const_autonomous]
  exact (hH₀.tendsto.comp hγ).neg

end ConstantLoop

/-! ### Time-independent Floer cylinders -/

namespace SmoothTwoForm

section TimeIndependent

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

/-- **The Moore path of a time-independent Floer cylinder.** Let `H` be autonomous,
`H t = H₀`, and let the Floer cylinder `u` not depend on `t`, `u(s, t) = γ(s)`. Then its Moore path
in the free loop space, parametrized by the action, is the Moore path of `γ` in `M` parametrized by
the values of `-H₀`, mapped into the free loop space by the constant-loop inclusion: the loop
`u(s, ·)` is the constant loop at `γ(s)`, whose action is `-H₀(γ(s))`. -/
theorem IsNondegenerate.floerMoorePath_eq_map_ofLevel {H₀ : M → ℝ} {γ : ℝ → M} {x y : M}
    (hHt : H = fun _ ↦ H₀) (hγu : u = fun z ↦ γ z.1) (hγ : Continuous γ)
    (hφ : StrictAnti fun s ↦ -H₀ (γ s)) (hφc : Continuous fun s ↦ -H₀ (γ s))
    (hφ₀ : Tendsto (fun s ↦ -H₀ (γ s)) atBot (𝓝 L₀))
    (hφ₁ : Tendsto (fun s ↦ -H₀ (γ s)) atTop (𝓝 L₁)) (hγ₀ : Tendsto γ atBot (𝓝 x))
    (hγ₁ : Tendsto γ atTop (𝓝 y)) :
    hω.floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁ =
      (MoorePath.ofLevel hγ hφ hφc hφ₀ hφ₁ hγ₀ hγ₁).map ContinuousMap.const' := by
  subst hHt hγu
  refine (hω.eq_floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁
    (by rw [MoorePath.length_map, MoorePath.length_ofLevel]) fun s ↦ ?_).symm
  -- The loop at `s` is the constant loop at `γ s`, of action `-H₀ (γ s)`.
  dsimp only
  rw [hωe.contractibleLoopAction_const_autonomous, MoorePath.map_apply,
    MoorePath.ofLevel_apply_sub, AddCircle.liftCurry_comp_fst hγ]
  rfl

end TimeIndependent

end SmoothTwoForm

/-! ### The time-independent cylinder of a Morse trajectory -/

section Morse

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M]
  {f : M → ℝ} {V : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ω : SmoothTwoForm 𝓘(ℝ, E) M}
  {p r y : M}

namespace IsAdaptedPseudoGradient

variable (hV : IsAdaptedPseudoGradient f V)
include hV

/-- The time-independent cylinder `(s, t) ↦ φ_s(y)` of an orbit of an adapted pseudo-gradient is
smooth. -/
theorem contMDiff_flow_comp_fst (y : M) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (⊤ : ℕ∞) fun z : ℝ × ℝ ↦ hV.flow z.1 y :=
  hV.contMDiff_flow_uncurry.comp (contDiff_fst.contMDiff.prodMk contMDiff_const)

/-- **The time-independent cylinder of a Morse trajectory solves the Floer equation** of the
autonomous Hamiltonian `-f`, for an almost complex structure `J` such that the Riemannian metric is
`ω(·, J ·)` along the orbit, when the pseudo-gradient is the gradient of `-f` along the orbit. -/
theorem isComplexLinearMap_perturbedMFDeriv_flow_comp_fst
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] (hω : ω.IsNondegenerate)
    (hVg : ∀ s, V (hV.flow s y) = Manifold.mgradient 𝓘(ℝ, E) (-f) (hV.flow s y))
    {J : (x : M) → AlmostComplexStructure (TangentSpace 𝓘(ℝ, E) x)}
    (hJg : ∀ s (v w : TangentSpace 𝓘(ℝ, E) (hV.flow s y)),
      ⟪v, w⟫ = ω.eval₂ (hV.flow s y) v (J (hV.flow s y) w)) (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (hV.flow z.1 y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ ↦ -f) (fun w ↦ hV.flow w.1 y) z).toLinearMap :=
  ((hω.isMIntegralCurve_mgradient_iff hJg).1 fun s ↦ hVg s ▸ hV.isMIntegralCurve_flow y s).2 z

/-- The time-independent cylinder of a trajectory between two different critical points is not
stationary. -/
theorem exists_flow_ne (hpr : p ≠ r) (hy : y ∈ hV.flow.unstableSet p ∩ hV.flow.stableSet r) :
    ∃ s, hV.flow s y ≠ y := by
  refine ⟨1, fun h ↦ (hV.strictAnti_flow_of_mfderiv_ne_zero
    (hV.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hpr hy) zero_lt_one).ne' ?_⟩
  change f (hV.flow 0 y) = f (hV.flow 1 y)
  rw [h, Flow.map_zero_apply]

end IsAdaptedPseudoGradient

namespace SmoothTwoForm

variable {H : ℝ → M → ℝ} {u : ℝ × ℝ → M}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace 𝓘(ℝ, E) x)}
  {L₀ L₁ : ℝ} {x₀ x₁ : C(AddCircle (1 : ℝ), M)}

variable (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
  (hH : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1 (uncurry H))
  (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
  (hJ : ∀ α, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt 𝓘(ℝ, E) α fun z : ℝ × ℝ ↦ J z.2)
    (univ ×ˢ (extChartAt 𝓘(ℝ, E) α).target))
  (hX : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
    (univ ×ˢ (extChartAt 𝓘(ℝ, E) α).target))
  (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
  (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
  (hcap : ∃ s w, IsCap 𝓘(ℝ, E) w fun t ↦ u (s, t)) (hns : ∃ s t, u (s, t) ≠ u (0, t))
  (h₀ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L₀))
  (h₁ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L₁))
  (hx₀ : Tendsto (AddCircle.liftCurry u hu.continuous hper) atBot (𝓝 x₀))
  (hx₁ : Tendsto (AddCircle.liftCurry u hu.continuous hper) atTop (𝓝 x₁))

variable {ι : Type*} (hV : IsAdaptedPseudoGradient f V) (hf : IsMorse 𝓘(ℝ, E) f)

/-- **The Floer Moore path of the time-independent cylinder of a Morse trajectory is its Morse
Moore path in the constant loops.** Let `w` record the trajectory of the adapted pseudo-gradient
`V` from `p` to a different critical point `r` through `y`, and let `u(s, t) = φ_s(y)` be its
time-independent cylinder, a Floer cylinder of the autonomous Hamiltonian `-f`. Then the Moore path
of `u` in the free loop space, parametrized by the action, is the Moore path of the trajectory in
`M`, parametrized by the values of `f`, mapped by the constant-loop inclusion `M → 𝓛M`. The
hypotheses on `u` are discharged in
`TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath_flow_eq_map_morseLevelPath`. -/
theorem IsNondegenerate.floerMoorePath_eq_map_morseLevelPath {c : ι → ℝ}
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (w : hV.morseBrokenTrajectoryRecords p r c)
    (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) (hr : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0) (hpr : p ≠ r)
    (hy : y ∈ hV.flow.unstableSet p ∩ hV.flow.stableSet r)
    (hwy : ∀ i, f (w.val i) = c i ∧ ∃ t, hV.flow t y = w.val i)
    (hHt : H = fun _ ↦ -f) (hγu : u = fun z ↦ hV.flow z.1 y) :
    hω.floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁ =
      (hV.morseLevelPath hf hdense w).map ContinuousMap.const' := by
  subst hHt hγu
  -- The actions tend to `f p` and `f r`, so `L₀ = f p` and `L₁ = f r`.
  have hfc := hf.contMDiff.continuous.neg
  obtain rfl : L₀ = f p := by
    simpa using tendsto_nhds_unique h₀ (hωe.tendsto_contractibleLoopAction_const
      (hfc.continuousAt (x := p)) (Flow.mem_unstableSet.1 hy.1))
  obtain rfl : L₁ = f r := by
    simpa using tendsto_nhds_unique h₁ (hωe.tendsto_contractibleLoopAction_const
      (hfc.continuousAt (x := r)) (Flow.mem_stableSet.1 hy.2))
  refine (hω.eq_floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁
    (by rw [MoorePath.length_map, IsAdaptedPseudoGradient.length_morseLevelPath])
    fun s ↦ ?_).symm
  -- The loop at `s` is the constant loop at `φ_s y`, of action `f (φ_s y)`, which is the point of
  -- the Morse Moore path at the time `f p - f (φ_s y)`.
  dsimp only
  rw [hωe.contractibleLoopAction_const_autonomous, Pi.neg_apply, neg_neg, MoorePath.map_apply,
    hV.morseLevelPath_eq_ofLevel hf hdense w hp hr hpr hy hwy, MoorePath.ofLevel_apply_sub,
    AddCircle.liftCurry_comp_fst (h := fun s ↦ hV.flow s y)
    (hV.flow.continuous continuous_id continuous_const)]
  rfl

omit hω hJt in
/-- **The Floer Moore path of a Morse trajectory, with the hypotheses on the cylinder
discharged.** Let the adapted pseudo-gradient `V` be the gradient of `-f` for a Riemannian
metric that is `ω(·, J₀ ·)` along the trajectory from `p` to `r` through `y`, for an `ω`-tame
almost complex structure `J₀`. Then the time-independent cylinder `(s, t) ↦ φ_s(y)` is a Floer
cylinder of the autonomous Hamiltonian `-f` from the constant loop at `p` to the constant loop at
`r`, and its Moore path in the free loop space, parametrized by the action, is the Moore path of
the trajectory in `M`, parametrized by the values of `f`, mapped by the constant-loop inclusion. -/
theorem IsNondegenerate.floerMoorePath_flow_eq_map_morseLevelPath
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] (hω : ω.IsNondegenerate)
    {J₀ : (x : M) → AlmostComplexStructure (TangentSpace 𝓘(ℝ, E) x)}
    (hJt : ∀ x, (hω.symplecticFormAt x).Tames (J₀ x))
    (hJ : ∀ α, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt 𝓘(ℝ, E) α fun _ : ℝ × ℝ ↦ J₀)
      (univ ×ˢ (extChartAt 𝓘(ℝ, E) α).target))
    (hX : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α fun _ : ℝ × ℝ ↦ -f)
      (univ ×ˢ (extChartAt 𝓘(ℝ, E) α).target))
    (hVg : ∀ s, V (hV.flow s y) = Manifold.mgradient 𝓘(ℝ, E) (-f) (hV.flow s y))
    (hJg : ∀ s (v w : TangentSpace 𝓘(ℝ, E) (hV.flow s y)),
      ⟪v, w⟫ = ω.eval₂ (hV.flow s y) v (J₀ (hV.flow s y) w)) {c : ι → ℝ}
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (w : hV.morseBrokenTrajectoryRecords p r c)
    (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) (hr : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0) (hpr : p ≠ r)
    (hy : y ∈ hV.flow.unstableSet p ∩ hV.flow.stableSet r)
    (hwy : ∀ i, f (w.val i) = c i ∧ ∃ t, hV.flow t y = w.val i) :
    hω.floerMoorePath hωe ((hf.contMDiff.neg.comp contMDiff_snd).of_le (by simp))
        (fun _ ↦ hJt) hJ hX ((hV.contMDiff_flow_comp_fst y).of_le (by simp)) (fun _ _ ↦ rfl)
        (hV.isComplexLinearMap_perturbedMFDeriv_flow_comp_fst hω hVg hJg)
        ⟨0, _, (isLoopCylinder_const (hV.flow 0 y)).isCap⟩
        ((hV.exists_flow_ne hpr hy).imp fun _ hs ↦ ⟨0, by rwa [Flow.map_zero_apply]⟩)
        (hωe.tendsto_contractibleLoopAction_const hf.contMDiff.continuous.neg.continuousAt
          (Flow.mem_unstableSet.1 hy.1))
        (hωe.tendsto_contractibleLoopAction_const hf.contMDiff.continuous.neg.continuousAt
          (Flow.mem_stableSet.1 hy.2))
        (AddCircle.tendsto_liftCurry_comp_fst (hV.flow.continuous continuous_id continuous_const)
          _ _ (Flow.mem_unstableSet.1 hy.1))
        (AddCircle.tendsto_liftCurry_comp_fst (hV.flow.continuous continuous_id continuous_const)
          _ _ (Flow.mem_stableSet.1 hy.2)) =
      (hV.morseLevelPath hf hdense w).map ContinuousMap.const' :=
  hω.floerMoorePath_eq_map_morseLevelPath hωe _ _ _ _ _ _ _ _ _ _ _ _ _ hV hf hdense w hp hr hpr
    hy hwy rfl rfl

/-- **The Floer evaluation of the time-independent cylinder of a Morse trajectory into loops.**
Let `Θ` be a map out of the free loop space sending the constant loops at the critical points of `f`
to one point `z₀`. Then the Floer Moore path of the time-independent cylinder of a trajectory from
the critical point `x` to the critical point `x'`, mapped by `Θ`, is the evaluation of the
trajectory into Moore loops at `z₀` through `θ = Θ ∘ i_M`
(`TauCeti.IsAdaptedPseudoGradient.morseLoopEvaluation`), from which the Barraud–Cornea cocycle of
`f` is built. -/
theorem IsNondegenerate.map_floerMoorePath_eq_toMoorePath_morseLoopEvaluation {c : ι → ℝ}
    (hdense : ∀ x x' : criticalPoints 𝓘(ℝ, E) f, Ioo (f x') (f x) ⊆ closure (range c))
    {Z : Type*} [TopologicalSpace Z] {Θ : C(C(AddCircle (1 : ℝ), M), Z)} {z₀ : Z}
    (hΘ : ∀ x : criticalPoints 𝓘(ℝ, E) f, Θ.comp ContinuousMap.const' x = z₀)
    {x x' : criticalPoints 𝓘(ℝ, E) f} (hxx' : x ≠ x')
    (w : hV.morseBrokenTrajectoryRecords x x' ((c ⁻¹' Ioo (f x') (f x)).domRestrict c))
    (hy : y ∈ hV.flow.unstableSet x ∩ hV.flow.stableSet x')
    (hwy : ∀ i, f (w.val i) = (c ⁻¹' Ioo (f x') (f x)).domRestrict c i ∧
      ∃ t, hV.flow t y = w.val i)
    (hHt : H = fun _ ↦ -f) (hγu : u = fun z ↦ hV.flow z.1 y) :
    (hω.floerMoorePath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁).map Θ =
      (hV.morseLoopEvaluation hf hdense hΘ x x' w).toMoorePath := by
  rw [IsAdaptedPseudoGradient.toMoorePath_morseLoopEvaluation,
    hω.floerMoorePath_eq_map_morseLevelPath hωe hH hJt hJ hX hu hper hfl hcap hns h₀ h₁ hx₀ hx₁
      hV hf _ w (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 x'.property) (Subtype.coe_injective.ne hxx') hy hwy
      hHt hγu,
    MoorePath.map_map]

end SmoothTwoForm

end Morse

end TauCeti
