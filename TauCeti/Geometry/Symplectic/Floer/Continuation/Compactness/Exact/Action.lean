/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hyperbolic.EReal
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.ShiftedCylinder
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path.Convergence
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Floer.UniqueContinuation.Manifold

/-!
# A strict Lyapunov function on the space of shifted continuation cylinders

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, let `Q ⊆ M` be compact, and let
`(G, J)` be a homotopy of Floer data that is constant for `s ≤ -r` and for `s ≥ r`. The space of
shifted cylinders (`TauCeti.SmoothTwoForm.shiftedCylinderSpace`) consists of the pairs `(σ, u)` of a
shift `σ ∈ [-∞, ∞]` and a solution `u`, with values in `Q`, of the Floer equation of the data
shifted by `σ`. It is compact, and the translations in `s` form a flow on it. This file constructs a
continuous function that decreases strictly along every orbit of this flow that is not a rest point.

The action `A(σ, u) = -∫_{u(0, ·)} α - ∫₀¹ G(σ, t, u(0, t)) dt` of the loop at `s = 0` is
continuous, but it may increase along the flow where `∂ₛG < 0`. Since `∂ₛG` is bounded below on
`[-r, r] × [0, 1] × Q` and vanishes for `|s| ≥ r`, the *tilted action* `A(σ, u) - m tanh σ` does not
increase if `m` is large.

* At a finite shift it then decreases strictly after increasing `m`, since `tanh` is strictly
  increasing.
* Over `±∞` the tilt is constant, and the action decreases strictly along a Floer cylinder that
  depends on `s`: if two of its loops have the same action, the energy between them vanishes, so the
  cylinder does not depend on `s` there, and hence nowhere by unique continuation.

## Main definitions

* `Floer.shiftedAction`: the action of the loop at `s = 0` of a shifted cylinder.
* `Floer.tiltedAction`: the action minus `m` times the hyperbolic tangent of the shift.

## Main results

* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.continuous_shiftedAction`,
  `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.continuous_tiltedAction`: the action and the
  tilted action are continuous on the space of shifted cylinders.
* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.shiftedAction_lt_of_eq_bot_or_eq_top`: over `±∞`
  the action decreases strictly along the orbits that are not rest points.
* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.exists_forall_tiltedAction_lt`: for large `m` the
  tilted action decreases strictly along all orbits that are not rest points.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the energy of continuation cylinders.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer, 2014,
  Chapter 11, on continuation maps.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold NNReal

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {G : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M} {r : ℝ≥0}

namespace Floer

/-- **The action of a shifted cylinder**: the action `-∫_γ α - ∫₀¹ G_σ(0, t, γ(t)) dt` of the loop
`γ = u(0, ·)` of the cylinder `u` of a pair `(σ, u)`, for the Hamiltonian `G_σ` shifted by `σ`. -/
noncomputable def shiftedAction (α : SmoothForm I M ℝ 1) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (x : EReal × C(ℝ × ℝ, M)) : ℝ :=
  -pathIntegral α.val (fun t ↦ x.2 (0, t)) 0 1 -
    ∫ t in 0..1, G (shiftPoint r x.1 (0, t)) (x.2 (0, t))

/-- The action of a shifted cylinder, written out. -/
theorem shiftedAction_def (α : SmoothForm I M ℝ 1) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (x : EReal × C(ℝ × ℝ, M)) :
    shiftedAction α r G x = -pathIntegral α.val (fun t ↦ x.2 (0, t)) 0 1 -
      ∫ t in 0..1, G (shiftPoint r x.1 (0, t)) (x.2 (0, t)) :=
  (rfl)

/-- **The tilted action of a shifted cylinder** `(σ, u)`: its action minus `m tanh σ`. -/
noncomputable def tiltedAction (α : SmoothForm I M ℝ 1) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ) (m : ℝ)
    (x : EReal × C(ℝ × ℝ, M)) : ℝ :=
  shiftedAction α r G x - m * EReal.tanh x.1

/-- The tilted action, written out. -/
theorem tiltedAction_def (α : SmoothForm I M ℝ 1) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ) (m : ℝ)
    (x : EReal × C(ℝ × ℝ, M)) :
    tiltedAction α r G m x = shiftedAction α r G x - m * EReal.tanh x.1 :=
  (rfl)

/-- The Hamiltonian `G` shifted by `σ`, plus `m` times the hyperbolic tangent of `s + σ`. -/
private noncomputable def tilted {P : Type*} (r : ℝ≥0) (G : ℝ × ℝ → P → ℝ) (m : ℝ) (σ : EReal)
    (z : ℝ × ℝ) (p : P) : ℝ :=
  G (shiftPoint r σ z) p + m * EReal.tanh (z.1 + σ)

/-- If the Hamiltonian `G + m tanh(s)` is nondecreasing in `s` at the points of `Q`, so are all
its shifts. -/
private theorem fderiv_tilted_nonneg {P : Type*} {G : ℝ × ℝ → P → ℝ} {Q : Set P} {m : ℝ}
    (hm : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ∀ p ∈ Q,
      0 ≤ fderiv ℝ (fun w ↦ G w p + m * Real.tanh w.1) z stdComplexLineReal)
    (σ : EReal) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) {p : P} (hp : p ∈ Q) :
    0 ≤ fderiv ℝ (fun w ↦ tilted r G m σ w p) z stdComplexLineReal := by
  induction σ with
  | bot =>
    simp only [tilted, shiftPoint_bot, EReal.add_bot]
    exact (fderiv_cylindrical_apply_stdComplexLineReal
      (fun t p ↦ G (-(r : ℝ), t) p + m * EReal.tanh ⊥) z p).ge
  | coe c =>
    have h := hm (z + (c, 0)) (by simpa using hz) p hp
    rw [← fderiv_comp_add_right] at h
    simpa only [tilted, shiftPoint_coe, ← EReal.coe_add, EReal.tanh_coe, Prod.fst_add] using h
  | top =>
    simp only [tilted, shiftPoint_top, EReal.coe_add_top]
    exact (fderiv_cylindrical_apply_stdComplexLineReal
      (fun t p ↦ G ((r : ℝ), t) p + m * EReal.tanh ⊤) z p).ge

end Floer

namespace SmoothTwoForm

open Floer

/-! ### Loops of equal action -/

section EqualAction

variable [FiniteDimensional ℝ E] {K : ℝ → M → ℝ}
  {J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M} {c : ℝ}

/-- A Floer cylinder does not depend on `s` between two loops of the same action: the energy between
them, which is the drop of the action, vanishes. -/
private theorem IsNondegenerate.apply_eq_of_neg_pathIntegral_sub_integral_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry K))
    (hJ₁ : ∀ t x, (hω.symplecticFormAt x).Tames (J₁ t x))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₁ z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ K w.2) u z).toLinearMap) (hc : 0 < c)
    (hact : -pathIntegral α.val (fun t ↦ u (c, t)) 0 1 - ∫ t in 0..1, K t (u (c, t)) =
      -pathIntegral α.val (fun t ↦ u (0, t)) 0 1 - ∫ t in 0..1, K t (u (0, t)))
    {a b t : ℝ} (ha : a ∈ Icc 0 c) (hb : b ∈ Icc 0 c) (ht : t ∈ Icc (0 : ℝ) 1) :
    u (a, t) = u (b, t) := by
  have hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.of_le (by simp)
  have hfl' (z : ℝ × ℝ) := isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hfl z)
  have hE := hω.setLIntegral_floerEnergyDensity_Icc_eq_sub_sub_integral_of_mextDeriv_eq hα
    (G := fun z ↦ K z.2) ((Floer.contMDiff_uncurry_comp_snd hK).of_le (by simp))
    (hu.of_le (by simp)) (fun z ↦ hper z.1 z.2) hc.le (fun z ↦ J₁ z.2 (u z))
    (fun z _ ↦ hJ₁ _ _) fun z _ ↦ hfl' z
  simp only [fderiv_cylindrical_apply_stdComplexLineReal, integral_zero, hact, sub_self,
    ENNReal.ofReal_zero] at hE
  have hρ := hω.eqOn_floerEnergyDensity_zero_of_setLIntegral_eq_zero (hK.of_le (by simp)) hu₁
    (S := Icc 0 c ×ˢ Icc 0 1) (by rw [interior_prod_eq, interior_Icc, interior_Icc,
      closure_prod_eq, closure_Ioo hc.ne, closure_Ioo zero_ne_one]) (fun z _ ↦ hJ₁ _ _)
    (fun z _ ↦ hfl' z) hE
  -- Hence `∂ₛu = 0` on this rectangle.
  refine isPreconnected_Icc.apply_eq_of_hasMFDerivWithinAt_zero (I := I) (γ := fun q ↦ u (q, t))
    isOpen_univ (hu.continuous.comp (by fun_prop)).continuousOn (fun q hq _ ↦ ?_) hb
    (mem_univ _) ha
  have hz : ((q, t) : ℝ × ℝ) ∈ Icc 0 c ×ˢ Icc (0 : ℝ) 1 := ⟨hq, ht⟩
  have hq' := Manifold.hasMFDerivAt_apply_fst ((hu₁ (q, t)).mdifferentiableAt one_ne_zero)
  rw [← stdComplexLineReal_eq, (hω.floerEnergyDensity_cylindrical_eq_zero_iff (H := K)
    (hJ₁ _ _) (hfl' (q, t))).1 (hρ hz), ContinuousLinearMap.smulRight_zero] at hq'
  exact hq'.hasMFDerivWithinAt

/-- **A Floer cylinder is stationary if two of its loops have the same action.** It agrees with its
small translates on an open set, hence everywhere by unique continuation. -/
private theorem IsNondegenerate.forall_apply_eq_of_neg_pathIntegral_sub_integral_eq
    [I.Boundaryless] [T2Space M] (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry K))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β fun z : ℝ × ℝ ↦ J₁ z.2)
      (univ ×ˢ (extChartAt I β).target))
    (hJ₁ : ∀ t x, (hω.symplecticFormAt x).Tames (J₁ t x))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₁ z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ K w.2) u z).toLinearMap) (hc : 0 < c)
    (hact : -pathIntegral α.val (fun t ↦ u (c, t)) 0 1 - ∫ t in 0..1, K t (u (c, t)) =
      -pathIntegral α.val (fun t ↦ u (0, t)) 0 1 - ∫ t in 0..1, K t (u (0, t)))
    (s t : ℝ) : u (s, t) = u (0, t) := by
  -- The cylinder has every period `d ∈ (0, c)` in `s`.
  refine Function.apply_eq_of_forall_periodic_Ioo (f := fun s ↦ u (s, t)) hc
    (fun d hd s ↦ ?_) s 0
  have hd' : Periodic u (d, 0) := by
    refine periodic_of_isComplexLinearMap_perturbedMFDeriv_of_eqOn
      (fun β ↦ (hJ β).of_le (by simp))
      (fun β ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤)
        (fun z _ y ↦ (Floer.contMDiff_uncurry_comp_snd hK) (z, y)) β).of_le (by simp))
      (hu.of_le (by simp)) hfl (isOpen_Ioo.prod isOpen_Ioo)
      ((nonempty_Ioo.2 (sub_pos.2 hd.2)).prod (nonempty_Ioo.2 zero_lt_one)) fun z hz ↦ ?_
    obtain ⟨a, b⟩ := z
    obtain ⟨⟨h₁, h₂⟩, hb⟩ := hz
    simp only [Prod.mk_add_mk, add_zero]
    exact hω.apply_eq_of_neg_pathIntegral_sub_integral_eq hα hK hJ₁ hu hper hfl hc hact
      ⟨h₁.le, by linarith [hd.1]⟩ ⟨by linarith [hd.1], by linarith⟩ (Ioo_subset_Icc_self hb)
  simpa using hd' (s, t)

end EqualAction

/-! ### The action on the space of shifted cylinders -/

/-- The action of a translate is the action of the loop of the cylinder at the shifted height. -/
theorem shiftedAction_shiftedCylinderFlow (c : ℝ) (x : shiftedCylinderSpace ω r G J Q) :
    shiftedAction α r G (shiftedCylinderFlow ω r G J Q c x).val =
      -pathIntegral α.val (fun t ↦ x.val.2 (c, t)) 0 1 -
        ∫ t in 0..1, G (shiftPoint r x.val.1 (c, t)) (x.val.2 (c, t)) := by
  simp [shiftedAction_def, shiftPoint_add_coe]

namespace IsNondegenerate.IsFloerHomotopy

variable {hω : ω.IsNondegenerate}

/-- **The action is continuous on the space of shifted cylinders**, since convergence there is
convergence in `C¹` on compact sets. -/
theorem continuous_shiftedAction [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    (h : hω.IsFloerHomotopy r G J) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q) :
    Continuous fun x : shiftedCylinderSpace ω r G J Q ↦ shiftedAction α r G x.val := by
  have := metrizableSpace_shiftedCylinderSpace (ω := ω) (r := r) (G := G) (J := J) hQ
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  refine .sub ?_ ?_
  · refine continuous_iff_seqContinuous.2 fun x y hxy ↦ ?_
    have hC1 (w : shiftedCylinderSpace ω r G J Q) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w.val.2 :=
      (isShiftedFloerCylinder_val w).contMDiff.of_le (by simp)
    exact ((α.isSmoothForm.of_le (by simp)).tendsto_pathIntegral_apply_prodMk
      (.of_forall fun n ↦ hC1 (x n)) (hC1 y)
      (((continuous_snd.comp continuous_subtypeVal).tendsto y).comp hxy)
      fun t _ ↦ h.tendstoLocallyUniformlyOn_fderiv_of_tendsto hα hQ hxy
        ((isShiftedFloerCylinder_val y).mem (0, t))).neg
  · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    simp only [apply_shiftPoint_eq_apply_clamp h.hamiltonian_clamp, EReal.coe_zero, zero_add]
    have h₁ : Continuous fun p : shiftedCylinderSpace ω r G J Q × ℝ ↦
        (((EReal.clamp r p.1.val.1, p.2), p.1.val.2 (0, p.2)) : (ℝ × ℝ) × M) := by
      fun_prop
    exact h.contMDiff.continuous.comp h₁

/-- **The tilted action is continuous on the space of shifted cylinders.** -/
theorem continuous_tiltedAction [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    (h : hω.IsFloerHomotopy r G J) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q) (m : ℝ) :
    Continuous fun x : shiftedCylinderSpace ω r G J Q ↦ tiltedAction α r G m x.val :=
  (h.continuous_shiftedAction hα hQ).sub (continuous_const.mul
    (EReal.continuous_tanh.comp (continuous_fst.comp continuous_subtypeVal)))

/-- For large `m` the Hamiltonian `G + m tanh(s)` is nondecreasing in `s` at the points of
`Q`. -/
private theorem exists_forall_fderiv_nonneg [FiniteDimensional ℝ E] (hQ : IsCompact Q)
    (h : hω.IsFloerHomotopy r G J) :
    ∃ m₀ : ℝ, ∀ m ≥ m₀, ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ∀ p ∈ Q,
      0 ≤ fderiv ℝ (fun w ↦ G w p + m * Real.tanh w.1) z stdComplexLineReal := by
  have hG1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G) := h.contMDiff.of_le (by simp)
  have hd (z : ℝ × ℝ) (p : M) : DifferentiableAt ℝ (fun w ↦ G w p) z :=
    ((contMDiff_iff_contDiff.1 (hG1.comp (contMDiff_id.prodMk contMDiff_const))).differentiable
      one_ne_zero) z
  have hs (z : ℝ × ℝ) : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.tanh w.1)
      ((1 / Real.cosh z.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (Real.hasDerivAt_tanh z.1).comp_hasFDerivAt z hasFDerivAt_fst
  have hsum (m : ℝ) (z : ℝ × ℝ) (p : M) :
      fderiv ℝ (fun w ↦ G w p + m * Real.tanh w.1) z stdComplexLineReal =
        fderiv ℝ (fun w ↦ G w p) z stdComplexLineReal +
          m * (1 / Real.cosh z.1 ^ 2) := by
    rw [((hd z p).hasFDerivAt.fun_add ((hs z).const_mul m)).fderiv]
    simp [stdComplexLineReal_eq]
  have hpos (s : ℝ) : 0 < 1 / Real.cosh s ^ 2 := one_div_pos.2 (pow_pos (Real.cosh_pos s) 2)
  -- On the compact set where `∂ₛG` may be nonzero, `-∂ₛG / tanh'` is bounded above.
  have hcont : Continuous fun q : (ℝ × ℝ) × M ↦
      -fderiv ℝ (fun w ↦ G w q.2) q.1 stdComplexLineReal /
        (1 / Real.cosh q.1.1 ^ 2) := by
    refine .div ?_ ?_ fun q ↦ (hpos q.1.1).ne'
    · have hG' := continuousOn_fderiv_of_contMDiffOn (g := G) isOpen_univ isOpen_univ
        hG1.contMDiffOn
      rw [univ_prod_univ, continuousOn_univ] at hG'
      exact (hG'.clm_apply continuous_const).neg
    · exact continuous_const.div (by fun_prop) fun q ↦ (pow_pos (Real.cosh_pos q.1.1) 2).ne'
  obtain ⟨m₀, hm₀⟩ := (((isCompact_Icc (a := -(r : ℝ)) (b := r)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod hQ).bddAbove_image hcont.continuousOn
  refine ⟨max m₀ 0, fun m hm z hz p hp ↦ ?_⟩
  rw [hsum]
  by_cases hzr : z.1 ∈ Icc (-(r : ℝ)) r
  · have hb := (hm₀ (mem_image_of_mem _ (mk_mem_prod (mk_mem_prod hzr hz) hp))).trans
      ((le_max_left _ _).trans hm)
    rw [div_le_iff₀ (hpos z.1)] at hb
    linarith
  · rw [Floer.fderiv_apply_stdComplexLineReal_eq_zero_of_notMem_Icc (a := -(r : ℝ)) (b := r)
      (H₀ := fun t ↦ G (-(r : ℝ), t)) (H₁ := fun t ↦ G ((r : ℝ), t)) (fun s hs t ↦ ?_)
      (fun s hs t ↦ ?_) p hzr, zero_add]
    · exact mul_nonneg ((le_max_right _ _).trans hm) (hpos _).le
    · rw [← h.hamiltonian_clamp s, EReal.clamp_coe, projIcc_of_le_left _ hs]
    · rw [← h.hamiltonian_clamp s, EReal.clamp_coe, projIcc_of_right_le _ hs]

/-- The loops `u(c, ·)` of a cylinder have continuous Hamiltonian terms. -/
private theorem continuous_apply_shiftPoint
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
    (x : shiftedCylinderSpace ω r G J Q) (c : ℝ) :
    Continuous fun t ↦ G (shiftPoint r x.val.1 (c, t)) (x.val.2 (c, t)) :=
  hG.continuous.comp (((contDiff_shiftPoint (r := r) (σ := x.val.1)).continuous.comp
    (by fun_prop : Continuous fun t : ℝ ↦ (c, t))).prodMk (by fun_prop))

/-- **The action, tilted by a multiple of the hyperbolic tangent of the shift, does not increase
along a cylinder**, if the multiple is large. -/
private theorem antitone_tiltedAction [FiniteDimensional ℝ E] (h : hω.IsFloerHomotopy r G J)
    (hα : mextDeriv α.val = ω.val) {m : ℝ}
    (hm : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ∀ p ∈ Q,
      0 ≤ fderiv ℝ (fun w ↦ G w p + m * Real.tanh w.1) z stdComplexLineReal)
    (x : shiftedCylinderSpace ω r G J Q) :
    Antitone fun c ↦ tiltedAction α r G m (shiftedCylinderFlow ω r G J Q c x).val := by
  intro a b hab
  have hsmooth : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
      (uncurry (tilted r G m x.val.1)) :=
    (h.contMDiff_shiftPoint _).add
      ((contDiff_const.mul ((EReal.contDiff_tanh_coe_add x.val.1).comp contDiff_fst)).contMDiff.comp
        contMDiff_fst)
  have hle := hω.neg_pathIntegral_sub_integral_le_sub_integral_Icc_of_mextDeriv_eq
    hα (hsmooth.of_le (by simp)) ((isShiftedFloerCylinder_val x).contMDiff.of_le (by simp))
    (fun z ↦ (isShiftedFloerCylinder_val x).apply_add_one z.1 z.2) hab
    (fun z ↦ J (shiftPoint r x.val.1 z) (x.val.2 z)) (fun z _ ↦ h.tames _ _) fun z _ ↦ by
      have hfl := isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1
        ((isShiftedFloerCylinder_val x).isComplexLinearMap z)
      rwa [← ω.hamiltonianVectorField_add_const _ (m * EReal.tanh (z.1 + x.val.1))] at hfl
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) ↦
      fderiv_tilted_nonneg (r := r) hm x.val.1 hz.2 ((isShiftedFloerCylinder_val x).mem z)
  have hint (c : ℝ) : ∫ t in 0..1, tilted r G m x.val.1 (c, t) (x.val.2 (c, t)) =
      (∫ t in 0..1, G (shiftPoint r x.val.1 (c, t)) (x.val.2 (c, t))) +
        m * EReal.tanh (x.val.1 + c) := by
    simp only [tilted, add_comm x.val.1]
    rw [intervalIntegral.integral_add
      ((continuous_apply_shiftPoint h.contMDiff x c).intervalIntegrable _ _) (by simp)]
    simp
  simp only [tiltedAction_def, shiftedAction_shiftedCylinderFlow, fst_shiftedCylinderFlow]
  rw [hint, hint] at hle
  linarith

/-! ### Strict decrease -/

/-- **A Floer cylinder over an end is stationary if two of its loops have the same action.** -/
private theorem forall_apply_eq_of_shiftedAction_eq [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M] (h : hω.IsFloerHomotopy r G J) (hα : mextDeriv α.val = ω.val)
    (x : shiftedCylinderSpace ω r G J Q) (hx : x.val.1 = ⊥ ∨ x.val.1 = ⊤) {c : ℝ} (hc : 0 < c)
    (hxc : shiftedAction α r G (shiftedCylinderFlow ω r G J Q c x).val = shiftedAction α r G x.val)
    (s t : ℝ) : x.val.2 (s, t) = x.val.2 (0, t) := by
  have hx' := isShiftedFloerCylinder_val x
  have hsh (t : ℝ) := shiftPoint_eq_of_eq_bot_or_eq_top (r := r) hx (c, t)
  rw [shiftedAction_shiftedCylinderFlow, shiftedAction_def] at hxc
  simp only [hsh] at hxc
  refine hω.forall_apply_eq_of_neg_pathIntegral_sub_integral_eq hα
    (K := fun t ↦ G (shiftPoint r x.val.1 (0, t))) ?_
    (J₁ := fun t ↦ J (shiftPoint r x.val.1 (0, t))) (fun β ↦ ?_) (fun _ _ ↦ h.tames _ _)
    hx'.contMDiff hx'.apply_add_one (hx'.isComplexLinearMap_of_eq_bot_or_eq_top hx) hc hxc s t
  · exact (h.contMDiff_shiftPoint x.val.1).comp
      (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  · simpa only [shiftPoint_eq_of_eq_bot_or_eq_top hx (_, _)] using
      h.contDiffOn_shiftPoint x.val.1 β

/-- **Over the ends the action decreases strictly** along every orbit of the translation flow that
is not a rest point. No tilt is needed there. -/
theorem shiftedAction_lt_of_eq_bot_or_eq_top [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    (h : hω.IsFloerHomotopy r G J) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    {x : shiftedCylinderSpace ω r G J Q} (hx : x.val.1 = ⊥ ∨ x.val.1 = ⊤) {c : ℝ} (hc : 0 < c)
    (hne : shiftedCylinderFlow ω r G J Q c x ≠ x) :
    shiftedAction α r G (shiftedCylinderFlow ω r G J Q c x).val < shiftedAction α r G x.val := by
  obtain ⟨m, hm⟩ := h.exists_forall_fderiv_nonneg hQ
  have hfix : x.val.1 + c = x.val.1 := by rcases hx with h' | h' <;> simp [h']
  have hle := h.antitone_tiltedAction hα (hm m le_rfl) x hc.le
  simp only [tiltedAction_def, fst_shiftedCylinderFlow, hfix, Flow.map_zero_apply,
    sub_le_sub_iff_right] at hle
  exact hle.lt_of_ne fun heq ↦ hne (forall_shiftedCylinderFlow_eq_iff.2
    ⟨hx, h.forall_apply_eq_of_shiftedAction_eq hα x hx hc heq⟩ c)

/-- **The tilted action is a strict Lyapunov function of the translation flow** on the space of
shifted cylinders with values in a compact set `Q`: for every large `m`, the function
`(σ, u) ↦ A(σ, u) - m tanh σ` decreases strictly along every orbit that is not a rest point. -/
theorem exists_forall_tiltedAction_lt [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    (h : hω.IsFloerHomotopy r G J) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q) :
    ∃ m₀ : ℝ, ∀ m > m₀, ∀ (x : shiftedCylinderSpace ω r G J Q) (c : ℝ), 0 < c →
      shiftedCylinderFlow ω r G J Q c x ≠ x →
        tiltedAction α r G m (shiftedCylinderFlow ω r G J Q c x).val <
          tiltedAction α r G m x.val := by
  obtain ⟨m₀, hm₀⟩ := h.exists_forall_fderiv_nonneg hQ
  refine ⟨m₀, fun m hm x c hc hne ↦ ?_⟩
  by_cases hend : x.val.1 = ⊥ ∨ x.val.1 = ⊤
  · have hfix : x.val.1 + c = x.val.1 := by rcases hend with h' | h' <;> simp [h']
    simpa only [tiltedAction_def, fst_shiftedCylinderFlow, hfix, sub_lt_sub_iff_right] using
      h.shiftedAction_lt_of_eq_bot_or_eq_top hα hQ hend hc hne
  · rw [not_or] at hend
    obtain ⟨s, hs⟩ : ∃ s : ℝ, (s : EReal) = x.val.1 := ⟨_, EReal.coe_toReal hend.2 hend.1⟩
    have hle := h.antitone_tiltedAction hα (hm₀ m₀ le_rfl) x hc.le
    have hlt : EReal.tanh (s : EReal) < EReal.tanh ((s + c : ℝ) : EReal) :=
      EReal.tanh_strictMono (EReal.coe_lt_coe (by simpa using hc))
    simp only [tiltedAction_def, fst_shiftedCylinderFlow, Flow.map_zero_apply, ← hs,
      ← EReal.coe_add] at hle ⊢
    nlinarith [mul_pos (sub_pos.2 hm) (sub_pos.2 hlt)]

end IsNondegenerate.IsFloerHomotopy

end SmoothTwoForm

end TauCeti
