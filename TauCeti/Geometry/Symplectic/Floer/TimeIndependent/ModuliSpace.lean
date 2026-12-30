/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Boundary.Basic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ModuliSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Energy
import TauCeti.Analysis.Calculus.Morse.LevelSlice
import TauCeti.Analysis.Calculus.Morse.Stable
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Basic

/-!
# The moduli space of time-independent Floer cylinders

Let `(E, ω)` be a symplectic vector space whose inner product is the metric `ω(·, J ·)` of a
constant compatible almost complex structure `J`, and let `H : E → ℝ` be a smooth autonomous
Hamiltonian such that `∇(-H)` is globally Lipschitz, with negative gradient flow `φ` of `-H`: its
orbits are the upward gradient lines `γ' = ∇H(γ)`. This file identifies the connecting
trajectories of `H` that do not depend on `t` with these gradient lines, as unparametrized curves.

* A gradient line in `K` from `p` to `q` gives the connecting trajectory `(s, t) ↦ φ(s, y)` in `K`
  between the constant loops at `p` and `q`
  (`TauCeti.SymplecticForm.isConnectingTrajectory_negativeGradientFlow`). Its energy is finite,
  being the energy `∫ ‖∇H(γ)‖²` of the gradient line.
* A connecting trajectory of `H` that does not depend on `t` arises in this way
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.eq_negativeGradientFlow`).
* Let `p ≠ q`. If every connecting trajectory in `K` from `p` to `q` is independent of `t`, and
  every gradient line from `p` to `q` lies in `K`, then the moduli space of connecting trajectories
  modulo translation is in bijection with the unparametrized gradient lines, represented by their
  intersections with the middle level `{H = (H p + H q) / 2}`
  (`TauCeti.SymplecticForm.morseTrajectorySliceEquivConnectingModuliSpace`).

For a small multiple `εH` the independence of `t` holds for all connecting trajectories in a compact
set, by `TauCeti.SymplecticForm.exists_pos_forall_eq_comp_fst_of_isComplexLinearMap`.

## References

* A. Floer, *Witten's complex and infinite dimensional Morse theory*, J. Differential Geom.
  **30** (1989), 207–221.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Gradient NNReal RealInnerProductSpace

namespace TauCeti.SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ω : SymplecticForm E} {J : AlmostComplexStructure E} {H : E → ℝ} {L : ℝ≥0} {K : Set E}
  {p q y : E}

omit [FiniteDimensional ℝ E] in
/-- The orbits of the negative gradient flow of `-H` are the upward gradient lines of `H`. -/
private theorem hasDerivAt_negativeGradientFlow_neg [CompleteSpace E]
    (hf : LipschitzWith L (∇ (-H))) (y : E) (s : ℝ) :
    HasDerivAt (fun s ↦ negativeGradientFlow (-H) hf s y)
      (∇ H (negativeGradientFlow (-H) hf s y)) s := by
  have h := (isNegativeGradient_negativeGradientFlow (-H) hf).isIntegralCurve y s
  simpa only [gradient_neg, neg_neg] using h

/-- The cylinder over a gradient line between two points has finite energy. -/
private theorem lintegral_floerEnergyDensity_negativeGradientFlow_ne_top
    (hH : Differentiable ℝ H) (hf : LipschitzWith L (∇ (-H)))
    (hyu : y ∈ Flow.unstableSet (negativeGradientFlow (-H) hf) p)
    (hys : y ∈ Flow.stableSet (negativeGradientFlow (-H) hf) q) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun _ ↦ H) (fun z ↦ negativeGradientFlow (-H) hf z.1 y) z) ≠ ⊤ := by
  have hγ := hasDerivAt_negativeGradientFlow_neg hf y
  have hint :=
    Flow.IsNegativeGradient.integrable_norm_gradient_sq_of_mem_unstableSet_inter_stableSet
      (isNegativeGradient_negativeGradientFlow (-H) hf) (fun _ ↦ hH.neg.differentiableAt)
      hH.neg.continuous.continuousAt hH.neg.continuous.continuousAt ⟨hyu, hys⟩
  -- The energy density at `(s, t)` is `‖∇H(γ(s))‖²`.
  have hdens (z : ℝ × ℝ) : ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ ↦ H)
      (fun z ↦ negativeGradientFlow (-H) hf z.1 y) z =
        ‖∇ (-H) (negativeGradientFlow (-H) hf z.1 y)‖ ^ 2 := by
    rw [floerEnergyDensity_comp_fst (γ := fun s ↦ negativeGradientFlow (-H) hf s y)
      (hγ z.1).differentiableAt, (hγ z.1).deriv, ← inner_gradient_left, real_inner_self_eq_norm_sq,
      gradient_neg, norm_neg]
  simp only [hdens]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact (hint.comp_fst (volume.restrict (Icc (0 : ℝ) 1))).lintegral_lt_top.ne

/-- **Gradient lines are connecting trajectories.** Let the inner product of `E` be the metric
`ω(·, J ·)`, and `H` a smooth autonomous Hamiltonian with `∇(-H)` globally Lipschitz. If the
gradient line `γ(s) = φ(s, y)` of `H`, where `φ` is the negative gradient flow of `-H`, runs in `K`
from `p` to `q`, then `(s, t) ↦ γ(s)` is a connecting trajectory of `H` in `K` between the constant
loops at `p` and `q`. -/
theorem isConnectingTrajectory_negativeGradientFlow (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hf : LipschitzWith L (∇ (-H)))
    (hyu : y ∈ Flow.unstableSet (negativeGradientFlow (-H) hf) p)
    (hys : y ∈ Flow.stableSet (negativeGradientFlow (-H) hf) q)
    (hK : ∀ s, negativeGradientFlow (-H) hf s y ∈ K) :
    ω.IsConnectingTrajectory (fun _ ↦ H) (fun _ _ ↦ J) K (fun _ ↦ p) (fun _ ↦ q)
      (fun z ↦ negativeGradientFlow (-H) hf z.1 y) where
  contDiff := (contDiff_negativeGradientFlow (-H) hf (n := ⊤) hH.neg).comp
    (contDiff_fst.prodMk contDiff_const)
  periodic _ _ := rfl
  mem z := hK z.1
  isComplexLinearMap z := by
    have hγ := hasDerivAt_negativeGradientFlow_neg hf y z.1
    rw [isComplexLinearMap_perturbedFDeriv_comp_fst_iff
      (γ := fun s ↦ negativeGradientFlow (-H) hf s y) hγ.differentiableAt, hγ.deriv,
      apply_hamiltonianVectorField_eq_gradient hg]
  lintegral_floerEnergyDensity_ne_top := lintegral_floerEnergyDensity_negativeGradientFlow_ne_top
    (hH.differentiable (by simp)) hf hyu hys
  tendstoUniformly_atBot := Tendsto.tendstoUniformly_const (Flow.mem_unstableSet.1 hyu)
  tendstoUniformly_atTop := Tendsto.tendstoUniformly_const (Flow.mem_stableSet.1 hys)

namespace IsConnectingTrajectory

variable {x₀ x₁ : ℝ → E} {u : ℝ × ℝ → E}

/-- **Time-independent connecting trajectories are gradient lines.** Let the inner product of `E`
be the metric `ω(·, J ·)`, and `H` an autonomous Hamiltonian with `∇(-H)` globally Lipschitz. A
connecting trajectory `u` of `H` that does not depend on `t` is `u(s, t) = φ(s, u(0, 0))`, where `φ`
is the negative gradient flow of `-H`. -/
theorem eq_negativeGradientFlow (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hf : LipschitzWith L (∇ (-H)))
    (h : ω.IsConnectingTrajectory (fun _ ↦ H) (fun _ _ ↦ J) K x₀ x₁ u)
    (hu : ∀ z, u z = u (z.1, 0)) (z : ℝ × ℝ) :
    u z = negativeGradientFlow (-H) hf z.1 (u 0) := by
  have hγ : Differentiable ℝ fun s ↦ u (s, 0) :=
    (h.contDiff.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const 0))
  have hcurve : IsIntegralCurve (fun s ↦ u (s, 0)) fun _ x ↦ -∇ (-H) x := fun s ↦ by
    have hfl := h.isComplexLinearMap (s, 0)
    rw [show u = fun z ↦ u (z.1, 0) from funext hu,
      isComplexLinearMap_perturbedFDeriv_comp_fst_iff (γ := fun s ↦ u (s, 0)) (hγ s),
      apply_hamiltonianVectorField_eq_gradient hg] at hfl
    simpa only [gradient_neg, neg_neg, ← hfl] using (hγ s).hasDerivAt
  exact (hu z).trans (_root_.TauCeti.eq_negativeGradientFlow (-H) hf hcurve z.1)

/-- The gradient line of a connecting trajectory that does not depend on `t` starts at the negative
end and finishes at the positive end. -/
theorem apply_zero_mem_unstableSet_inter_stableSet (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hf : LipschitzWith L (∇ (-H)))
    (h : ω.IsConnectingTrajectory (fun _ ↦ H) (fun _ _ ↦ J) K x₀ x₁ u)
    (hu : ∀ z, u z = u (z.1, 0)) (t : ℝ) :
    u 0 ∈ Flow.unstableSet (negativeGradientFlow (-H) hf) (x₀ t) ∩
      Flow.stableSet (negativeGradientFlow (-H) hf) (x₁ t) :=
  ⟨Flow.mem_unstableSet.2 <| (h.tendstoUniformly_atBot.tendsto_at t).congr fun s ↦
      h.eq_negativeGradientFlow hg hf hu (s, t),
    Flow.mem_stableSet.2 <| (h.tendstoUniformly_atTop.tendsto_at t).congr fun s ↦
      h.eq_negativeGradientFlow hg hf hu (s, t)⟩

end IsConnectingTrajectory

section Equiv

variable (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
  (hf : LipschitzWith L (∇ (-H)))
  (hK : Flow.unstableSet (negativeGradientFlow (-H) hf) p ∩
    Flow.stableSet (negativeGradientFlow (-H) hf) q ⊆ K)

/-- The connecting trajectory `(s, t) ↦ φ(s, y)` over the gradient line through a point `y` of the
middle level between `p` and `q`. -/
private noncomputable def sliceTrajectory (y : morseTrajectorySlice hf p q) :
    ω.connectingTrajectorySpace (fun _ ↦ H) (fun _ _ ↦ J) K (fun _ ↦ p) (fun _ ↦ q) :=
  have hy := mem_morseTrajectorySlice.1 y.property
  have h := isConnectingTrajectory_negativeGradientFlow hg hH hf hy.1 hy.2.1 fun s ↦
    hK (Flow.isInvariant_unstableSet_inter_stableSet _ p q s ⟨hy.1, hy.2.1⟩)
  ⟨⟨_, h.contDiff.continuous⟩, mem_connectingTrajectorySpace.2 h⟩

@[simp]
private theorem sliceTrajectory_apply (y : morseTrajectorySlice hf p q) (z : ℝ × ℝ) :
    (sliceTrajectory hg hH hf hK y).val z = negativeGradientFlow (-H) hf z.1 y :=
  rfl

/-- Every gradient line from `p` to `q`, where `p ≠ q`, meets the middle level exactly once. -/
private theorem existsUnique_negativeGradientFlow_eq_middle (hH : Differentiable ℝ H)
    (hpq : p ≠ q) (hy : y ∈ Flow.unstableSet (negativeGradientFlow (-H) hf) p ∩
      Flow.stableSet (negativeGradientFlow (-H) hf) q) :
    ∃! t, (-H) (negativeGradientFlow (-H) hf t y) = ((-H) p + (-H) q) / 2 := by
  have hφ := isNegativeGradient_negativeGradientFlow (-H) hf
  have hd (t : ℝ) : DifferentiableAt ℝ (-H) (negativeGradientFlow (-H) hf t y) :=
    hH.neg.differentiableAt
  have hc (x : E) : ContinuousAt (-H) x := hH.neg.continuous.continuousAt
  have hlt := hφ.value_lt_of_mem_unstableSet_inter_stableSet hd (hc p) (hc q) hpq hy
  exact hφ.existsUnique_time_value_of_mem_unstableSet_inter_stableSet hd (hc p) (hc q) hy
    ⟨by linarith, by linarith⟩

/-- A point of the middle level is determined by the class of its cylinder, and every class in
the moduli space comes from such a point. -/
private theorem bijective_mk_sliceTrajectory (hpq : p ≠ q)
    (hu : ∀ u, ω.IsConnectingTrajectory (fun _ ↦ H) (fun _ _ ↦ J) K (fun _ ↦ p) (fun _ ↦ q) u →
      ∀ z, u z = u (z.1, 0)) :
    Bijective fun y : morseTrajectorySlice hf p q ↦ (Quotient.mk _ (sliceTrajectory hg hH hf hK y) :
      ω.ConnectingModuliSpace (fun _ ↦ H) (fun _ _ ↦ J) K (fun _ ↦ p) (fun _ ↦ q)) := by
  have hd : Differentiable ℝ H := hH.differentiable (by simp)
  refine ⟨fun y y' h ↦ ?_, fun c ↦ ?_⟩
  · -- Two points of the middle level on the same gradient line agree.
    obtain ⟨c, hc⟩ := ConnectingModuliSpace.mk_eq_mk_iff.1 h
    have hc0 : negativeGradientFlow (-H) hf c y' = y := by
      simpa [sliceTrajectory_apply] using hc 0
    have hy := mem_morseTrajectorySlice.1 y.property
    have hy' := mem_morseTrajectorySlice.1 y'.property
    have h0 : c = 0 := (existsUnique_negativeGradientFlow_eq_middle hf hd hpq
      ⟨hy'.1, hy'.2.1⟩).unique (by rw [hc0]; exact hy.2.2)
        (by rw [_root_.Flow.map_zero_apply]; exact hy'.2.2)
    rw [h0, _root_.Flow.map_zero_apply] at hc0
    exact Subtype.ext hc0.symm
  · obtain ⟨u, rfl⟩ := Quotient.exists_rep c
    have hut := isConnectingTrajectory_val u
    have hflow := hut.eq_negativeGradientFlow hg hf (hu _ hut)
    have hmem := hut.apply_zero_mem_unstableSet_inter_stableSet hg hf (hu _ hut) 0
    obtain ⟨t, ht, -⟩ := existsUnique_negativeGradientFlow_eq_middle hf hd hpq hmem
    have hmem' := Flow.isInvariant_unstableSet_inter_stableSet _ p q t hmem
    refine ⟨⟨_, mem_morseTrajectorySlice.2 ⟨hmem'.1, hmem'.2, ht⟩⟩,
      ConnectingModuliSpace.mk_eq_mk_iff.2 ⟨t, fun z ↦ ?_⟩⟩
    rw [sliceTrajectory_apply, hflow, Prod.fst_add]
    exact _root_.Flow.map_add _ z.1 t _

/-- **Floer cylinders modulo translation are unparametrized gradient lines.** Let the inner product
of `E` be the metric `ω(·, J ·)`, and `H` a smooth autonomous Hamiltonian with `∇(-H)` globally
Lipschitz. Let `p ≠ q` be points such that every gradient line of `H` from `p` to `q` lies in `K`
and every connecting trajectory of `H` in `K` from `p` to `q` is independent of `t`. Then the
gradient lines from `p` to `q`, represented by their intersections `y` with the middle level
`{H = (H p + H q) / 2}`, are in bijection with the moduli space of connecting trajectories in `K`
from `p` to `q`: the point `y` corresponds to the class of `(s, t) ↦ φ(s, y)`. -/
noncomputable def morseTrajectorySliceEquivConnectingModuliSpace (hpq : p ≠ q)
    (hu : ∀ u, ω.IsConnectingTrajectory (fun _ ↦ H) (fun _ _ ↦ J) K (fun _ ↦ p) (fun _ ↦ q) u →
      ∀ z, u z = u (z.1, 0)) :
    morseTrajectorySlice hf p q ≃
      ω.ConnectingModuliSpace (fun _ ↦ H) (fun _ _ ↦ J) K (fun _ ↦ p) (fun _ ↦ q) :=
  Equiv.ofBijective _ (bijective_mk_sliceTrajectory hg hH hf hK hpq hu)

/-- The class corresponding to the point `y` of the middle level is that of a connecting trajectory
`u` exactly when `u` is a translate of `(s, t) ↦ φ(s, y)`. -/
theorem morseTrajectorySliceEquivConnectingModuliSpace_apply_eq_mk_iff (hpq : p ≠ q)
    (hu : ∀ u, ω.IsConnectingTrajectory (fun _ ↦ H) (fun _ _ ↦ J) K (fun _ ↦ p) (fun _ ↦ q) u →
      ∀ z, u z = u (z.1, 0)) (y : morseTrajectorySlice hf p q)
    (u : ω.connectingTrajectorySpace (fun _ ↦ H) (fun _ _ ↦ J) K (fun _ ↦ p) (fun _ ↦ q)) :
    morseTrajectorySliceEquivConnectingModuliSpace hg hH hf hK hpq hu y = Quotient.mk _ u ↔
      ∃ c : ℝ, ∀ z, u.val (z + (c, 0)) = negativeGradientFlow (-H) hf z.1 y := by
  rw [morseTrajectorySliceEquivConnectingModuliSpace, Equiv.ofBijective_apply,
    ConnectingModuliSpace.mk_eq_mk_iff]
  simp only [sliceTrajectory_apply]

end Equiv

end TauCeti.SymplecticForm
