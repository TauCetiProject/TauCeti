/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Lp.Linfty.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Superposition operators on `L^∞`

Let `H z : V → Y` be a family of maps depending on a point `z` of a measure space. The superposition
operator (or Nemytskii operator) of `H` sends `f` to `z ↦ H z (f z)`. This file shows that it is
`C^n` from the ball of radius `r` of `L^∞(μ, V)` to `L^∞(μ, Y)` when the family is jointly
continuous, bounded and uniformly `C^n` on the ball `B(0, r)` of `V` for `z` in a set `U` of full
measure; for `n = 0`, where uniformly `C^0` is no condition, it has to be uniformly equicontinuous
there.

The family is only assumed to be continuous in `z` on `U`, and its members are only used on
`B(0, r)`. This is the situation of an equation on a punctured surface, read in a chart around a
reference map: the coefficients need not extend continuously to the punctures, and they are defined
only for small values of the unknown. For a family that is continuous and bounded on the whole space
and globally defined in the fibre, `BoundedContinuousFunction.contDiff_diagCLM_comp` gives the
corresponding statement on bounded continuous functions.

* `MeasureTheory.Lp.superpositionTop H`: the superposition operator on `L^∞`, with junk value `0`
  where `z ↦ H z (f z)` is not essentially bounded
  (`MeasureTheory.Lp.superpositionTop_eq_toLp`, `MeasureTheory.Lp.superpositionTop_of_not_memLp`).
* `MeasureTheory.Lp.continuousOn_superpositionTop`: it is continuous on the ball of radius `r` if
  the family is bounded and uniformly equicontinuous on `B(0, r)`.
* `MeasureTheory.Lp.hasFDerivAt_superpositionTop`: if the family is bounded and uniformly `C¹` on
  `B(0, r)`, its derivative at `f` is multiplication by `z ↦ ∂_y H z (f z)`.
* `MeasureTheory.Lp.contDiffOn_superpositionTop`: it is `C^n` on the ball of radius `r` if the
  family is jointly continuous, bounded, uniformly equicontinuous and uniformly `C^n` on
  `B(0, r)`.

## References

* J. Appell and P. P. Zabrejko, *Nonlinear Superposition Operators*, Cambridge Tracts in
  Mathematics **95**, Cambridge University Press, 1990.
-/

public section

noncomputable section

open Function Metric Set TauCeti TopologicalSpace
open scoped ENNReal

namespace MeasureTheory.Lp

universe u v

section Defs

variable {α V Y : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup V]
  [NormedAddCommGroup Y] {H : α → V → Y}

open Classical in
/-- The **superposition operator** `f ↦ (z ↦ H z (f z))` of a family `H` of maps, on `L^∞`. Its
value is `0` at those `f` for which `z ↦ H z (f z)` is not essentially bounded and measurable. -/
def superpositionTop (H : α → V → Y) (f : Lp V ∞ μ) : Lp Y ∞ μ :=
  if h : MemLp (fun z ↦ H z (f z)) ∞ μ then h.toLp _ else 0

/-- Where `z ↦ H z (f z)` is essentially bounded, the superposition operator is its class. -/
theorem superpositionTop_eq_toLp {f : Lp V ∞ μ} (h : MemLp (fun z ↦ H z (f z)) ∞ μ) :
    superpositionTop H f = h.toLp _ :=
  dite_eq_left h

/-- Where `z ↦ H z (f z)` is not essentially bounded, the superposition operator takes the junk
value `0`. -/
@[simp]
theorem superpositionTop_of_not_memLp {f : Lp V ∞ μ} (h : ¬ MemLp (fun z ↦ H z (f z)) ∞ μ) :
    superpositionTop H f = 0 :=
  dite_eq_right h

/-- The superposition operator is almost everywhere given by `z ↦ H z (f z)`. -/
theorem coeFn_superpositionTop {f : Lp V ∞ μ} (h : MemLp (fun z ↦ H z (f z)) ∞ μ) :
    superpositionTop H f =ᵐ[μ] fun z ↦ H z (f z) := by
  rw [superpositionTop_eq_toLp h]
  exact h.coeFn_toLp

end Defs

section Regularity

variable {α : Type*} [TopologicalSpace α] [PseudoMetrizableSpace α] [SecondCountableTopology α]
  [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} {U : Set α} {r C : ℝ} {n : ℕ}

section Basic

variable {V Y : Type*} [NormedAddCommGroup V] [NormedAddCommGroup Y] {H : α → V → Y}

/-- If the family `H` is jointly continuous and bounded on `U × B(0, r)`, and `U` has full measure,
then `z ↦ H z (f z)` is essentially bounded for `f` in the ball of radius `r` of `L^∞`. -/
theorem memLp_top_superposition (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hc : ContinuousOn (uncurry H) (U ×ˢ ball 0 r)) (hC : ∀ z ∈ U, ∀ y ∈ ball 0 r, ‖H z y‖ ≤ C)
    {f : Lp V ∞ μ} (hf : f ∈ ball 0 r) : MemLp (fun z ↦ H z (f z)) ∞ μ := by
  refine memLp_top_of_bound (hc.comp_aestronglyMeasurable (f := fun z ↦ (z, f z))
    (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable f)) ?_) C ?_
  · filter_upwards [hU, ae_mem_ball_of_mem_ball hf] with z hz hfz using ⟨hz, hfz⟩
  · filter_upwards [hU, ae_mem_ball_of_mem_ball hf] with z hz hfz using hC z hz _ hfz

/-- **Continuity of superposition operators on `L^∞`.** If the family `H` is jointly continuous,
bounded and uniformly equicontinuous on `B(0, r)` for `z` in a set `U` of full measure, then its
superposition operator is continuous on the ball of radius `r`. -/
theorem continuousOn_superpositionTop (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hc : ContinuousOn (uncurry H) (U ×ˢ ball 0 r)) (hC : ∀ z ∈ U, ∀ y ∈ ball 0 r, ‖H z y‖ ≤ C)
    (hu : UniformEquicontinuousOn (fun z : U ↦ H z) (ball 0 r)) :
    ContinuousOn (superpositionTop H : Lp V ∞ μ → Lp Y ∞ μ) (ball 0 r) := by
  refine Metric.continuousOn_iff.2 fun f hf ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformEquicontinuousOn_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun g hg hgf ↦ ?_⟩
  rw [_root_.dist_eq_norm] at hgf ⊢
  refine (norm_le_of_ae_bound_top (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  filter_upwards [hU, ae_mem_ball_of_mem_ball hf, ae_mem_ball_of_mem_ball hg, coeFn_sub g f,
    ae_norm_le_norm_top (g - f),
    coeFn_sub (superpositionTop H g) (superpositionTop H f),
    coeFn_superpositionTop (memLp_top_superposition hU hc hC hf),
    coeFn_superpositionTop (memLp_top_superposition hU hc hC hg)] with z hz hfz hgz h₁ h₂ h₃ h₄ h₅
  rw [h₃, Pi.sub_apply, h₄, h₅, ← _root_.dist_eq_norm]
  refine (hδε _ hgz _ hfz ?_ ⟨z, hz⟩).le
  rw [_root_.dist_eq_norm, ← Pi.sub_apply, ← h₁]
  exact h₂.trans_lt hgf

end Basic

/-- **The derivative of a superposition operator on `L^∞`.** If the family `H` is bounded and
uniformly `C¹` on `B(0, r)` for `z` in a set `U` of full measure, then at every `f` in the ball of
radius `r` its superposition operator has derivative `h ↦ (z ↦ ∂_y H z (f z) (h z))`. -/
theorem hasFDerivAt_superpositionTop {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : α → V → Y} (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hH : IsUniformlyC1On U (ball 0 r) H) (hC : ∀ z ∈ U, ∀ y ∈ ball 0 r, ‖H z y‖ ≤ C)
    {f : Lp V ∞ μ} (hf : f ∈ ball 0 r) :
    HasFDerivAt (superpositionTop H)
      (operatorMultiplication ∞ (superpositionTop (fun z ↦ fderiv ℝ (H z)) f)) f := by
  obtain ⟨K, hK⟩ := hH.exists_norm_fderiv_le
  have hf' : 0 < r - ‖f‖ := sub_pos.2 (mem_ball_zero_iff.1 hf)
  refine hasFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
  -- One radius `η` within which every member of the family is `c`-close to its linearization.
  obtain ⟨η, hη, hle⟩ := hH.uniformEquicontinuousOn_fderiv
    |>.exists_pos_norm_image_sub_sub_le_of_hasFDerivAt (G := fun z : U ↦ H z)
      (fun z y hy ↦ (hH.differentiableAt z z.property y hy).hasFDerivAt) hc
  filter_upwards [ball_mem_nhds f (lt_min hη hf'), isOpen_ball.mem_nhds hf] with g hgf hg
  rw [mem_ball, _root_.dist_eq_norm] at hgf
  refine norm_le_of_ae_bound_top (by positivity) ?_
  filter_upwards [hU, ae_norm_le_norm_top f, coeFn_sub g f, ae_norm_le_norm_top (g - f),
    coeFn_sub (superpositionTop H g - superpositionTop H f)
      (operatorMultiplication ∞ (superpositionTop (fun z ↦ fderiv ℝ (H z)) f) (g - f)),
    coeFn_sub (superpositionTop H g) (superpositionTop H f),
    coeFn_superpositionTop (memLp_top_superposition hU hH.continuousOn hC hf),
    coeFn_superpositionTop (memLp_top_superposition hU hH.continuousOn hC hg),
    coeFn_superpositionTop (memLp_top_superposition hU hH.continuousOn_fderiv hK hf),
    operatorMultiplication_ae (superpositionTop (fun z ↦ fderiv ℝ (H z)) f) (g - f)]
    with z hz hfz h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [h₁, Pi.sub_apply] at h₂
  rw [h₃, Pi.sub_apply, h₄, Pi.sub_apply, h₅, h₆, h₈, h₇, h₁, Pi.sub_apply]
  have hsub : ball (f z) (min η (r - ‖f‖)) ⊆ ball 0 r := ball_subset_ball' (by
    rw [dist_zero_right]
    linarith [min_le_right η (r - ‖f‖)])
  refine (hle ⟨z, hz⟩ (f z) _ (min_le_left _ _) hsub (g z) ?_ (f z)
    (mem_ball_self (lt_min hη hf'))).trans (by gcongr)
  rw [mem_ball, _root_.dist_eq_norm]
  exact h₂.trans_lt hgf

/-- A superposition operator on `L^∞` is `C^(n+1)` on the ball of radius `r` if the family is
bounded and uniformly `C¹` on `B(0, r)`, and the superposition operator of its fibre derivative is
`C^n` there. -/
private theorem contDiffOn_succ_superpositionTop {V Y : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : α → V → Y}
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hH : IsUniformlyC1On U (ball 0 r) H)
    (hC : ∀ z ∈ U, ∀ y ∈ ball 0 r, ‖H z y‖ ≤ C)
    (h' : ContDiffOn ℝ n
      (superpositionTop (fun z ↦ fderiv ℝ (H z)) : Lp V ∞ μ → Lp (V →L[ℝ] Y) ∞ μ) (ball 0 r)) :
    ContDiffOn ℝ (n + 1) (superpositionTop H : Lp V ∞ μ → Lp Y ∞ μ) (ball 0 r) := by
  have hd (f : Lp V ∞ μ) (hf : f ∈ ball 0 r) := hasFDerivAt_superpositionTop hU hH hC hf
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := n) isOpen_ball).2
    ⟨fun f hf ↦ (hd f hf).differentiableAt.differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
  have hM : ContDiff ℝ n (operatorMultiplication (𝕜 := ℝ) (E := V) (F := Y) (μ := μ) ∞) :=
    ContinuousLinearMap.contDiff _
  exact (hM.comp_contDiffOn h').congr fun f hf ↦ (hd f hf).fderiv

/-- `MeasureTheory.Lp.contDiffOn_superpositionTop` with a target in a universe that contains the
domain, which the induction on `n` needs: the fibre derivatives take values in `V →L[ℝ] Y`. -/
private theorem contDiffOn_superpositionTop_aux {V : Type u} {Y : Type (max u v)}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : α → V → Y} (hU : ∀ᵐ z ∂μ, z ∈ U) (hc : ContinuousOn (uncurry H) (U ×ˢ ball 0 r))
    (hC : ∀ z ∈ U, ∀ y ∈ ball 0 r, ‖H z y‖ ≤ C)
    (hu : UniformEquicontinuousOn (fun z : U ↦ H z) (ball 0 r))
    (hH : IsUniformlyContDiffOn n U (ball 0 r) H) :
    ContDiffOn ℝ n (superpositionTop H : Lp V ∞ μ → Lp Y ∞ μ) (ball 0 r) := by
  induction n generalizing Y C with
  | zero => exact contDiffOn_zero.2 (continuousOn_superpositionTop hU hc hC hu)
  | succ n ih =>
    obtain ⟨hH₁, hH'⟩ := isUniformlyContDiffOn_succ_iff.1 hH
    obtain ⟨K, hK⟩ := hH₁.exists_norm_fderiv_le
    exact contDiffOn_succ_superpositionTop hU hH₁ hC
      (ih hH₁.continuousOn_fderiv hK hH₁.uniformEquicontinuousOn_fderiv hH')

/-- **Superposition operators on `L^∞` are `C^n`.** Let the family `H` be jointly continuous,
bounded, uniformly equicontinuous and uniformly `C^n` on `B(0, r)` for `z` in a set `U` of full
measure. Then its superposition operator is `C^n` on the ball of radius `r` of `L^∞`. For `n ≠ 0`
uniform equicontinuity is automatic (`TauCeti.IsUniformlyC1On.uniformEquicontinuousOn`). -/
theorem contDiffOn_superpositionTop {V : Type u} {Y : Type v} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : α → V → Y}
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hc : ContinuousOn (uncurry H) (U ×ˢ ball 0 r))
    (hC : ∀ z ∈ U, ∀ y ∈ ball 0 r, ‖H z y‖ ≤ C)
    (hu : UniformEquicontinuousOn (fun z : U ↦ H z) (ball 0 r))
    (hH : IsUniformlyContDiffOn n U (ball 0 r) H) :
    ContDiffOn ℝ n (superpositionTop H : Lp V ∞ μ → Lp Y ∞ μ) (ball 0 r) := by
  cases n with
  | zero => exact contDiffOn_zero.2 (continuousOn_superpositionTop hU hc hC hu)
  | succ n =>
    obtain ⟨hH₁, hH'⟩ := isUniformlyContDiffOn_succ_iff.1 hH
    obtain ⟨K, hK⟩ := hH₁.exists_norm_fderiv_le
    exact contDiffOn_succ_superpositionTop hU hH₁ hC (contDiffOn_superpositionTop_aux hU
      hH₁.continuousOn_fderiv hK hH₁.uniformEquicontinuousOn_fderiv hH')

end Regularity

end MeasureTheory.Lp
