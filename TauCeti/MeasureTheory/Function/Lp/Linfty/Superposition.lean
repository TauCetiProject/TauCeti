/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import Mathlib.Analysis.Calculus.ContDiff.Operations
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
continuous and uniformly `C^n` on the ball `B(0, r)` of `V` for `z` in a set `U` of full measure;
for `n = 0`, where uniformly `C^0` is no condition, it has to be uniformly equicontinuous there.

The family need not be bounded for this. By uniform equicontinuity, `z ↦ H z (f z)` is essentially
bounded either for all `f` in the ball or for none of them, and in the second case the operator has
its junk value `0` on the whole ball. Boundedness is needed for the operator to be given by
`z ↦ H z (f z)` and for the formula for its derivative: for `H z y = z + y` on the line, the
operator is `0`, but the fibre derivative is the identity.

The family is only assumed to be continuous in `z` on `U`, and its members are only used on
`B(0, r)`. This is the situation of an equation on a punctured surface, read in a chart around a
reference map: the coefficients need not extend continuously to the punctures, and they are defined
only for small values of the unknown. For a family that is continuous and bounded on the whole space
and globally defined in the fibre, `BoundedContinuousFunction.contDiff_diagCLM_comp` gives the
corresponding statement on bounded continuous functions.

* `MeasureTheory.Lp.superpositionTop H`: the superposition operator on `L^∞`, with junk value `0`
  where `z ↦ H z (f z)` is not essentially bounded
  (`MeasureTheory.Lp.superpositionTop_eq_toLp`, `MeasureTheory.Lp.superpositionTop_of_not_memLp`).
* `MeasureTheory.Lp.memLp_top_superposition`: `z ↦ H z (f z)` is essentially bounded for `f` in the
  ball of radius `r` if the family is jointly continuous and bounded on `B(0, r)`.
* `MeasureTheory.Lp.continuousOn_superpositionTop`: the operator is continuous on the ball of radius
  `r` if the family is jointly continuous and uniformly equicontinuous on `B(0, r)`.
* `MeasureTheory.Lp.hasFDerivAt_superpositionTop`: if the family is uniformly `C¹` on `B(0, r)` and
  `z ↦ H z (f z)` is essentially bounded, the derivative of the operator at `f` is multiplication by
  `z ↦ ∂_y H z (f z)`.
* `MeasureTheory.Lp.contDiffOn_superpositionTop`: the operator is `C^n` on the ball of radius `r` if
  the family is jointly continuous, uniformly equicontinuous and uniformly `C^n` on `B(0, r)`.
* `MeasureTheory.Lp.contDiffAt_superpositionTop_add_toLpTop`: for a bounded map `w` and a continuous
  linear map `e` into the bounded continuous functions, `x ↦ (z ↦ H z (w z + e x z))` is `C^n` with
  values in `L^∞`, near every `x₀` for which `w + e x₀` lies in the ball. If the family satisfies
  its bounds on the whole fibre, this holds at every `x`
  (`MeasureTheory.Lp.contDiff_superpositionTop_add_toLpTop`).

## References

* J. Appell and P. P. Zabrejko, *Nonlinear Superposition Operators*, Cambridge Tracts in
  Mathematics **95**, Cambridge University Press, 1990.
-/

public section

noncomputable section

open Function Metric Set TauCeti TopologicalSpace
open BoundedContinuousFunction (coeFn_toLpTop toLpTop)
open scoped BoundedContinuousFunction ENNReal Topology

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

/-- If the family `H` is jointly continuous on `U × B(0, r)`, and `U` has full measure, then
`z ↦ H z (f z)` is measurable for `f` in the ball of radius `r` of `L^∞`. -/
private theorem aestronglyMeasurable_superposition (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hc : ContinuousOn (uncurry H) (U ×ˢ ball 0 r)) {f : Lp V ∞ μ} (hf : f ∈ ball 0 r) :
    AEStronglyMeasurable (fun z ↦ H z (f z)) μ := by
  refine hc.comp_aestronglyMeasurable (f := fun z ↦ (z, f z))
    (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hU, ae_mem_ball_of_mem_ball hf] with z hz hfz using ⟨hz, hfz⟩

/-- If the family `H` is jointly continuous and bounded on `U × B(0, r)`, and `U` has full measure,
then `z ↦ H z (f z)` is essentially bounded for `f` in the ball of radius `r` of `L^∞`. -/
theorem memLp_top_superposition (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hc : ContinuousOn (uncurry H) (U ×ˢ ball 0 r)) (hC : ∀ z ∈ U, ∀ y ∈ ball 0 r, ‖H z y‖ ≤ C)
    {f : Lp V ∞ μ} (hf : f ∈ ball 0 r) : MemLp (fun z ↦ H z (f z)) ∞ μ := by
  refine memLp_top_of_bound (aestronglyMeasurable_superposition hU hc hf) C ?_
  filter_upwards [hU, ae_mem_ball_of_mem_ball hf] with z hz hfz using hC z hz _ hfz

/-- If the family `H` is jointly continuous and uniformly equicontinuous on `B(0, r)`, then whether
`z ↦ H z (f z)` is essentially bounded does not change under small changes of `f` in the ball. -/
private theorem eventually_memLp_top_superposition_iff (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hc : ContinuousOn (uncurry H) (U ×ˢ ball 0 r))
    (hu : UniformEquicontinuousOn (fun z : U ↦ H z) (ball 0 r)) {f : Lp V ∞ μ}
    (hf : f ∈ ball 0 r) :
    ∀ᶠ g in 𝓝[ball 0 r] f, MemLp (fun z ↦ H z (f z)) ∞ μ ↔ MemLp (fun z ↦ H z (g z)) ∞ μ := by
  obtain ⟨δ, hδ, hδ₁⟩ := Metric.uniformEquicontinuousOn_iff.1 hu 1 one_pos
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds f hδ)]
    with g hg hgf
  have hd : MemLp (fun z ↦ H z (g z) - H z (f z)) ∞ μ := by
    refine memLp_top_of_bound ((aestronglyMeasurable_superposition hU hc hg).sub
      (aestronglyMeasurable_superposition hU hc hf)) 1 ?_
    rw [mem_ball, _root_.dist_eq_norm] at hgf
    filter_upwards [hU, ae_mem_ball_of_mem_ball hf, ae_mem_ball_of_mem_ball hg, coeFn_sub g f,
      ae_norm_le_norm_top (g - f)] with z hz hfz hgz h₁ h₂
    rw [h₁, Pi.sub_apply, ← _root_.dist_eq_norm] at h₂
    rw [← _root_.dist_eq_norm]
    exact (hδ₁ _ hgz _ hfz (h₂.trans_lt hgf) ⟨z, hz⟩).le
  exact ⟨fun h ↦ by simpa [Pi.add_def] using h.add hd,
    fun h ↦ by simpa [Pi.sub_def] using h.sub hd⟩

/-- **Continuity of superposition operators on `L^∞`.** If the family `H` is jointly continuous and
uniformly equicontinuous on `B(0, r)` for `z` in a set `U` of full measure, then its superposition
operator is continuous on the ball of radius `r`. No bound on `H` is needed: near an `f` for which
`z ↦ H z (f z)` is not essentially bounded, the operator is constantly equal to its junk value. -/
theorem continuousOn_superpositionTop (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hc : ContinuousOn (uncurry H) (U ×ˢ ball 0 r))
    (hu : UniformEquicontinuousOn (fun z : U ↦ H z) (ball 0 r)) :
    ContinuousOn (superpositionTop H : Lp V ∞ μ → Lp Y ∞ μ) (ball 0 r) := by
  intro f hf
  have hev := eventually_memLp_top_superposition_iff hU hc hu hf
  by_cases hfm : MemLp (fun z ↦ H z (f z)) ∞ μ
  swap
  · refine (continuousWithinAt_const (b := 0)).congr_of_eventuallyEq ?_
      (superpositionTop_of_not_memLp hfm)
    filter_upwards [hev] with g hg using superpositionTop_of_not_memLp (hg.not.1 hfm)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformEquicontinuousOn_iff.1 hu (ε / 2) (half_pos hε)
  filter_upwards [hev, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds f hδ)]
    with g hgm hg hgf
  rw [mem_ball, _root_.dist_eq_norm] at hgf
  rw [_root_.dist_eq_norm]
  refine (norm_le_of_ae_bound_top (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  filter_upwards [hU, ae_mem_ball_of_mem_ball hf, ae_mem_ball_of_mem_ball hg, coeFn_sub g f,
    ae_norm_le_norm_top (g - f),
    coeFn_sub (superpositionTop H g) (superpositionTop H f),
    coeFn_superpositionTop hfm, coeFn_superpositionTop (hgm.1 hfm)] with z hz hfz hgz h₁ h₂ h₃ h₄ h₅
  rw [h₃, Pi.sub_apply, h₄, h₅, ← _root_.dist_eq_norm]
  refine (hδε _ hgz _ hfz ?_ ⟨z, hz⟩).le
  rw [_root_.dist_eq_norm, ← Pi.sub_apply, ← h₁]
  exact h₂.trans_lt hgf

end Basic

/-- **The derivative of a superposition operator on `L^∞`.** If the family `H` is uniformly `C¹`
on `B(0, r)` for `z` in a set `U` of full measure, then at every `f` in the ball of radius `r` for
which `z ↦ H z (f z)` is essentially bounded, its superposition operator has derivative
`h ↦ (z ↦ ∂_y H z (f z) (h z))`. For a bounded family, `MeasureTheory.Lp.memLp_top_superposition`
gives the last condition. -/
theorem hasFDerivAt_superpositionTop {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : α → V → Y} (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hH : IsUniformlyC1On U (ball 0 r) H) {f : Lp V ∞ μ} (hf : f ∈ ball 0 r)
    (hfm : MemLp (fun z ↦ H z (f z)) ∞ μ) :
    HasFDerivAt (superpositionTop H)
      (operatorMultiplication ∞ (superpositionTop (fun z ↦ fderiv ℝ (H z)) f)) f := by
  obtain ⟨K, hK⟩ := hH.exists_norm_fderiv_le
  have hf' : 0 < r - ‖f‖ := sub_pos.2 (mem_ball_zero_iff.1 hf)
  refine hasFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
  -- One radius `η` within which every member of the family is `c`-close to its linearization.
  obtain ⟨η, hη, hle⟩ := hH.uniformEquicontinuousOn_fderiv
    |>.exists_pos_norm_image_sub_sub_le_of_hasFDerivAt (G := fun z : U ↦ H z)
      (fun z y hy ↦ (hH.differentiableAt z z.property y hy).hasFDerivAt) hc
  have hev := eventually_memLp_top_superposition_iff hU hH.continuousOn
    (hH.uniformEquicontinuousOn (convex_ball 0 r)) hf
  rw [isOpen_ball.nhdsWithin_eq hf] at hev
  filter_upwards [ball_mem_nhds f (lt_min hη hf'), hev] with g hgf hgm
  rw [mem_ball, _root_.dist_eq_norm] at hgf
  refine norm_le_of_ae_bound_top (by positivity) ?_
  filter_upwards [hU, ae_norm_le_norm_top f, coeFn_sub g f, ae_norm_le_norm_top (g - f),
    coeFn_sub (superpositionTop H g - superpositionTop H f)
      (operatorMultiplication ∞ (superpositionTop (fun z ↦ fderiv ℝ (H z)) f) (g - f)),
    coeFn_sub (superpositionTop H g) (superpositionTop H f),
    coeFn_superpositionTop hfm, coeFn_superpositionTop (hgm.1 hfm),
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
uniformly `C¹` on `B(0, r)`, and the superposition operator of its fibre derivative is `C^n` there.
Either `z ↦ H z (f z)` is essentially bounded for all `f` in the ball, or the operator is `0` on
it. -/
private theorem contDiffOn_succ_superpositionTop {V Y : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : α → V → Y}
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hH : IsUniformlyC1On U (ball 0 r) H)
    (h' : ContDiffOn ℝ n
      (superpositionTop (fun z ↦ fderiv ℝ (H z)) : Lp V ∞ μ → Lp (V →L[ℝ] Y) ∞ μ) (ball 0 r)) :
    ContDiffOn ℝ (n + 1) (superpositionTop H : Lp V ∞ μ → Lp Y ∞ μ) (ball 0 r) := by
  have hiff {f g : Lp V ∞ μ} (hf : f ∈ ball 0 r) (hg : g ∈ ball 0 r) :
      MemLp (fun z ↦ H z (f z)) ∞ μ ↔ MemLp (fun z ↦ H z (g z)) ∞ μ :=
    (convex_ball 0 r).isPreconnected.induction₂
      (fun f g : Lp V ∞ μ ↦ MemLp (fun z ↦ H z (f z)) ∞ μ ↔ MemLp (fun z ↦ H z (g z)) ∞ μ)
      (fun _ ↦ eventually_memLp_top_superposition_iff hU hH.continuousOn
        (hH.uniformEquicontinuousOn (convex_ball 0 r)))
      (fun _ _ _ _ _ _ ↦ Iff.trans) (fun _ _ _ _ ↦ Iff.symm) hf hg
  by_cases hm : ∀ f ∈ ball (0 : Lp V ∞ μ) r, MemLp (fun z ↦ H z (f z)) ∞ μ
  swap
  · push Not at hm
    obtain ⟨f, hf, hfm⟩ := hm
    exact (contDiffOn_const (c := 0)).congr fun g hg ↦
      superpositionTop_of_not_memLp ((hiff hf hg).not.1 hfm)
  have hd (f : Lp V ∞ μ) (hf : f ∈ ball 0 r) := hasFDerivAt_superpositionTop hU hH hf (hm f hf)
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
    (hu : UniformEquicontinuousOn (fun z : U ↦ H z) (ball 0 r))
    (hH : IsUniformlyContDiffOn n U (ball 0 r) H) :
    ContDiffOn ℝ n (superpositionTop H : Lp V ∞ μ → Lp Y ∞ μ) (ball 0 r) := by
  induction n generalizing Y with
  | zero => exact contDiffOn_zero.2 (continuousOn_superpositionTop hU hc hu)
  | succ n ih =>
    obtain ⟨hH₁, hH'⟩ := isUniformlyContDiffOn_succ_iff.1 hH
    exact contDiffOn_succ_superpositionTop hU hH₁
      (ih hH₁.continuousOn_fderiv hH₁.uniformEquicontinuousOn_fderiv hH')

/-- **Superposition operators on `L^∞` are `C^n`.** Let the family `H` be jointly continuous,
uniformly equicontinuous and uniformly `C^n` on `B(0, r)` for `z` in a set `U` of full measure. Then
its superposition operator is `C^n` on the ball of radius `r` of `L^∞`. No bound on `H` is needed:
if `z ↦ H z (f z)` is not essentially bounded, the operator is `0` on the ball. For `n ≠ 0`
uniform equicontinuity is automatic (`TauCeti.IsUniformlyC1On.uniformEquicontinuousOn`). -/
theorem contDiffOn_superpositionTop {V : Type u} {Y : Type v} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : α → V → Y}
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hc : ContinuousOn (uncurry H) (U ×ˢ ball 0 r))
    (hu : UniformEquicontinuousOn (fun z : U ↦ H z) (ball 0 r))
    (hH : IsUniformlyContDiffOn n U (ball 0 r) H) :
    ContDiffOn ℝ n (superpositionTop H : Lp V ∞ μ → Lp Y ∞ μ) (ball 0 r) := by
  cases n with
  | zero => exact contDiffOn_zero.2 (continuousOn_superpositionTop hU hc hu)
  | succ n =>
    obtain ⟨hH₁, hH'⟩ := isUniformlyContDiffOn_succ_iff.1 hH
    exact contDiffOn_succ_superpositionTop hU hH₁ (contDiffOn_superpositionTop_aux hU
      hH₁.continuousOn_fderiv hH₁.uniformEquicontinuousOn_fderiv hH')

end Regularity

section BoundedContinuous

variable {α : Type*} [TopologicalSpace α] [PseudoMetrizableSpace α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} {U : Set α} {r C : ℝ} {n : ℕ}
  {E V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : α → V → Y} {w : α → V}

/-- **Superposition along an affine family of maps, near a point.** Let the family `H` be jointly
continuous, bounded, uniformly equicontinuous and uniformly `C^n` on `B(0, r)` for `z` in a set `U`
of full measure. Let `w` be essentially bounded, and let `e` be a continuous linear map into the
bounded continuous functions such that `w + e x₀` lies in the ball of radius `r` of `L^∞`. Then the
superposition operator of `H` along `w + e x` is a `C^n` function of `x` at `x₀`, and for `x` near
`x₀` it is almost everywhere `z ↦ H z (w z + e x z)`. -/
theorem contDiffAt_superpositionTop_add_toLpTop (e : E →L[ℝ] (α →ᵇ V)) (hw : MemLp w ∞ μ)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hc : ContinuousOn (uncurry H) (U ×ˢ ball 0 r))
    (hC : ∀ z ∈ U, ∀ y ∈ ball 0 r, ‖H z y‖ ≤ C)
    (hu : UniformEquicontinuousOn (fun z : U ↦ H z) (ball 0 r))
    (hH : IsUniformlyContDiffOn n U (ball 0 r) H) {x₀ : E}
    (hx₀ : hw.toLp w + toLpTop μ ℝ (e x₀) ∈ ball 0 r) :
    ContDiffAt ℝ n (fun x ↦ superpositionTop H (hw.toLp w + toLpTop μ ℝ (e x))) x₀ ∧
      ∀ᶠ x in 𝓝 x₀, superpositionTop H (hw.toLp w + toLpTop μ ℝ (e x)) =ᵐ[μ]
        fun z ↦ H z (w z + e x z) := by
  have hE : ContDiff ℝ n fun x ↦ hw.toLp w + toLpTop μ ℝ (e x) :=
    contDiff_const.add (toLpTop μ ℝ ∘L e).contDiff
  have hb := isOpen_ball.mem_nhds hx₀
  have hS := (contDiffOn_superpositionTop hU hc hu hH).contDiffAt hb
  refine ⟨ContDiffAt.comp (g := superpositionTop H) x₀ hS hE.contDiffAt, ?_⟩
  filter_upwards [hE.continuous.continuousAt.preimage_mem_nhds hb] with x hx
  filter_upwards [coeFn_superpositionTop (memLp_top_superposition hU hc hC hx),
    coeFn_add (hw.toLp w) (toLpTop μ ℝ (e x)), hw.coeFn_toLp, coeFn_toLpTop (𝕜 := ℝ) μ (e x)]
    with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.add_apply, h₃, h₄]

/-- **Superposition along an affine family of maps.** Let the family `H` be jointly continuous,
bounded, uniformly equicontinuous and uniformly `C^n` on the whole fibre for `z` in a set `U` of
full measure, let `w` be essentially bounded, and let `e` be a continuous linear map into the
bounded continuous functions. Then the superposition operator of `H` along `w + e x` is a `C^n`
function of `x`, and it is almost everywhere `z ↦ H z (w z + e x z)`. -/
theorem contDiff_superpositionTop_add_toLpTop (e : E →L[ℝ] (α →ᵇ V)) (hw : MemLp w ∞ μ)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hc : ContinuousOn (uncurry H) (U ×ˢ univ))
    (hC : ∀ z ∈ U, ∀ y, ‖H z y‖ ≤ C) (hu : UniformEquicontinuousOn (fun z : U ↦ H z) univ)
    (hH : IsUniformlyContDiffOn n U univ H) :
    ContDiff ℝ n (fun x ↦ superpositionTop H (hw.toLp w + toLpTop μ ℝ (e x))) ∧
      ∀ x, superpositionTop H (hw.toLp w + toLpTop μ ℝ (e x)) =ᵐ[μ] fun z ↦ H z (w z + e x z) := by
  have h (x : E) := contDiffAt_superpositionTop_add_toLpTop (x₀ := x)
    (r := ‖hw.toLp w + toLpTop μ ℝ (e x)‖ + 1) e hw hU
    (hc.mono (prod_mono_right (subset_univ _))) (fun z hz y _ ↦ hC z hz y)
    (hu.mono (subset_univ _)) (hH.mono (subset_univ _)) (by simp)
  exact ⟨contDiff_iff_contDiffAt.2 fun x ↦ (h x).1, fun x ↦ (h x).2.self_of_nhds⟩

end BoundedContinuous

end MeasureTheory.Lp
