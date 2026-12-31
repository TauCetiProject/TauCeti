/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Parametric
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Operator.Equicontinuity
import TauCeti.Topology.Algebra.Equicontinuity
import TauCeti.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Families of maps that are uniformly `C¹` or `C^n` in the fibre variable

A nonlinear first-order equation on a noncompact domain, such as the Floer equation on a surface
with cylindrical ends, has coefficients `H z y` depending on a domain point `z` and on the value `y`
of the unknown. The superposition operator `ξ ↦ (z ↦ H z (ξ z))` is `C¹` between Sobolev spaces when
`H` is `C¹` in `y` with bounds that do not depend on `z`. When the unknown is read in a chart, the
coefficients exist only for `y` in a ball. This file isolates the condition and the ways it is
checked and used.

* `TauCeti.IsUniformlyC1On U s H`: the family `H z`, for `z ∈ U`, is differentiable at the points of
  `s`, jointly continuous with its derivative on `U × s`, and the derivatives are bounded and
  uniformly equicontinuous on `s`, uniformly in `z ∈ U`.
* `TauCeti.IsUniformlyC1On.add`, `TauCeti.IsUniformlyC1On.const_smul` and
  `TauCeti.IsUniformlyC1On.sum`: closure under linear combinations; and
  `TauCeti.IsUniformlyC1On.congr`: the condition depends only on the values on `U × s`, for open
  `s`.
* `TauCeti.IsUniformlyC1On.smul_of_contDiffOn`: a jointly `C¹` family vanishing for `z` off a
  compact set, multiplied by a continuous weight in `z`, is uniformly `C¹` on smaller balls.
* `TauCeti.IsUniformlyC1On.smul_of_norm_iteratedFDeriv_le`: a jointly `C¹` family, multiplied by a
  continuous weight in `z`, is uniformly `C¹` on a convex open set if it is `C²` in `y` there, with
  first and second derivatives bounded uniformly in `z`.
* `TauCeti.IsUniformlyC1On.comp_right`: precomposition with a compactly supported `C¹` map `κ` into
  `s` gives a family uniformly `C¹` on the whole fibre. With the cutoffs `κ` of
  `TauCeti.exists_contDiff_eventuallyEq_id_forall_mem_ball`, which are the identity near the
  origin, this extends the germ at `y = 0` of a family given on a ball.
* `TauCeti.IsUniformlyC1On.forall_hasFDerivAt_and_exists_norm_fderiv_le_and_uniformEquicontinuous`:
  the bounds over the whole base, for a family that is zero over the points outside `U`.
* `TauCeti.IsUniformlyContDiffOn n U s H`: the version of order `n`, in which the fibre derivatives
  of order less than `n` are uniformly `C¹`. By `TauCeti.isUniformlyContDiffOn_succ_iff` it can be
  checked and used one derivative at a time, and `TauCeti.IsUniformlyContDiffOn.smul_of_contDiffOn`
  is the version for `C^n` families with compact support in the base. A `C^(n+1)` family whose fibre
  derivatives of the orders `1, …, n + 1` are bounded on an open convex `s` is uniformly `C^n`
  (`TauCeti.IsUniformlyContDiffOn.of_norm_iteratedFDeriv_le`). For `n ≠ 0` its members are
  `C^n` on `s` (`TauCeti.IsUniformlyContDiffOn.contDiffOn`). It is preserved by constant
  multiples (`TauCeti.IsUniformlyContDiffOn.const_smul`) and, for an open set of fibre points, it
  depends only on the values on `U × s` and is preserved by sums and by composition with continuous
  linear maps (`TauCeti.IsUniformlyContDiffOn.congr`, `TauCeti.IsUniformlyContDiffOn.add`,
  `TauCeti.IsUniformlyContDiffOn.sum` and `TauCeti.IsUniformlyContDiffOn.continuousLinearMap_comp`).
  For a regular value theorem in
  positive index, the superposition operator has to be more than `C¹`.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal Uniformity

namespace TauCeti

variable {X V Y : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The family of maps `H z : V → Y`, for `z ∈ U`, is **uniformly `C¹`** on the set `s` of fibre
points: it is differentiable there, `H` and its fibre derivative are jointly continuous on `U × s`,
and the fibre derivatives are bounded and uniformly equicontinuous on `s`, uniformly in `z ∈ U`.
No bound on `H` itself is required. -/
structure IsUniformlyC1On (U : Set X) (s : Set V) (H : X → V → Y) : Prop where
  /-- The family is jointly continuous. -/
  continuousOn : ContinuousOn (uncurry H) (U ×ˢ s)
  /-- Each member is differentiable at the points of `s`. -/
  differentiableAt : ∀ z ∈ U, ∀ y ∈ s, DifferentiableAt ℝ (H z) y
  /-- The derivative in the fibre variable is jointly continuous. -/
  continuousOn_fderiv : ContinuousOn (uncurry fun z ↦ fderiv ℝ (H z)) (U ×ˢ s)
  /-- The derivative in the fibre variable is bounded. -/
  exists_norm_fderiv_le : ∃ K : ℝ≥0, ∀ z ∈ U, ∀ y ∈ s, ‖fderiv ℝ (H z) y‖ ≤ K
  /-- The derivatives in the fibre variable are uniformly equicontinuous. -/
  uniformEquicontinuousOn_fderiv : UniformEquicontinuousOn (fun z : U ↦ fderiv ℝ (H z)) s

namespace IsUniformlyC1On

variable {U : Set X} {s t : Set V} {H : X → V → Y}

/-- Restriction to a smaller set of fibre points. -/
theorem mono (h : IsUniformlyC1On U s H) (hts : t ⊆ s) : IsUniformlyC1On U t H where
  continuousOn := h.continuousOn.mono (prod_mono_right hts)
  differentiableAt z hz y hy := h.differentiableAt z hz y (hts hy)
  continuousOn_fderiv := h.continuousOn_fderiv.mono (prod_mono_right hts)
  exists_norm_fderiv_le := h.exists_norm_fderiv_le.imp fun _ hK z hz y hy ↦ hK z hz y (hts hy)
  uniformEquicontinuousOn_fderiv := h.uniformEquicontinuousOn_fderiv.mono hts

/-- A constant family is uniformly `C¹`. -/
theorem const (U : Set X) (s : Set V) (y₀ : Y) :
    IsUniformlyC1On U s fun (_ : X) (_ : V) ↦ y₀ where
  continuousOn := continuousOn_const
  differentiableAt _ _ _ _ := differentiableAt_const y₀
  continuousOn_fderiv := by
    simpa only [fderiv_fun_const, uncurry_def, Pi.zero_apply] using continuousOn_const
  exists_norm_fderiv_le := ⟨0, by simp⟩
  uniformEquicontinuousOn_fderiv := by
    simpa only [fderiv_fun_const, Pi.zero_def] using
      (uniformEquicontinuous_const (ι := U) (β := V) (0 : V →L[ℝ] Y)).uniformEquicontinuousOn s

/-- For an open set `s` of fibre points, being uniformly `C¹` depends only on the values of the
family on `U × s`. -/
theorem congr {H' : X → V → Y} (h : IsUniformlyC1On U s H) (hs : IsOpen s)
    (hH : ∀ z ∈ U, ∀ y ∈ s, H' z y = H z y) : IsUniformlyC1On U s H' := by
  have hev (z : X) (hz : z ∈ U) (y : V) (hy : y ∈ s) : H' z =ᶠ[𝓝 y] H z :=
    Filter.eventually_of_mem (hs.mem_nhds hy) (hH z hz)
  have hd (z : X) (hz : z ∈ U) (y : V) (hy : y ∈ s) : fderiv ℝ (H' z) y = fderiv ℝ (H z) y :=
    (hev z hz y hy).fderiv_eq
  refine ⟨h.continuousOn.congr fun q hq ↦ hH q.1 hq.1 q.2 hq.2,
    fun z hz y hy ↦ (h.differentiableAt z hz y hy).congr_of_eventuallyEq (hev z hz y hy),
    h.continuousOn_fderiv.congr fun q hq ↦ hd q.1 hq.1 q.2 hq.2, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := h.exists_norm_fderiv_le
    exact ⟨K, fun z hz y hy ↦ (hd z hz y hy).symm ▸ hK z hz y hy⟩
  · exact h.uniformEquicontinuousOn_fderiv.congr fun z y hy ↦ (hd z z.property y hy).symm

/-- The sum of two uniformly `C¹` families is uniformly `C¹`. -/
theorem add {H' : X → V → Y} (h : IsUniformlyC1On U s H) (h' : IsUniformlyC1On U s H') :
    IsUniformlyC1On U s fun z y ↦ H z y + H' z y := by
  have hd (z : X) (hz : z ∈ U) (y : V) (hy : y ∈ s) :
      fderiv ℝ (fun y ↦ H z y + H' z y) y = fderiv ℝ (H z) y + fderiv ℝ (H' z) y :=
    fderiv_fun_add (h.differentiableAt z hz y hy) (h'.differentiableAt z hz y hy)
  refine ⟨h.continuousOn.add h'.continuousOn,
    fun z hz y hy ↦ (h.differentiableAt z hz y hy).fun_add (h'.differentiableAt z hz y hy),
    (h.continuousOn_fderiv.add h'.continuousOn_fderiv).congr fun q hq ↦ hd q.1 hq.1 q.2 hq.2,
    ?_, ?_⟩
  · obtain ⟨K, hK⟩ := h.exists_norm_fderiv_le
    obtain ⟨K', hK'⟩ := h'.exists_norm_fderiv_le
    refine ⟨K + K', fun z hz y hy ↦ ?_⟩
    rw [hd z hz y hy, NNReal.coe_add]
    exact norm_add_le_of_le (hK z hz y hy) (hK' z hz y hy)
  · exact (h.uniformEquicontinuousOn_fderiv.add h'.uniformEquicontinuousOn_fderiv).congr
      fun z y hy ↦ (hd z z.property y hy).symm

/-- Composing a uniformly `C¹` family with a fixed continuous linear map gives a uniformly `C¹`
family. -/
theorem continuousLinearMap_comp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (h : IsUniformlyC1On U s H) (L : Y →L[ℝ] Z) : IsUniformlyC1On U s fun z y ↦ L (H z y) := by
  have hd (z : X) (hz : z ∈ U) (y : V) (hy : y ∈ s) :
      fderiv ℝ (fun y ↦ L (H z y)) y = L.comp (fderiv ℝ (H z) y) :=
    (L.hasFDerivAt.comp y (h.differentiableAt z hz y hy).hasFDerivAt).fderiv
  obtain ⟨K, hK⟩ := h.exists_norm_fderiv_le
  refine ⟨L.continuous.comp_continuousOn h.continuousOn,
    fun z hz y hy ↦ L.differentiableAt.comp y (h.differentiableAt z hz y hy),
    (continuousOn_const.clm_comp h.continuousOn_fderiv).congr fun q hq ↦ hd q.1 hq.1 q.2 hq.2,
    ⟨‖L‖₊ * K, fun z hz y hy ↦ ?_⟩, ?_⟩
  · rw [hd z hz y hy, NNReal.coe_mul, coe_nnNorm]
    exact (L.opNorm_comp_le _).trans (by gcongr; exact hK z hz y hy)
  · have hL : UniformEquicontinuousOn (fun (_ : U) (_ : V) ↦ L) s :=
      (uniformEquicontinuous_const L).uniformEquicontinuousOn s
    exact (hL.clm_comp h.uniformEquicontinuousOn_fderiv (K := ‖L‖₊) (fun _ _ _ ↦ le_rfl)
      fun z ↦ hK z z.property).congr fun z y hy ↦ (hd z z.property y hy).symm

/-- A constant multiple of a uniformly `C¹` family is uniformly `C¹`. -/
theorem const_smul (h : IsUniformlyC1On U s H) (c : ℝ) :
    IsUniformlyC1On U s fun z y ↦ c • H z y := by
  simpa using h.continuousLinearMap_comp (c • ContinuousLinearMap.id ℝ Y)

/-- A finite sum of uniformly `C¹` families is uniformly `C¹`. -/
theorem sum {ι : Type*} {t : Finset ι} {H : ι → X → V → Y}
    (h : ∀ i ∈ t, IsUniformlyC1On U s (H i)) :
    IsUniformlyC1On U s fun z y ↦ ∑ i ∈ t, H i z y := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const U s (0 : Y)
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (t.mem_insert_self i)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- On a convex set, the members of a uniformly `C¹` family are uniformly equicontinuous: they are
Lipschitz with one constant. -/
theorem uniformEquicontinuousOn (h : IsUniformlyC1On U s H) (hs : Convex ℝ s) :
    UniformEquicontinuousOn (fun z : U ↦ H z) s := by
  obtain ⟨K, hK⟩ := h.exists_norm_fderiv_le
  exact LipschitzOnWith.uniformEquicontinuousOn _ K fun z ↦ hs.lipschitzOnWith_of_nnNorm_fderiv_le
    (h.differentiableAt z z.property) fun y hy ↦ mod_cast hK z z.property y hy

/-- On a ball around the origin, a uniformly `C¹` family bounded at the origin is bounded. -/
theorem exists_norm_le {r C : ℝ} (h : IsUniformlyC1On U (ball 0 r) H) (hC : ∀ z ∈ U, ‖H z 0‖ ≤ C) :
    ∃ C', ∀ z ∈ U, ∀ y ∈ ball 0 r, ‖H z y‖ ≤ C' := by
  obtain ⟨K, hK⟩ := h.exists_norm_fderiv_le
  refine ⟨C + K * r, fun z hz y hy ↦ ?_⟩
  have hr : 0 < r := pos_of_mem_ball hy
  have hle := (convex_ball (0 : V) r).norm_image_sub_le_of_norm_fderiv_le (h.differentiableAt z hz)
    (hK z hz) (mem_ball_self hr) hy
  rw [sub_zero] at hle
  calc ‖H z y‖ ≤ ‖H z 0‖ + ‖H z y - H z 0‖ := norm_le_insert' _ _
    _ ≤ C + K * r := by
      gcongr
      · exact hC z hz
      · exact hle.trans (by gcongr; exact (mem_ball_zero_iff.1 hy).le)

/-- **A `C¹` family with compact support in the base is uniformly `C¹` on smaller balls.** If `H`
and its fibre derivative are jointly continuous on `U × B(0, r)`, and `H` vanishes off a compact
subset `K` of `U`, then `H` is uniformly `C¹` on `B(0, r')` for `r' < r`. -/
theorem of_isCompact {X : Type*} [PseudoMetricSpace X] [FiniteDimensional ℝ V] {U K : Set X}
    {H : X → V → Y} {r r' : ℝ} (hK : IsCompact K) (hKU : K ⊆ U) (hr : r' < r)
    (hH : ContinuousOn (uncurry H) (U ×ˢ ball 0 r))
    (hd : ∀ z ∈ U, ∀ y ∈ ball (0 : V) r, DifferentiableAt ℝ (H z) y)
    (hc : ContinuousOn (uncurry fun z ↦ fderiv ℝ (H z)) (U ×ˢ ball 0 r))
    (h0 : ∀ z ∉ K, ∀ y ∈ ball (0 : V) r, H z y = 0) : IsUniformlyC1On U (ball 0 r') H := by
  have hB : ball (0 : V) r' ⊆ ball 0 r := ball_subset_ball hr.le
  have h0' (z : X) (hz : z ∉ K) (y : V) (hy : y ∈ ball (0 : V) r) : fderiv ℝ (H z) y = 0 := by
    have : H z =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with y' hy' using h0 z hz y' hy'
    simp [this.fderiv_eq]
  have hcK : ContinuousOn (uncurry fun z ↦ fderiv ℝ (H z)) (K ×ˢ closedBall (0 : V) r') :=
    hc.mono (prod_mono hKU (closedBall_subset_ball hr))
  have hcomp : IsCompact (K ×ˢ closedBall (0 : V) r') := hK.prod (isCompact_closedBall 0 r')
  refine ⟨hH.mono (prod_mono_right hB), fun z hz y hy ↦ hd z hz y (hB hy),
    hc.mono (prod_mono_right hB), ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcK
    refine ⟨C.toNNReal, fun z _ y hy ↦ ?_⟩
    by_cases hz : z ∈ K
    · exact (hC (z, y) ⟨hz, ball_subset_closedBall hy⟩).trans (Real.le_coe_toNNReal C)
    · simp [h0' z hz y (hB hy)]
  · -- Uniform continuity on the compact set `K × closedBall 0 r'` controls the members over `K`.
    have hu := hcomp.uniformContinuousOn_of_continuous hcK
    refine Metric.uniformEquicontinuousOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδε⟩ := uniformContinuousOn_iff.1 hu ε hε
    refine ⟨δ, hδ, fun y hy y' hy' hyy' z ↦ ?_⟩
    by_cases hz : (z : X) ∈ K
    · exact hδε (z, y) ⟨hz, ball_subset_closedBall hy⟩ (z, y') ⟨hz, ball_subset_closedBall hy'⟩
        (by simpa [Prod.dist_eq, hδ] using hyy')
    · simpa [h0' z hz y (hB hy), h0' z hz y' (hB hy')] using hε

/-- **A weighted `C¹` family with compact support in the base is uniformly `C¹` on smaller balls.**
If `H` is jointly `C¹` on `U × B(0, r)`, vanishes off a compact subset `K` of the open set `U`, and
the weight `w` is continuous on `U`, then `(z, y) ↦ w z • H z y` is uniformly `C¹` on `B(0, r')` for
`r' < r`. The weight need not be differentiable. -/
theorem smul_of_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ V] {U K : Set X} {H : X → V → Y} {w : X → ℝ} {r r' : ℝ} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hr : r' < r) (hw : ContinuousOn w U)
    (hH : ContDiffOn ℝ 1 (uncurry H) (U ×ˢ ball 0 r))
    (h0 : ∀ z ∉ K, ∀ y ∈ ball (0 : V) r, H z y = 0) :
    IsUniformlyC1On U (ball 0 r') fun z y ↦ w z • H z y :=
  of_isCompact hK hKU hr
    ((hw.comp continuousOn_fst fun _ hq ↦ (mem_prod.1 hq).1).smul hH.continuousOn)
    (fun z hz y hy ↦ ((hH.contDiffAt ((hU.prod isOpen_ball).mem_nhds
      (x := (z, y)) ⟨hz, hy⟩)).differentiableAt
        one_ne_zero).hasFDerivAt_slice_snd.differentiableAt.const_smul (w z))
    (hH.continuousOn_fderiv_const_smul_slice_right (hU.prod isOpen_ball)
      (hw.comp continuousOn_fst fun _ hq ↦ (mem_prod.1 hq).1))
    fun z hz y hy ↦ by rw [h0 z hz y hy, smul_zero]

/-- **A `C²` family with bounded derivatives is uniformly `C¹`.** Let `s` be a convex set, and let
`H` and its fibre derivative be jointly continuous on `U × s`. If the members `H z`, `z ∈ U`, are
`C²` at the points of `s`, with first and second derivatives bounded by `C`, then `H` is uniformly
`C¹` on `s`: by the mean value inequality the fibre derivatives are Lipschitz with constant `C`. The
base `U` need not be compact. -/
theorem of_norm_iteratedFDeriv_le {C : ℝ} (hs : Convex ℝ s) (hH : ContinuousOn (uncurry H) (U ×ˢ s))
    (hc : ContinuousOn (uncurry fun z ↦ fderiv ℝ (H z)) (U ×ˢ s))
    (hd : ∀ z ∈ U, ∀ y ∈ s, ContDiffAt ℝ 2 (H z) y)
    (h₁ : ∀ z ∈ U, ∀ y ∈ s, ‖iteratedFDeriv ℝ 1 (H z) y‖ ≤ C)
    (h₂ : ∀ z ∈ U, ∀ y ∈ s, ‖iteratedFDeriv ℝ 2 (H z) y‖ ≤ C) : IsUniformlyC1On U s H where
  continuousOn := hH
  differentiableAt z hz y hy := (hd z hz y hy).differentiableAt two_ne_zero
  continuousOn_fderiv := hc
  exists_norm_fderiv_le := ⟨C.toNNReal, fun z hz y hy ↦
    (norm_iteratedFDeriv_one (𝕜 := ℝ) (H z)).symm.trans_le
      ((h₁ z hz y hy).trans (Real.le_coe_toNNReal C))⟩
  uniformEquicontinuousOn_fderiv :=
    LipschitzOnWith.uniformEquicontinuousOn _ C.toNNReal fun z ↦
      hs.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun y hy ↦ (ContDiffAt.fderiv_right (m := 1) (hd z z.property y hy)
          one_add_one_eq_two.le).differentiableAt one_ne_zero) fun y hy ↦ by
            rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one (𝕜 := ℝ),
              norm_iteratedFDeriv_fderiv]
            exact (h₂ z z.property y hy).trans (Real.le_coe_toNNReal C)

/-- **A weighted `C¹` family with bounded derivatives is uniformly `C¹`.** If `H` is jointly `C¹` on
`U × s`, for `U` open and `s` open and convex, the weight `w` is continuous on `U`, and the maps
`w z • H z` are `C²` on `s` with first and second derivatives bounded by `C`, then
`(z, y) ↦ w z • H z y` is uniformly `C¹` on `s`. The weight need not be differentiable. -/
theorem smul_of_norm_iteratedFDeriv_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {H : X → V → Y} {w : X → ℝ} {C : ℝ} (hU : IsOpen U) (hs : IsOpen s)
    (hsc : Convex ℝ s) (hw : ContinuousOn w U) (hH : ContDiffOn ℝ 1 (uncurry H) (U ×ˢ s))
    (hd : ∀ z ∈ U, ∀ y ∈ s, ContDiffAt ℝ 2 (fun y ↦ w z • H z y) y)
    (h₁ : ∀ z ∈ U, ∀ y ∈ s, ‖iteratedFDeriv ℝ 1 (fun y ↦ w z • H z y) y‖ ≤ C)
    (h₂ : ∀ z ∈ U, ∀ y ∈ s, ‖iteratedFDeriv ℝ 2 (fun y ↦ w z • H z y) y‖ ≤ C) :
    IsUniformlyC1On U s fun z y ↦ w z • H z y :=
  of_norm_iteratedFDeriv_le hsc
    ((hw.comp continuousOn_fst fun _ hq ↦ (mem_prod.1 hq).1).smul hH.continuousOn)
    (hH.continuousOn_fderiv_const_smul_slice_right (hU.prod hs)
      (hw.comp continuousOn_fst fun _ hq ↦ (mem_prod.1 hq).1)) hd h₁ h₂

/-- **Extension by a cutoff in the fibre.** If `H` is uniformly `C¹` on `s` and `κ` is a compactly
supported `C¹` map with values in `s`, then `(z, y) ↦ H z (κ y)` is uniformly `C¹` on the whole
fibre. -/
theorem comp_right (h : IsUniformlyC1On U s H) {κ : V → V} (hκ : ContDiff ℝ 1 κ)
    (hκc : HasCompactSupport κ) (hκs : ∀ y, κ y ∈ s) :
    IsUniformlyC1On U univ fun z y ↦ H z (κ y) := by
  have hκd (y : V) : HasFDerivAt κ (fderiv ℝ κ y) y := (hκ.differentiable one_ne_zero y).hasFDerivAt
  have hκ'c : Continuous (fderiv ℝ κ) := hκ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hκ'c.bounded_above_of_compact_support (hκc.fderiv ℝ)
  have hC' (y : V) : ‖fderiv ℝ κ y‖ ≤ C.toNNReal := (hC y).trans (Real.le_coe_toNNReal C)
  have hκL : LipschitzWith C.toNNReal κ := lipschitzWith_of_norm_hasFDerivAt_le hκd hC'
  have hκ'u : UniformContinuous (fderiv ℝ κ) :=
    (hκc.fderiv ℝ).uniformContinuous_of_continuous hκ'c
  have hd (z : X) (hz : z ∈ U) (y : V) :
      HasFDerivAt (fun y ↦ H z (κ y)) ((fderiv ℝ (H z) (κ y)).comp (fderiv ℝ κ y)) y :=
    (h.differentiableAt z hz _ (hκs y)).hasFDerivAt.comp y (hκd y)
  have hmaps : ContinuousOn (fun q : X × V ↦ (q.1, κ q.2)) (U ×ˢ univ) :=
    (continuous_fst.prodMk (hκ.continuous.comp continuous_snd)).continuousOn
  have hmapsTo : MapsTo (fun q : X × V ↦ (q.1, κ q.2)) (U ×ˢ univ) (U ×ˢ s) :=
    fun q hq ↦ ⟨hq.1, hκs q.2⟩
  obtain ⟨K, hK⟩ := h.exists_norm_fderiv_le
  -- The fibre derivative of `H z` read along `κ`, which maps the whole fibre into `s`.
  have hκ2 : Tendsto (fun p : V × V ↦ (κ p.1, κ p.2)) (𝓤 V ⊓ 𝓟 (univ ×ˢ univ))
      (𝓤 V ⊓ 𝓟 (s ×ˢ s)) :=
    tendsto_inf.2 ⟨hκL.uniformContinuous.mono_left inf_le_left,
      tendsto_principal.2 (.of_forall fun p ↦ ⟨hκs p.1, hκs p.2⟩)⟩
  have hA : UniformEquicontinuousOn (fun (z : U) y ↦ fderiv ℝ (H z) (κ y)) univ := fun W hW ↦
    hκ2.eventually (h.uniformEquicontinuousOn_fderiv W hW)
  have hB : UniformEquicontinuousOn (fun (_ : U) ↦ fderiv ℝ κ) univ := fun W hW ↦
    Filter.Eventually.filter_mono inf_le_left ((hκ'u.eventually_mem hW).mono fun _ h _ ↦ h)
  refine ⟨h.continuousOn.comp hmaps hmapsTo, fun z hz y _ ↦ (hd z hz y).differentiableAt,
    ((h.continuousOn_fderiv.comp hmaps hmapsTo).clm_comp
      (hκ'c.comp continuous_snd).continuousOn).congr fun q hq ↦ (hd q.1 hq.1 q.2).fderiv,
    ⟨K * C.toNNReal, fun z hz y _ ↦ ?_⟩, ?_⟩
  · rw [(hd z hz y).fderiv, NNReal.coe_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hK z hz _ (hκs y)) (hC' y) (norm_nonneg _) K.coe_nonneg)
  · exact (hA.clm_comp hB (fun z y _ ↦ hK z z.property _ (hκs y))
      fun _ y _ ↦ hC' y).congr fun z y _ ↦ (hd z z.property y).fderiv.symm

/-- A family uniformly `C¹` on the whole fibre over `U`, and zero over the points outside `U`,
satisfies its bounds over every point of the base: all members are differentiable, with derivatives
that are bounded and uniformly equicontinuous. -/
theorem forall_hasFDerivAt_and_exists_norm_fderiv_le_and_uniformEquicontinuous
    (h : IsUniformlyC1On U univ H) (h0 : ∀ z ∉ U, H z = 0) :
    (∀ z y, HasFDerivAt (H z) (fderiv ℝ (H z) y) y) ∧
      (∃ K : ℝ≥0, ∀ z y, ‖fderiv ℝ (H z) y‖ ≤ K) ∧
        UniformEquicontinuous fun z ↦ fderiv ℝ (H z) := by
  have hd (z : X) (hz : z ∉ U) : fderiv ℝ (H z) = 0 := by rw [h0 z hz, fderiv_zero]
  refine ⟨fun z y ↦ ?_, ?_, ?_⟩
  · by_cases hz : z ∈ U
    · exact (h.differentiableAt z hz y (mem_univ y)).hasFDerivAt
    · simpa [hd z hz, h0 z hz] using hasFDerivAt_zero (𝕜 := ℝ) (F := Y) y
  · obtain ⟨K, hK⟩ := h.exists_norm_fderiv_le
    refine ⟨K, fun z y ↦ ?_⟩
    by_cases hz : z ∈ U
    · exact hK z hz y (mem_univ y)
    · simp [hd z hz]
  · convert UniformEquicontinuous.indicator (F := fun z ↦ fderiv ℝ (H z))
      ((uniformEquicontinuousOn_univ _).1 h.uniformEquicontinuousOn_fderiv) using 1
    funext z
    by_cases hz : z ∈ U <;> simp [hz, hd]

end IsUniformlyC1On

section ContDiff

variable {U : Set X} {s t : Set V} {H : X → V → Y} {m n : ℕ}

/-- The family of maps `H z : V → Y`, for `z ∈ U`, is **uniformly `C^n`** on the set `s` of fibre
points: its fibre derivatives of every order less than `n` form uniformly `C¹` families. Hence the
fibre derivatives of orders `1, …, n` are jointly continuous on `U × s`, and bounded and uniformly
equicontinuous on `s`, uniformly in `z ∈ U`. As for `TauCeti.IsUniformlyC1On`, no bound on `H`
itself is required; for `n = 0` there is no condition. For a single map this is close to
`TauCeti.UniformContDiffOn`, but a family that is unbounded, or only continuous in `z`, is not a
single map into a space of bounded functions. -/
def IsUniformlyContDiffOn (n : ℕ) (U : Set X) (s : Set V) (H : X → V → Y) : Prop :=
  ∀ k < n, IsUniformlyC1On U s fun z ↦ iteratedFDeriv ℝ k (H z)

/-- The defining property of `TauCeti.IsUniformlyContDiffOn`. -/
theorem isUniformlyContDiffOn_iff : IsUniformlyContDiffOn n U s H ↔
    ∀ k < n, IsUniformlyC1On U s fun z ↦ iteratedFDeriv ℝ k (H z) :=
  Iff.rfl

/-- Every family is uniformly `C^0`: the condition is empty. -/
@[simp]
theorem isUniformlyContDiffOn_zero : IsUniformlyContDiffOn 0 U s H :=
  fun _ hk ↦ absurd hk (Nat.not_lt_zero _)

/-- Being uniformly `C^(n+1)` means being uniformly `C¹` with a uniformly `C^n` fibre derivative. -/
theorem isUniformlyContDiffOn_succ_iff : IsUniformlyContDiffOn (n + 1) U s H ↔
    IsUniformlyC1On U s H ∧ IsUniformlyContDiffOn n U s fun z ↦ fderiv ℝ (H z) := by
  simp only [isUniformlyContDiffOn_iff]
  constructor
  · refine fun h ↦ ⟨?_, fun k hk ↦ ?_⟩
    · simpa [iteratedFDeriv_zero_eq_comp] using (h 0 n.succ_pos).continuousLinearMap_comp
        (continuousMultilinearCurryFin0 ℝ V Y : _ →L[ℝ] Y)
    · simpa [iteratedFDeriv_succ_eq_comp_right] using
        (h (k + 1) (Nat.succ_lt_succ hk)).continuousLinearMap_comp
          (Z := V [×k]→L[ℝ] V →L[ℝ] Y)
          (continuousMultilinearCurryRightEquiv' ℝ k V
            Y).toContinuousLinearEquiv.toContinuousLinearMap
  · rintro ⟨h, h'⟩ (_ | k) hk
    · simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using h.continuousLinearMap_comp
        (continuousMultilinearCurryFin0 ℝ V Y).symm.toContinuousLinearEquiv.toContinuousLinearMap
    · have hk' : (fun z ↦ iteratedFDeriv ℝ (k + 1) (H z)) = fun z y ↦
          (continuousMultilinearCurryRightEquiv' ℝ k V Y).symm
            (iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ (H z) y) y) :=
        funext₂ fun _ _ ↦ iteratedFDeriv_succ_eq_comp_right
      rw [hk']
      exact (h' k (Nat.lt_of_succ_lt_succ hk)).continuousLinearMap_comp
        (continuousMultilinearCurryRightEquiv' ℝ k V
          Y).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Uniformly `C^n` for `n = 1` is uniformly `C¹`. -/
@[simp]
theorem isUniformlyContDiffOn_one_iff :
    IsUniformlyContDiffOn 1 U s H ↔ IsUniformlyC1On U s H := by
  rw [← zero_add 1, isUniformlyContDiffOn_succ_iff, and_iff_left]
  simp [isUniformlyContDiffOn_iff]

namespace IsUniformlyContDiffOn

/-- A uniformly `C^n` family is uniformly `C^m` for `m ≤ n`. -/
theorem of_le (h : IsUniformlyContDiffOn n U s H) (hmn : m ≤ n) : IsUniformlyContDiffOn m U s H :=
  fun k hk ↦ h k (hk.trans_le hmn)

/-- A uniformly `C^n` family is uniformly `C¹` when `n ≠ 0`. -/
theorem isUniformlyC1On (h : IsUniformlyContDiffOn n U s H) (hn : n ≠ 0) :
    IsUniformlyC1On U s H :=
  isUniformlyContDiffOn_one_iff.1 (h.of_le (Nat.one_le_iff_ne_zero.2 hn))

/-- Restriction to a smaller set of fibre points. -/
theorem mono (h : IsUniformlyContDiffOn n U s H) (hts : t ⊆ s) : IsUniformlyContDiffOn n U t H :=
  fun k hk ↦ (h k hk).mono hts

/-- A constant family is uniformly `C^n`. -/
theorem const (n : ℕ) (U : Set X) (s : Set V) (y₀ : Y) :
    IsUniformlyContDiffOn n U s fun (_ : X) (_ : V) ↦ y₀ := by
  rintro (_ | k) -
  · simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using IsUniformlyC1On.const U s _
  · simpa only [iteratedFDeriv_const_of_ne k.succ_ne_zero, Pi.zero_def] using
      IsUniformlyC1On.const U s _

/-- The members of a uniformly `C^n` family are `C^n` on the set of fibre points when `n ≠ 0`. -/
theorem contDiffOn (h : IsUniformlyContDiffOn n U s H) (hn : n ≠ 0) {z : X} (hz : z ∈ U) :
    ContDiffOn ℝ n (H z) s := by
  -- The iterated derivatives of `H z` form a Taylor series on `s` up to order `n`.
  refine HasFTaylorSeriesUpToOn.contDiffOn (f' := ftaylorSeries ℝ (H z))
    ⟨fun y _ ↦ by simp [ftaylorSeries], fun m hm y hy ↦ ?_, fun m hm ↦ ?_⟩
  · have he : (ftaylorSeries ℝ (H z) y m.succ).curryLeft =
        fderiv ℝ (iteratedFDeriv ℝ m (H z)) y := by
      ext v w
      simp [ftaylorSeries, fderiv_iteratedFDeriv]
    rw [he]
    exact ((h m (Nat.cast_lt.1 hm)).differentiableAt z hz y hy).hasFDerivAt.hasFDerivWithinAt
  · obtain hm | rfl := (Nat.cast_le.1 hm).lt_or_eq
    · exact fun y hy ↦ ((h m hm).differentiableAt z hz y hy).continuousAt.continuousWithinAt
    · -- The derivative of top order is the fibre derivative of the one before.
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hc : ContinuousOn (fderiv ℝ (iteratedFDeriv ℝ j (H z))) s :=
        (h j j.lt_succ_self).continuousOn_fderiv.comp (by fun_prop : ContinuousOn (Prod.mk z) s)
          fun _ hy ↦ ⟨hz, hy⟩
      simpa only [ftaylorSeries, iteratedFDeriv_succ_eq_comp_left] using
        (LinearIsometryEquiv.continuous _).comp_continuousOn hc

/-- For an open set `s` of fibre points, being uniformly `C^n` depends only on the values of the
family on `U × s`. -/
theorem congr {H' : X → V → Y} (h : IsUniformlyContDiffOn n U s H) (hs : IsOpen s)
    (hH : ∀ z ∈ U, ∀ y ∈ s, H' z y = H z y) : IsUniformlyContDiffOn n U s H' :=
  fun k hk ↦ (h k hk).congr hs fun z hz y hy ↦ (Filter.EventuallyEq.iteratedFDeriv ℝ
    (show H' z =ᶠ[𝓝 y] H z from eventually_of_mem (hs.mem_nhds hy) (hH z hz)) k).eq_of_nhds

/-- On an open set of fibre points, the sum of two uniformly `C^n` families is uniformly `C^n`. -/
theorem add {H' : X → V → Y} (h : IsUniformlyContDiffOn n U s H)
    (h' : IsUniformlyContDiffOn n U s H') (hs : IsOpen s) :
    IsUniformlyContDiffOn n U s fun z y ↦ H z y + H' z y :=
  fun k hk ↦ ((h k hk).add (h' k hk)).congr hs fun _ hz _ hy ↦ fun_iteratedFDeriv_add_apply
    (((h.contDiffOn hk.ne_bot hz).contDiffAt (hs.mem_nhds hy)).of_le (by exact_mod_cast hk.le))
    (((h'.contDiffOn hk.ne_bot hz).contDiffAt (hs.mem_nhds hy)).of_le (by exact_mod_cast hk.le))

/-- A constant multiple of a uniformly `C^n` family is uniformly `C^n`. -/
theorem const_smul (h : IsUniformlyContDiffOn n U s H) (c : ℝ) :
    IsUniformlyContDiffOn n U s fun z y ↦ c • H z y := fun k hk ↦ by
  have hk' : (fun z ↦ iteratedFDeriv ℝ k fun y ↦ c • H z y) =
      fun z y ↦ c • iteratedFDeriv ℝ k (H z) y :=
    funext₂ fun z y ↦ iteratedFDeriv_fun_const_smul_apply (H z) c y k
  rw [hk']
  exact (h k hk).const_smul c

/-- On an open set of fibre points, a finite sum of uniformly `C^n` families is uniformly `C^n`. -/
theorem sum {ι : Type*} {t : Finset ι} {H : ι → X → V → Y}
    (h : ∀ i ∈ t, IsUniformlyContDiffOn n U s (H i)) (hs : IsOpen s) :
    IsUniformlyContDiffOn n U s fun z y ↦ ∑ i ∈ t, H i z y := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const n U s (0 : Y)
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (t.mem_insert_self i)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) hs

/-- On an open set of fibre points, composing a uniformly `C^n` family with a fixed continuous
linear map gives a uniformly `C^n` family. -/
theorem continuousLinearMap_comp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (h : IsUniformlyContDiffOn n U s H) (hs : IsOpen s) (L : Y →L[ℝ] Z) :
    IsUniformlyContDiffOn n U s fun z y ↦ L (H z y) :=
  fun k hk ↦ ((h k hk).continuousLinearMap_comp
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ V) Y Z L)).congr hs
      fun _ hz _ hy ↦ L.iteratedFDeriv_comp_left
        ((h.contDiffOn hk.ne_bot hz).contDiffAt (hs.mem_nhds hy)) (by exact_mod_cast hk.le)

/-- **A weighted `C^n` family with compact support in the base is uniformly `C^n` on smaller
balls.** If `H` is jointly `C^n` on `U × B(0, r)`, vanishes off a compact subset `K` of the open set
`U`, and the weight `w` is continuous on `U`, then `(z, y) ↦ w z • H z y` is uniformly `C^n` on
`B(0, r')` for `r' < r`. The weight need not be differentiable. -/
theorem smul_of_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ V] {U K : Set X} {H : X → V → Y} {w : X → ℝ} {r r' : ℝ} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hr : r' < r) (hw : ContinuousOn w U)
    (hH : ContDiffOn ℝ n (uncurry H) (U ×ˢ ball 0 r))
    (h0 : ∀ z ∉ K, ∀ y ∈ ball (0 : V) r, H z y = 0) :
    IsUniformlyContDiffOn n U (ball 0 r') fun z y ↦ w z • H z y := by
  intro k hk
  have hopen : IsOpen (U ×ˢ ball (0 : V) r) := hU.prod isOpen_ball
  -- The fibre derivative of order `k < n` is jointly `C¹` and has the same support in the base.
  have hHk : ContDiffOn ℝ 1 (uncurry fun z ↦ iteratedFDeriv ℝ k (H z)) (U ×ˢ ball 0 r) :=
    fun q hq ↦ ((hH.contDiffAt (hopen.mem_nhds hq)).iteratedFDeriv_snd (f := H) (m := 1) (i := k)
      (by exact_mod_cast (by omega : 1 + k ≤ n))).contDiffWithinAt
  refine (IsUniformlyC1On.smul_of_contDiffOn hU hK hKU hr hw hHk fun z hz y hy ↦ ?_).congr
    isOpen_ball fun z hz y hy ↦ ?_
  · have hev : H z =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with y' hy' using h0 z hz y' hy'
    simp [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  · refine iteratedFDeriv_const_smul_apply' (ContDiffAt.of_le (n := n) ?_ (by exact_mod_cast hk.le))
    exact (hH.contDiffAt (hopen.mem_nhds ⟨hz, ball_subset_ball hr.le hy⟩)).comp y
      (contDiffAt_const.prodMk contDiffAt_id)

/-- **Bounded fibre derivatives make a smooth family uniformly `C^n`.** If `H` is jointly `C^(n+1)`
on `U × s`, for an open set `U` and an open convex set `s` of fibre points, and its fibre
derivatives of the orders `1, …, n + 1` are bounded on `U × s`, then `H` is uniformly `C^n` on `s`:
the bound on the derivative of order `n + 1` makes the derivatives of order `n` uniformly
equicontinuous. -/
theorem of_norm_iteratedFDeriv_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {U : Set X} {s : Set V} {H : X → V → Y} {n : ℕ} (hU : IsOpen U)
    (hs : IsOpen s) (hsc : Convex ℝ s) (hH : ContDiffOn ℝ (n + 1) (uncurry H) (U ×ˢ s))
    (hb : ∀ k, 1 ≤ k → k ≤ n + 1 → ∃ C, ∀ z ∈ U, ∀ y ∈ s, ‖iteratedFDeriv ℝ k (H z) y‖ ≤ C) :
    IsUniformlyContDiffOn n U s H := by
  intro k hk
  have hopen : IsOpen (U ×ˢ s) := hU.prod hs
  -- The fibre derivative of order `j ≤ k + 1` is jointly `C¹`.
  have hj (j : ℕ) (hj : j ≤ k + 1) (q : X × V) (hq : q ∈ U ×ˢ s) :
      ContDiffAt ℝ 1 (uncurry fun z ↦ iteratedFDeriv ℝ j (H z)) q :=
    (hH.contDiffAt (hopen.mem_nhds hq)).iteratedFDeriv_snd (f := H) (m := 1) (i := j)
      (by exact_mod_cast (by omega : 1 + j ≤ n + 1))
  have hd (j : ℕ) (hj' : j ≤ k + 1) (z : X) (hz : z ∈ U) (y : V) (hy : y ∈ s) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ j (H z)) y :=
    ((hj j hj' (z, y) ⟨hz, hy⟩).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  obtain ⟨C₁, hC₁⟩ := hb (k + 1) (by omega) (by omega)
  obtain ⟨C₂, hC₂⟩ := hb (k + 2) (by omega) (by omega)
  refine ⟨fun q hq ↦ (hj k k.le_succ q hq).continuousAt.continuousWithinAt,
    hd k k.le_succ, fun q hq ↦ ?_, ⟨C₁.toNNReal, fun z hz y hy ↦ ?_⟩, ?_⟩
  · exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ V)
      Y).continuous.continuousAt.comp (hj (k + 1) le_rfl q hq).continuousAt).continuousWithinAt
  · rw [norm_fderiv_iteratedFDeriv]
    exact (hC₁ z hz y hy).trans (Real.le_coe_toNNReal C₁)
  · refine LipschitzOnWith.uniformEquicontinuousOn _ C₂.toNNReal fun z ↦ ?_
    have h := hsc.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (hd (k + 1) le_rfl z z.property)
      (C := C₂.toNNReal) fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv]
        exact (hC₂ z z.property y hy).trans (Real.le_coe_toNNReal C₂)
    rw [fderiv_iteratedFDeriv]
    simpa using (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ V)
      Y).isometry.lipschitzWith.comp_lipschitzOnWith h

end IsUniformlyContDiffOn

end ContDiff

end TauCeti
