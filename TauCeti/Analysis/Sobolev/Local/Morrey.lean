/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Morrey
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical

/-!
# Morrey's embedding for local Sobolev maps on planar domains

Let `Ω ⊆ ℂ` be open, let `F` be a real normed space and let `2 < p ≤ ∞`.
This file proves that a map `u ∈ W^{1,p}_loc(Ω, F)`, in the sense of `TauCeti.MemWkpLoc p Ω 1`,
has a representative that is continuous on `Ω` and Hölder continuous with exponent
`α = 1 - 2 / p` on compact subsets of `Ω`, with the local Morrey inequality

`‖u*(x) - u*(y)‖ ≤ C ‖Du‖_{Lᵖ(B(x, 2|x - y|))} |x - y|^α` whenever `closedBall x (2|x - y|) ⊆ Ω`.

The representative is the precise representative `u*` of `u`, the limit of its averages over
shrinking balls; it agrees with `u` almost everywhere on `Ω`. The statements here fix the codomain
`F` first, so their constant `C` depends on `p` and `F`; it is taken from the Banach-valued
estimates, whose constant depends on `p` alone. At the endpoint `p = ∞` the exponent is `1` and
`u*` is Lipschitz on compact subsets. Applied to the weak derivative, this shows that a continuous
map in `W^{2,p}_loc` is `C¹`.

These are the planar cases, through `TauCeti.memWkpLoc_one_iff_memW1pLoc`, of the estimates for
domains of any finite dimension and Banach targets in
`TauCeti.Analysis.Sobolev.Local.FirstOrder.Morrey`. Only the results on `W^{2,p}_loc` assume
that `F` is finite-dimensional.

## Main declarations

* `TauCeti.MemWkpLoc.continuousOn_preciseRepresentative`: the precise representative is continuous
  on `Ω`.
* `TauCeti.MemWkpLoc.exists_dist_preciseRepresentative_le`: the local Morrey inequality.
* `TauCeti.MemWkpLoc.exists_norm_preciseRepresentative_le`: the local Morrey sup bound
  `‖u*(x)‖ ≤ C (r^{-2/p} ‖u‖_{Lᵖ(B(x, r))} + r^α ‖Du‖_{Lᵖ(B(x, r))})`.
* `TauCeti.MemWkpLoc.eqOn_preciseRepresentative_sub`: precise representatives of members of
  `MemWkpLoc p Ω 1` subtract on `Ω`.
* `TauCeti.MemWkpLoc.exists_holderOnWith_preciseRepresentative_of_isCompact`: Hölder continuity
  with exponent `1 - 2 / p` on compact subsets of `Ω`.
* `TauCeti.MemWkpLoc.exists_lipschitzOnWith_preciseRepresentative_of_isCompact`: the endpoint
  `p = ∞`.
* `TauCeti.not_memWkpLoc_two_top_of_not_isBoundedUnder`: a `C¹` map whose classical second
  derivative is unbounded near a point of `Ω` is not in `W^{2,∞}_loc`.
* `TauCeti.MemWkpLoc.contDiffOn_one_of_continuousOn`: a continuous member of `W^{2,p}_loc` is `C¹`
  on `Ω`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 (Morrey's embedding for local Sobolev spaces).
* L. C. Evans, *Partial Differential Equations*, §5.6.2, Theorem 4.
-/

public section

noncomputable section

open Filter Metric Set MeasureTheory Module TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

section Planar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {Ω : Opens ℂ}
  {u : ℂ → F}

/-- The dimension of `ℂ` over `ℝ`, as an extended real exponent, is `2`. -/
private theorem finrank_real_complex_lt (hp : 2 < p) : (finrank ℝ ℂ : ℝ≥0∞) < p := by
  rwa [Complex.finrank_real_complex, Nat.cast_ofNat]

/-- **Continuity of `W^{1,p}_loc` maps for `p > 2`.** The precise representative of
`u ∈ MemWkpLoc p Ω 1`, which agrees with `u` almost everywhere on `Ω`
(`TauCeti.MemLpLoc.ae_eq_preciseRepresentative`), is continuous on `Ω`. -/
theorem MemWkpLoc.continuousOn_preciseRepresentative (hp : 2 < p) (hu : MemWkpLoc p Ω 1 u) :
    ContinuousOn (preciseRepresentative volume u) Ω :=
  (memWkpLoc_one_iff_memW1pLoc.1 hu).continuousOn_preciseRepresentative
    (finrank_real_complex_lt hp)

/-- For `p > 2`, on `Ω` the precise representative of a difference of members of
`MemWkpLoc p Ω 1` is the difference of their precise representatives, both being continuous
there. -/
theorem MemWkpLoc.eqOn_preciseRepresentative_sub (hp : 2 < p) {f g : ℂ → F}
    (hf : MemWkpLoc p Ω 1 f) (hg : MemWkpLoc p Ω 1 g) :
    EqOn (preciseRepresentative volume (f - g))
      (preciseRepresentative volume f - preciseRepresentative volume g) Ω :=
  (memWkpLoc_one_iff_memW1pLoc.1 hf).eqOn_preciseRepresentative_sub (finrank_real_complex_lt hp)
    (memWkpLoc_one_iff_memW1pLoc.1 hg)

/-- **The local Morrey inequality for `W^{1,p}_loc` maps.** Let `2 < p ≤ ∞` and `α = 1 - 2 / p`.
There is a constant `C > 0`, depending only on `p` and `F`, such that the following holds. Let
`u ∈ MemWkpLoc p Ω 1` with weak derivative `D` on `Ω`, and let `x, y` be points with
`closedBall x (2 |x - y|) ⊆ Ω`. Then the precise representative `u*` of `u` satisfies

`‖u*(x) - u*(y)‖ ≤ C ‖D‖_{Lᵖ(B(x, 2 |x - y|))} |x - y|^α`. -/
theorem MemWkpLoc.exists_dist_preciseRepresentative_le (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens ℂ} {u : ℂ → F} {D : ℂ → ℂ →L[ℝ] F}, MemWkpLoc p Ω 1 u →
      HasWeakFDerivOn volume Ω u D → ∀ {x y : ℂ}, closedBall x (2 * dist x y) ⊆ Ω →
        dist (preciseRepresentative volume u x) (preciseRepresentative volume u y) ≤
          C * (eLpNorm D p (volume.restrict (ball x (2 * dist x y)))).toReal *
            dist x y ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by
  obtain ⟨C, hC, hdist⟩ := HasWeakFDerivOn.exists_dist_preciseRepresentative_le
    (μ := (volume : Measure ℂ)) (finrank_real_complex_lt hp)
  refine ⟨C, hC, fun {Ω u D} hu hD x y hxy => ?_⟩
  simpa only [Complex.finrank_real_complex, Nat.cast_ofNat] using
    hdist hD (hu.memLpLoc_of_hasWeakFDerivOn hD) hxy

/-- **The local Morrey sup bound.** Let `2 < p ≤ ∞` and `α = 1 - 2 / p`. There is a constant
`C > 0`, depending only on `p` and `F`, such that the following holds. Let `u ∈ MemWkpLoc p Ω 1`
with weak derivative `D` on `Ω`, let `r > 0` and let `x` be a point with `closedBall x r ⊆ Ω`. Then
the precise representative `u*` of `u` satisfies

`‖u*(x)‖ ≤ C (r^{-2/p} ‖u‖_{Lᵖ(B(x, r))} + r^α ‖D‖_{Lᵖ(B(x, r))})`.

This is the planar case of `TauCeti.HasWeakFDerivOn.exists_enorm_preciseRepresentative_le`. -/
theorem MemWkpLoc.exists_norm_preciseRepresentative_le (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens ℂ} {u : ℂ → F} {D : ℂ → ℂ →L[ℝ] F}, MemWkpLoc p Ω 1 u →
      HasWeakFDerivOn volume Ω u D → ∀ {x : ℂ} {r : ℝ}, 0 < r → closedBall x r ⊆ Ω →
        ‖preciseRepresentative volume u x‖ ≤
          C * (r ^ (-(2 / p.toReal)) * (eLpNorm u p (volume.restrict (ball x r))).toReal +
            r ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) *
              (eLpNorm D p (volume.restrict (ball x r))).toReal) := by
  obtain ⟨C, hC, hsup⟩ := HasWeakFDerivOn.exists_enorm_preciseRepresentative_le
    (μ := (volume : Measure ℂ)) (finrank_real_complex_lt hp)
  refine ⟨C, hC, fun {Ω u D} hu hD x r hr hxr => ?_⟩
  have hfin : ∀ {G : Type _} [NormedAddCommGroup G] {g : ℂ → G}, MemLpLoc p Ω g →
      eLpNorm g p (volume.restrict (ball x r)) ≠ ∞ := fun hg =>
    ((memLpLoc_iff.1 hg _ hxr (isCompact_closedBall _ _)).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)).eLpNorm_ne_top
  have hU := hfin hu.memLpLoc
  have hD' := hfin (hu.memLpLoc_of_hasWeakFDerivOn hD)
  have h := ENNReal.toReal_mono (by finiteness) (hsup hD hr (ball_subset_closedBall.trans hxr))
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at h
  simpa only [Complex.finrank_real_complex, Nat.cast_ofNat] using h

/-- **Morrey's embedding for `W^{1,p}_loc` maps on compact sets.** If `2 < p ≤ ∞`, the precise
representative of `u ∈ MemWkpLoc p Ω 1` is Hölder continuous with exponent `1 - 2 / p` on every
compact subset of `Ω`. -/
theorem MemWkpLoc.exists_holderOnWith_preciseRepresentative_of_isCompact (hp : 2 < p)
    (hu : MemWkpLoc p Ω 1 u) {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - 2 / p).toNNReal
      (preciseRepresentative volume u) K := by
  simpa only [Complex.finrank_real_complex, Nat.cast_ofNat] using
    (memWkpLoc_one_iff_memW1pLoc.1 hu).exists_holderOnWith_preciseRepresentative_of_isCompact
      (finrank_real_complex_lt hp) hK hKΩ

/-- **`W^{1,∞}_loc` maps are locally Lipschitz.** At the endpoint `p = ∞` the Morrey exponent
`1 - 2 / p` is `1`: the precise representative of `u ∈ MemWkpLoc ∞ Ω 1` is Lipschitz on every
compact subset of `Ω`. -/
theorem MemWkpLoc.exists_lipschitzOnWith_preciseRepresentative_of_isCompact
    (hu : MemWkpLoc ∞ Ω 1 u) {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ≥0, LipschitzOnWith C (preciseRepresentative volume u) K :=
  (memWkpLoc_one_iff_memW1pLoc.1 hu).exists_lipschitzOnWith_preciseRepresentative_of_isCompact
    hK hKΩ

variable [FiniteDimensional ℝ F]

/-- **Unbounded second derivatives rule out `W^{2,∞}_loc`.** A map that is `C¹` on an open set
`Ω` and whose classical second derivative is unbounded near a point `z₀ ∈ Ω` is not in
`W^{2,∞}_loc` on `Ω`: its derivative would be in `W^{1,∞}_loc`, hence Lipschitz near `z₀`. -/
theorem not_memWkpLoc_two_top_of_not_isBoundedUnder {z₀ : ℂ} (hu : ContDiffOn ℝ 1 u Ω)
    (hz₀ : z₀ ∈ Ω)
    (hunb : ¬ IsBoundedUnder (· ≤ ·) (𝓝[≠] z₀) fun z ↦ ‖fderiv ℝ (fderiv ℝ u) z‖) :
    ¬ MemWkpLoc ∞ Ω 2 u := by
  intro h
  have hloc : LocallyIntegrableOn (fderiv ℝ u) Ω volume :=
    (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn
      Ω.isOpen.measurableSet
  obtain ⟨D, hD, hDk⟩ := h.exists_weakFDeriv_of_isOpen
  have hdu : MemWkpLoc ∞ Ω 1 (fderiv ℝ u) := hDk.congr_ae (hD.ae_eq_fderiv hloc
    fun z hz ↦ (hu.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hz))
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen z₀ hz₀
  have hK : closedBall z₀ (r / 2) ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrΩ
  obtain ⟨C, hC⟩ := hdu.exists_lipschitzOnWith_preciseRepresentative_of_isCompact
    (isCompact_closedBall z₀ (r / 2)) hK
  have heq : EqOn (preciseRepresentative volume (fderiv ℝ u)) (fderiv ℝ u) (ball z₀ (r / 2)) :=
    eqOn_preciseRepresentative_of_continuousOn isOpen_ball
      (hloc.mono_set (ball_subset_closedBall.trans hK)) EventuallyEq.rfl
      ((hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).mono
        (ball_subset_closedBall.trans hK))
  have hlip : LipschitzOnWith C (fderiv ℝ u) (ball z₀ (r / 2)) := fun x hx y hy ↦ by
    rw [← heq hx, ← heq hy]
    exact hC (ball_subset_closedBall hx) (ball_subset_closedBall hy)
  refine hunb (isBoundedUnder_of_eventually_le (a := (C : ℝ)) ?_)
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z₀ (half_pos hr))] with z hz
  exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hz) hlip

/-- **Continuous `W^{2,p}_loc` maps are `C¹` for `p > 2`.** The weak derivative of
`u ∈ MemWkpLoc p Ω 2` is in `W^{1,p}_loc`, so it agrees almost everywhere with its continuous
precise representative, which is then a continuous weak derivative of `u`. If `u` itself is
continuous on `Ω`, it is therefore `C¹` there. -/
theorem MemWkpLoc.contDiffOn_one_of_continuousOn (hp : 2 < p) (hv : MemWkpLoc p Ω 2 u)
    (hc : ContinuousOn u Ω) : ContDiffOn ℝ 1 u Ω := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨D, hD, hD1⟩ := hv.exists_weakFDeriv_of_isOpen
  have hD' := hD.congr_ae_deriv (hD1.memLpLoc.ae_eq_preciseRepresentative (one_le_two.trans hp.le))
  simpa using hD'.contDiffOn_succ hc (n := 0)
    (contDiffOn_zero.2 (hD1.continuousOn_preciseRepresentative hp))

end Planar

end TauCeti
