/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LoopMultiplication
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.Fourier
import TauCeti.Analysis.Sobolev.Cylinder.Density
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.Topology.Instances.AddCircle.Coe

/-!
# Slicing commutes with multiplication by a path of loops

Let `F` be a finite-dimensional complex inner product space and `S : ℝ → C(S¹, F →L[ℝ] F)` a
continuous bounded path of loops of real-linear maps, such as the zeroth-order coefficients
`S(s, t)` of a linear Cauchy–Riemann operator `∂s + i (∂t - S(s, t))` on the cylinder. Slicing a
section of the cylinder into the path `s ↦ f(s, ·)` of its slices, each read in `H⁰(S¹, F)` through
its Fourier coefficients (`TauCeti.CylinderSobolev.sliceLpₗᵢ`), carries the pointwise product
`(s, t) ↦ S(s, t) f(s, t)` to the path `s ↦ S(s) f(s, ·)`, where the loop `S(s)` acts on the whole
of `H⁰(S¹, F)` by `TauCeti.CircleSobolev.mulLoopL2`
(`TauCeti.CylinderSobolev.ae_sliceLpₗᵢ_eq_mulLoopL2`).

This is the zeroth-order part of the identification of a Cauchy–Riemann operator on the cylinder
with a trajectory operator `u ↦ (ι ∘ u)' + A(s) u` on paths of loops; the first-order parts are
`TauCeti.CylinderSobolev.ae_derivative_prev_sliceH1L` and
`TauCeti.CylinderSobolev.ae_weakFDeriv_sliceH1L_apply_one`.

Both sides are bounded real-linear in the section, so it suffices to compare them on the dense
classes of test sections (`TauCeti.CylinderSobolev.dense_testSectionLp`). The slices of a
continuous section of period one in `t` are the classes of continuous loops, since the Fourier
coefficients of the slices (`TauCeti.CylinderSobolev.ae_coeff_sliceLpₗᵢ`) are those of the loops,
and on classes of continuous loops `mulLoopL2` is pointwise multiplication
(`TauCeti.CircleSobolev.mulLoopL2_ofContinuousMap`).

## Main results

* `TauCeti.CylinderSobolev.ae_sliceLpₗᵢ_eq_mulLoopL2`: the slices of the product `S(s, t) f(s, t)`
  are the products of the loops `S(s)` with the slices of `f`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operator `∂s + J ∂t + S` on the cylinder as the operator
  `d/ds + A(s)` on paths of loops.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open ContinuousMap (applyContinuousLinearMap applyContinuousLinearMap_apply)
open TauCeti.StripSobolev (stripMeasure stripMeasure_eq_prod)
open scoped ENNReal

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F]

/-- The loop `t ↦ g (s, t)` of a continuous map `g` of period one in `t`. -/
private def sliceLoop {g : ℝ × ℝ → F} (hg : Continuous g) (hp : ∀ s t, g (s, t + 1) = g (s, t))
    (s : ℝ) : C(AddCircle (1 : ℝ), F) :=
  ⟨(show Function.Periodic (fun t ↦ g (s, t)) 1 from hp s).lift,
    continuous_coinduced_dom.2 (hg.comp (continuous_const.prodMk continuous_id))⟩

/-- The loop `t ↦ g (s, t)` takes the value `g (s, t)` at the class of `t`. -/
private theorem sliceLoop_coe {g : ℝ × ℝ → F} (hg : Continuous g)
    (hp : ∀ s t, g (s, t + 1) = g (s, t)) (s t : ℝ) :
    sliceLoop hg hp s (t : AddCircle (1 : ℝ)) = g (s, t) :=
  (show Function.Periodic (fun t ↦ g (s, t)) 1 from hp s).lift_coe t

variable [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- A finite-dimensional complex space is complete, as slicing needs. -/
local instance instCompleteSpaceSliceLoopMultiplication : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

/-- **Slices of a continuous section.** If `f ∈ L²(ℝ × S¹, F)` is represented by a continuous map
`g` of period one in `t`, then for almost every `s` the slice of `f` at `s` is the class in
`H⁰(S¹, F)` of the continuous loop `t ↦ g (s, t)`. -/
private theorem ae_sliceLpₗᵢ_eq_ofContinuousMap {f : Lp F 2 stripMeasure} {g : ℝ × ℝ → F}
    (hfg : f =ᵐ[stripMeasure] g) (hg : Continuous g) (hp : ∀ s t, g (s, t + 1) = g (s, t)) :
    ∀ᵐ s, sliceLpₗᵢ f s = CircleSobolev.ofContinuousMap 1 (sliceLoop hg hp s) := by
  have hprod : ∀ᵐ z ∂(volume.prod (volume.restrict (Icc (0 : ℝ) 1))), f z = g z := by
    rw [← stripMeasure_eq_prod]
    exact hfg
  filter_upwards [ae_coeff_sliceLpₗᵢ f, Measure.ae_ae_of_ae_prod hprod] with s hs hsg
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rw [hs n, CircleSobolev.coeff_ofContinuousMap, AddCircle.fourierCoeff_eq_intervalIntegral _ n 0,
    zero_add, div_one, one_smul]
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hsg
  filter_upwards [hsg] with t ht htI
  rw [uIoc_of_le zero_le_one] at htI
  rw [ht (Ioc_subset_Icc_self htI), sliceLoop_coe]

/-- **Slicing commutes with multiplication by a path of loops.** Let `S` be a continuous bounded
path of loops of real-linear maps of `F`, and let `g ∈ L²(ℝ × S¹, F)` be the product
`(s, t) ↦ S(s, t) f(s, t)` of a section `f ∈ L²(ℝ × S¹, F)`. Then for almost every `s` the slice
of `g` at `s` is the loop `S(s)` applied to the slice of `f` at `s`, on `H⁰(S¹, F)`. -/
theorem ae_sliceLpₗᵢ_eq_mulLoopL2 {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS : Continuous S)
    (hSb : ∃ K, ∀ s t, ‖S s t‖ ≤ K) {f g : Lp F 2 stripMeasure}
    (hg : g =ᵐ[stripMeasure] fun z ↦ S z.1 z.2 (f z)) :
    ∀ᵐ s, sliceLpₗᵢ g s = CircleSobolev.mulLoopL2 1 (S s) (sliceLpₗᵢ f s) := by
  obtain ⟨K, hK⟩ := hSb
  have hSc : Continuous fun z : ℝ × ℝ ↦ S z.1 z.2 := AddCircle.continuous_uncurry_apply_coe hS
  -- The two multiplication operators, on `L²(ℝ × S¹, F)` and on `L²(ℝ, H⁰(S¹, F))`.
  have hC : MemLp (fun z : ℝ × ℝ ↦ S z.1 z.2) ∞ stripMeasure :=
    memLp_top_of_bound hSc.aestronglyMeasurable K
      (ae_of_all _ fun z ↦ hK z.1 z.2)
  have hm : MemLp (fun s ↦ CircleSobolev.mulLoopL2 1 (S s)) ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound ((CircleSobolev.continuous_mulLoopL2 1).comp hS).aestronglyMeasurable K
      (ae_of_all _ fun s ↦ ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hK 0 0))
        (CircleSobolev.norm_mulLoopL2_apply_le 1 (hK s)))
  set Mc := Lp.operatorMultiplication 2 (hC.toLp _)
  set Ms := Lp.operatorMultiplication 2 (hm.toLp _)
  have hMc (f : Lp F 2 stripMeasure) : Mc f =ᵐ[stripMeasure] fun z ↦ S z.1 z.2 (f z) := by
    filter_upwards [Lp.operatorMultiplication_ae (hC.toLp _) f, hC.coeFn_toLp] with z h₁ h₂
    rw [h₁, h₂]
  -- The identity on the dense classes of test sections, whose slices are continuous loops.
  have key (f : Lp F 2 stripMeasure) : sliceLpₗᵢ (Mc f) = Ms (sliceLpₗᵢ f) := by
    refine dense_testSectionLp.induction (P := fun f ↦ sliceLpₗᵢ (Mc f) = Ms (sliceLpₗᵢ f))
      (fun η hη ↦ ?_) (isClosed_eq (sliceLpₗᵢ.continuous.comp Mc.continuous)
        (Ms.continuous.comp sliceLpₗᵢ.continuous)) f
    obtain ⟨ξ, hξ, hηξ⟩ := mem_testSectionLp_iff.1 hη
    obtain ⟨hξ2, hξp, -⟩ := mem_testSection_iff.1 hξ
    have hξc : Continuous ξ := hξ2.continuous
    have hgc : Continuous fun z : ℝ × ℝ ↦ S z.1 z.2 (ξ z) := hSc.clm_apply hξc
    have hgp (s t : ℝ) : S (s, t + 1).1 ((s, t + 1).2 : AddCircle (1 : ℝ)) (ξ (s, t + 1)) =
        S (s, t).1 ((s, t).2 : AddCircle (1 : ℝ)) (ξ (s, t)) := by
      simp [hξp]
    refine Lp.ext ?_
    have hηg : Mc η =ᵐ[stripMeasure] fun z ↦ S z.1 z.2 (ξ z) :=
      (hMc η).trans (hηξ.mono fun z hz ↦ by simp only [hz])
    filter_upwards [ae_sliceLpₗᵢ_eq_ofContinuousMap hηg hgc hgp,
      ae_sliceLpₗᵢ_eq_ofContinuousMap hηξ hξc hξp,
      Lp.operatorMultiplication_ae (hm.toLp _) (sliceLpₗᵢ η), hm.coeFn_toLp] with s h₁ h₂ h₃ h₄
    rw [h₁, h₃, h₄, h₂, CircleSobolev.mulLoopL2_ofContinuousMap]
    congr 1
    ext x
    induction x using QuotientAddGroup.induction_on with | H t => ?_
    simpa [applyContinuousLinearMap_apply] using
      (sliceLoop_coe hgc hgp s t).trans (by rw [← sliceLoop_coe hξc hξp s t])
  have hgf : g = Mc f := Lp.ext (hg.trans (hMc f).symm)
  filter_upwards [Lp.operatorMultiplication_ae (hm.toLp _) (sliceLpₗᵢ f), hm.coeFn_toLp]
    with s h₁ h₂
  rw [hgf, key, h₁, h₂]

end TauCeti.CylinderSobolev
