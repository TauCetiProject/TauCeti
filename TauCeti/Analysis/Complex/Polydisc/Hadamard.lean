/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Complex.Polydisc.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ParametricIntegral.Segment
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Global holomorphic Hadamard division on star-convex sets and polydiscs

Let `s` be a subset of a finite-dimensional complex normed space `E` that is star-convex with
respect to `a`, and let `f : E → F` be analytic on a neighbourhood of `s` with values in a complete
complex normed space. Averaging the Fréchet derivative along segments from `a`,

`G z = ∫ τ in 0..1, fderiv ℂ f (a + τ • (z - a))`,

produces an operator-valued map `G : E → E →L[ℂ] F` that is analytic on a neighbourhood of `s`,
evaluates at `a` to `fderiv ℂ f a`, and satisfies `f z - f a = G z (z - a)` for every `z ∈ s`
(`StarConvex.exists_analyticOnNhd_sub_eq`). Neither openness nor nonemptiness of `s` is required.
This globalizes the germ-level factorization `AnalyticAt.exists_analyticAt_eventually_sub_eq` in
`TauCeti.Analysis.Analytic.Hadamard`.

Expanding `z - a` along a finite basis `b` of `E` expresses `f z - f a` as a linear combination of
the affine coordinate differences `b.coord j z - b.coord j a` with analytic coefficients whose
values at `a` are the directional derivatives `fderiv ℂ f a (b j)`
(`Module.Basis.exists_analyticOnNhd_sub_eq_sum`,
`Module.Basis.exists_analyticOnNhd_univ_sub_eq_sum`). On coordinate space `ι → ℂ` this specializes
to star-convex sets (`StarConvex.exists_analyticOnNhd_sub_eq_sum`) and to open polydiscs
(`TauCeti.exists_analyticOnNhd_polydisc_sub_eq_sum`), with no positivity restriction on the radii.

## Main results

* `StarConvex.exists_analyticOnNhd_sub_eq`: global operator-valued holomorphic Hadamard division on
  any star-convex subset of a finite-dimensional complex normed space.
* `Module.Basis.exists_analyticOnNhd_sub_eq_sum_smul`,
  `Module.Basis.exists_analyticOnNhd_sub_eq_sum`,
  `Module.Basis.exists_analyticOnNhd_univ_sub_eq_sum`: coordinate expansion along a finite basis on
  a star-convex set and on the whole space.
* `StarConvex.exists_analyticOnNhd_sub_eq_sum`: coordinate holomorphic Hadamard division on a
  star-convex subset of `ι → ℂ`.
* `TauCeti.starConvex_polydisc`, `TauCeti.exists_analyticOnNhd_polydisc_sub_eq_sum`: coordinate
  holomorphic Hadamard division on `TauCeti.polydisc a r`.

## References

* Olivier Benoist, *Stein spaces and morphisms to projective spaces*, Theorem 3.1.
* Hans Grauert and Reinhold Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften 236, Springer, 1979, Chapter V, §7.
* Lars Hörmander, *An Introduction to Complex Analysis in Several Variables*, §2.2.
-/

public section

noncomputable section

open AffineMap Filter MeasureTheory Metric Set
open scoped Topology unitInterval

namespace StarConvex

/-- **Holomorphic Hadamard lemma on a star-convex set.** Let `s` be a subset of a
finite-dimensional complex normed space `E` that is star-convex with respect to `a`, and let
`f : E → F` be analytic on a neighbourhood of `s` with values in a complete complex normed space.
Then there exists `G : E → E →L[ℂ] F`, analytic on a neighbourhood of `s` with
`G a = fderiv ℂ f a`, such that `f z - f a = G z (z - a)` for every `z ∈ s`. Neither openness nor
nonemptiness of `s` is required. -/
theorem exists_analyticOnNhd_sub_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {s : Set E} {a : E} (hs : StarConvex ℝ a s) {f : E → F} (hf : AnalyticOnNhd ℂ f s) :
    ∃ G : E → E →L[ℂ] F, AnalyticOnNhd ℂ G s ∧ G a = fderiv ℂ f a ∧
      ∀ z ∈ s, f z - f a = G z (z - a) := by
  have : IsScalarTower ℝ ℂ E := ⟨fun r z v ↦ by
    let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
    simpa [L] using map_real_smul L.toAddMonoidHom L.continuous r z⟩
  let : NormedSpace ℝ F := .restrictScalars ℝ ℂ F
  have : IsScalarTower ℝ ℂ F := .restrictScalars ℝ ℂ F
  have : SMulCommClass ℂ ℝ F := SMulCommClass.symm ℝ ℂ F
  set G : E → E →L[ℂ] F := fun z ↦ ∫ τ in (0 : ℝ)..1, fderiv ℂ f (lineMap a z τ)
  have hline (z : E) (τ : ℝ) : lineMap a z τ = a + (τ : ℂ) • (z - a) := by
    rw [lineMap_apply_module', add_comm, ← algebraMap_smul ℂ τ (z - a)]
    rfl
  refine ⟨G, fun z hz ↦ ?_, by simp [G], fun z hz ↦ ?_⟩
  · have hEq : G = fun q ↦
        ∫ t : I, (1 : ℂ) • fderiv ℂ f (a + ((t : ℝ) : ℂ) • (q - a)) := by
      ext1 q
      simp only [G, one_smul, ← hline]
      exact TauCeti.intervalIntegral_eq_integral_unitInterval _
    rw [hEq]
    refine TauCeti.analyticAt_integral_smul (μ := volume)
      (f := fun p : E × ℂ ↦ fderiv ℂ f (a + p.2 • (p.1 - a)))
      (φ := fun t : I ↦ ((t : ℝ) : ℂ)) (g := fun _ : I ↦ (1 : ℂ))
      (K := Complex.ofReal '' Icc (0 : ℝ) 1)
      (isCompact_Icc.image Complex.continuous_ofReal)
      (Complex.continuous_ofReal.comp continuous_subtypeVal)
      (fun t : I ↦ ⟨(t : ℝ), t.property, rfl⟩)
      (fun y hy ↦ ?_) (integrable_const _)
    rcases hy with ⟨τ, hτ, rfl⟩
    have hmem : a + (τ : ℂ) • (z - a) ∈ s := by
      rw [← hline]
      exact hs.segment_subset hz (lineMap_mem_segment ℝ a z hτ)
    exact ((hf _ hmem).fderiv).comp_of_eq (f := fun p : E × ℂ ↦ a + p.2 • (p.1 - a))
      (analyticAt_const.add (analyticAt_snd.smul (analyticAt_fst.sub analyticAt_const))) rfl
  · have hseg (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : lineMap a z τ ∈ s :=
      hs.segment_subset hz (lineMap_mem_segment ℝ a z hτ)
    have hcont : ContinuousOn (fun τ : ℝ ↦ fderiv ℂ f (lineMap a z τ)) (Icc 0 1) :=
      fun τ hτ ↦ ((hf _ (hseg τ hτ)).fderiv.continuousAt.comp_continuousWithinAt
        lineMap_continuous.continuousWithinAt)
    have hDcont : ContinuousOn (fun w : E ↦ (fderiv ℂ f w).restrictScalars ℝ) s :=
      (ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ).continuous.comp_continuousOn
        fun w hw ↦ (hf w hw).fderiv.continuousAt.continuousWithinAt
    rw [hs.sub_eq_intervalIntegral_lineMap_apply hDcont
      (fun w hw ↦ ((hf w hw).differentiableAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hz]
    simpa only [G, ContinuousLinearMap.coe_restrictScalars'] using
      (ContinuousLinearMap.intervalIntegral_apply
        (hcont.intervalIntegrable_of_Icc zero_le_one) (z - a)).symm

end StarConvex

namespace Module.Basis

/-- **Vector-valued holomorphic Hadamard division along a basis.** On a star-convex subset `s` of
`E` with centre `a`, expanding `StarConvex.exists_analyticOnNhd_sub_eq` along a finite basis `b`
writes `f z - f a` as `∑ j, b.repr (z - a) j • g j z` with analytic cofactors satisfying
`g j a = fderiv ℂ f a (b j)`. -/
theorem exists_analyticOnNhd_sub_eq_sum_smul {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (b : Module.Basis ι ℂ E) {s : Set E} {a : E} (hs : StarConvex ℝ a s) {f : E → F}
    (hf : AnalyticOnNhd ℂ f s) :
    ∃ g : ι → E → F, (∀ j, AnalyticOnNhd ℂ (g j) s) ∧ (∀ j, g j a = fderiv ℂ f a (b j)) ∧
      ∀ z ∈ s, f z - f a = ∑ j, b.repr (z - a) j • g j z := by
  have : FiniteDimensional ℂ E := Module.Finite.of_basis b
  obtain ⟨G, hG, hGa, hsub⟩ := hs.exists_analyticOnNhd_sub_eq hf
  refine ⟨fun j z ↦ G z (b j), fun j z hz ↦
    ((ContinuousLinearMap.apply ℂ F (b j)).analyticAt _).comp (hG z hz),
    fun j ↦ by dsimp only; rw [hGa], fun z hz ↦ ?_⟩
  conv_lhs => rw [hsub z hz, ← b.sum_repr (z - a), map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul (G z) _ _

/-- **Scalar holomorphic Hadamard division along a basis on a star-convex set.** For a complex
basis `b` of `E` and `f : E → ℂ` analytic on a neighbourhood of a set `s` star-convex at `a`, the
difference `f z - f a` is a sum of coordinate differences `b.coord j z - b.coord j a` multiplied by
analytic functions whose values at `a` are `fderiv ℂ f a (b j)`. -/
theorem exists_analyticOnNhd_sub_eq_sum {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (b : Module.Basis ι ℂ E) {s : Set E} {a : E} (hs : StarConvex ℝ a s) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f s) :
    ∃ g : ι → E → ℂ, (∀ j, AnalyticOnNhd ℂ (g j) s) ∧ (∀ j, g j a = fderiv ℂ f a (b j)) ∧
      ∀ z ∈ s, f z - f a = ∑ j, (b.coord j z - b.coord j a) * g j z := by
  obtain ⟨g, hg, hga, hsub⟩ := b.exists_analyticOnNhd_sub_eq_sum_smul hs hf
  refine ⟨g, hg, hga, fun z hz ↦ ?_⟩
  simpa only [Basis.coord_apply, map_sub, Finsupp.coe_sub, Pi.sub_apply, smul_eq_mul] using
    hsub z hz

/-- **Global holomorphic Hadamard division for entire functions along a basis.** On a complex normed
space `E` equipped with a finite basis `b`, every entire function `f : E → ℂ` satisfies
`f z - f a = ∑ j, (b.coord j z - b.coord j a) * g j z` for entire functions `g j` with
`g j a = fderiv ℂ f a (b j)`. -/
theorem exists_analyticOnNhd_univ_sub_eq_sum {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (b : Module.Basis ι ℂ E) (a : E) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) :
    ∃ g : ι → E → ℂ, (∀ j, AnalyticOnNhd ℂ (g j) univ) ∧ (∀ j, g j a = fderiv ℂ f a (b j)) ∧
      ∀ z, f z - f a = ∑ j, (b.coord j z - b.coord j a) * g j z := by
  let : NormedSpace ℝ E := .restrictScalars ℝ ℂ E
  obtain ⟨g, hg, hga, hsub⟩ := b.exists_analyticOnNhd_sub_eq_sum (starConvex_univ a) hf
  exact ⟨g, hg, hga, fun z ↦ hsub z (mem_univ z)⟩

end Module.Basis

namespace StarConvex

/-- **Coordinate holomorphic Hadamard division on a star-convex subset of `ι → ℂ`.** If `s` is
star-convex with respect to `a` and `f : (ι → ℂ) → ℂ` is analytic on a neighbourhood of `s`, then
`f z - f a = ∑ j, (z j - a j) * g j z` on `s` for analytic functions `g j` satisfying
`g j a = fderiv ℂ f a (Pi.single j 1)`. -/
theorem exists_analyticOnNhd_sub_eq_sum {ι : Type*} [Fintype ι] {s : Set (ι → ℂ)} {a : ι → ℂ}
    (hs : StarConvex ℝ a s) {f : (ι → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f s) :
    ∃ g : ι → (ι → ℂ) → ℂ, (∀ j, AnalyticOnNhd ℂ (g j) s) ∧
      (∀ [DecidableEq ι] (j : ι), g j a = fderiv ℂ f a (Pi.single j 1)) ∧
      ∀ z ∈ s, f z - f a = ∑ j, (z j - a j) * g j z := by
  classical
  obtain ⟨g, hg, hga, hsub⟩ := (Pi.basisFun ℂ ι).exists_analyticOnNhd_sub_eq_sum hs hf
  refine ⟨g, hg, fun j ↦ ?_, fun z hz ↦ ?_⟩
  · convert hga j using 2
    ext k
    simp [Pi.basisFun_apply, Pi.single_apply]
  · simpa only [Module.Basis.coord_apply, Pi.basisFun_repr] using hsub z hz

end StarConvex

namespace TauCeti

/-- Every open polydisc `TauCeti.polydisc a r` is star-convex with respect to its centre `a` (it is
convex and contains `a` when all radii are positive, and empty when some radius is nonpositive). -/
theorem starConvex_polydisc {ι : Type*} [Finite ι] (a : ι → ℂ) (r : ι → ℝ) :
    StarConvex ℝ a (polydisc a r) := by
  by_cases hr : ∃ i, r i ≤ 0
  · rw [polydisc_eq_bot_iff.2 hr, TopologicalSpace.Opens.coe_bot]
    exact starConvex_empty a
  · push Not at hr
    rw [coe_polydisc]
    exact (convex_pi fun i _ ↦ convex_ball (a i) (r i)).starConvex fun i _ ↦ mem_ball_self (hr i)

/-- **Holomorphic Hadamard division on a polydisc.** For `f : (ι → ℂ) → ℂ` analytic on an open
polydisc `TauCeti.polydisc a r`, there exist analytic functions `g j` on `polydisc a r` with
`g j a = fderiv ℂ f a (Pi.single j 1)` such that `f z - f a = ∑ j, (z j - a j) * g j z` for every
`z ∈ polydisc a r`. No positivity assumption on `r` is needed. -/
theorem exists_analyticOnNhd_polydisc_sub_eq_sum {ι : Type*} [Fintype ι] {a : ι → ℂ} {r : ι → ℝ}
    {f : (ι → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc a r)) :
    ∃ g : ι → (ι → ℂ) → ℂ, (∀ j, AnalyticOnNhd ℂ (g j) (polydisc a r)) ∧
      (∀ [DecidableEq ι] (j : ι), g j a = fderiv ℂ f a (Pi.single j 1)) ∧
      ∀ z ∈ polydisc a r, f z - f a = ∑ j, (z j - a j) * g j z :=
  (starConvex_polydisc a r).exists_analyticOnNhd_sub_eq_sum hf

end TauCeti
