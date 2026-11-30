/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Normed.Lp.MeasurableSpace

/-!
# Measures on `L^p` products

Over a one-element index type `ι`, reading off the unique coordinate and including it back with
`PiLp.single` are inverse to each other. So every measure on `PiLp p (fun _ : ι => X)` is the
image of its law on the unique coordinate under `PiLp.single p default`. This reduces a
one-dimensional identification of a law on `EuclideanSpace ℝ ι` to its coordinate marginal.

On a finite product of finite-dimensional real normed spaces, the points `x` with a prescribed
coordinate `x j = a` in a nontrivial factor form a translate of a proper subspace, the kernel of
the `j`-th projection, hence a null set for every additive Haar measure, for every exponent `p`.

## Main results

* `PiLp.map_single_map_eval`: over a one-element index type, a measure is the image of its
  coordinate law under `PiLp.single p default`.
* `PiLp.addHaar_setOf_apply_eq_eq_zero`: a coordinate hyperplane `{x | x j = a}` in a nontrivial
  factor is null for every additive Haar measure.
-/

public section

open MeasureTheory

open scoped ENNReal

namespace PiLp

variable {p : ℝ≥0∞} {ι : Type*} {β : ι → Type*}

/-- **A measure on a one-coordinate `L^p` product is determined by its coordinate law.** Over a
one-element index type, pushing a measure forward to the unique coordinate and back along
`PiLp.single p default` returns the measure. -/
theorem map_single_map_eval {X : Type*} [DecidableEq ι] [Unique ι] [MeasurableSpace X] [Zero X]
    (μ : Measure (PiLp p fun _ : ι => X)) :
    (μ.map fun x => x default).map (single p default) = μ := by
  have hcomp : single p (default : ι) ∘ (fun x : PiLp p (fun _ : ι => X) => x default) = id := by
    funext x
    ext i
    obtain rfl := Unique.eq_default i
    simp
  rw [Measure.map_map (measurable_single default) (by fun_prop), hcomp, Measure.map_id]

/-- On a finite product of finite-dimensional real normed spaces, the coordinate hyperplane
`{x | x j = a}` in a nontrivial factor `β j` is null for every additive Haar measure.

No `Fact (1 ≤ p)` is needed: the topology and the additive group of `PiLp p β` are those of
`Π i, β i` for every exponent, so the statement transfers along `PiLp.homeomorph`. -/
theorem addHaar_setOf_apply_eq_eq_zero [Finite ι]
    [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace ℝ (β i)] [∀ i, FiniteDimensional ℝ (β i)]
    [MeasurableSpace (PiLp p β)] [BorelSpace (PiLp p β)] (μ : Measure (PiLp p β))
    [μ.IsAddHaarMeasure] (j : ι) [Nontrivial (β j)] (a : β j) :
    μ {x : PiLp p β | x j = a} = 0 := by
  classical
  have := Fintype.ofFinite ι
  borelize (Π i, β i)
  -- Without `Fact (1 ≤ p)` there is no normed structure on `PiLp p β`, so we push `μ` forward to
  -- the additive Haar measure `μ.map e` on `Π i, β i`.
  have : ContinuousAdd (PiLp p β) := ⟨(PiLp.continuous_toLp p β).comp
    (((PiLp.continuous_ofLp p β).comp continuous_fst).add
      ((PiLp.continuous_ofLp p β).comp continuous_snd))⟩
  let e : PiLp p β ≃ₜ Π i, β i := PiLp.homeomorph p β
  have : (μ.map e).IsAddHaarMeasure :=
    (WithLp.linearEquiv p ℝ (Π i, β i)).toAddEquiv.isAddHaarMeasure_map μ e.continuous
      e.symm.continuous
  -- The hyperplane is, by definition of `e`, the preimage of the hyperplane in `Π i, β i`.
  rw [show {x : PiLp p β | x j = a} = e ⁻¹' {f | f j = a} from rfl,
    ← e.measurableEmbedding.map_apply]
  -- In `Π i, β i` the hyperplane is a translate of the kernel of the `j`-th projection.
  let s : Submodule ℝ (Π i, β i) := LinearMap.ker (LinearMap.proj j)
  have hs : s ≠ ⊤ := by
    obtain ⟨b, hb⟩ := exists_ne (0 : β j)
    rw [Ne, LinearMap.ker_eq_top]
    exact fun h ↦ hb (by simpa using LinearMap.congr_fun h (Pi.single j b))
  have hset : {f : Π i, β i | f j = a} = (· + -Pi.single j a) ⁻¹' s := by
    ext x
    simp [s, add_neg_eq_zero]
  rw [hset, measure_preimage_add_right]
  exact Measure.addHaar_submodule _ s hs

end PiLp
