/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Translate
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.Probability.Kernel.Finite

/-!
# Translating point measures

On a topological additive group `G` with its Borel σ-algebra, translation by `x` acts on point
measures by pushing forward along `y ↦ y - x`: `(x +ᵥ ξ)(B) = ξ(B + x)`, so that a point of `ξ`
at `x` is moved to the origin, and `x +ᵥ δ_y = δ_{y - x}`. Translating by `0` is the identity
and translating by `x + y` is translating by `y`, then by `x`, so this is an additive action of
`G` on `TauCeti.PointMeasure G`, compatible with the action on locally finite measures.

Each translation is measurable. When subtraction is jointly measurable and `G` is σ-compact, the
action is jointly measurable: for a measurable `B`, the count `ξ(B + x)` is the increasing limit
of the masses `ξ((B + x) ∩ Kₙ)` on a compact exhaustion, each of which integrates the jointly
measurable indicator `1_B(y - x)` against a measurable family of finite measures.

## Main definitions

* The `VAdd`, `AddAction`, `MeasurableConstVAdd` and `MeasurableVAdd₂` instances of `G` on
  `TauCeti.PointMeasure G`, `x +ᵥ ξ = ξ.map (· - x)`.

## Main results

* `TauCeti.PointMeasure.toMeasure_vadd`, `TauCeti.PointMeasure.toLocallyFinite_vadd`: the
  underlying measure of `x +ᵥ ξ` is `ξ.map (· - x)`, and translation commutes with forgetting
  integrality.
* `TauCeti.PointMeasure.count_vadd`: `(x +ᵥ ξ).count A = ξ.count (A + x)` for every set `A`.
* `TauCeti.PointMeasure.vadd_dirac`: `x +ᵥ δ_y = δ_{y - x}`.
* `TauCeti.measurable_vadd_pointMeasure`: the translation action is jointly measurable.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  (8.1), p. 69.
* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. II,
  2nd ed., Springer, 2008, Lemma 12.1.I, p. 178.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

namespace PointMeasure

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [AddGroup G]
  [IsTopologicalAddGroup G]

/-- Translation `(x +ᵥ ξ)(B) = ξ(B + x)` of a point measure, by pushing forward along
`y ↦ y - x`; the translate of a locally finite measure stays integer-valued. -/
instance : VAdd G (PointMeasure G) where
  vadd x ξ := mk ((x +ᵥ (ξ : LocallyFiniteMeasure G) : LocallyFiniteMeasure G) : Measure G) <| by
    rw [LocallyFiniteMeasure.toMeasure_vadd, toMeasure_toLocallyFinite]
    exact ξ.isIntegerValued.map

/-- Translation commutes with forgetting integrality. -/
@[simp]
theorem toLocallyFinite_vadd (x : G) (ξ : PointMeasure G) :
    ((x +ᵥ ξ : PointMeasure G) : LocallyFiniteMeasure G) = x +ᵥ (ξ : LocallyFiniteMeasure G) :=
  LocallyFiniteMeasure.ext (by rw [toMeasure_toLocallyFinite]; exact toMeasure_mk _ _)

/-- The underlying measure of the translate `x +ᵥ ξ` is the pushforward of `ξ` along
`y ↦ y - x`. -/
@[simp]
theorem toMeasure_vadd (x : G) (ξ : PointMeasure G) :
    ((x +ᵥ ξ : PointMeasure G) : Measure G) = (ξ : Measure G).map (· - x) := by
  rw [← toMeasure_toLocallyFinite, toLocallyFinite_vadd, LocallyFiniteMeasure.toMeasure_vadd,
    toMeasure_toLocallyFinite]

/-- Translation of point measures is an additive action of `G`, the restriction of the action on
locally finite measures. -/
instance : AddAction G (PointMeasure G) where
  zero_vadd ξ := toLocallyFinite_injective (by rw [toLocallyFinite_vadd, zero_vadd])
  add_vadd x y ξ := toLocallyFinite_injective (by simp only [toLocallyFinite_vadd, add_vadd])

/-- The translate `x +ᵥ ξ` counts in `A` the points of `ξ` in `A + x = (· + x) '' A`; no
measurability of `A` is needed. -/
@[simp]
theorem count_vadd (x : G) (ξ : PointMeasure G) (A : Set G) :
    (x +ᵥ ξ).count A = ξ.count ((· + x) '' A) := by
  rw [count_def, count_def, ← toMeasure_toLocallyFinite, toLocallyFinite_vadd,
    LocallyFiniteMeasure.vadd_apply, toMeasure_toLocallyFinite, image_add_right]
  simp only [sub_eq_add_neg]

/-- Translating the one-point configuration at `y` by `x` moves the point to `y - x`. -/
@[simp]
theorem vadd_dirac (x y : G) : x +ᵥ PointMeasure.dirac y = PointMeasure.dirac (y - x) :=
  ext (by rw [toMeasure_vadd, toMeasure_dirac, toMeasure_dirac,
    Measure.map_dirac' (continuous_sub_right x).measurable])

/-- Each translation of point measures is measurable. -/
instance : MeasurableConstVAdd G (PointMeasure G) where
  measurable_const_vadd x := measurable_iff.2 <| by
    simpa only [toMeasure_vadd, Function.comp_def] using
      (Measure.measurable_map _ (continuous_sub_right x).measurable).comp measurable_toMeasure

end PointMeasure

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [AddGroup G]
  [IsTopologicalAddGroup G]

/-- **The translation action on point measures is jointly measurable** when subtraction is
jointly measurable and `G` is σ-compact: `(x, ξ) ↦ x +ᵥ ξ` is measurable. -/
theorem measurable_vadd_pointMeasure [MeasurableSub₂ G] [SigmaCompactSpace G] :
    Measurable fun p : G × PointMeasure G => p.1 +ᵥ p.2 := by
  refine PointMeasure.measurable_iff.2 (Measure.measurable_of_measurable_coe _ fun B hB => ?_)
  -- The closures `Kₙ` of the compact covering sets are compact (a topological group is R₁),
  -- closed, increasing, and cover `G`.
  set K : ℕ → Set G := fun n => closure (compactCovering G n)
  have hKc (n : ℕ) : IsCompact (K n) := (isCompact_compactCovering G n).closure
  have hK (n : ℕ) : MeasurableSet (K n) := isClosed_closure.measurableSet
  have hKU : ⋃ n, K n = univ :=
    eq_univ_of_univ_subset (iUnion_compactCovering G ▸ iUnion_mono fun n => subset_closure)
  -- The kernel `(x, ξ) ↦ ξ` restricted to `Kₙ` is pointwise finite, hence s-finite, so the mass
  -- `ξ((B + x) ∩ Kₙ)` of a measurable slice is a measurable function of `(x, ξ)`.
  let κ : Kernel (G × PointMeasure G) G :=
    Kernel.mk (fun p => (p.2 : Measure G)) (PointMeasure.measurable_toMeasure.comp measurable_snd)
  have ht : MeasurableSet {q : (G × PointMeasure G) × G | q.2 - q.1.1 ∈ B} :=
    hB.preimage (measurable_sub.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
  have hm (n : ℕ) :
      Measurable fun p => κ.restrict (hK n) p (Prod.mk p ⁻¹' {q | q.2 - q.1.1 ∈ B}) := by
    have (p : G × PointMeasure G) : IsFiniteMeasure (κ.restrict (hK n) p) := by
      rw [Kernel.restrict_apply, Kernel.coe_mk]
      exact isFiniteMeasure_restrict.2 ((hKc n).measure_lt_top (μ := (p.2 : Measure G))).ne
    have := Kernel.isSFiniteKernel_of_isFiniteMeasure (κ.restrict (hK n))
    exact Kernel.measurable_kernel_prodMk_left ht
  convert Measurable.iSup hm using 1
  funext p
  rw [PointMeasure.toMeasure_vadd, Measure.map_apply (measurable_sub_const p.1) hB,
    ← Measure.restrict_univ (μ := (p.2 : Measure G)), ← hKU,
    Measure.restrict_iUnion_apply_eq_iSup
      (Monotone.directed_le fun m n h => closure_mono (compactCovering_subset G h))
      ((measurable_sub_const p.1) hB)]
  simp only [κ, Kernel.restrict_apply, Kernel.coe_mk]
  -- The slice of `{q | q.2 - q.1.1 ∈ B}` at `p` is `(· - p.1) ⁻¹' B` by definition.
  rfl

/-- Translation of point measures is jointly measurable on a σ-compact group with jointly
measurable subtraction. -/
instance [MeasurableSub₂ G] [SigmaCompactSpace G] : MeasurableVAdd₂ G (PointMeasure G) :=
  ⟨measurable_vadd_pointMeasure⟩

end TauCeti
