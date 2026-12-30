/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Defs
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
import TauCeti.Probability.Kernel.Integral

/-!
# The kernel of the Stieltjes measures of the paths of a process

For a real process `X : R → Ω → ℝ`, indexed by a linear order `R` which may have gaps, each path
`t ↦ X t ω` has a Stieltjes measure `dX(ω) = TauCeti.stieltjesMeasureOfMono (X · ω)` on `R`. This
file bundles `ω ↦ dX(ω)` as a kernel from `Ω` to `R`.

## Main definitions and results

* `TauCeti.stieltjesKernelOfMono X`: the kernel `ω ↦ dX(ω)`. It is defined without a proof that
  this map is measurable, and is the zero kernel if it is not. If the closed intervals of `R` are
  compact (`CompactIccSpace`), the map is measurable when each `X t` is measurable and the paths are
  monotone and right-continuous (`TauCeti.measurable_stieltjesMeasureOfMono`), for instance for an
  adapted increasing process. The definition of the kernel does not need this compactness.
* `TauCeti.stieltjesKernelOfMono_apply`: its values.
* `TauCeti.stieltjesKernelOfMono_sub_const`: it does not change when a random variable constant in
  time is subtracted from `X`.
* `TauCeti.isSFiniteKernel_stieltjesKernelOfMono`: it is always s-finite, so it can be composed with
  an s-finite measure on `Ω`. The masses of the measures `dX(ω)` may be infinite.
* `Measurable.setLIntegral_stieltjesMeasureOfMono`: the integral
  `∫⁻ s in {s | (s, ω) ∈ D}, f (s, ω)` against `dX(ω)` is a random variable, for a jointly
  measurable function `f` and a measurable set `D`, if the measures `dX(ω)` form a measurable
  family.

## Provenance

The definition of `stieltjesKernelOfMono` is that of `kernelOfRightContAdaptedMono` in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, file
`BrownianMotion/StochasticIntegral/MonotoneProcess.lean` by Yongxi Lin. The proofs were written
independently of that file.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω R : Type*} [MeasurableSpace Ω] [LinearOrder R] [TopologicalSpace R]
  [OrderTopology R] [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  {X : R → Ω → ℝ}

open scoped Classical in
/-- The kernel from `Ω` to `R` sending `ω` to the Stieltjes measure
`stieltjesMeasureOfMono (X · ω)` of the path of the process `X`, if this map is measurable, and the
zero kernel otherwise. -/
def stieltjesKernelOfMono (X : R → Ω → ℝ) : Kernel Ω R :=
  if h : Measurable fun ω ↦ stieltjesMeasureOfMono (X · ω) then
    ⟨fun ω ↦ stieltjesMeasureOfMono (X · ω), h⟩
  else 0

/-- The value at `ω` of the kernel `stieltjesKernelOfMono X` is the Stieltjes measure of the path of
`X`. See `measurable_stieltjesMeasureOfMono` for the measurability hypothesis. -/
theorem stieltjesKernelOfMono_apply (hX : Measurable fun ω ↦ stieltjesMeasureOfMono (X · ω))
    (ω : Ω) : stieltjesKernelOfMono X ω = stieltjesMeasureOfMono (X · ω) := by
  rw [stieltjesKernelOfMono, dite_eq_left hX, Kernel.coe_mk]

/-- If the Stieltjes measures of the paths of `X` do not form a measurable family, then the kernel
`stieltjesKernelOfMono X` is `0`. -/
theorem stieltjesKernelOfMono_of_not_measurable
    (hX : ¬ Measurable fun ω ↦ stieltjesMeasureOfMono (X · ω)) : stieltjesKernelOfMono X = 0 := by
  rw [stieltjesKernelOfMono, dite_eq_right hX]

/-- Subtracting from `X` a process constant in time does not change the kernel of the Stieltjes
measures of the paths. The random variable `c` need not be measurable. -/
@[simp]
theorem stieltjesKernelOfMono_sub_const (X : R → Ω → ℝ) (c : Ω → ℝ) :
    stieltjesKernelOfMono (fun t ω ↦ X t ω - c ω) = stieltjesKernelOfMono X := by
  have h : (fun ω ↦ stieltjesMeasureOfMono fun t ↦ X t ω - c ω)
      = fun ω ↦ stieltjesMeasureOfMono (X · ω) := by
    simp only [stieltjesMeasureOfMono_sub_const]
  by_cases hX : Measurable fun ω ↦ stieltjesMeasureOfMono (X · ω)
  · ext1 ω
    rw [stieltjesKernelOfMono_apply hX, stieltjesKernelOfMono_apply (h ▸ hX), congrFun h ω]
  · rw [stieltjesKernelOfMono_of_not_measurable hX,
      stieltjesKernelOfMono_of_not_measurable (h ▸ hX)]

/-- The kernel of the Stieltjes measures of the paths gives no mass to a bottom element. -/
@[simp]
theorem stieltjesKernelOfMono_singleton_bot [OrderBot R] (X : R → Ω → ℝ) (ω : Ω) :
    stieltjesKernelOfMono X ω {⊥} = 0 := by
  by_cases hX : Measurable fun ω ↦ stieltjesMeasureOfMono (X · ω)
  · rw [stieltjesKernelOfMono_apply hX, stieltjesMeasureOfMono_singleton_bot]
  · simp [stieltjesKernelOfMono_of_not_measurable hX]

/-- The kernel of the Stieltjes measures of the paths is s-finite. -/
instance isSFiniteKernel_stieltjesKernelOfMono (X : R → Ω → ℝ) :
    IsSFiniteKernel (stieltjesKernelOfMono X) := by
  by_cases hX : Measurable fun ω ↦ stieltjesMeasureOfMono (X · ω)
  swap
  · rw [stieltjesKernelOfMono_of_not_measurable hX]
    infer_instance
  cases isEmpty_or_nonempty R
  · infer_instance
  obtain ⟨u, v, -, huv⟩ := exists_monotone_Ioc_iUnion_eq_compl_botSet (R := R)
  refine Kernel.isSFiniteKernel_of_iUnion_eq_univ _ (s := fun n ↦ Ioc (u n) (v n) ∪ botSet)
    (fun n ↦ measurableSet_Ioc.union measurableSet_botSet) ?_ fun ω n ↦ ?_
  · rw [← iUnion_union, huv, compl_union_self]
  · rw [stieltjesKernelOfMono_apply hX]
    refine measure_union_ne_top ?_ (by simp)
    exact stieltjesMeasureOfMono_Ioc_ne_top _ _ _

/-- If the Stieltjes measures of the paths of `X` form a measurable family, then the integrals
against them of a jointly measurable function `f`, over the sections of a measurable set `D`, form
a random variable. See `measurable_stieltjesMeasureOfMono` for the measurability of the family. For
instance `D` can be the set of the pairs `(s, ω)` such that `s` is strictly before a measurable
random time. -/
theorem _root_.Measurable.setLIntegral_stieltjesMeasureOfMono {f : R × Ω → ℝ≥0∞}
    (hf : Measurable f) (hX : Measurable fun ω ↦ stieltjesMeasureOfMono (X · ω)) {D : Set (R × Ω)}
    (hD : MeasurableSet D) :
    Measurable fun ω ↦ ∫⁻ s in {s | (s, ω) ∈ D}, f (s, ω) ∂(stieltjesMeasureOfMono (X · ω)) := by
  simpa only [stieltjesKernelOfMono_apply hX] using
    hf.setLIntegral_kernel_prodMk_right (κ := stieltjesKernelOfMono X) hD

end TauCeti
