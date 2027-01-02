/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Basic
public import TauCeti.MeasureTheory.Group.Inversion
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Convolutions of `L²` functions as coefficients of the left regular representation

Let `μ` be a measure on a group `G` that is invariant under left translation and inversion. For
`f` and `g` in `L²(μ)` the convolution is a coefficient of the left regular representation, read at
the inverse: `(f ⋆ₘ[μ] g) x = ⟪g', L_{x⁻¹} f⟫` with `g' y = conj (g y⁻¹)`. If `G` is a
topological group and `μ` is moreover locally finite and inner regular for compact sets on sets of
finite measure, strong continuity of the regular representation makes `f ⋆ₘ[μ] g` continuous.

## Main statements

* `MeasureTheory.mconvolution_apply_eq_inner_leftRegular`: the coefficient formula.
* `MeasureTheory.MemLp.continuous_mconvolution`: on a topological group, the convolution of two `L²`
  functions is continuous when `μ` is also locally finite and inner regular for compact sets on sets
  of finite measure.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC (2016), §2.5.
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace MeasureTheory

variable {G 𝕜 : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G] [RCLike 𝕜]
  {μ : Measure G} [μ.IsInvInvariant] [MeasurableMul G] [μ.IsMulLeftInvariant] {f g : G → 𝕜}

/-- **A convolution of `L²` functions is a coefficient of the left regular representation**, read
at the inverse: `(f ⋆ₘ[μ] g) x = ⟪g', L_{x⁻¹} f⟫` with `g' y = conj (g y⁻¹)`. -/
theorem mconvolution_apply_eq_inner_leftRegular (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (x : G) :
    (f ⋆ₘ[μ] g) x = ⟪hg.conj_comp_inv.toLp _, μ.leftRegular 𝕜 𝕜 2 x⁻¹ (hf.toLp f)⟫_𝕜 := by
  rw [mconvolution_def, L2.inner_def, ← integral_mul_left_eq_self _ x]
  refine integral_congr_ae ?_
  filter_upwards [hg.conj_comp_inv.coeFn_toLp, μ.coeFn_leftRegular (𝕜 := 𝕜) 2 x⁻¹ (hf.toLp f),
    (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae hf.coeFn_toLp] with y hgy hLy hfy
  rw [hgy, hLy, inv_inv, hfy]
  simp

/-- **The convolution of two `L²` functions is continuous**, for a locally finite measure that is
inner regular for compact sets on sets of finite measure and invariant under left translation and
inversion. -/
theorem MemLp.continuous_mconvolution [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Continuous (f ⋆ₘ[μ] g) := by
  rw [funext (mconvolution_apply_eq_inner_leftRegular hf hg)]
  exact continuous_const.inner
    ((μ.continuous_leftRegular_apply 2 ENNReal.ofNat_ne_top (hf.toLp f)).comp continuous_inv)

end MeasureTheory
