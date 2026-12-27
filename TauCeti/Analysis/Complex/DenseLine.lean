/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Module.DenseLine

/-!
# Lines of irrational slope in the complex plane

Let `w` be a complex number of irrational slope `im w / re w`. The translates of a line of
direction `w` by the points of `ℤ + iℤ` are dense in `ℂ`. Hence, for an additive subgroup `L` of `ℂ`
that contains `ℤ + iℤ`, the image of the line in `ℂ / L` is dense. These are the cases `e₁ = 1` and
`e₂ = i` of the results of `TauCeti.Topology.Algebra.Module.DenseLine`, which cover every lattice
`L` in `ℂ`.

## Main results

* `Complex.dense_setOf_add_mul_add_intCast`: the translates of the line are dense in `ℂ`.
* `Submodule.dense_range_quotientMk_add_mul`: the image of the line is dense in `ℂ / L`.
-/

public section

open Set

/-- The numbers `1` and `i` span `ℂ` over `ℝ`. -/
private theorem Complex.span_one_I_eq_top : Submodule.span ℝ {1, Complex.I} = ⊤ := by
  simpa [Set.pair_comm] using Complex.basisOneI.span_eq

/-- If the slope of `w` is irrational, then the translates of each line of direction `w` by the
points of `ℤ + iℤ` are dense in the plane. -/
theorem Complex.dense_setOf_add_mul_add_intCast {w : ℂ} (hw : Irrational (w.im / w.re)) (z : ℂ) :
    Dense {u : ℂ | ∃ (t : ℝ) (m n : ℤ), u = z + t * w + (m + n * Complex.I)} := by
  simpa [Complex.re_add_im] using
    TauCeti.dense_setOf_add_smul_add_zsmul Complex.span_one_I_eq_top hw z

/-- If `L` contains `ℤ + iℤ` and the slope of `w` is irrational, then the images in `ℂ / L` of the
lines of direction `w` are dense. -/
theorem Submodule.dense_range_quotientMk_add_mul (L : Submodule ℤ ℂ) (h₁ : 1 ∈ L)
    (hI : Complex.I ∈ L) {w : ℂ} (hw : Irrational (w.im / w.re)) (z : ℂ) :
    Dense (range fun t : ℝ ↦
      (_root_.Quotient.mk _ (z + t * w) : AddAction.orbitRel.Quotient L ℂ)) := by
  simpa [Complex.re_add_im] using
    L.dense_range_quotientMk_add_smul Complex.span_one_I_eq_top h₁ hI hw z
