/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Topology.Algebra.Module.DenseLine

/-!
# Lines of irrational slope in the complex plane

Let `w` be a complex number of irrational slope `im w / re w`, and let `L` be an additive subgroup
of `ℂ` that contains `ℤ + iℤ`. Then the image in `ℂ / L` of each line of direction `w` is dense.
This is the case `e₁ = 1` and `e₂ = i` of the result of `TauCeti.Topology.Algebra.Module.DenseLine`,
which covers every lattice `L` in `ℂ`.

## Main results

* `Submodule.dense_range_quotientMk_add_mul`: the image of the line is dense in `ℂ / L`.
-/

public section

open Set

/-- If `L` contains `ℤ + iℤ` and the slope of `w` is irrational, then the images in `ℂ / L` of the
lines of direction `w` are dense. -/
theorem Submodule.dense_range_quotientMk_add_mul (L : Submodule ℤ ℂ) (h₁ : 1 ∈ L)
    (hI : Complex.I ∈ L) {w : ℂ} (hw : Irrational (w.im / w.re)) (z : ℂ) :
    Dense (range fun t : ℝ ↦
      (_root_.Quotient.mk _ (z + t * w) : AddAction.orbitRel.Quotient L ℂ)) := by
  simpa [Complex.re_add_im] using
    L.dense_range_quotientMk_add_smul (RCLike.span_one_I (K := ℂ)) h₁ hI hw z
