/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Norm bounds for degree-one Walsh sums

The norm of a degree-one Walsh sum is even. Its cube Laplacian, the sum over all
coordinates of the directional half-differences, is bounded pointwise by the norm
itself. Together with the even-function spectral gap, this yields sharp comparisons
between the first and second moments of signed sums.

## References

* R. Latała and K. Oleszkiewicz, On the best constant in the Khinchin–Kahane
  inequality, Studia Mathematica 109 (1994), 101–104.
-/

public section

open Finset

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]

/-- The norm of a degree-one Walsh sum is unchanged when all coordinates are flipped. -/
theorem norm_sum_walsh_singleton_add_one_smul [Module ℝ E] (v : ι → E) (x : ι → ZMod 2) :
    ‖∑ i, walsh {i} (x + 1) • v i‖ = ‖∑ i, walsh {i} x • v i‖ := by
  have hw (i : ι) : walsh {i} (x + 1) = -walsh {i} x := by
    simp [walsh_add, walsh_singleton, ZMod.val_one_eq_one_mod]
  simp only [hw, neg_smul, sum_neg_distrib, norm_neg]

variable [DecidableEq ι] [NormedSpace ℝ E]

/-- The cube Laplacian of the norm of a degree-one Walsh sum is bounded pointwise
by that norm. The cube Laplacian sums the directional half-differences over all coordinates. -/
theorem sum_norm_sub_add_single_div_two_le_norm_sum_walsh_singleton_smul
    (v : ι → E) (x : ι → ZMod 2) :
    (∑ i, (‖∑ j, walsh {j} x • v j‖ -
      ‖∑ j, walsh {j} (x + Pi.single i 1) • v j‖) / 2) ≤
        ‖∑ j, walsh {j} x • v j‖ := by
  obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' ℝ (∑ j, walsh {j} x • v j)
  have hnorm : g (∑ j, walsh {j} x • v j) = ‖∑ j, walsh {j} x • v j‖ := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hgv
  have hle (i : ι) :
      (‖∑ j, walsh {j} x • v j‖ -
        ‖∑ j, walsh {j} (x + Pi.single i 1) • v j‖) / 2 ≤
          g (walsh {i} x • v i) := by
    have hb : g (∑ j, walsh {j} (x + Pi.single i 1) • v j) ≤
        ‖∑ j, walsh {j} (x + Pi.single i 1) • v j‖ :=
      (Real.le_norm_self _).trans (by simpa only [one_mul] using g.le_of_opNorm_le hg _)
    have hflip : g (∑ j, walsh {j} (x + Pi.single i 1) • v j) =
        ‖∑ j, walsh {j} x • v j‖ - 2 * g (walsh {i} x • v i) := by
      rw [sum_walsh_singleton_add_single_smul, map_sub, map_nsmul, hnorm]
      norm_num [nsmul_eq_mul]
    linarith
  calc
    _ ≤ ∑ i, g (walsh {i} x • v i) := sum_le_sum fun i _ ↦ hle i
    _ = _ := by simpa only [← map_sum] using hnorm

end TauCeti
