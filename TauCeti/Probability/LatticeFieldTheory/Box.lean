/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Pi.Interval
public import TauCeti.Probability.LatticeFieldTheory.FiniteVolume

import TauCeti.Algebra.Order.Interval.Finset.Group

/-!
# Lattice boxes and their Gibbs measures

The box `V_R = [-R, R]^d ∩ ℤ^d`, which is `Finset.Icc (-R) R` in `Fin d → ℤ`, is the standard
finite volume of a lattice field on `ℤ^d`. Membership is described by
`Finset.mem_Icc_neg_iff_forall_abs_le` and the number `(2 R + 1) ^ d` of points by
`Pi.card_Icc_neg_natCast`. The Gibbs measure on `V_R` with free boundary conditions, as a measure on
the configurations of `ℤ^d`, is the case `Λ = V_R` of `finiteVolumeGibbs`.

## Main declarations

* `TauCeti.LatticeFieldTheory.boxGibbs d J ρ R`: the free-boundary Gibbs measure on the box, as a
  measure on the configurations of `ℤ^d`. It is an abbreviation, so the lemmas about
  `finiteVolumeGibbs` apply to it.
* `TauCeti.LatticeFieldTheory.ae_boxGibbs_sum_Icc_eq`: under the Gibbs measure on `V_R`, the sum of
  the spins over `V_N` is almost surely the sum over the smaller of the two boxes.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (1.8) and (1.11).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.LatticeFieldTheory

variable {d : ℕ} {R : ℕ}

/-- The free-boundary Gibbs measure on the box `V_R` of a coupling `J` on `ℤ^d`, as a measure on
the configurations of `ℤ^d`: the image under extension by zero of the finite-volume Gibbs measure
of the restriction of `J` to `V_R`. -/
abbrev boxGibbs (d : ℕ) (J : Sym2 (Fin d → ℤ) → ℝ) (ρ : Measure ℝ) (R : ℕ) :
    Measure ((Fin d → ℤ) → ℝ) :=
  finiteVolumeGibbs J ρ (Finset.Icc (-(R : Fin d → ℤ)) R)

/-- For the Gibbs measure on the box `V_R`, the sum of the spins over the box `V_N` is almost surely
the sum over the smaller of the two boxes. -/
theorem ae_boxGibbs_sum_Icc_eq (J : Sym2 (Fin d → ℤ) → ℝ) (ρ : Measure ℝ) (N : ℕ) :
    ∀ᵐ ω ∂boxGibbs d J ρ R, ∑ x ∈ Finset.Icc (-(N : Fin d → ℤ)) N, ω x =
      ∑ x ∈ Finset.Icc (-((min N R : ℕ) : Fin d → ℤ)) (min N R : ℕ), ω x := by
  have hmin : ((min N R : ℕ) : Fin d → ℤ) = (N : Fin d → ℤ) ⊓ R := by ext; simp
  rw [hmin, ← Finset.Icc_neg_inter_Icc_neg]
  exact ae_finiteVolumeGibbs_sum_eq_sum_inter J ρ _ _

end TauCeti.LatticeFieldTheory
