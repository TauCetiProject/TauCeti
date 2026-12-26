/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TopologicalEntropy.ToralEndomorphism
public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Dynamics.TopologicalEntropy.DynamicalDistance
import TauCeti.Dynamics.TopologicalEntropy.LinearBowenVolume
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Order.CompleteLattice.Basic

/-!
# The topological entropy of toral endomorphisms

For an integer matrix `A`, the topological entropy of the toral endomorphism of `A` is the sum of
`log ‖λ‖` over the complex roots `λ` of the characteristic polynomial of `A` with `1 < ‖λ‖`, counted
with multiplicity (`TauCeti.coverEntropy_toralEndomorphism`). The determinant of `A` may be zero.

The volume of the Bowen balls of a real endomorphism decays at an exponential rate given by its
characteristic roots of modulus greater than one
(`MeasureTheory.Measure.expGrowthInf_measure_linearBowenBall`,
`MeasureTheory.Measure.expGrowthSup_measure_linearBowenBall`). For the real matrix action of `A`
these are roots of the characteristic polynomial of `A`
(`TauCeti.expGrowthInf_volume_bowenBall_mulVec`,
`TauCeti.expGrowthSup_volume_bowenBall_mulVec`).

For small radii the Bowen balls of the toral endomorphism, about any point, have the same volume
growth rates (`TauCeti.exists_forall_expGrowth_volume_bowenBall_toralEndomorphism`). They determine
the entropy
(`MeasureTheory.Measure.coverEntropy_eq_iSup_expGrowthSup_inv_measure_dynEntourage_ball`).

## References

* R. Bowen, *Entropy for group endomorphisms and homogeneous spaces*, Trans. Amer. Math. Soc. 153
  (1971), 401–414.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, §8.4.
-/

public section

namespace TauCeti

open Dynamics ExpGrowth Filter MeasureTheory Polynomial Set
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A Bowen ball centered at zero of the real matrix action of `A` consists of the points whose
images under the powers of the linear map of `A` stay small. -/
private theorem bowenBall_mulVec_eq_setOf_norm_pow_lt (A : Matrix ι ι ℤ) (r : ℝ) (n : ℕ) :
    (dynEntourage (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
        {p | dist p.1 p.2 < r} n).ball 0 =
      {x | ∀ k < n, ‖((A.map (Int.castRingHom ℝ)).mulVecLin ^ k) x‖ < r} := by
  rw [dynEntourage_dist_lt_ball_zero (Matrix.mulVec_zero _)]
  simp only [FunLike.coe_pow_eq_iterate, Matrix.coe_mulVecLin]

/-- The volumes of the Bowen balls centered at zero of the real matrix action of `A` have lower
exponential growth rate `-∑ log ‖λ‖`, over the complex characteristic roots `λ` of `A` with
`1 < ‖λ‖`, counted with multiplicity. -/
theorem expGrowthInf_volume_bowenBall_mulVec (A : Matrix ι ι ℤ) {r : ℝ} (hr : 0 < r) :
    expGrowthInf (fun n ↦ volume ((dynEntourage
        (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
        {p | dist p.1 p.2 < r} n).ball 0)) =
      ((-(((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum : ℝ) :
        EReal) := by
  simp only [bowenBall_mulVec_eq_setOf_norm_pow_lt]
  rw [Measure.expGrowthInf_measure_linearBowenBall volume _ hr, Matrix.charpoly_mulVecLin,
    Int.coe_castRingHom, Matrix.aroots_charpoly_map_intCast]

/-- The volumes of the Bowen balls centered at zero of the real matrix action of `A` have upper
exponential growth rate `-∑ log ‖λ‖`, over the complex characteristic roots `λ` of `A` with
`1 < ‖λ‖`, counted with multiplicity. -/
theorem expGrowthSup_volume_bowenBall_mulVec (A : Matrix ι ι ℤ) {r : ℝ} (hr : 0 < r) :
    expGrowthSup (fun n ↦ volume ((dynEntourage
        (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
        {p | dist p.1 p.2 < r} n).ball 0)) =
      ((-(((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum : ℝ) :
        EReal) := by
  simp only [bowenBall_mulVec_eq_setOf_norm_pow_lt]
  rw [Measure.expGrowthSup_measure_linearBowenBall volume _ hr, Matrix.charpoly_mulVecLin,
    Int.coe_castRingHom, Matrix.aroots_charpoly_map_intCast]

/-- For all radii up to one that depends only on `A`, the volumes of the Bowen balls of the toral
endomorphism of `A` about any point have lower and upper exponential growth rate `-∑ log ‖λ‖`, over
the complex characteristic roots `λ` of `A` with `1 < ‖λ‖`, counted with multiplicity. -/
theorem exists_forall_expGrowth_volume_bowenBall_toralEndomorphism (A : Matrix ι ι ℤ) :
    ∃ r₀ > 0, ∀ x : UnitAddTorus ι, ∀ r > 0, r ≤ r₀ →
      expGrowthInf (fun n ↦ volume {y | ∀ k < n, dist ((toralEndomorphism A)^[k] x)
        ((toralEndomorphism A)^[k] y) < r}) =
          ((-(((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum : ℝ) :
            EReal) ∧
      expGrowthSup (fun n ↦ volume {y | ∀ k < n, dist ((toralEndomorphism A)^[k] x)
        ((toralEndomorphism A)^[k] y) < r}) =
          ((-(((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum : ℝ) :
            EReal) := by
  obtain ⟨r₀, hr₀, h⟩ := exists_forall_volume_bowenBall_toralEndomorphism_eq_mulVec A
  refine ⟨r₀, hr₀, fun x r hr hrr₀ ↦ ?_⟩
  have heq : (fun n ↦ volume {y | ∀ k < n, dist ((toralEndomorphism A)^[k] x)
      ((toralEndomorphism A)^[k] y) < r}) =ᶠ[atTop] fun n ↦ volume ((dynEntourage
        (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
        {p | dist p.1 p.2 < r} n).ball 0) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← h r hrr₀ n hn, ← ball_dynEntourage_eq_setOf_forall_dist_lt]
    exact Measure.measure_dynEntourage_dist_lt_ball volume
      (toralEndomorphism A).toAddMonoidHom r n x
  rw [expGrowthInf_congr heq, expGrowthSup_congr heq]
  exact ⟨expGrowthInf_volume_bowenBall_mulVec A hr, expGrowthSup_volume_bowenBall_mulVec A hr⟩

/-- **Topological entropy of toral endomorphisms.** For an integer matrix `A`, the topological
entropy of the toral endomorphism of `A` is `∑ log ‖λ‖`, over the complex characteristic roots `λ`
of `A` with `1 < ‖λ‖`, counted with multiplicity. -/
theorem coverEntropy_toralEndomorphism (A : Matrix ι ι ℤ) :
    coverEntropy (toralEndomorphism A) univ =
      (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum := by
  obtain ⟨r₀, hr₀, h⟩ := exists_forall_expGrowth_volume_bowenBall_toralEndomorphism A
  refine (Measure.coverEntropy_eq_iSup_expGrowthSup_inv_measure_dynEntourage_ball
    (volume : Measure (UnitAddTorus ι)) (toralEndomorphism A).toAddMonoidHom
    (toralEndomorphism A).continuous).trans
    (Antitone.biSup_gt_eq_of_eqOn_Ioc (fun r r' hr ↦ expGrowthSup_monotone fun n ↦
      ENNReal.inv_le_inv.2 (measure_mono (SetRel.ball_mono (dynEntourage_monotone _ n
        fun _ hp ↦ lt_of_lt_of_le hp hr) 0))) hr₀ fun r hr ↦ ?_)
  have hrate := (h 0 r hr.1 hr.2).1
  simp only [← ball_dynEntourage_eq_setOf_forall_dist_lt] at hrate
  exact (expGrowthSup_inv (u := fun n ↦ volume
    ((dynEntourage (toralEndomorphism A) {p | dist p.1 p.2 < r} n).ball 0))).trans
      (by rw [hrate, ← EReal.coe_neg, neg_neg])

end TauCeti
