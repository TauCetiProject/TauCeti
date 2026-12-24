/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TopologicalEntropy.ToralEndomorphism
public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Dynamics.TopologicalEntropy.LinearBowenVolume
import TauCeti.LinearAlgebra.Charpoly.Roots
import TauCeti.LinearAlgebra.Charpoly.Spectral.Split
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# The spectral entropy bound for toral endomorphisms

For an integer matrix `A`, the topological entropy of the toral endomorphism of `A` is at most
the sum of `log ‖λ‖` over the complex roots `λ` of the characteristic polynomial of `A` with
`1 < ‖λ‖`, counted with multiplicity
(`TauCeti.coverEntropy_toralEndomorphism_le_sum_log_norm_aroots`).

The real matrix action splits as the sum of invariant subspaces on which its characteristic roots
have modulus at most one and above one (`LinearMap.exists_isCompl_restrict_aroots_norm_le_one`).
The volume of real Bowen balls then decays at the exponential rate of `|det|⁻¹` of the expanding
block (`TauCeti.expGrowthInf_volume_bowenBall_mulVec`,
`TauCeti.expGrowthSup_volume_bowenBall_mulVec`), which bounds the entropy through the toral
covering estimate
(`TauCeti.coverEntropy_toralEndomorphism_le_of_expGrowthInf_volume_bowenBall_mulVec`). The
determinant of the expanding block is the product of its characteristic roots.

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

/-- The sum of `log ‖z‖` over the complex roots `z` of a polynomial with `1 < ‖z‖`, counted with
multiplicity, is nonnegative. -/
theorem sum_log_norm_aroots_nonneg {R : Type*} [CommRing R] [Algebra R ℂ] (p : R[X]) :
    0 ≤ (((p.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum :=
  Multiset.sum_nonneg fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    exact Real.log_nonneg (Multiset.mem_filter.1 hz).2.le

/-- The volumes of the Bowen balls centered at zero of the real matrix action of `A` have lower
exponential growth rate at least `-∑ log ‖λ‖` and upper rate at most `-∑ log ‖λ‖`. -/
private theorem expGrowth_volume_bowenBall_mulVec_bounds (A : Matrix ι ι ℤ) {r : ℝ} (hr : 0 < r) :
    ((-(((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum : ℝ) :
        EReal) ≤ expGrowthInf (fun n ↦ volume ((dynEntourage
          (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
          {p | dist p.1 p.2 < r} n).ball 0)) ∧
      expGrowthSup (fun n ↦ volume ((dynEntourage
          (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
          {p | dist p.1 p.2 < r} n).ball 0)) ≤
        ((-(((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum : ℝ) :
          EReal) := by
  set f : Module.End ℝ (ι → ℝ) := (A.map (Int.castRingHom ℝ)).mulVecLin with hf
  have hroots : f.charpoly.aroots ℂ = A.charpoly.aroots ℂ := by
    rw [hf, Matrix.charpoly_mulVecLin, Int.coe_castRingHom, Matrix.aroots_charpoly_map_intCast]
  obtain ⟨S, I, hSI, hS, hI, hstable, hexp⟩ := f.exists_isCompl_restrict_aroots_norm_le_one
  set d := LinearMap.det (f.restrict hI)
  -- The determinant of the expanding block is the product of the expanding roots.
  have hd : (d : ℂ) = (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖)).prod := by
    rw [← hroots, ← hexp, ← Complex.coe_algebraMap]
    exact LinearMap.algebraMap_det_eq_prod_aroots_charpoly _ (IsAlgClosed.splits _)
  have hpos : ∀ z ∈ (A.charpoly.aroots ℂ).filter (fun z ↦ 1 < ‖z‖), 1 < ‖z‖ :=
    fun z hz ↦ (Multiset.mem_filter.1 hz).2
  have hprod : (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖)).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h ↦ by
      have := hpos 0 h
      norm_num at this
  have hlog : Real.log |d| = (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map
      fun z ↦ Real.log ‖z‖).sum := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hd, Multiset.norm_prod,
      Real.log_multiset_prod, Multiset.map_map, Function.comp_def]
    simp only [Multiset.mem_map]
    rintro _ ⟨z, hz, rfl⟩
    exact (zero_lt_one.trans (hpos z hz)).ne'
  have hd0 : d ≠ 0 := Complex.ofReal_ne_zero.1 (hd ▸ hprod)
  have hlogd : ENNReal.log (ENNReal.ofReal |d|⁻¹) = ((-Real.log |d| : ℝ) : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (inv_pos.2 (abs_pos.2 hd0)), Real.log_inv]
  rw [← hlog, ← hlogd]
  simp only [dynEntourage_dist_lt_ball_zero
    (T := fun x ↦ (A.map (Int.castRingHom ℝ)).mulVec x) (Matrix.mulVec_zero _)]
  constructor
  · simpa only [FunLike.coe_pow_eq_iterate, hf, Matrix.coe_mulVecLin] using
      Measure.log_inv_det_restrict_le_expGrowthInf_measure_linearBowenBall
        volume f hSI hS hI (by rw [hstable]; exact fun z hz ↦ (Multiset.mem_filter.1 hz).2)
        (by rw [hexp, hroots]; exact hpos) hr
  · simpa only [FunLike.coe_pow_eq_iterate, hf, Matrix.coe_mulVecLin] using
      Measure.expGrowthSup_measure_linearBowenBall_le_log_inv_det_restrict volume f hSI hS hI hd0 r

/-- The volumes of the Bowen balls centered at zero of the real matrix action of `A` have lower
exponential growth rate `-∑ log ‖λ‖`, over the complex characteristic roots `λ` of `A` with
`1 < ‖λ‖`, counted with multiplicity. -/
theorem expGrowthInf_volume_bowenBall_mulVec (A : Matrix ι ι ℤ) {r : ℝ} (hr : 0 < r) :
    expGrowthInf (fun n ↦ volume ((dynEntourage
        (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
        {p | dist p.1 p.2 < r} n).ball 0)) =
      ((-(((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum : ℝ) :
        EReal) :=
  have h := expGrowth_volume_bowenBall_mulVec_bounds A hr
  le_antisymm (expGrowthInf_le_expGrowthSup.trans h.2) h.1

/-- The volumes of the Bowen balls centered at zero of the real matrix action of `A` have upper
exponential growth rate `-∑ log ‖λ‖`, over the complex characteristic roots `λ` of `A` with
`1 < ‖λ‖`, counted with multiplicity. -/
theorem expGrowthSup_volume_bowenBall_mulVec (A : Matrix ι ι ℤ) {r : ℝ} (hr : 0 < r) :
    expGrowthSup (fun n ↦ volume ((dynEntourage
        (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
        {p | dist p.1 p.2 < r} n).ball 0)) =
      ((-(((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum : ℝ) :
        EReal) :=
  have h := expGrowth_volume_bowenBall_mulVec_bounds A hr
  le_antisymm h.2 (h.1.trans expGrowthInf_le_expGrowthSup)

/-- **Entropy of toral endomorphisms is bounded by the expanding eigenvalues.** For an integer
matrix `A`, the topological entropy of the toral endomorphism of `A` is at most
`∑ log ‖λ‖` over the complex characteristic roots `λ` of `A` with `1 < ‖λ‖`, counted with
multiplicity. -/
theorem coverEntropy_toralEndomorphism_le_sum_log_norm_aroots (A : Matrix ι ι ℤ) :
    coverEntropy (toralEndomorphism A) univ ≤
      (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum :=
  coverEntropy_toralEndomorphism_le_of_expGrowthInf_volume_bowenBall_mulVec A fun _ hr _ ↦ by
    rw [expGrowthInf_volume_bowenBall_mulVec A hr, EReal.coe_neg]

end TauCeti
