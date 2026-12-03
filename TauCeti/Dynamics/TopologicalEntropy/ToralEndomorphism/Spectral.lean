/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TopologicalEntropy.ToralEndomorphism
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Dynamics.TopologicalEntropy.LinearBowenVolume
import TauCeti.LinearAlgebra.Charpoly.Roots
import TauCeti.LinearAlgebra.Charpoly.SpectralSplit

/-!
# The spectral entropy bound for toral endomorphisms

For an integer matrix `A`, the topological entropy of the toral endomorphism of `A` is at most
the sum of `log ‖λ‖` over the complex roots `λ` of the characteristic polynomial of `A` with
`1 < ‖λ‖`, counted with multiplicity
(`TauCeti.coverEntropy_toralEndomorphism_le_sum_log_norm_aroots`).

The real matrix action splits as the sum of invariant subspaces on which its characteristic roots
have modulus at most one and above one (`LinearMap.exists_isCompl_restrict_aroots_norm_le_one`).
The volume of real Bowen balls then decays at least like `|det|⁻¹` of the expanding block
(`MeasureTheory.Measure.log_inv_det_restrict_le_expGrowthInf_measure_linearBowenBall`), which
bounds the entropy through the toral covering estimate
(`TauCeti.coverEntropy_toralEndomorphism_le_of_expGrowthInf_volume_bowenBall_mulVec`). The
determinant of the expanding block is the product of its characteristic roots.
-/

public section

namespace TauCeti

open Dynamics ExpGrowth Filter MeasureTheory Polynomial Set
open scoped ENNReal

/-- The logarithm of a product of complex numbers of norm greater than one is the sum of the
logarithms of their norms. -/
private theorem log_norm_multiset_prod (s : Multiset ℂ) (hs : ∀ z ∈ s, 1 < ‖z‖) :
    Real.log ‖s.prod‖ = (s.map fun z ↦ Real.log ‖z‖).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans (hs a (Multiset.mem_cons_self a s)))
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero fun h ↦ by
      have := hs 0 (Multiset.mem_cons_of_mem h)
      norm_num at this
    rw [Multiset.prod_cons, norm_mul, Real.log_mul (norm_ne_zero_iff.2 ha)
      (norm_ne_zero_iff.2 hprod), ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz),
      Multiset.map_cons, Multiset.sum_cons]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Entropy of toral endomorphisms is bounded by the expanding eigenvalues.** For an integer
matrix `A`, the topological entropy of the toral endomorphism of `A` is at most
`∑ log ‖λ‖` over the complex characteristic roots `λ` of `A` with `1 < ‖λ‖`, counted with
multiplicity. -/
theorem coverEntropy_toralEndomorphism_le_sum_log_norm_aroots (A : Matrix ι ι ℤ) :
    coverEntropy (toralEndomorphism A) univ ≤
      (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum := by
  set f : Module.End ℝ (ι → ℝ) := (A.map (Int.castRingHom ℝ)).mulVecLin with hf
  have hroots : f.charpoly.aroots ℂ = A.charpoly.aroots ℂ := by
    rw [hf, Matrix.charpoly_mulVecLin, Matrix.charpoly_map, aroots_def, aroots_def,
      Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℝ ℂ).comp (Int.castRingHom ℝ)) (algebraMap ℤ ℂ)]
  obtain ⟨S, I, hSI, hS, hI, hstable, hexp⟩ := f.exists_isCompl_restrict_aroots_norm_le_one
  set d := LinearMap.det (f.restrict hI)
  -- The determinant of the expanding block is the product of the expanding roots.
  have hd : (d : ℂ) = (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖)).prod := by
    rw [← hroots, ← hexp, ← Complex.coe_algebraMap]
    exact LinearMap.algebraMap_det_eq_prod_aroots_charpoly _ (IsAlgClosed.splits _)
  have hpos : ∀ z ∈ (A.charpoly.aroots ℂ).filter (fun z ↦ 1 < ‖z‖), 1 < ‖z‖ :=
    fun z hz ↦ (Multiset.mem_filter.1 hz).2
  have hlog : Real.log |d| = (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map
      fun z ↦ Real.log ‖z‖).sum := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hd, log_norm_multiset_prod _ hpos]
  have hd0 : d ≠ 0 := fun h0 ↦ by
    have hne : (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖)).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h ↦ by
        have := hpos 0 h
        norm_num at this
    rw [← hd, h0, Complex.ofReal_zero] at hne
    exact hne rfl
  rw [← hlog]
  refine coverEntropy_toralEndomorphism_le_of_expGrowthInf_volume_bowenBall_mulVec A
    fun r hr _ ↦ ?_
  have key := MeasureTheory.Measure.log_inv_det_restrict_le_expGrowthInf_measure_linearBowenBall
    volume f hSI hS hI (by rw [hstable]; exact fun z hz ↦ (Multiset.mem_filter.1 hz).2)
    (by rw [hexp]; exact fun z hz ↦ (Multiset.mem_filter.1 hz).2) hr
  rw [ENNReal.log_ofReal_of_pos (inv_pos.2 (abs_pos.2 hd0)), Real.log_inv] at key
  rw [← EReal.coe_neg]
  convert key using 4 with n
  have hfun : (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x) = ⇑f := rfl
  ext x
  simp only [SetRel.mem_ball, mem_dynEntourage, mem_ofPred_eq, FunLike.coe_pow_eq_iterate, hfun]
  refine forall₂_congr fun k _ ↦ ?_
  rw [Function.iterate_fixed (map_zero f) k, dist_zero_right]

end TauCeti
