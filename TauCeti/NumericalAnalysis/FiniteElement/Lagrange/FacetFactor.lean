/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Element
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Factoring out a barycentric coordinate

A polynomial vanishing on a facet of a spanning simplex has the corresponding barycentric
coordinate as a factor. This turns a zero trace into a lower-degree polynomial, useful for
constructing cell tests for Raviart–Thomas fields. We extend the vanishing to the supporting
hyperplane by Lagrange face unisolvence, then project onto that hyperplane parallel to an edge.
-/

public section

open TauCeti MvPolynomial

namespace Affine.Simplex

variable {ι : Type*} {d k : ℕ} [NeZero d]
  (K : Simplex ℝ (EuclideanSpace ℝ ι) d) (hK : affineSpan ℝ (Set.range K.points) = ⊤)

/-- A polynomial of degree at most `k` vanishing on the facet opposite vertex `i` factors
as the `i`-th barycentric coordinate times a polynomial of degree strictly below `k`, with
the zero quotient allowed even at `k = 0`. -/
theorem exists_eq_coord_mul_of_eqOn_faceOpposite (i : Fin (d + 1))
    {f : EuclideanSpace ℝ ι → ℝ} (hf : f ∈ polynomialsDegLE ι k)
    (hz : Set.EqOn f 0 (K.faceOpposite i).closedInterior) :
    ∃ q : MvPolynomial ι ℝ, (q ≠ 0 → q.totalDegree < k) ∧
      ∀ x, f x = (K.affineBasis hK).coord i x * polynomialEvalₗ ι q x := by
  classical
  let b := K.affineBasis hK
  have := b.finiteDimensional
  have : Finite ι := (PiLp.linearIndependent_single_one (ι := ι) 2 ℝ).finite
  obtain ⟨p, hp, rfl⟩ := (mem_polynomialsDegLE_iff ι).1 hf
  obtain ⟨r, _, hr⟩ := (mem_polynomialsDegLE_iff ι).1 (b.coord i).coe_mem_polynomialsDegLE
  have : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.mpr (by have := NeZero.pos d; omega)
  obtain ⟨j, hj⟩ := exists_ne i
  have hrpos : 0 < r.totalDegree := by
    by_contra! h
    obtain ⟨c, hc⟩ := (mem_polynomialsDegLE_zero_iff ι).1
      ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι 0 r).2 h)
    rw [hr] at hc
    have he : b.coord i (b i) = b.coord i (b j) :=
      (congrFun hc (b i)).trans (congrFun hc (b j)).symm
    simp [b.coord_apply_ne hj.symm] at he
  -- Use nodes of positive degree even for constant polynomials.
  have hspan : Set.EqOn (polynomialEvalₗ ι p) 0
      (affineSpan ℝ (Set.range (K.faceOpposite i).points)) := by
    rw [faceOpposite] at hz ⊢
    exact K.eqOn_zero_of_face hK (polynomialsDegLE_mono ι k.le_succ hf) _ fun α hα ↦
      hz ((K.node_mem_closedInterior_face_iff k.succ_pos α _).2 hα)
  let u := b j -ᵥ b i
  let y (l : ι) : MvPolynomial ι ℝ := X l + r * C (u l)
  have hy : aeval y p = 0 := by
    apply polynomialEvalₗ_injective ι
    rw [map_zero]
    funext x
    have hx : (b.coord i) ((b.coord i x) • u +ᵥ x) = 0 := by
      rw [AffineMap.map_vadd, map_smul, AffineMap.linear_apply_vsub]
      simp [b.coord_apply_ne hj.symm]
    have he := hspan ((K.mem_affineSpan_faceOpposite_iff hK i).2 hx)
    rw [polynomialEvalₗ_apply, ← aeval_eq_eval, comp_aeval_apply]
    have hrx := congrFun hr x
    rw [polynomialEvalₗ_apply] at hrx
    simpa [y, aeval_eq_eval, polynomialEvalₗ_apply, hrx, add_comm] using he
  have hd := dvd_aeval_sub_of_forall_dvd_sub p (f := y) (g := X) (a := r)
    (fun l ↦ by simp [y])
  rw [hy, aeval_X_left_apply, zero_sub, dvd_neg] at hd
  obtain ⟨q, rfl⟩ := hd
  refine ⟨q, fun hq ↦ ?_, fun x ↦ ?_⟩
  · rw [totalDegree_mul_of_isDomain (by rintro rfl; simp at hrpos) hq] at hp
    omega
  · rw [← hr, polynomialEvalₗ_apply, map_mul, polynomialEvalₗ_apply, polynomialEvalₗ_apply]

end Affine.Simplex
