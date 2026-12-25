/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.RingTheory.MvPolynomial.RaviartThomas

/-!
# Affine pullback of Raviart–Thomas fields

The inverse linear part of an affine equivalence sends the radial term of the
composed field to a radial term plus a polynomial field of degree at most `k`.
The extra polynomial comes from the translation.
-/

public section

open MvPolynomial TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {k : ℕ}

local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℝ κ

/-- The contravariant affine pullback, omitting the constant determinant factor,
carries Raviart–Thomas fields to Raviart–Thomas fields of the same order. -/
theorem AffineEquiv.exists_raviartThomas_pullback (e : E ≃ᵃ[ℝ] F)
    {v : κ → MvPolynomial κ ℝ} (hv : v ∈ raviartThomas κ ℝ k) :
    ∃ w ∈ raviartThomas ι ℝ k, ∀ x : E,
      WithLp.toLp 2 (fun i ↦ polynomialEvalₗ ι (w i) x) =
        e.linear.symm (WithLp.toLp 2 fun j ↦ polynomialEvalₗ κ (v j) (e x)) := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_raviartThomas.mp hv
  let P (x : E) : F := WithLp.toLp 2 fun j ↦ polynomialEvalₗ κ (p j) (e x)
  let Q := polynomialEvalₗ κ q ∘ e
  have hP (j : κ) : (fun x ↦ P x j) ∈ polynomialsDegLE ι k :=
    comp_affineMap_mem_polynomialsDegLE ((polynomialEvalₗ_mem_polynomialsDegLE_iff κ k
      (p j)).mpr (mem_polyFieldsTotalDegreeLE.mp hp j)) e.toAffineMap
  have hQ : Q ∈ polynomialsDegLE ι k :=
    comp_affineMap_mem_polynomialsDegLE
      ((polynomialEvalₗ_mem_polynomialsDegLE_iff κ k q).mpr hq.totalDegree_le) e.toAffineMap
  -- Translation contributes only a polynomial of degree at most k.
  have h (i : ι) : (fun x ↦ e.linear.symm (P x) i + e.linear.symm (e 0) i * Q x) ∈
      polynomialsDegLE ι k := by
    have hlin := e.linear.symm.toLinearMap.toAffineMap.apply_mem_polynomialsDegLE_one i
    exact add_mem (by simpa only [one_mul, LinearMap.coe_toAffineMap, Function.comp_def,
      LinearEquiv.coe_toLinearMap] using comp_mem_polynomialsDegLE hlin hP)
      ((polynomialsDegLE ι k).smul_mem (e.linear.symm (e 0) i) hQ)
  choose r hr her using fun i ↦ (mem_polynomialsDegLE_iff ι).mp (h i)
  obtain ⟨s, hs, hes⟩ := (mem_polynomialsDegLE_iff ι).mp hQ
  refine ⟨r + xMul s, add_mem (polyFieldsTotalDegreeLE_le_raviartThomas k
    (mem_polyFieldsTotalDegreeLE.mpr hr)) (xMul_mem_raviartThomas_of_totalDegree_le hs), ?_⟩
  intro x
  have he : e x = e.linear x + e 0 := by
    simpa only [vadd_eq_add, add_zero] using e.map_vadd (0 : E) x
  have hv : WithLp.toLp 2 (fun j ↦ polynomialEvalₗ κ ((p + xMul q) j) (e x)) =
      P x + Q x • e x := by
    ext j
    simp [P, Q, xMul_apply, mul_comm]
  rw [hv, map_add, map_smul, he, map_add, LinearEquiv.symm_apply_apply]
  ext i
  simp only [Pi.add_apply, map_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, her,
    xMul_apply]
  have hsx := congrFun hes x
  simp only [polynomialEvalₗ_apply, map_mul, eval_X] at hsx ⊢
  rw [hsx]
  ring
