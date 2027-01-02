/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The image and the determinant of `id - f`

For endomorphisms `P` and `Q` of a module with `Q ∘ₗ P = id`, the endomorphism `id - Q` factors as
`(-Q) ∘ₗ (id - P)`, and `-Q` has a unit determinant, inverse to that of `-P`. So `det (id - Q)` is
nonzero exactly when `det (id - P)` is, over every commutative ring. For instance, the condition
`det (1 - φ_*) ≠ 0` on the map induced by a homeomorphism `φ` is the same for `φ` and `φ⁻¹`.
Likewise, when `P` and `Q` are inverse to each other, `id - Q` and `id - P` have the same image,
so `φ` and `φ⁻¹` have the same coinvariants `H ⧸ (1 - φ_*)`.

For the second iterate of any endomorphism `f`, the factorization `1 - f ∘ₗ f = (1 - f) ∘ₗ (1 + f)`
gives `det (1 - f ∘ₗ f) = det (1 - f) * det (1 + f)`. For every power, `1 - f` divides
`1 - f ^ n`, so `det (1 - f)` divides `det (1 - f ^ n)`.

For a polynomial family `c ↦ ∑ i ∈ S, c ^ e i • f i` of endomorphisms with positive exponents `e i`,
the determinant of `1 - ∑ i ∈ S, c ^ e i • f i` is a polynomial in `c` with value `1` at `c = 0`. So
over a domain it has only finitely many zeros.

## Main results

* `LinearMap.det_id_sub_ne_zero_iff_of_comp_eq_id`: if `Q ∘ₗ P = id`, then `det (id - Q) ≠ 0`
  exactly when `det (id - P) ≠ 0`.
* `LinearMap.range_id_sub_eq_of_comp_eq_id`: if `P` and `Q` are inverse to each other, then
  `id - Q` and `id - P` have the same image.
* `LinearMap.det_one_sub_comp_self`: `det (1 - f ∘ₗ f) = det (1 - f) * det (1 + f)`.
* `LinearMap.det_one_sub_dvd_det_one_sub_pow`: `det (1 - f)` divides `det (1 - f ^ n)`.
* `LinearMap.finite_setOf_det_one_sub_sum_pow_smul_eq_zero`: over a domain, a polynomial family of
  endomorphisms `f c` with `f 0 = 0` has `det (1 - f c) = 0` for finitely many scalars `c` only.
-/

public section

namespace LinearMap

/-- If `P` and `Q` are inverse to each other, then `id - Q` and `id - P` have the same image, since
`id - Q = -(id - P) ∘ₗ Q` and `id - P = -(id - Q) ∘ₗ P`. -/
theorem range_id_sub_eq_of_comp_eq_id {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P Q : M →ₗ[R] M} (hQP : Q ∘ₗ P = id) (hPQ : P ∘ₗ Q = id) :
    range (id - Q) = range (id - P) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨-Q z, by simp [← comp_apply P Q, hPQ, neg_add_eq_sub]⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨-P z, by simp [← comp_apply Q P, hQP, neg_add_eq_sub]⟩

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `Q ∘ₗ P = id`, then `det (id - Q) ≠ 0` exactly when `det (id - P) ≠ 0`, since
`id - Q = (-Q) ∘ₗ (id - P)` and `det (-Q)` is a unit, with inverse `det (-P)`. -/
theorem det_id_sub_ne_zero_iff_of_comp_eq_id {P Q : M →ₗ[R] M} (hQP : Q ∘ₗ P = id) :
    (id - Q).det ≠ 0 ↔ (id - P).det ≠ 0 := by
  have hsplit : id - Q = (-Q) ∘ₗ (id - P) := by
    rw [comp_sub, comp_id, neg_comp, hQP]
    abel
  have hunit : IsUnit (-Q).det :=
    .of_mul_eq_one _ (by rw [← det_comp, neg_comp, comp_neg, neg_neg, hQP, det_id])
  rw [hsplit, det_comp, ne_eq, ne_eq, hunit.mul_right_eq_zero]

/-- The determinant of `1 - f ∘ₗ f` is `det (1 - f) * det (1 + f)`, by the factorization
`1 - f ∘ₗ f = (1 - f) ∘ₗ (1 + f)`. -/
theorem det_one_sub_comp_self (f : M →ₗ[R] M) :
    (1 - f ∘ₗ f).det = (1 - f).det * (1 + f).det := by
  rw [← Module.End.mul_eq_comp, ← map_mul, mul_add, mul_one, sub_mul, one_mul, sub_add_sub_cancel]

/-- The determinant of `1 - f` divides that of `1 - f ^ n`, since `1 - f` divides `1 - f ^ n`
(`one_sub_dvd_one_sub_pow`). In particular `1 - f` is nondegenerate when `1 - f ^ n` is. -/
theorem det_one_sub_dvd_det_one_sub_pow (f : M →ₗ[R] M) (n : ℕ) :
    (1 - f).det ∣ (1 - f ^ n).det :=
  map_dvd LinearMap.det (one_sub_dvd_one_sub_pow f n)

/-- Over a domain, `det (1 - ∑ i ∈ S, c ^ e i • f i)` vanishes for only finitely many scalars `c`,
if all exponents `e i` are positive. -/
theorem finite_setOf_det_one_sub_sum_pow_smul_eq_zero [IsDomain R] {ι : Type*} {S : Finset ι}
    {e : ι → ℕ} (f : ι → Module.End R M) (he : ∀ i ∈ S, e i ≠ 0) :
    {c : R | LinearMap.det (1 - ∑ i ∈ S, c ^ e i • f i) = 0}.Finite := by
  classical
  by_cases hM : ∃ s : Finset M, Nonempty (Module.Basis s R M)
  · obtain ⟨s, ⟨b⟩⟩ := hM
    -- the determinant is the value at `c` of a polynomial whose value at `0` is `1`
    let P : Matrix s s (Polynomial R) :=
      1 - ∑ i ∈ S, (Polynomial.X ^ e i : Polynomial R) • (toMatrix b b (f i)).map Polynomial.C
    have hP (c : R) : P.det.eval c = LinearMap.det (1 - ∑ i ∈ S, c ^ e i • f i) := by
      have hPc : (Polynomial.evalRingHom c).mapMatrix P =
          toMatrix b b (1 - ∑ i ∈ S, c ^ e i • f i) := by
        ext i j
        simp [P, Matrix.sum_apply, Matrix.one_apply, apply_ite (Polynomial.eval c),
          Polynomial.eval_finsetSum, toMatrix_one, mul_comm (c ^ _)]
      rw [← det_toMatrix b, ← hPc, ← RingHom.map_det, Polynomial.coe_evalRingHom]
    have hP₀ : P.det ≠ 0 := fun h ↦ by
      have h₁ := hP 0
      rw [h, Finset.sum_eq_zero fun i hi ↦ by rw [zero_pow (he i hi), zero_smul]] at h₁
      simp at h₁
    exact (Polynomial.finite_setOfPred_isRoot hP₀).subset fun c hc ↦ (hP c).trans hc
  · simp [coe_det, hM]

end LinearMap
