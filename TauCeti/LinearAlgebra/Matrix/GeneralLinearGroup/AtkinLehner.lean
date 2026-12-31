/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.GeneralLinearGroup.innerAut` occurs in `innerAut_atkinLehnerUnitGL_apply`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
public import Mathlib.LinearAlgebra.Matrix.Notation
-- The Iwahori subgroup occurs in the statement that `w_ϖ` normalizes it.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
-- Non-public: `fin_cases` and `Matrix.det_fin_two` are used only in proofs.
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
-- Non-public: `TauCeti.scalar_mem_center` is used only in a proof.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# The Atkin–Lehner element of `GL₂` attached to a unit

For a unit `u` of a commutative semiring `K`, the **Atkin–Lehner element** is

```text
w_u = (0 1; u 0) ∈ GL₂(K),   w_u⁻¹ = (0 u⁻¹; 1 0),   w_u² = u,
```

(`TauCeti.atkinLehnerUnitGL`). Conjugation by it exchanges the diagonal entries of a `2 × 2`
matrix and swaps the off-diagonal entries, rescaled by `u` and `u⁻¹`:

```text
w_u (a b; c d) w_u⁻¹ = (d, u⁻¹c; u b, a).
```

Since `w_u²` is a scalar, conjugation by `w_u` is an involution, and conjugation by `w_u⁻¹` is
given by the same formula. For `u = r` an element of a ring `A` invertible in `K`, conjugation by
`w_r` normalizes the standard order `O₀(r)` of `M₂(K)`; see
`TauCeti/RingTheory/IntegralOrder/AtkinLehner.lean`.

This element is parametrised by a unit of an arbitrary commutative semiring. It is unrelated to
the real Atkin–Lehner matrices `TauCeti.atkinLehnerGL` of the theory of modular forms, which are
attached to an integer matrix of a prescribed shape.

## Main definitions

* `TauCeti.atkinLehnerUnitGL u`: the Atkin–Lehner element `(0 1; u 0)` of `GL₂(K)`.

## Main results

* `TauCeti.atkinLehnerUnitGL_mul_self`: `w_u² = u`; in particular `w_u²` is central
  (`TauCeti.atkinLehnerUnitGL_mul_self_mem_center`).
* `TauCeti.innerAut_atkinLehnerUnitGL_apply`: the entries of `w_u x w_u⁻¹`.
* `TauCeti.inv_mul_mul_atkinLehnerUnitGL`: the entries of `w_u⁻¹ x w_u`, given by the same
  formula.
* `TauCeti.det_coe_atkinLehnerUnitGL`, `TauCeti.det_atkinLehnerUnitGL`: the determinant of `w_u` is
  `-u`, as an element of `K` and as a unit.
* `TauCeti.atkinLehnerUnitGL_mem_normalizer_map_iwahori`: over a local ring with maximal ideal
  `(ϖ)`, `w_ϖ` normalizes the Iwahori subgroup of `GL₂`.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160, for
  the involution `(0 1; N 0)` of the level `Γ₀(N)`.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti

section CommSemiring

variable {K : Type*} [CommSemiring K]

/-- The **Atkin–Lehner element** `w_u = (0 1; u 0)` of `GL₂(K)` for a unit `u` of `K`, with inverse
`(0 u⁻¹; 1 0)` and square the scalar `u` (`TauCeti.atkinLehnerUnitGL_mul_self`). -/
def atkinLehnerUnitGL (u : Kˣ) : GL (Fin 2) K where
  val := !![0, 1; (u : K), 0]
  inv := !![0, ((u⁻¹ : Kˣ) : K); 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp]
theorem coe_atkinLehnerUnitGL (u : Kˣ) :
    (atkinLehnerUnitGL u : Matrix (Fin 2) (Fin 2) K) = !![0, 1; (u : K), 0] :=
  (rfl)

@[simp]
theorem coe_atkinLehnerUnitGL_inv (u : Kˣ) :
    (↑(atkinLehnerUnitGL u)⁻¹ : Matrix (Fin 2) (Fin 2) K) = !![0, ((u⁻¹ : Kˣ) : K); 1, 0] :=
  (rfl)

/-- The square of the Atkin–Lehner element `w_u` is the scalar `u`. -/
theorem atkinLehnerUnitGL_mul_self (u : Kˣ) :
    atkinLehnerUnitGL u * atkinLehnerUnitGL u = u • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Units.smul_def]

/-- The square of the Atkin–Lehner element `w_u` is central. -/
theorem atkinLehnerUnitGL_mul_self_mem_center (u : Kˣ) :
    atkinLehnerUnitGL u * atkinLehnerUnitGL u ∈ Subgroup.center (GL (Fin 2) K) := by
  have h : atkinLehnerUnitGL u * atkinLehnerUnitGL u = GeneralLinearGroup.scalar (Fin 2) u := by
    rw [atkinLehnerUnitGL_mul_self]
    ext i j
    simp [Units.smul_def, Matrix.diagonal_apply, Matrix.one_apply]
  exact h ▸ scalar_mem_center u

/-- **Conjugation by the Atkin–Lehner element**: `w_u (a b; c d) w_u⁻¹ = (d, u⁻¹c; u b, a)`. This
is not a simp lemma: simp rewrites `innerAut` with `innerAut_apply` first. -/
theorem innerAut_atkinLehnerUnitGL_apply (u : Kˣ) (x : Matrix (Fin 2) (Fin 2) K) :
    innerAut (atkinLehnerUnitGL u) x =
      !![x 1 1, ((u⁻¹ : Kˣ) : K) * x 1 0; u * x 0 1, x 0 0] := by
  rw [innerAut_apply, coe_atkinLehnerUnitGL, coe_atkinLehnerUnitGL_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Conjugation by the inverse of the Atkin–Lehner element agrees with conjugation by it, as `w_u²`
is a scalar: `w_u⁻¹ (a b; c d) w_u = (d, u⁻¹c; u b, a)`. -/
theorem inv_mul_mul_atkinLehnerUnitGL (u : Kˣ) (x : Matrix (Fin 2) (Fin 2) K) :
    (↑(atkinLehnerUnitGL u)⁻¹ : Matrix (Fin 2) (Fin 2) K) * x * atkinLehnerUnitGL u =
      !![x 1 1, ((u⁻¹ : Kˣ) : K) * x 1 0; u * x 0 1, x 0 0] := by
  rw [coe_atkinLehnerUnitGL, coe_atkinLehnerUnitGL_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

end CommSemiring

/-- The determinant of the matrix of the Atkin–Lehner element `w_u` is `-u`. -/
theorem det_coe_atkinLehnerUnitGL {K : Type*} [CommRing K] (u : Kˣ) :
    (atkinLehnerUnitGL u : Matrix (Fin 2) (Fin 2) K).det = -u := by
  simp [Matrix.det_fin_two]

/-- The determinant of the Atkin–Lehner element `w_u`, as a unit, is `-u`. -/
@[simp]
theorem det_atkinLehnerUnitGL {K : Type*} [CommRing K] (u : Kˣ) :
    GeneralLinearGroup.det (atkinLehnerUnitGL u) = -u :=
  Units.ext (det_coe_atkinLehnerUnitGL u)

/-- **The Atkin–Lehner element of a generator of the maximal ideal normalizes the Iwahori
subgroup.** For a local ring `R` with maximal ideal `(ϖ)` and a commutative `R`-algebra `K` in which
`ϖ` is a unit, `w_ϖ⁻¹ (a b; ϖ c d) w_ϖ = (d c; ϖ b a)`. -/
theorem atkinLehnerUnitGL_mem_normalizer_map_iwahori {R K : Type*} [CommRing R] [IsLocalRing R]
    [CommRing K] [Algebra R K] {ϖ : R} (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) {u : Kˣ}
    (hu : (u : K) = algebraMap R K ϖ) :
    atkinLehnerUnitGL u ∈ Subgroup.normalizer
      ((iwahori (Fin 2) R).map (GeneralLinearGroup.map (algebraMap R K)) :
        Set (GL (Fin 2) K)) := by
  have key {x : GL (Fin 2) K}
      (hx : x ∈ (iwahori (Fin 2) R).map (GeneralLinearGroup.map (algebraMap R K))) :
      (atkinLehnerUnitGL u)⁻¹ * x * atkinLehnerUnitGL u ∈
        (iwahori (Fin 2) R).map (GeneralLinearGroup.map (algebraMap R K)) := by
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
      (hϖ ▸ mem_upperTriangularCongruenceSubgroup_iff.1 hg Fin.zero_lt_one)
    have hdet : IsUnit (!![g 1 1, c; ϖ * g 0 1, g 0 0]).det := by
      convert (GeneralLinearGroup.det g).isUnit using 1
      rw [GeneralLinearGroup.val_det_apply, det_fin_two_of, det_fin_two, ← hc]
      ring
    refine ⟨GeneralLinearGroup.mk'' _ hdet, mem_upperTriangularCongruenceSubgroup_iff.2 ?_,
      Units.ext ?_⟩
    · simp [Fin.forall_fin_two, hϖ, Ideal.mul_mem_right]
    · rw [Units.val_mul, Units.val_mul, inv_mul_mul_atkinLehnerUnitGL]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← hc, ← hu, mul_comm _ (u : K)]
  refine Subgroup.mem_normalizer_iff''.2 fun x ↦ ⟨key, fun hx ↦ ?_⟩
  -- Conjugating twice by `w_ϖ` changes nothing, as `w_ϖ²` is central.
  convert key hx using 1
  have h := Subgroup.mem_center_iff.1 (atkinLehnerUnitGL_mul_self_mem_center u) x
  calc x = (atkinLehnerUnitGL u * atkinLehnerUnitGL u)⁻¹ *
        (x * (atkinLehnerUnitGL u * atkinLehnerUnitGL u)) := by rw [h, inv_mul_cancel_left]
    _ = _ := by group

end TauCeti
