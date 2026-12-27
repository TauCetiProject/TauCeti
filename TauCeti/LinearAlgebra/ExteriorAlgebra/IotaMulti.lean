/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import TauCeti.Data.Fin.Sum
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import TauCeti.Data.Fin.Interleave
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.Logic.Equiv.Prod

/-!
# Wedge products of families of vectors

For a family `v : Fin (n + 1) → M`, the wedge product `ιMulti R n (v ∘ p.succAbove)` omits the
factor `v p`. Multiplying it on the left by `ι R (v p)` restores the full wedge product up to the
sign `(-1)^p` of moving `v p` back to position `p`
(`ExteriorAlgebra.ι_mul_ιMulti_comp_succAbove`). Multiplying by any other factor `ι R (v i)`
gives `0`, since `v i` then occurs twice (`ExteriorAlgebra.ι_mul_ιMulti_comp_succAbove_of_ne`).

These are the identities behind the expansion of a top-degree form `d(∑_p (-1)^p f_p v̂_p)`, as
in the coordinate expression of the exterior derivative of an `(n - 1)`-form.

Appending a vector `y` to `v : Fin n → M` multiplies the wedge product by `ι R y` on the right
(`ExteriorAlgebra.ιMulti_snoc`).

The wedge product of a basis `b` indexed by `Fin n` is a volume element: the coefficient `c` of
`c • ιMulti R n b` is determined by the product (`Module.Basis.smul_ιMulti_injective`).

For vectors `v : Fin (2 * N) → M` and coefficients `C j i k`, the product of the `N` two-forms
`∑ i k, C j i k • v i ∧ v k` is the signed sum over permutations
`∑ σ, sign σ * ∏ j, C j (σ (2 j)) (σ (2 j + 1))` times the wedge product of `v`
(`ExteriorAlgebra.prod_ofFn_sum_smul_ι_mul_ι`); the positions `2 j` and `2 j + 1` are written
with `TauCeti.finSumFinInterleaveEquiv N`.

A polynomial over the exterior algebra whose coefficients are vectors squares to zero, like a vector
(`ExteriorAlgebra.polynomial_mul_self_eq_zero`).
-/

public section

namespace ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Wedging the omitted factor `v p` back in front of `v ∘ p.succAbove` gives `(-1)^p` times the
full wedge product of `v`. -/
theorem ι_mul_ιMulti_comp_succAbove {n : ℕ} (v : Fin (n + 1) → M) (p : Fin (n + 1)) :
    ι R (v p) * ιMulti R n (v ∘ p.succAbove) = (-1 : R) ^ (p : ℕ) • ιMulti R (n + 1) v := by
  have hv : v ∘ p.succAbove = p.removeNth v := funext fun i ↦ (Fin.removeNth_apply p v i).symm
  -- `Matrix.vecCons` is defined as `Fin.cons`.
  have hcons : (Fin.cons (v p) (p.removeNth v) : Fin (n + 1) → M) =
      Matrix.vecCons (v p) (p.removeNth v) := rfl
  rw [hv, ι_mul_ιMulti, hcons, ← AlternatingMap.neg_one_pow_smul_map_insertNth,
    Fin.insertNth_self_removeNth]
  simp [← Int.cast_smul_eq_zsmul R]

/-- Wedging any factor `v i` other than the omitted one in front of `v ∘ p.succAbove` gives `0`,
since `v i` already occurs among the remaining factors. -/
theorem ι_mul_ιMulti_comp_succAbove_of_ne {n : ℕ} (v : Fin (n + 1) → M) {i p : Fin (n + 1)}
    (h : i ≠ p) : ι R (v i) * ιMulti R n (v ∘ p.succAbove) = 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
  rw [ι_mul_ιMulti]
  exact ιMulti_eq_zero_of_not_inj fun hinj ↦ Fin.succ_ne_zero k (hinj (by simp)).symm

/-- Deleting a non-initial factor from a wedge product `v₀ ∧ ⋯ ∧ vₙ₊₁` leaves `v₀` wedged with
the corresponding deletion from the tail. -/
theorem ιMulti_succ_removeNth_succ {n : ℕ} (v : Fin (n + 2) → M) (i : Fin (n + 1)) :
    ιMulti R (n + 1) (i.succ.removeNth v) =
      ι R (v 0) * ιMulti R n (i.removeNth (Matrix.vecTail v)) := by
  rw [ιMulti_succ_apply]
  congr 2
  ext j
  simp [Matrix.vecTail, Fin.removeNth_apply, Fin.succ_succAbove_succ]

/-- The wedge product of `v_1, …, v_n, y` is the wedge product of `v_1, …, v_n` times `y`. -/
theorem ιMulti_snoc {n : ℕ} (v : Fin n → M) (y : M) :
    ιMulti R (n + 1) (Fin.snoc v y) = ιMulti R n v * ι R y := by
  rw [← mul_one (ι R y), ← ιMulti_zero_apply (R := R) (Matrix.vecTail fun _ : Fin 1 ↦ y),
    ← ιMulti_succ_apply (fun _ : Fin 1 ↦ y), ιMulti_mul_ιMulti, Fin.append_right_eq_snoc]

/-- The wedge product of a basis is a volume element whose multiples have a unique coefficient:
`c • ιMulti R n b = d • ιMulti R n b` only if `c = d`. -/
theorem _root_.Module.Basis.smul_ιMulti_injective {n : ℕ} (b : Module.Basis (Fin n) R M) :
    Function.Injective fun c : R ↦ c • ιMulti R n b := fun c d h ↦ by
  simpa only [map_smul, liftAlternating_apply_ιMulti, Pi.single_eq_same, b.det_self,
    smul_eq_mul, mul_one] using
    congrArg (liftAlternating (Pi.single n b.det : ∀ i, M [⋀^Fin i]→ₗ[R] R)) h

/-- **A product of two-forms.** For vectors `v : Fin (2 * N) → M` and coefficients `C j i k`, the
product of the two-forms `∑ i k, C j i k • v i ∧ v k`, `j = 0, …, N - 1`, is the signed sum
`∑ σ, sign σ * ∏ j, C j (σ (2 j)) (σ (2 j + 1))` over the permutations of `Fin (2 * N)` times the
wedge product of `v`. -/
theorem prod_ofFn_sum_smul_ι_mul_ι {N : ℕ} (C : Fin N → Fin (2 * N) → Fin (2 * N) → R)
    (v : Fin (2 * N) → M) :
    (List.ofFn fun j ↦ ∑ p : Fin (2 * N) × Fin (2 * N),
      C j p.1 p.2 • (ι R (v p.1) * ι R (v p.2))).prod =
      (∑ σ : Equiv.Perm (Fin (2 * N)), ((σ.sign : ℤ) : R) *
        ∏ j, C j (σ (TauCeti.finSumFinInterleaveEquiv N (.inl j)))
          (σ (TauCeti.finSumFinInterleaveEquiv N (.inr j)))) • ιMulti R (2 * N) v := by
  set E := TauCeti.finSumFinInterleaveEquiv N
  -- Expand the product; a choice of a pair for each `j` is a function on the `2 N` positions.
  let F : (Fin (2 * N) → Fin (2 * N)) ≃ (Fin N → Fin (2 * N) × Fin (2 * N)) :=
    (E.symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivArrowProd _ _)
  have hF (g : Fin (2 * N) → Fin (2 * N)) (j : Fin N) :
      F g j = (g (E (.inl j)), g (E (.inr j))) := by
    simp [F]
  have key (g : Fin (2 * N) → Fin (2 * N)) :
      (List.ofFn fun j ↦ C j (F g j).1 (F g j).2 • (ι R (v (F g j).1) * ι R (v (F g j).2))).prod =
        (∏ j, C j (g (E (.inl j))) (g (E (.inr j)))) • ιMulti R (2 * N) (v ∘ g) := by
    have h := (MultilinearMap.mkPiAlgebraFin R N _).map_smul_univ
      (fun j ↦ C j (F g j).1 (F g j).2) fun j ↦ ι R (v (F g j).1) * ι R (v (F g j).2)
    simp only [MultilinearMap.mkPiAlgebraFin_apply, hF, RingHom.id_apply] at h
    simp only [hF, ιMulti_apply, Function.comp_apply]
    rw [h, TauCeti.prod_ofFn_mul_finSumFinInterleaveEquiv fun i ↦ ι R (v (g i))]
  have h := (MultilinearMap.mkPiAlgebraFin R N (ExteriorAlgebra R M)).map_sum
    fun j (p : Fin (2 * N) × Fin (2 * N)) ↦ C j p.1 p.2 • (ι R (v p.1) * ι R (v p.2))
  simp only [MultilinearMap.mkPiAlgebraFin_apply] at h
  rw [h, ← F.sum_comp, Finset.sum_smul]
  simp only [key]
  -- Only the bijective functions contribute.
  refine (Fintype.sum_of_injective
    (fun σ : Equiv.Perm (Fin (2 * N)) ↦ (σ : Fin (2 * N) → Fin (2 * N)))
    DFunLike.coe_injective _ _ (fun g hg ↦ ?_) fun σ ↦ ?_).symm
  · rw [AlternatingMap.map_eq_zero_of_not_injective, smul_zero]
    exact fun hinj ↦ hg ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj.of_comp), rfl⟩
  · rw [AlternatingMap.map_perm, mul_comm (_ : R), mul_smul, Units.smul_def,
      Int.cast_smul_eq_zsmul]

open Polynomial Finset in
/-- A polynomial over the exterior algebra whose coefficients are vectors squares to zero. -/
theorem polynomial_mul_self_eq_zero {f : (ExteriorAlgebra R M)[X]}
    (hf : ∀ i, f.coeff i ∈ LinearMap.range (ι R : M →ₗ[R] ExteriorAlgebra R M)) : f * f = 0 := by
  choose v hv using hf
  ext n
  rw [coeff_mul, coeff_zero]
  -- The terms with indices `(i, j)` and `(j, i)` cancel, and those with indices `(i, i)` vanish.
  refine sum_involution (fun ij _ ↦ ij.swap) (fun ij _ ↦ ?_) (fun ij _ h hij ↦ h ?_)
    (fun ij h ↦ by simpa [add_comm] using h) fun ij _ ↦ ij.swap_swap
  · simp [← hv]
  · rw [show ij.2 = ij.1 from congrArg Prod.fst hij, ← hv, ι_sq_zero]

end ExteriorAlgebra
