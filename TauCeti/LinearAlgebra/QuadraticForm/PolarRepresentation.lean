/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal
public import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
public import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.QuadraticForm.FppfNormalForm
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Quadratic forms as polar values of a nondegenerate form

Let `q` be a nondegenerate quadratic form on `Aˡ` over a commutative ring `A`, with coefficient
matrix `M` and polar form `b_q`. If `l` is even, the Gram matrix `M + Mᵀ` of `b_q` is invertible, so
every quadratic form on `Aˡ` is `x ↦ b_q(x, E x)` for some matrix `E`.

If `l` is odd, this fails when `2` is not invertible: over a field of characteristic two `b_q` has a
nonzero radical, and `x ↦ b_q(x, E x)` vanishes on it. But `q` does not vanish there. This file
shows that, for every `l`, **every quadratic form on `Aˡ` is `x ↦ b_q(x, E x) + c q(x)`** for some
matrix `E` and some scalar `c`. Moreover, if its coefficients lie in an ideal `I`, then `E` and `c`
can be chosen with entries in `I`. These are the equations for the infinitesimal deformations of the
isometries of `q`.

In odd rank, the solution is explicit for the standard split form, and it can be transported along
isometries. In general `q` is split over a faithfully flat algebra, and since the equations are
linear in `E` and `c`, their solutions descend (`LinearMap.one_tmul_mem_range_baseChange_iff`).

## Main results

* `QuadraticForm.IsDiscrNondegenerate.exists_isAltMod_sub_mul_add_smul`: the statement above, in
  terms of matrices: two matrices have the same quadratic form when their difference is alternating
  (`Matrix.isAltMod_bot_iff`).
-/

public section

open Matrix
open scoped TensorProduct
open TauCeti.QuadraticForm (splitForm splitForm_single polar_splitForm_single)

namespace QuadraticForm

universe u

/-- Every quadratic form is `x ↦ b(x, E x) + c q(x)`, where `q` is the form of the matrix `M` and
`b` is its polar form. -/
private def IsRepresenting {ι A : Type*} [Fintype ι] [CommRing A] (M : Matrix ι ι A) : Prop :=
  ∀ C : Matrix ι ι A, ∃ (E : Matrix ι ι A) (c : A), IsAltMod ⊥ (C - ((M + Mᵀ) * E + c • M))

section Transport

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]

/-- The explicit solution when `J` is a right inverse of the polar Gram matrix up to the matrix unit
at `m`, that is `(M + Mᵀ) J = 1 - e_mm`, and the diagonal coefficient of `M` at `m` is `1`. -/
private theorem isRepresenting_of_mul_eq {M J : Matrix ι ι A} {m : ι}
    (hJ : (M + Mᵀ) * J = 1 - single m m 1) (hm : M m m = 1) : IsRepresenting M := fun C ↦ by
  set e : Matrix ι ι A := single m m 1 with he
  set D := C - C m m • M with hD
  have hDm : D m m = 0 := by simp [hD, hm]
  have hee : e * e = e := by simp [he]
  have het : eᵀ = e := by simp [he]
  have heD : e * Dᵀ * e = 0 := by simp [he, hDm]
  refine ⟨J * (D - e * D + Dᵀ * e), C m m, ?_⟩
  have h : C - ((M + Mᵀ) * (J * (D - e * D + Dᵀ * e)) + C m m • M) = e * D - (e * D)ᵀ := by
    calc _ = D - (1 - e) * (D - e * D + Dᵀ * e) := by rw [← Matrix.mul_assoc, hJ, hD]; abel
      _ = e * D - Dᵀ * e + (e * D - e * e * D) + e * Dᵀ * e := by noncomm_ring
      _ = _ := by rw [hee, heD, sub_self, transpose_mul, het, add_zero, add_zero]
  rw [h]
  exact isAltMod_sub_transpose ⊥ _

/-- The property is invariant under invertible changes of coordinates. -/
private theorem IsRepresenting.of_congr {M M' : Matrix ι ι A} (hM' : IsRepresenting M')
    (W : GL ι A) (hW : IsAltMod ⊥ (W.valᵀ * M' * W.val - M)) : IsRepresenting M := fun C ↦ by
  set V := W⁻¹.val
  have hWV : W.val * V = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hVW : V * W.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hVWt : W.valᵀ * Vᵀ = 1 := by rw [← transpose_mul, hVW, transpose_one]
  obtain ⟨E, c, h⟩ := hM' (Vᵀ * C * V)
  refine ⟨V * E * W.val, c, ?_⟩
  have e : C - ((M + Mᵀ) * (V * E * W.val) + c • M) =
      W.valᵀ * (Vᵀ * C * V - ((M' + M'ᵀ) * E + c • M')) * W.val +
        c • (W.valᵀ * M' * W.val - M) := by
    have h1 : W.valᵀ * (Vᵀ * C * V) * W.val = C := by
      calc _ = (W.valᵀ * Vᵀ) * C * (V * W.val) := by simp only [Matrix.mul_assoc]
        _ = C := by rw [hVWt, hVW, Matrix.one_mul, Matrix.mul_one]
    have h2 : (M + Mᵀ) * (V * E * W.val) = W.valᵀ * ((M' + M'ᵀ) * E) * W.val := by
      calc _ = W.valᵀ * (M' + M'ᵀ) * (W.val * V) * E * W.val := by
            rw [← hW.transpose_mul_add_transpose_mul]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hWV, Matrix.mul_one, Matrix.mul_assoc W.valᵀ]
    rw [h2, Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.mul_add W.valᵀ, Matrix.add_mul _ _ W.val,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    abel
  rw [e]
  exact (h.transpose_mul_mul _).add (hW.smul c)

end Transport

section Split

variable (A : Type*) [CommRing A] (n : ℕ)

/-- The property for the split form of odd rank. -/
private theorem isRepresenting_splitForm :
    IsRepresenting (coefficientMatrix (splitForm A (2 * n + 1)) (Pi.basisFun A _)) := by
  set m : Fin (2 * n + 1) := ⟨n, by omega⟩ with hmdef
  have hrev (i : Fin (2 * n + 1)) : i = i.rev ↔ i = m := by
    simp only [Fin.ext_iff, Fin.val_rev, hmdef]
    omega
  refine isRepresenting_of_mul_eq (m := m)
    (J := of fun i j ↦ if i = j.rev ∧ i ≠ m then 1 else 0) ?_ ?_
  · rw [← toMatrix_polarBilin_eq_coefficientMatrix_add_transpose]
    ext i k
    rw [Matrix.mul_apply, Finset.sum_eq_single k.rev (fun j _ hj ↦ by simp [hj]) (by simp)]
    have hk : k.rev = m ↔ k = m := by
      rw [← hrev, ← hrev, Fin.rev_rev, eq_comm]
    have hk' : k.rev = k.rev.rev ↔ k = m := (hrev _).trans hk
    rw [LinearMap.BilinForm.toMatrix_apply, QuadraticMap.polarBilin_apply_apply,
      Pi.basisFun_apply, Pi.basisFun_apply, polar_splitForm_single, of_apply, Matrix.sub_apply,
      Matrix.one_apply, single_apply]
    by_cases h : k = m
    · rw [h]
      have hm : m.rev = m := ((hrev m).mpr rfl).symm
      by_cases hi : i = m
      · simp [hi, hm]
      · simp [hi, Ne.symm hi, hm]
    · rw [ite_eq_right (hk'.not.mpr h), ite_eq_left ⟨rfl, hk.not.mpr h⟩, Fin.rev_rev]
      simp [Ne.symm h, Pi.single_apply, eq_comm]
  · rw [coefficientMatrix_apply, ite_eq_left rfl, Pi.basisFun_apply, splitForm_single,
      ite_eq_left ((hrev m).mpr rfl), one_mul]

end Split

section Descent

variable {ι R : Type*} [CommRing R]

/-- The coefficients of the quadratic form of a matrix `N`: the entries `N i i` and the sums
`N i j + N j i` for `i ≠ j`. -/
private def formCoeff [DecidableEq ι] : Matrix ι ι R →ₗ[R] ι × ι → R where
  toFun N p := if p.1 = p.2 then N p.1 p.1 else N p.1 p.2 + N p.2 p.1
  map_add' N N' := by
    ext p
    simp only [Matrix.add_apply, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c N := by
    ext p
    simp only [Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

section

variable [DecidableEq ι]

private theorem formCoeff_apply (N : Matrix ι ι R) (p : ι × ι) :
    formCoeff N p = if p.1 = p.2 then N p.1 p.1 else N p.1 p.2 + N p.2 p.1 :=
  rfl

private theorem formCoeff_eq_zero_iff {N : Matrix ι ι R} : formCoeff N = 0 ↔ IsAltMod ⊥ N := by
  simp only [isAltMod_iff, Ideal.mem_bot, funext_iff, Prod.forall, formCoeff_apply, Pi.zero_apply]
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa using h i i, fun i j ↦ ?_⟩, fun h i j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp [show N i i = 0 by simpa using h i i]
    · simpa [hij] using h i j
  · split_ifs
    exacts [h.1 i, h.2 i j]

private theorem formCoeff_map {S : Type*} [CommRing S] (f : R →+* S) (N : Matrix ι ι R) :
    formCoeff (N.map f) = f ∘ formCoeff N := by
  ext p
  simp only [formCoeff_apply, map_apply, Function.comp_apply, apply_ite f, map_add]

end

/-- The property descends along faithfully flat algebras. -/
private theorem IsRepresenting.of_map [Fintype ι] (S : Type*) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {M : Matrix ι ι R}
    (hM : IsRepresenting (M.map (algebraMap R S))) : IsRepresenting M := fun C ↦ by
  classical
  -- The equations are linear in `(E, c)`, with coefficients in `R`.
  let F : Matrix ι ι R × R →ₗ[R] ι × ι → R := formCoeff ∘ₗ
    (LinearMap.mulLeft R (M + Mᵀ)).coprod (LinearMap.toSpanSingleton R _ M)
  have hF (E : Matrix ι ι R) (c : R) : F (E, c) = formCoeff ((M + Mᵀ) * E + c • M) := by simp [F]
  suffices h : formCoeff C ∈ LinearMap.range F by
    obtain ⟨⟨E, c⟩, h⟩ := h
    refine ⟨E, c, formCoeff_eq_zero_iff.mp ?_⟩
    rw [map_sub, ← hF, h, sub_self]
  set f := algebraMap R S
  -- Compare vectors in `S ⊗ R^κ = S^κ`.
  let e := TensorProduct.piScalarRight R S S (ι × ι)
  have he (s : S) (v : ι × ι → R) : e (s ⊗ₜ v) = s • (f ∘ v) := by
    ext p
    simp [e, f, Algebra.smul_def, mul_comm]
  obtain ⟨E, c, h⟩ := hM (C.map f)
  have hP : M.map f + (M.map f)ᵀ = (M + Mᵀ).map f := by
    rw [Matrix.map_add _ (map_add f), transpose_map]
  rw [← formCoeff_eq_zero_iff, map_sub, sub_eq_zero, hP, map_add, map_smul] at h
  have hE (i j : ι) : (M + Mᵀ).map f * single i j (E i j) =
      E i j • ((M + Mᵀ) * single i j 1).map f := by
    rw [Matrix.map_mul, map_single, map_one, ← Matrix.mul_smul, smul_single, smul_eq_mul, mul_one]
  rw [← LinearMap.one_tmul_mem_range_baseChange_iff (A := S)]
  refine ⟨∑ i, ∑ j, E i j ⊗ₜ (single i j 1, 0) + c ⊗ₜ (0, 1), e.injective ?_⟩
  simp only [map_add, map_sum, LinearMap.baseChange_tmul, he, hF, one_smul, zero_smul, add_zero,
    Matrix.mul_zero, zero_add, ← formCoeff_map]
  rw [h]
  conv_rhs => rw [matrix_eq_sum_single E]
  simp only [Matrix.mul_sum, map_sum, hE, map_smul]

end Descent

/-- A nondegenerate form represents all forms. -/
private theorem IsDiscrNondegenerate.isRepresenting {A : Type u} [CommRing A] {l : ℕ}
    {q : QuadraticForm A (Fin l → A)} (hq : q.IsDiscrNondegenerate) :
    IsRepresenting (coefficientMatrix q (Pi.basisFun A _)) := by
  obtain hl | ⟨n, rfl⟩ := Nat.even_or_odd l
  · -- In even rank the polar form is perfect.
    have h := (isDiscrNondegenerate_iff_of_even (Pi.basisFun A (Fin l)) (by simpa using hl)).mp hq
    rw [polarDiscr_def, toMatrix_polarBilin_eq_coefficientMatrix_add_transpose] at h
    set M := coefficientMatrix q (Pi.basisFun A (Fin l))
    refine fun C ↦ ⟨(M + Mᵀ)⁻¹ * C, 0, ?_⟩
    rw [zero_smul, add_zero, mul_nonsing_inv_cancel_left _ _ h, sub_self]
    exact .zero
  obtain ⟨S, _, _, P, _, hP⟩ := isFlatLocallySplit_iff.mp hq.isFlatLocallySplit
  refine .of_map S ((isRepresenting_splitForm S n).of_congr P ?_)
  rw [isAltMod_bot_iff]
  intro x
  have h := isSplitting_iff.mp hP x
  rw [baseChangeForm_apply, ← baseChangeForm_self (splitForm S _), baseChangeForm_apply,
    Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] at h
  rw [sub_mulVec, dotProduct_sub, Matrix.dotProduct_transpose_mul_mul_mulVec, h, sub_self]

/-- **Every quadratic form is `x ↦ b_q(x, E x) + c q(x)`**, for `q` nondegenerate over any
commutative ring, with coefficient matrix `M`: for every matrix `C` with entries in an ideal `I`
there are a matrix `E` with entries in `I` and a scalar `c ∈ I` such that `C` and
`(M + Mᵀ) E + c M` have the same quadratic form. Nothing is assumed of `2`. -/
theorem IsDiscrNondegenerate.exists_isAltMod_sub_mul_add_smul {A : Type u} [CommRing A] {l : ℕ}
    {q : QuadraticForm A (Fin l → A)} (hq : q.IsDiscrNondegenerate) {I : Ideal A}
    {C : Matrix (Fin l) (Fin l) A} (hC : ∀ i j, C i j ∈ I) :
    letI M := coefficientMatrix q (Pi.basisFun A (Fin l))
    ∃ (E : Matrix (Fin l) (Fin l) A) (c : A), (∀ i j, E i j ∈ I) ∧ c ∈ I ∧
      IsAltMod ⊥ (C - ((M + Mᵀ) * E + c • M)) := by
  set M := coefficientMatrix q (Pi.basisFun A (Fin l))
  -- Solve the equation for the matrix units, and combine the solutions linearly.
  choose E c h using fun p : Fin l × Fin l ↦ hq.isRepresenting (single p.1 p.2 1)
  refine ⟨∑ p, C p.1 p.2 • E p, ∑ p, C p.1 p.2 * c p,
    fun i j ↦ ?_, sum_mem fun p _ ↦ I.mul_mem_right _ (hC _ _), ?_⟩
  · rw [Matrix.sum_apply]
    exact sum_mem fun p _ ↦ I.mul_mem_right _ (hC _ _)
  have hCsum : C = ∑ p : Fin l × Fin l, C p.1 p.2 • single p.1 p.2 (1 : A) := by
    conv_lhs => rw [matrix_eq_sum_single C]
    simp [Fintype.sum_prod_type]
  have e : C - ((M + Mᵀ) * ∑ p, C p.1 p.2 • E p + (∑ p, C p.1 p.2 * c p) • M) =
      ∑ p : Fin l × Fin l, C p.1 p.2 • (single p.1 p.2 1 - ((M + Mᵀ) * E p + c p • M)) := by
    conv_lhs => enter [1]; rw [hCsum]
    simp only [Matrix.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      smul_sub, smul_add, Matrix.mul_smul, mul_smul]
  rw [e]
  exact Finset.sum_induction _ (IsAltMod ⊥) (fun _ _ ↦ .add) .zero fun p _ ↦ (h p).smul _

end QuadraticForm
