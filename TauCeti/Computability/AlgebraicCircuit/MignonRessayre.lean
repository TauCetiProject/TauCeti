/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.MvPolynomial.Hessian
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.PrescribedValues

/-!
# The Mignon--Ressayre lower bound for the permanent

If the permanent of the generic `m × m` matrix over a field `F` is the determinant of an `n × n`
matrix `A` whose entries have total degree at most `1`, and either `ringChar F = 0` or
`m ≤ ringChar F`, then `m ^ 2 ≤ 2 * n` (`TauCeti.sq_le_two_mul_of_det_eq_permanent`).

The proof compares ranks of evaluated formal Hessian matrices (`MvPolynomial.hessianEval`, from
`TauCeti.Algebra.MvPolynomial.Hessian`) at a zero of the permanent:

1. **Affine chain rule (`MvPolynomial.rank_hessianEval_aeval_le`)**: degree-`≤ 1` polynomial
   substitutions do not increase Hessian rank.
2. **Singular determinant bound (`TauCeti.rank_hessianEval_det_le`)**: at any singular `n × n`
   matrix `Y` over any field `F`, the Hessian `H` of the generic determinant satisfies
   `H.rank ≤ 2 * n`. Choosing a nonzero `v` with `Y *ᵥ v = 0`, matrices `Z` with `Z *ᵥ v = 0` form
   a subspace `W` of codimension at most `n` that is totally isotropic for `Matrix.toBilin' Hᵀ`
   (by applying `MvPolynomial.hessianEval_aeval_of_totalDegree_le_one` to
   `det (Y + s Z + t Z') = 0`), whence `H.rank ≤ 2 * n` by
   `LinearMap.BilinForm.finrank_add_finrank_orthogonal'`.
3. **Invertible Hessian of the permanent
   (`TauCeti.exists_eval_permanent_eq_zero_isUnit_hessianEval`)**: for `m = 2`, the permanent
   vanishes at `0` and its Hessian is an involution of rank `4` in every characteristic. For
   `m ≥ 3`, at `permanentZeroPoint m F` (entry `1 - m` at `(0, 0)` and `1` elsewhere), the
   permanent vanishes and its Hessian is `(m - 3)! • ((m - 2) • (K ⊗ K) - m • (K' ⊗ K'))`,
   invertible whenever `m - 1`, `m - 2`, and `(m - 3)!` are nonzero in `F`.

## References

* T. Mignon and N. Ressayre, *A quadratic bound for the determinant and permanent problem*,
  Int. Math. Res. Not. 2004, no. 79, 4241--4253 (introduced the Hessian-rank method over `ℂ` and
  the zero point `(1 - m, 1, ..., 1)`).
* J.-Y. Cai, X. Chen, and D. Li, *Quadratic lower bound for permanent vs. determinant in any
  characteristic*, Comput. Complexity 19 (2010), 37--56, Section 2.1, pp. 41--42, Theorem 2.2
  (extended the quadratic lower bound to positive characteristic `≠ 2`).
* R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity*, version 9.0.3,
  Lemma 7.2, Corollary 7.3, and Theorem 7.4, pp. 69--70 (exposition followed here for the singular
  determinant Hessian rank bound and the permanent Hessian computation).
* P. Bürgisser, *Completeness classes in algebraic complexity theory*, arXiv:2406.06217v1 (2024),
  Theorem 2.36, p. 17.
-/

public section

noncomputable section

open MvPolynomial Finset Matrix

namespace TauCeti

/-! ### Rank of the Hessian of the determinant at a singular matrix -/

section SingularDet

private theorem mulVec_affine_pencil_eq_zero {ι R : Type*} [CommSemiring R] [Fintype ι]
    {Y : Matrix ι ι R} {v : ι → R} (hYv : Y *ᵥ v = 0) {z z' : ι × ι → R}
    (hz : Matrix.of (Function.curry z) *ᵥ v = 0) (hz' : Matrix.of (Function.curry z') *ᵥ v = 0) :
    (Matrix.of fun i j ↦
      (C (Y i j) + C (z (i, j)) * X 0 + C (z' (i, j)) * X 1 : MvPolynomial (Fin 2) R)) *ᵥ
        (fun j ↦ C (v j)) = 0 := by
  have hscale (u : ι × ι → R) (hu : Matrix.of (Function.curry u) *ᵥ v = 0) (i : ι) (t : Fin 2) :
      ∑ j, (C (u (i, j)) * X t * C (v j) : MvPolynomial (Fin 2) R) = 0 := by
    have h := congrArg (fun a ↦ C a * X t) (congrFun hu i)
    simp only [mulVec, dotProduct, of_apply, Function.curry_apply, Pi.zero_apply, map_zero,
      zero_mul, map_sum, map_mul, Finset.sum_mul] at h
    simpa only [mul_right_comm] using h
  ext i
  simp only [mulVec, dotProduct, of_apply, Pi.zero_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j, (C (Y i j) * C (v j) : MvPolynomial (Fin 2) R) = 0 := by
    simpa only [mulVec, dotProduct, Pi.zero_apply, ← map_mul, ← map_sum, map_zero] using
      congrArg C (congrFun hYv i)
  rw [h1, hscale z hz i 0, hscale z' hz' i 1, add_zero, add_zero]

private theorem dotProduct_hessianEval_det_eq_zero {ι R : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] {Y : Matrix ι ι R} {v : ι → R} (hv : v ≠ 0) (hYv : Y *ᵥ v = 0)
    {z z' : ι × ι → R} (hz : Matrix.of (Function.curry z) *ᵥ v = 0)
    (hz' : Matrix.of (Function.curry z') *ᵥ v = 0) :
    z ⬝ᵥ (Matrix.mvPolynomialX ι ι R).det.hessianEval (fun p ↦ Y p.fst p.snd) *ᵥ z' = 0 := by
  let f : ι × ι → MvPolynomial (Fin 2) R := fun p ↦
    C (Y p.fst p.snd) + C (z p) * X 0 + C (z' p) * X 1
  have hf : ∀ p, (f p).totalDegree ≤ 1 := fun p ↦
    (totalDegree_add _ _).trans <| max_le
      ((totalDegree_add _ _).trans <| max_le (by simp)
        ((totalDegree_mul _ _).trans (by simp [totalDegree_X])))
      ((totalDegree_mul _ _).trans (by simp [totalDegree_X]))
  have hCv : (fun j ↦ (C (v j) : MvPolynomial (Fin 2) R)) ≠ 0 :=
    fun h0 ↦ hv <| funext fun j ↦ C_injective (Fin 2) R (by simpa using congrFun h0 j)
  have hdet0 : aeval f (Matrix.mvPolynomialX ι ι R).det = 0 := by
    let M : Matrix ι ι (MvPolynomial (Fin 2) R) := Matrix.of fun i j ↦ f (i, j)
    have hM : (fun p : ι × ι ↦ M p.fst p.snd) = f := funext fun ⟨i, j⟩ ↦ rfl
    rw [← hM, AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval]
    exact exists_mulVec_eq_zero_iff.mp ⟨_, hCv, mulVec_affine_pencil_eq_zero hYv hz hz'⟩
  have hhes := congrArg (fun H ↦ H 0 1)
    (hessianEval_aeval_of_totalDegree_le_one (Matrix.mvPolynomialX ι ι R).det f hf 0)
  rw [hdet0] at hhes
  have hL0 (p : ι × ι) : eval 0 (pderiv (0 : Fin 2) (f p)) = z p := by simp [f, pderiv_X]
  have hL1 (p : ι × ι) : eval 0 (pderiv (1 : Fin 2) (f p)) = z' p := by simp [f, pderiv_X]
  have hf0 : (fun p ↦ eval 0 (f p)) = fun p ↦ Y p.fst p.snd := funext fun ⟨i, j⟩ ↦ by simp [f]
  simp only [hessianEval_apply, map_zero, Matrix.mul_apply, transpose_apply, of_apply, hL0, hL1,
    hf0, Finset.sum_mul] at hhes
  rw [dotProduct]
  simp only [mulVec, dotProduct, hessianEval_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    (mul_assoc _ _ _).symm).trans hhes.symm

/-- **Hessian rank bound for a singular determinant.** Over any field `F`, at any singular matrix
`Y` (`Y.det = 0`), the Hessian of the generic `n × n` determinant has rank at most `2 * n`. -/
theorem rank_hessianEval_det_le {ι F : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (Y : Matrix ι ι F) (hY : Y.det = 0) :
    ((Matrix.mvPolynomialX ι ι F).det.hessianEval (fun p ↦ Y p.fst p.snd)).rank ≤
      2 * Fintype.card ι := by
  obtain ⟨v, hv, hYv⟩ := exists_mulVec_eq_zero_iff.mpr hY
  let H := (Matrix.mvPolynomialX ι ι F).det.hessianEval (fun p ↦ Y p.fst p.snd)
  let φ : (ι × ι → F) →ₗ[F] (ι → F) :=
    { toFun := fun z ↦ Matrix.of (Function.curry z) *ᵥ v
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp [mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp [mulVec, dotProduct, mul_assoc, Finset.mul_sum] }
  let B : LinearMap.BilinForm F (ι × ι → F) := Matrix.toBilin' Hᵀ
  have hB (x y : ι × ι → F) : B x y = y ⬝ᵥ H *ᵥ x := by
    rw [Matrix.toBilin'_apply', dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hker : LinearMap.ker B = LinearMap.ker H.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, hB, mulVecLin_apply]
    refine ⟨fun hx ↦ funext fun p ↦ ?_, fun hx y ↦ by rw [hx, dotProduct_zero]⟩
    simpa [single_dotProduct] using hx (Pi.single p 1)
  have hle : LinearMap.ker φ ≤ B.orthogonal (LinearMap.ker φ) := fun z hz z' hz' ↦ by
    rw [hB]
    exact dotProduct_hessianEval_det_eq_zero hv hYv hz hz'
  have horth := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) (LinearMap.ker φ)
  have hmono := Submodule.finrank_mono hle
  have hinf := Submodule.finrank_mono
    (inf_le_right : LinearMap.ker φ ⊓ LinearMap.ker B ≤ LinearMap.ker B)
  have hrnH := H.mulVecLin.finrank_range_add_finrank_ker
  have hrnφ := φ.finrank_range_add_finrank_ker
  have hrange : Module.finrank F (LinearMap.range φ) ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (LinearMap.range φ)
  rw [hker] at horth hinf
  rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hrnH
  rw [Module.finrank_fintype_fun_eq_card] at horth hrnφ
  change H.rank ≤ 2 * Fintype.card ι
  omega

end SingularDet

/-! ### Hessian of the generic permanent -/

section PermanentHessian

private theorem pderiv_prod_X_of_notMem {ι R : Type*} [CommSemiring R] (f : ι → ι)
    {s : Finset ι} (a : ι) {j : ι} (hj : j ∉ s) :
    pderiv (a, j) (∏ k ∈ s, (X (f k, k) : MvPolynomial (ι × ι) R)) = 0 := by
  refine Finset.prod_induction _ (fun g ↦ pderiv (a, j) g = 0)
    (fun p q hp hq ↦ by simp [Derivation.leibniz, hp, hq]) (by simp) fun k hk ↦ ?_
  refine pderiv_X_of_ne fun h ↦ ?_
  have hkj : k = j := congrArg Prod.snd h
  exact hj (hkj ▸ hk)

private theorem pderiv_prod_X {ι R : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (f : ι → ι) (b l : ι) :
    pderiv (b, l) (∏ k : ι, (X (f k, k) : MvPolynomial (ι × ι) R)) =
      if f l = b then ∏ k ∈ Finset.univ.erase l, X (f k, k) else 0 := by
  have hkill := pderiv_prod_X_of_notMem (R := R) f b (Finset.notMem_erase l Finset.univ)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Derivation.leibniz, hkill,
    smul_zero, zero_add, smul_eq_mul, pderiv_X, Pi.single_apply]
  by_cases h : f l = b <;> simp [h]

private theorem pderiv_pderiv_prod_X {ι R : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (f : ι → ι) (a j b l : ι) :
    pderiv (a, j) (pderiv (b, l) (∏ k : ι, (X (f k, k) : MvPolynomial (ι × ι) R))) =
      if f l = b ∧ f j = a ∧ j ≠ l then
        ∏ k ∈ (Finset.univ.erase l).erase j, X (f k, k)
      else 0 := by
  rw [pderiv_prod_X]
  by_cases hlb : f l = b
  · simp only [hlb, ↓reduceIte, true_and]
    by_cases hjl : j = l
    · subst hjl
      simp [pderiv_prod_X_of_notMem (R := R) f a (Finset.notMem_erase j Finset.univ)]
    · have hjmem : j ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hjl, Finset.mem_univ j⟩
      have hkill := pderiv_prod_X_of_notMem (R := R) f a
        (Finset.notMem_erase j (Finset.univ.erase l))
      rw [← Finset.mul_prod_erase _ _ hjmem, Derivation.leibniz, hkill, smul_zero, zero_add,
        smul_eq_mul, pderiv_X, Pi.single_apply]
      by_cases h : f j = a <;> simp [h, hjl]
  · simp [hlb]

/-- Explicit entry formula for the Hessian of the generic permanent at any point `x`. -/
theorem hessianEval_permanent_apply {ι R : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (x : ι × ι → R) (a j b l : ι) :
    (Matrix.mvPolynomialX ι ι R).permanent.hessianEval x (a, j) (b, l) =
      ∑ σ : Equiv.Perm ι,
        if σ l = b ∧ σ j = a ∧ j ≠ l then
          ∏ k ∈ (Finset.univ.erase l).erase j, x (σ k, k)
        else 0 := by
  simp only [hessianEval_apply, permanent, mvPolynomialX_apply, map_sum, pderiv_pderiv_prod_X]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs <;> simp

/-- For `m = 2`, the Hessian of the generic permanent is an involution and hence invertible at
every point and over every commutative semiring. -/
theorem isUnit_hessianEval_permanent_fin_two {R : Type*} [CommSemiring R]
    (x : Fin 2 × Fin 2 → R) :
    IsUnit ((Matrix.mvPolynomialX (Fin 2) (Fin 2) R).permanent.hessianEval x) := by
  have h01 : (Finset.univ.erase (0 : Fin 2)).erase 1 = ∅ := by decide
  have h10 : (Finset.univ.erase (1 : Fin 2)).erase 0 = ∅ := by decide
  have hH (a j b l : Fin 2) :
      (Matrix.mvPolynomialX (Fin 2) (Fin 2) R).permanent.hessianEval x (a, j) (b, l) =
        if a ≠ b ∧ j ≠ l then 1 else 0 := by
    rw [hessianEval_permanent_apply, Equiv.Perm.univ_fin_two, Finset.sum_pair (by decide)]
    fin_cases a <;> fin_cases j <;> fin_cases b <;> fin_cases l <;> simp [h01, h10]
  have hsq : (Matrix.mvPolynomialX (Fin 2) (Fin 2) R).permanent.hessianEval x *
      (Matrix.mvPolynomialX (Fin 2) (Fin 2) R).permanent.hessianEval x = 1 := by
    ext ⟨a, j⟩ ⟨c, d⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hH, Matrix.one_apply]
    fin_cases a <;> fin_cases j <;> fin_cases c <;> fin_cases d <;> simp
  exact ⟨⟨_, _, hsq, hsq⟩, rfl⟩

end PermanentHessian

/-! ### The permanent Hessian at `permanentZeroPoint` for `m ≥ 3` -/

section PermanentZeroPoint

/-- The point `x₀` in `Fin m × Fin m → R` with entry `1 - m` at `(0, 0)` and `1` elsewhere. -/
@[expose]
def permanentZeroPoint (m : ℕ) (R : Type*) [Ring R] : Fin m × Fin m → R :=
  fun p ↦ if p.fst.val = 0 ∧ p.snd.val = 0 then 1 - (m : R) else 1

private theorem permanentZeroPoint_of_snd_ne_zero {R : Type*} [Ring R] {m : ℕ} [NeZero m]
    (i : Fin m) {j : Fin m} (hj : j ≠ 0) : permanentZeroPoint m R (i, j) = 1 := by
  have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
  simp [permanentZeroPoint, hjv]

/-- For every `m ≥ 1` and every commutative ring `R`, the generic `m × m` permanent vanishes at
`permanentZeroPoint m R`. -/
theorem eval_permanentZeroPoint_permanent {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    eval (permanentZeroPoint m R) (Matrix.mvPolynomialX (Fin m) (Fin m) R).permanent = 0 := by
  have : NeZero m := ⟨by omega⟩
  simp only [permanent, mvPolynomialX_apply, map_sum, map_prod, eval_X]
  have hprod (σ : Equiv.Perm (Fin m)) :
      ∏ k : Fin m, permanentZeroPoint m R (σ k, k) = 1 + if σ 0 = 0 then -(m : R) else 0 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)),
      Finset.prod_eq_one fun k hk ↦
        permanentZeroPoint_of_snd_ne_zero (σ k) (Finset.ne_of_mem_erase hk),
      mul_one, permanentZeroPoint]
    simp only [Fin.val_zero, and_true, Fin.val_eq_zero_iff]
    split_ifs <;> ring
  simp_rw [hprod, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite, mul_zero, add_zero, Equiv.Perm.card_filter_apply_eq]
  rw [← Nat.mul_factorial_pred (by omega : m ≠ 0)]
  push_cast; ring

private def offDiagMat (n : ℕ) (R : Type*) [Semiring R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private def offDiagZeroMat (n : ℕ) (R : Type*) [Semiring R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i ≠ j ∧ i.val ≠ 0 ∧ j.val ≠ 0 then 1 else 0

private def offDiagInv (k : ℕ) (F : Type*) [Field F] : Matrix (Fin (k + 3)) (Fin (k + 3)) F :=
  ((k + 2 : ℕ) : F)⁻¹ • Matrix.of (fun _ _ ↦ 1) - 1

private def offDiagWeight (k : ℕ) (R : Type*) [Semiring R] : Fin (k + 3) → R :=
  fun i ↦ if i = 0 then 0 else 1

private def offDiagProj (k : ℕ) (F : Type*) [Field F] : Matrix (Fin (k + 3)) (Fin (k + 3)) F :=
  1 - ((k + 2 : ℕ) : F)⁻¹ • vecMulVec (offDiagWeight k F) (offDiagWeight k F)

private theorem offDiagMat_transpose (n : ℕ) (R : Type*) [Semiring R] :
    (offDiagMat n R)ᵀ = offDiagMat n R := Matrix.ext fun _ _ ↦ by simp [offDiagMat, eq_comm]

private theorem offDiagZeroMat_transpose (n : ℕ) (R : Type*) [Semiring R] :
    (offDiagZeroMat n R)ᵀ = offDiagZeroMat n R :=
  Matrix.ext fun _ _ ↦ by simp [offDiagZeroMat, ne_comm, and_comm]

private theorem offDiagInv_transpose (k : ℕ) (F : Type*) [Field F] :
    (offDiagInv k F)ᵀ = offDiagInv k F :=
  Matrix.ext fun _ _ ↦ by simp [offDiagInv, Matrix.sub_apply, Matrix.one_apply, eq_comm]

private theorem offDiagProj_transpose (k : ℕ) (F : Type*) [Field F] :
    (offDiagProj k F)ᵀ = offDiagProj k F :=
  Matrix.ext fun _ _ ↦ by
    simp [offDiagProj, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply, eq_comm, mul_comm]

private theorem prod_permanentZeroPoint_erase₂ {R : Type*} [CommRing R] (k : ℕ)
    (σ : Equiv.Perm (Fin (k + 3))) (j l : Fin (k + 3)) :
    ∏ i ∈ (Finset.univ.erase l).erase j, permanentZeroPoint (k + 3) R (σ i, i) =
      1 + if j ≠ 0 ∧ l ≠ 0 ∧ σ 0 = 0 then -((k + 3 : ℕ) : R) else 0 := by
  by_cases h0 : (0 : Fin (k + 3)) ∈ (Finset.univ.erase l).erase j
  · rw [← Finset.mul_prod_erase _ _ h0, Finset.prod_eq_one fun i hi ↦
      permanentZeroPoint_of_snd_ne_zero (σ i) (Finset.ne_of_mem_erase hi),
      mul_one, permanentZeroPoint]
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp h0).left.symm
    have hl0 : l ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp h0).right).left.symm
    simp only [Fin.val_zero, and_true, Fin.val_eq_zero_iff, hj0, hl0, ne_eq, not_false_eq_true,
      true_and]
    split_ifs <;> ring
  · rw [Finset.prod_eq_one fun i hi ↦
      permanentZeroPoint_of_snd_ne_zero (σ i) fun h ↦ h0 (h ▸ hi)]
    have hnot : ¬ (j ≠ 0 ∧ l ≠ 0 ∧ σ 0 = 0) := fun ⟨hj0, hl0, _⟩ ↦
      h0 (Finset.mem_erase.mpr ⟨hj0.symm, Finset.mem_erase.mpr ⟨hl0.symm, Finset.mem_univ 0⟩⟩)
    simp [hnot]

private theorem sum_perm_fix_zero_correction {R : Type*} [CommRing R] (k : ℕ)
    {a j b l : Fin (k + 3)} (hab : a ≠ b) (hjl : j ≠ l) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 3)) ↦ σ l = b ∧ σ j = a),
      if j ≠ 0 ∧ l ≠ 0 ∧ σ 0 = 0 then -((k + 3 : ℕ) : R) else 0) =
      if a ≠ 0 ∧ b ≠ 0 ∧ j ≠ 0 ∧ l ≠ 0 then -(((k + 3 : ℕ) : R) * (k.factorial : R)) else 0 := by
  by_cases h0 : a ≠ 0 ∧ b ≠ 0 ∧ j ≠ 0 ∧ l ≠ 0
  · rcases h0 with ⟨ha0, hb0, hj0, hl0⟩
    have hinj {u v w : Fin (k + 3)} (h12 : u ≠ v) (h13 : u ≠ w) (h23 : v ≠ w) :
        Function.Injective (![u, v, w] : Fin 3 → Fin (k + 3)) := fun x y h ↦ by
      fin_cases x <;> fin_cases y <;> simp_all
    have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + 3)) ↦
        (σ l = b ∧ σ j = a) ∧ j ≠ 0 ∧ l ≠ 0 ∧ σ 0 = 0) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin (k + 3)) ↦
          ∀ i : Fin 3, σ ((![l, j, 0] : Fin 3 → Fin (k + 3)) i) =
            (![b, a, 0] : Fin 3 → Fin (k + 3)) i := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj0, hl0, ne_eq, not_false_eq_true]
      refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ i ↦ by fin_cases i <;> assumption,
        fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩⟩
    have hcard3 : (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + 3)) ↦
        ∀ i : Fin 3, σ (![l, j, 0] i) = ![b, a, 0] i).card = k.factorial := by
      simpa using Equiv.Perm.card_filter_forall_apply_eq
        (hinj (Ne.symm hjl) hl0 hj0) (hinj (Ne.symm hab) hb0 ha0)
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_zero,
      add_zero, Finset.filter_filter, hfilt, hcard3]
    simp only [ha0, hb0, hj0, hl0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    ring
  · simp only [h0, ↓reduceIte]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    rcases (Finset.mem_filter.mp hσ).right with ⟨hσl, hσj⟩
    have hfalse : ¬ (j ≠ 0 ∧ l ≠ 0 ∧ σ 0 = 0) := fun ⟨hj0, hl0, hσ0⟩ ↦ h0 ⟨?_, ?_, hj0, hl0⟩
    · simp [hfalse]
    · exact fun ha ↦ hj0 (σ.injective (hσj.trans (ha.trans hσ0.symm)))
    · exact fun hb ↦ hl0 (σ.injective (hσl.trans (hb.trans hσ0.symm)))

private theorem sum_hessian_permanent_zeroPoint {R : Type*} [CommRing R] (k : ℕ)
    {a j b l : Fin (k + 3)} (hab : a ≠ b) (hjl : j ≠ l) :
    (∑ σ : Equiv.Perm (Fin (k + 3)),
      if σ l = b ∧ σ j = a ∧ j ≠ l then
        ∏ i ∈ (Finset.univ.erase l).erase j, permanentZeroPoint (k + 3) R (σ i, i)
      else 0) =
      ((k + 1).factorial : R) -
        if a ≠ 0 ∧ b ≠ 0 ∧ j ≠ 0 ∧ l ≠ 0 then ((k + 3 : ℕ) : R) * (k.factorial : R) else 0 := by
  have hcard2 : (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + 3)) ↦ σ l = b ∧ σ j = a).card =
      (k + 1).factorial := by
    have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + 3)) ↦ σ l = b ∧ σ j = a) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin (k + 3)) ↦
          ∀ i : Fin 2, σ (![l, j] i) = ![b, a] i := by
      ext σ; simp [Fin.forall_fin_two]
    rw [hfilt]
    simpa [show k + 3 - 2 = k + 1 by omega] using Equiv.Perm.card_filter_forall_apply_eq
      (Matrix.injective_pair_iff_ne.mpr (Ne.symm hjl))
      (Matrix.injective_pair_iff_ne.mpr (Ne.symm hab))
  calc _ = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 3)) ↦ σ l = b ∧ σ j = a),
          (1 + if j ≠ 0 ∧ l ≠ 0 ∧ σ 0 = 0 then -((k + 3 : ℕ) : R) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases h : σ l = b ∧ σ j = a
        · simp only [h, hjl, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            prod_permanentZeroPoint_erase₂]
        · have h' : ¬ (σ l = b ∧ σ j = a ∧ j ≠ l) := fun ⟨h1, h2, _⟩ ↦ h ⟨h1, h2⟩
          simp only [h, h', ↓reduceIte]
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard2,
          sum_perm_fix_zero_correction k hab hjl]
        split_ifs <;> ring

private theorem hessianEval_permanent_zeroPoint_apply {R : Type*} [CommRing R] (k : ℕ)
    (a j b l : Fin (k + 3)) :
    (Matrix.mvPolynomialX (Fin (k + 3)) (Fin (k + 3)) R).permanent.hessianEval
        (permanentZeroPoint (k + 3) R) (a, j) (b, l) =
      (k.factorial : R) *
        (((k + 1 : ℕ) : R) * (offDiagMat (k + 3) R a b * offDiagMat (k + 3) R j l) -
          ((k + 3 : ℕ) : R) *
            (offDiagZeroMat (k + 3) R a b * offDiagZeroMat (k + 3) R j l)) := by
  rw [hessianEval_permanent_apply]
  by_cases hab : a = b
  · subst hab
    have hzero (σ : Equiv.Perm (Fin (k + 3))) : ¬ (σ l = a ∧ σ j = a ∧ j ≠ l) :=
      fun ⟨h1, h2, hjl⟩ ↦ hjl (σ.injective (h2.trans h1.symm))
    simp [hzero, offDiagMat, offDiagZeroMat]
  by_cases hjl : j = l
  · subst hjl; simp [offDiagMat, offDiagZeroMat]
  rw [sum_hessian_permanent_zeroPoint k hab hjl, Nat.factorial_succ]
  simp only [offDiagMat, offDiagZeroMat, of_apply, hab, hjl, ↓reduceIte, ne_eq, not_false_eq_true,
    true_and, Fin.val_eq_zero_iff, Nat.cast_mul]
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> by_cases hj0 : j = 0 <;>
    by_cases hl0 : l = 0 <;> simp [ha0, hb0, hj0, hl0] <;> ring

private theorem offDiagMat_mul_inv {F : Type*} [Field F] (k : ℕ) (hm1 : ((k + 2 : ℕ) : F) ≠ 0) :
    offDiagMat (k + 3) F * offDiagInv k F = 1 ∧ offDiagInv k F * offDiagMat (k + 3) F = 1 := by
  let J : Matrix (Fin (k + 3)) (Fin (k + 3)) F := Matrix.of fun _ _ ↦ 1
  have hK : offDiagMat (k + 3) F = J - 1 := Matrix.ext fun i j ↦ by
    simp only [offDiagMat, J, Matrix.sub_apply, of_apply, Matrix.one_apply]; split_ifs <;> ring
  have hJJ : J * J = ((k + 3 : ℕ) : F) • J := Matrix.ext fun _ _ ↦ by simp [J, Matrix.mul_apply]
  have h1 : offDiagMat (k + 3) F * offDiagInv k F = 1 := by
    rw [hK, offDiagInv]
    change (J - 1) * (((k + 2 : ℕ) : F)⁻¹ • J - 1) = 1
    simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hJJ, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, J, of_apply,
      mul_one]
    have hsc : ((k + 2 : ℕ) : F)⁻¹ * ((k + 3 : ℕ) : F) - ((k + 2 : ℕ) : F)⁻¹ - 1 = 0 := by
      have h : ((k + 3 : ℕ) : F) - 1 = ((k + 2 : ℕ) : F) := by push_cast; ring
      rw [← mul_sub_one, h, inv_mul_cancel₀ hm1, sub_self]
    rw [← sub_eq_zero]
    trans (((k + 2 : ℕ) : F)⁻¹ * ((k + 3 : ℕ) : F) - ((k + 2 : ℕ) : F)⁻¹ - 1)
    · ring
    · exact hsc
  exact ⟨h1, by
    simpa [transpose_mul, offDiagMat_transpose, offDiagInv_transpose] using
      congrArg Matrix.transpose h1⟩

private theorem offDiagZeroMat_eq_sub {R : Type*} [Ring R] (k : ℕ) :
    offDiagZeroMat (k + 3) R =
      diagonal (offDiagWeight k R) * offDiagMat (k + 3) R -
        vecMulVec (offDiagWeight k R) (Pi.single 0 1) := by
  ext i j
  simp only [offDiagZeroMat, offDiagMat, offDiagWeight, Matrix.sub_apply, diagonal_mul, of_apply,
    vecMulVec_apply, Pi.single_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i = j <;>
    simp [hi, hj, hij, eq_comm]

private theorem offDiagZeroMat_mul_inv_mul {F : Type*} [Field F] (k : ℕ)
    (hm1 : ((k + 2 : ℕ) : F) ≠ 0) (Y : Matrix (Fin (k + 3)) (Fin (k + 3)) F)
    (hYrow : ∀ j, Y 0 j = 0) :
    offDiagZeroMat (k + 3) F * offDiagInv k F * Y = offDiagProj k F * Y := by
  let w := offDiagWeight k F
  have hEY : diagonal w * Y = Y := by
    ext i j
    by_cases hi : i = 0
    · subst hi; simp [w, offDiagWeight, hYrow j]
    · simp [w, offDiagWeight, hi]
  have hsingle : Pi.single (0 : Fin (k + 3)) (1 : F) ᵥ* offDiagInv k F = offDiagInv k F 0 := by
    ext l
    simp [vecMul, single_dotProduct]
  have hrow : (Pi.single (0 : Fin (k + 3)) (1 : F) ᵥ* offDiagInv k F) ᵥ* Y =
      ((k + 2 : ℕ) : F)⁻¹ • (w ᵥ* Y) := by
    rw [hsingle]
    ext j
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l = 0
    · subst hl; simp [w, offDiagWeight, hYrow j]
    · simp only [offDiagInv, Matrix.sub_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_one,
        Matrix.one_apply, Ne.symm hl, ↓reduceIte, sub_zero, w, offDiagWeight, hl]
      ring
  have hvec : vecMulVec w (Pi.single 0 1) * offDiagInv k F * Y =
      ((k + 2 : ℕ) : F)⁻¹ • (vecMulVec w w * Y) := by
    rw [vecMulVec_mul, vecMulVec_mul, hrow, vecMulVec_mul, vecMulVec_smul]
  calc offDiagZeroMat (k + 3) F * offDiagInv k F * Y
      = (diagonal w * offDiagMat (k + 3) F - vecMulVec w (Pi.single 0 1)) *
          offDiagInv k F * Y := by rw [offDiagZeroMat_eq_sub]
    _ = diagonal w * (offDiagMat (k + 3) F * offDiagInv k F) * Y -
          vecMulVec w (Pi.single 0 1) * offDiagInv k F * Y := by simp [sub_mul, Matrix.mul_assoc]
    _ = Y - ((k + 2 : ℕ) : F)⁻¹ • (vecMulVec w w * Y) := by
        rw [(offDiagMat_mul_inv k hm1).left, Matrix.mul_one, hEY, hvec]
    _ = offDiagProj k F * Y := by simp [offDiagProj, w, sub_mul]

private theorem offDiagProj_mulVec_weight {F : Type*} [Field F] (k : ℕ)
    (hm1 : ((k + 2 : ℕ) : F) ≠ 0) :
    offDiagProj k F *ᵥ offDiagWeight k F = 0 ∧ offDiagWeight k F ᵥ* offDiagProj k F = 0 := by
  let w := offDiagWeight k F
  have hww : w ⬝ᵥ w = ((k + 2 : ℕ) : F) := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 3)))]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (k + 3)), w i * w i = ((k + 2 : ℕ) : F) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : F)) fun i hi ↦ by
        simp [w, offDiagWeight, Finset.ne_of_mem_erase hi]]
      simp
    rw [hrest]
    simp [w, offDiagWeight]
  have hPw : offDiagProj k F *ᵥ w = 0 := by
    rw [offDiagProj, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hww, op_smul_eq_smul,
      smul_smul, inv_mul_cancel₀ hm1, one_smul, sub_self]
  exact ⟨hPw, by rw [← offDiagProj_transpose, vecMul_transpose, hPw]⟩

private theorem offDiagZeroMat_conj_eq_proj {F : Type*} [Field F] (k : ℕ)
    (hm1 : ((k + 2 : ℕ) : F) ≠ 0) (X : Matrix (Fin (k + 3)) (Fin (k + 3)) F)
    (hY0r : ∀ j, (offDiagMat (k + 3) F * X * offDiagMat (k + 3) F) 0 j = 0)
    (hY0c : ∀ i, (offDiagMat (k + 3) F * X * offDiagMat (k + 3) F) i 0 = 0) :
    offDiagZeroMat (k + 3) F * X * offDiagZeroMat (k + 3) F =
      offDiagProj k F * (offDiagMat (k + 3) F * X * offDiagMat (k + 3) F) * offDiagProj k F := by
  let Y := offDiagMat (k + 3) F * X * offDiagMat (k + 3) F
  have hKinv := offDiagMat_mul_inv k hm1
  have hXeq : X = offDiagInv k F * Y * offDiagInv k F := by
    calc X = (offDiagInv k F * offDiagMat (k + 3) F) * X *
          (offDiagMat (k + 3) F * offDiagInv k F) := by rw [hKinv.left, hKinv.right]; simp
      _ = offDiagInv k F * Y * offDiagInv k F := by simp [Y, Matrix.mul_assoc]
  have hYP : Y * (offDiagInv k F * offDiagZeroMat (k + 3) F) = Y * offDiagProj k F := by
    simpa only [transpose_mul, transpose_transpose, offDiagZeroMat_transpose, offDiagInv_transpose,
      offDiagProj_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose (offDiagZeroMat_mul_inv_mul k hm1 Yᵀ hY0c)
  calc offDiagZeroMat (k + 3) F * X * offDiagZeroMat (k + 3) F
      = offDiagZeroMat (k + 3) F * offDiagInv k F *
          (Y * (offDiagInv k F * offDiagZeroMat (k + 3) F)) := by rw [hXeq]; simp [Matrix.mul_assoc]
    _ = offDiagProj k F * (Y * offDiagProj k F) := by
        rw [hYP]
        exact offDiagZeroMat_mul_inv_mul k hm1 _ fun j ↦ by simp [Y, Matrix.mul_apply, hY0r]
    _ = offDiagProj k F * Y * offDiagProj k F := by simp [Y, Matrix.mul_assoc]

private theorem offDiagProj_mul_eq_self {F : Type*} [Field F] (k : ℕ)
    {Y : Matrix (Fin (k + 3)) (Fin (k + 3)) F} (hwY : offDiagWeight k F ᵥ* Y = 0) :
    offDiagProj k F * Y = Y := by
  simp [offDiagProj, sub_mul, vecMulVec_mul, hwY]

private theorem mul_offDiagProj_eq_self {F : Type*} [Field F] (k : ℕ)
    {Y : Matrix (Fin (k + 3)) (Fin (k + 3)) F} (hYw : Y *ᵥ offDiagWeight k F = 0) :
    Y * offDiagProj k F = Y := by
  simpa only [transpose_mul, transpose_transpose, offDiagProj_transpose] using
    congrArg Matrix.transpose (offDiagProj_mul_eq_self k (Y := Yᵀ) (by rwa [vecMul_transpose]))

private theorem hessian_core_mulVec_injective {F : Type*} [Field F] (k : ℕ)
    (hm1 : ((k + 2 : ℕ) : F) ≠ 0) (hm2 : ((k + 1 : ℕ) : F) ≠ 0)
    (X : Matrix (Fin (k + 3)) (Fin (k + 3)) F)
    (hX : ((k + 1 : ℕ) : F) • (offDiagMat (k + 3) F * X * offDiagMat (k + 3) F) =
      ((k + 3 : ℕ) : F) • (offDiagZeroMat (k + 3) F * X * offDiagZeroMat (k + 3) F)) :
    X = 0 := by
  have h2 : (2 : F) ≠ 0 := fun h20 ↦ by
    obtain ⟨q, hq⟩ := Nat.even_mul_succ_self (k + 1)
    have hmul : ((k + 1 : ℕ) : F) * ((k + 2 : ℕ) : F) = 0 := by
      have hcast : (k + 1) * (k + 2) = 2 * q := by rw [hq, two_mul]
      simpa [h20] using congrArg (Nat.cast (R := F)) hcast
    exact (mul_eq_zero.mp hmul).elim hm2 hm1
  let Y := offDiagMat (k + 3) F * X * offDiagMat (k + 3) F
  have hY0r : ∀ j, Y 0 j = 0 := fun j ↦ (mul_eq_zero.mp <| by
    have h0 : (offDiagZeroMat (k + 3) F * X * offDiagZeroMat (k + 3) F) 0 j = 0 := by
      simp [Matrix.mul_apply, offDiagZeroMat]
    simpa only [Matrix.smul_apply, smul_eq_mul, h0, mul_zero] using
      congrFun (congrFun hX 0) j).resolve_left hm2
  have hY0c : ∀ i, Y i 0 = 0 := fun i ↦ (mul_eq_zero.mp <| by
    have h0 : (offDiagZeroMat (k + 3) F * X * offDiagZeroMat (k + 3) F) i 0 = 0 := by
      simp [Matrix.mul_apply, offDiagZeroMat]
    simpa only [Matrix.smul_apply, smul_eq_mul, h0, mul_zero] using
      congrFun (congrFun hX i) 0).resolve_left hm2
  have hYeq : ((k + 1 : ℕ) : F) • Y =
      ((k + 3 : ℕ) : F) • (offDiagProj k F * Y * offDiagProj k F) :=
    offDiagZeroMat_conj_eq_proj k hm1 X hY0r hY0c ▸ hX
  have hPw := offDiagProj_mulVec_weight k hm1
  have hwY : offDiagWeight k F ᵥ* Y = 0 := (smul_eq_zero.mp <| by
    simpa only [vecMul_smul, ← vecMul_vecMul, hPw.right, zero_vecMul, smul_zero] using
      congrArg (fun M ↦ offDiagWeight k F ᵥ* M) hYeq).resolve_left hm2
  have hYw : Y *ᵥ offDiagWeight k F = 0 := (smul_eq_zero.mp <| by
    simpa only [smul_mulVec, ← mulVec_mulVec, hPw.left, mulVec_zero, smul_zero] using
      congrArg (fun M ↦ M *ᵥ offDiagWeight k F) hYeq).resolve_left hm2
  have hY0 : Y = 0 := by
    rw [offDiagProj_mul_eq_self k hwY, mul_offDiagProj_eq_self k hYw] at hYeq
    ext i j
    have hcast : ((k + 3 : ℕ) : F) - ((k + 1 : ℕ) : F) = (2 : F) := by push_cast; ring
    have h : ((k + 1 : ℕ) : F) * Y i j = ((k + 3 : ℕ) : F) * Y i j := congrFun (congrFun hYeq i) j
    exact (mul_eq_zero.mp (by rw [← hcast, sub_mul, h, sub_self])).resolve_left h2
  have hKinv := offDiagMat_mul_inv k hm1
  calc X = (offDiagInv k F * offDiagMat (k + 3) F) * X *
          (offDiagMat (k + 3) F * offDiagInv k F) := by rw [hKinv.left, hKinv.right]; simp
    _ = offDiagInv k F * Y * offDiagInv k F := by simp [Y, Matrix.mul_assoc]
    _ = 0 := by rw [hY0, Matrix.mul_zero, Matrix.zero_mul]

/-- The Hessian of the generic `m × m` permanent at `permanentZeroPoint m F` is invertible
whenever `m - 1`, `m - 2`, and `(m - 3)!` are nonzero in `F` (which in particular forces `3 ≤ m`
and `(2 : F) ≠ 0`). -/
theorem isUnit_hessianEval_permanent_permanentZeroPoint {F : Type*} [Field F] {m : ℕ}
    (hm1 : ((m - 1 : ℕ) : F) ≠ 0) (hm2 : ((m - 2 : ℕ) : F) ≠ 0)
    (hfac : ((m - 3).factorial : F) ≠ 0) :
    IsUnit ((Matrix.mvPolynomialX (Fin m) (Fin m) F).permanent.hessianEval
      (permanentZeroPoint m F)) := by
  have hm : 3 ≤ m := by
    by_contra hlt
    interval_cases m <;> simp at hm1 hm2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel] at hfac
  have hm1' : ((k + 2 : ℕ) : F) ≠ 0 := by simpa [show k + 3 - 1 = k + 2 by omega] using hm1
  have hm2' : ((k + 1 : ℕ) : F) ≠ 0 := by simpa [show k + 3 - 2 = k + 1 by omega] using hm2
  rw [← mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (hessianEval _ _).mulVecLin).mpr fun x hx ↦ ?_
  let X : Matrix (Fin (k + 3)) (Fin (k + 3)) F := Matrix.of (Function.curry x)
  have hX : ((k + 1 : ℕ) : F) • (offDiagMat (k + 3) F * X * offDiagMat (k + 3) F) =
      ((k + 3 : ℕ) : F) • (offDiagZeroMat (k + 3) F * X * offDiagZeroMat (k + 3) F) := by
    ext a j
    have h := congrFun hx (a, j)
    simp only [mulVecLin_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      hessianEval_permanent_zeroPoint_apply, Pi.zero_apply, mul_assoc, ← Finset.mul_sum] at h
    have hinner := (mul_eq_zero.mp h).resolve_left hfac
    have hprod (M : Matrix (Fin (k + 3)) (Fin (k + 3)) F) (hMT : Mᵀ = M) :
        (M * X * M) a j = ∑ b, ∑ l, M a b * M j l * x (b, l) := by
      simp only [Matrix.mul_apply, Finset.sum_mul, X, of_apply, Function.curry_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hlj : M l j = M j l := congrFun (congrFun hMT j) l
      rw [hlj]; ring
    simp only [Matrix.smul_apply, smul_eq_mul, hprod _ (offDiagMat_transpose _ _),
      hprod _ (offDiagZeroMat_transpose _ _), Finset.mul_sum]
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simpa only [← Finset.sum_sub_distrib, sub_mul, mul_assoc] using hinner
  have hX0 := hessian_core_mulVec_injective k hm1' hm2' X hX
  exact funext fun ⟨a, j⟩ ↦ congrFun (congrFun hX0 a) j

/-- For `m ≥ 2` and a field `F` of characteristic `0` or at least `m`, there is a zero of the
generic `m × m` permanent at which its Hessian is invertible. -/
theorem exists_eval_permanent_eq_zero_isUnit_hessianEval {F : Type*} [Field F] {m : ℕ} (hm : 2 ≤ m)
    (hchar : ringChar F = 0 ∨ m ≤ ringChar F) :
    ∃ x : Fin m × Fin m → F,
      eval x (Matrix.mvPolynomialX (Fin m) (Fin m) F).permanent = 0 ∧
        IsUnit ((Matrix.mvPolynomialX (Fin m) (Fin m) F).permanent.hessianEval x) := by
  rcases hm.eq_or_lt with rfl | hm3
  · refine ⟨0, ?_, isUnit_hessianEval_permanent_fin_two 0⟩
    have h0 : (Matrix.mvPolynomialX (Fin 2) (Fin 2) F).map (eval 0) = 0 := by ext i j; simp
    rw [Matrix.map_permanent, h0, Matrix.permanent_zero]
  · have hne {a : ℕ} (ha0 : 0 < a) (ham : a < m) : (a : F) ≠ 0 := by
      rw [ne_eq, ringChar.spec]
      rcases hchar with h0 | hm'
      · rw [h0, zero_dvd_iff]; omega
      · exact Nat.not_dvd_of_pos_of_lt ha0 (ham.trans_le hm')
    have hfac : ((m - 3).factorial : F) ≠ 0 := by
      rcases hchar with h0 | hm'
      · have : CharP F 0 := ringChar.of_eq h0
        have : CharZero F := CharP.charP_to_charZero F
        exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      · have : Fact (ringChar F).Prime :=
          ⟨(CharP.char_is_prime_or_zero F _).resolve_right (by omega)⟩
        exact ((IsUnit.natCast_factorial_iff_of_charP (A := F) (ringChar F)).mpr (by omega)).ne_zero
    exact ⟨permanentZeroPoint m F, eval_permanentZeroPoint_permanent (by omega),
      isUnit_hessianEval_permanent_permanentZeroPoint
        (hne (by omega) (by omega)) (hne (by omega) (by omega)) hfac⟩

end PermanentZeroPoint

/-! ### The Mignon--Ressayre bound -/

/-- **Mignon--Ressayre bound.** Over a field of characteristic `0` or of characteristic at least
`m`, if the permanent of the generic `m × m` matrix is the determinant of an `n × n` matrix whose
entries have total degree at most `1`, then `m ^ 2 ≤ 2 * n`. -/
theorem sq_le_two_mul_of_det_eq_permanent {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m × Fin m) F))
    (hA : ∀ i j, (A i j).totalDegree ≤ 1) (hchar : ringChar F = 0 ∨ m ≤ ringChar F)
    (h : A.det = (Matrix.mvPolynomialX (Fin m) (Fin m) F).permanent) : m ^ 2 ≤ 2 * n := by
  match m with
  | 0 => simp
  | 1 =>
    by_cases hn : n = 0
    · subst hn
      exfalso
      have h1 := congrArg (eval (0 : Fin 1 × Fin 1 → F)) h
      simp [Matrix.det_isEmpty, Matrix.permanent_unique] at h1
    · omega
  | k + 2 =>
    obtain ⟨x, hx0, hunit⟩ :=
      exists_eval_permanent_eq_zero_isUnit_hessianEval (F := F) (by omega) hchar
    let Y : Matrix (Fin n) (Fin n) F := A.map (eval x)
    have hYdet : Y.det = 0 := by simpa [Y, h, hx0] using ((eval x).map_det A).symm
    have hperm_rank :
        ((Matrix.mvPolynomialX (Fin (k + 2)) (Fin (k + 2)) F).permanent.hessianEval x).rank =
          (k + 2) ^ 2 := by
      rw [rank_of_isUnit _ hunit, Fintype.card_prod, Fintype.card_fin, sq]
    have hchain := rank_hessianEval_aeval_le (Matrix.mvPolynomialX (Fin n) (Fin n) F).det
      (fun p : Fin n × Fin n ↦ A p.fst p.snd) (fun ⟨i, j⟩ ↦ hA i j) x
    rw [AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval, h, hperm_rank] at hchain
    exact hchain.trans (by simpa [Y] using rank_hessianEval_det_le Y hYdet)

/-! ### Sharpness and necessity examples -/

/-- Attainment of the Mignon--Ressayre bound at `m = 2, n = 2` over any field. -/
example {F : Type*} [Field F] :
    ∃ A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) F),
      (∀ i j, (A i j).totalDegree ≤ 1) ∧
        A.det = (Matrix.mvPolynomialX (Fin 2) (Fin 2) F).permanent ∧ 2 ^ 2 = 2 * 2 := by
  refine ⟨!![X (0, 0), -X (0, 1); X (1, 0), X (1, 1)], fun i j ↦ ?_, ?_, rfl⟩
  · fin_cases i <;> fin_cases j <;> simp [totalDegree_neg, totalDegree_X]
  · rw [Matrix.det_fin_two, Matrix.permanent, Equiv.Perm.univ_fin_two, Finset.sum_pair (by decide)]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mvPolynomialX_apply, Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring

/-- Necessity of the characteristic hypothesis: over `ZMod 2`, the generic `3 × 3` matrix has
`det = permanent` and entries of degree `1`, violating `3 ^ 2 ≤ 2 * 3`. -/
example :
    let A := Matrix.mvPolynomialX (Fin 3) (Fin 3) (ZMod 2)
    (∀ i j, (A i j).totalDegree ≤ 1) ∧ A.det = A.permanent ∧ ¬ (3 ^ 2 ≤ 2 * 3) := by
  refine ⟨fun i j ↦ by simp [totalDegree_X], ?_, by decide⟩
  obtain ⟨c, hc⟩ := Matrix.two_dvd_det_sub_permanent (Matrix.mvPolynomialX (Fin 3) (Fin 3) (ZMod 2))
  have htwo : (2 : MvPolynomial (Fin 3 × Fin 3) (ZMod 2)) = 0 := by
    calc (2 : MvPolynomial (Fin 3 × Fin 3) (ZMod 2)) = C (2 : ZMod 2) := (map_ofNat C 2).symm
      _ = C 0 := congrArg C CharTwo.two_eq_zero
      _ = 0 := map_zero C
  exact sub_eq_zero.mp (by simpa [htwo] using hc)

/-- Necessity of the degree bound: a `1 × 1` matrix with the `2 × 2` permanent as its entry has
`det = permanent` in characteristic `0`, violating `2 ^ 2 ≤ 2 * 1`. -/
example :
    ∃ A : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2 × Fin 2) ℚ),
      A.det = (Matrix.mvPolynomialX (Fin 2) (Fin 2) ℚ).permanent ∧ ¬ (2 ^ 2 ≤ 2 * 1) :=
  ⟨!![(Matrix.mvPolynomialX (Fin 2) (Fin 2) ℚ).permanent], by simp, by decide⟩

end TauCeti
