/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Form

/-!
# The Clifford algebra of `q_A` is the scalar extension of the Clifford algebra of `q`

Let `q` be a quadratic form on `R^n`, let `A` be a commutative `R`-algebra, and let
`q_A = QuadraticForm.baseChangeForm q A` be the form on `A^n` with the same coefficients. The
morphism `CliffordAlgebra.baseChangeHom q A : C(q) → C(q_A)` extends to an isomorphism of
`A`-algebras `A ⊗[R] C(q) ≃ C(q_A)` (`CliffordAlgebra.baseChangeFormEquiv`). Nothing assumes `2`
invertible, in contrast to Mathlib's `CliffordAlgebra.equivBaseChange`, which is stated for
Mathlib's `QuadraticForm.baseChange`.

Under this isomorphism the grade involution, the reversal and the projections onto the even and odd
parts of `C(q_A)` are the scalar extensions of those of `C(q)`, and the vectors `ι(A^n)` are the
image of the scalar extension of `ι`.

## Main declarations

* `CliffordAlgebra.baseChangeFormEquiv`: the isomorphism `A ⊗[R] C(q) ≃ₐ[A] C(q_A)`.
* `CliffordAlgebra.baseChangeFormEquiv_baseChange_involute`,
  `CliffordAlgebra.baseChangeFormEquiv_baseChange_reverse`: compatibility with the involutions.
* `CliffordAlgebra.proj_evenOdd_baseChangeFormEquiv`: compatibility with the `ℤ/2`-grading.
* `CliffordAlgebra.baseChangeFormEquiv_mem_range_ι_iff`: compatibility with the vectors.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.2, for Clifford algebras of quadratic
  spaces over a ring.
-/

public section

open scoped TensorProduct

namespace CliffordAlgebra

open QuadraticForm (baseChangeForm baseChangeForm_apply coefficientMatrix coefficientMatrix_apply)

variable {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n] (q : QuadraticForm R (n → R))
  (A : Type*) [CommRing A] [Algebra R A]

/-- The vector `Σ mᵢ ⊗ ι(eᵢ)` of `A ⊗ C(q)` attached to `m ∈ A^n`. -/
private noncomputable def tensorVector : (n → A) →ₗ[A] A ⊗[R] CliffordAlgebra q :=
  ∑ i, (LinearMap.proj i).smulRight (1 ⊗ₜ[R] ι q (Pi.single i 1))

private theorem tensorVector_apply (m : n → A) :
    tensorVector q A m = ∑ i, m i • (1 ⊗ₜ[R] ι q (Pi.single i 1)) := by
  simp [tensorVector]

private theorem tensorVector_algebraMap_comp (x : n → R) :
    tensorVector q A (algebraMap R A ∘ x) = 1 ⊗ₜ[R] ι q x := by
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp only [tensorVector_apply, Function.comp_apply, map_sum, map_smul, TensorProduct.tmul_sum,
    TensorProduct.tmul_smul, algebraMap_smul]

/-- The square of `Σ mᵢ ⊗ ι(eᵢ)` is `q_A(m)`: the products `ι(eᵢ) ι(eⱼ)` differ from the
coefficients of `q` by an alternating array. -/
private theorem tensorVector_mul_self (m : n → A) :
    tensorVector q A m * tensorVector q A m =
      algebraMap A (A ⊗[R] CliffordAlgebra q) (baseChangeForm q A m) := by
  set M := coefficientMatrix q (Pi.basisFun R n)
  let c (i j : n) : CliffordAlgebra q :=
    ι q (Pi.single i 1) * ι q (Pi.single j 1) - algebraMap R _ (M i j)
  have hdiag (i : n) : c i i = 0 := by
    simp [c, M, coefficientMatrix_apply, ι_sq_scalar]
  have hlt {i j : n} (hij : i < j) : c i j + c j i = 0 := by
    have h := ι_mul_ι_add_swap (Q := q) (Pi.single i 1) (Pi.single j 1)
    simp only [c, M, coefficientMatrix_apply, hij.ne, hij.ne', hij, not_lt.mpr hij.le, ite_false,
      ite_true, Pi.basisFun_apply, map_zero, sub_zero]
    rw [← h]
    abel
  have hswap (i j : n) : c i j + c j i = 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt h
    · rw [hdiag, add_zero]
    · rw [add_comm]
      exact hlt h
  have hzero : ∑ p : n × n, (m p.1 * m p.2) • ((1 : A) ⊗ₜ[R] c p.1 p.2) = 0 := by
    refine Finset.sum_involution (fun p _ ↦ p.swap) (fun p _ ↦ ?_) (fun p _ hp ↦ ?_)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Prod.swap_swap _)
    · rw [Prod.fst_swap, Prod.snd_swap, mul_comm (m p.2), ← smul_add, ← TensorProduct.tmul_add,
        hswap, TensorProduct.tmul_zero, smul_zero]
    · intro h
      have h12 : p.1 = p.2 := by simpa using (congrArg Prod.fst h).symm
      exact hp (by rw [h12, hdiag, TensorProduct.tmul_zero, smul_zero])
  rw [tensorVector_apply, Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← sub_eq_zero, ← hzero, baseChangeForm_apply, dotProduct, map_sum]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have halg : algebraMap A (A ⊗[R] CliffordAlgebra q) (m p.1 * (M.map (algebraMap R A) p.1 p.2 *
      m p.2)) = (m p.1 * m p.2) • ((1 : A) ⊗ₜ[R] algebraMap R (CliffordAlgebra q) (M p.1 p.2)) := by
    rw [Algebra.TensorProduct.algebraMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.algebraMap_eq_smul_one (A := CliffordAlgebra q), ← TensorProduct.smul_tmul,
      Algebra.smul_def, Algebra.algebraMap_self_apply, Matrix.map_apply]
    congr 1
    ring
  rw [halg, smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← smul_sub,
    ← TensorProduct.tmul_sub]

/-- **The Clifford algebra of `q_A` is the scalar extension of that of `q`**: the isomorphism of
`A`-algebras `A ⊗[R] C(q) ≃ C(q_A)` extending `CliffordAlgebra.baseChangeHom`, with no assumption
on `2`. -/
noncomputable def baseChangeFormEquiv :
    A ⊗[R] CliffordAlgebra q ≃ₐ[A] CliffordAlgebra (baseChangeForm q A) :=
  AlgEquiv.ofAlgHom
    (AlgHom.liftEquiv R A _ _ (baseChangeHom q A))
    (lift (baseChangeForm q A) ⟨tensorVector q A, tensorVector_mul_self q A⟩)
    (by
      refine CliffordAlgebra.hom_ext (LinearMap.ext fun m ↦ ?_)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, lift_ι_apply,
        tensorVector_apply, map_sum, map_smul, AlgHom.liftEquiv_tmul, one_smul, AlgHom.id_apply]
      rw [← ι_eq_sum_smul_baseChangeHom])
    (by
      refine Algebra.TensorProduct.ext (by ext) (CliffordAlgebra.hom_ext (LinearMap.ext fun x ↦ ?_))
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply,
        AlgHom.liftEquiv_tmul, one_smul, baseChangeHom_ι, lift_ι_apply,
        tensorVector_algebraMap_comp, AlgHom.id_apply])

variable {q A}

/-- On pure tensors, `baseChangeFormEquiv` is `a ⊗ x ↦ a • x_A`. -/
@[simp]
theorem baseChangeFormEquiv_tmul (a : A) (x : CliffordAlgebra q) :
    baseChangeFormEquiv q A (a ⊗ₜ[R] x) = a • baseChangeHom q A x := by
  rw [baseChangeFormEquiv, AlgEquiv.ofAlgHom_apply, AlgHom.liftEquiv_tmul]

/-- The inverse isomorphism sends the image of `x ∈ C(q)` to `1 ⊗ x`. -/
@[simp]
theorem baseChangeFormEquiv_symm_baseChangeHom (x : CliffordAlgebra q) :
    (baseChangeFormEquiv q A).symm (baseChangeHom q A x) = 1 ⊗ₜ[R] x := by
  rw [AlgEquiv.symm_apply_eq, baseChangeFormEquiv_tmul, one_smul]

/-- `baseChangeHom` commutes with the grade involution. -/
theorem baseChangeHom_involute (x : CliffordAlgebra q) :
    baseChangeHom q A (involute x) = involute (baseChangeHom q A x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    simp only [AlgHom.commutes, IsScalarTower.algebraMap_apply R A (CliffordAlgebra _)]
  | ι x => rw [involute_ι, map_neg, baseChangeHom_ι, involute_ι]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `baseChangeHom` preserves the parity-`i` part. -/
theorem baseChangeHom_mem_evenOdd {i : ZMod 2} {x : CliffordAlgebra q} (hx : x ∈ evenOdd q i) :
    baseChangeHom q A x ∈ evenOdd (baseChangeForm q A) i := by
  have hpow : ∀ (k : ℕ) (y : CliffordAlgebra q), y ∈ LinearMap.range (ι q) ^ k →
      baseChangeHom q A y ∈ LinearMap.range (ι (baseChangeForm q A)) ^ k := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [pow_zero] at hy ⊢
      obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy
      exact Submodule.mem_one.mpr ⟨algebraMap R A r, by
        rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]⟩
    | succ k ih =>
      intro y hy
      rw [pow_succ] at hy ⊢
      refine Submodule.mul_induction_on hy (fun a ha b hb ↦ ?_) fun a b ha hb ↦ ?_
      · obtain ⟨m, rfl⟩ := hb
        rw [map_mul, baseChangeHom_ι]
        exact Submodule.mul_mem_mul (ih a ha) (LinearMap.mem_range_self _ _)
      · rw [map_add]
        exact add_mem ha hb
  rw [evenOdd] at hx
  induction hx using Submodule.iSup_induction' with
  | mem k y hy => exact Submodule.mem_iSup_of_mem k (hpow k y hy)
  | zero => simp only [map_zero, zero_mem]
  | add y z _ _ hy hz => simpa only [map_add] using add_mem hy hz

/-- `baseChangeFormEquiv` carries the scalar extension of the grade involution of `C(q)` to the
grade involution of `C(q_A)`. -/
@[simp]
theorem baseChangeFormEquiv_baseChange_involute (x : A ⊗[R] CliffordAlgebra q) :
    baseChangeFormEquiv q A ((involute (Q := q)).toLinearMap.baseChange A x) =
      involute (baseChangeFormEquiv q A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [baseChangeHom_involute]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `baseChangeFormEquiv` carries the scalar extension of the reversal of `C(q)` to the reversal
of `C(q_A)`. -/
@[simp]
theorem baseChangeFormEquiv_baseChange_reverse (x : A ⊗[R] CliffordAlgebra q) :
    baseChangeFormEquiv q A ((reverse (Q := q)).baseChange A x) =
      reverse (baseChangeFormEquiv q A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [baseChangeHom_reverse]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The `ℤ/2`-grading of `C(q_A)` is the scalar extension of that of `C(q)`**:
`baseChangeFormEquiv` commutes with the projections onto the parity-`i` parts. -/
theorem proj_evenOdd_baseChangeFormEquiv (i : ZMod 2) (x : A ⊗[R] CliffordAlgebra q) :
    GradedAlgebra.proj (evenOdd (baseChangeForm q A)) i (baseChangeFormEquiv q A x) =
      baseChangeFormEquiv q A ((GradedAlgebra.proj (evenOdd q) i).baseChange A x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, baseChangeFormEquiv_tmul, baseChangeFormEquiv_tmul, map_smul]
    congr 1
    induction x using DirectSum.Decomposition.inductionOn (evenOdd q) with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | @homogeneous j x =>
      simp only [GradedAlgebra.proj_apply]
      by_cases hij : j = i
      · subst hij
        rw [DirectSum.decompose_of_mem_same _ (baseChangeHom_mem_evenOdd x.property),
          DirectSum.decompose_of_mem_same _ x.property]
      · rw [DirectSum.decompose_of_mem_ne _ (baseChangeHom_mem_evenOdd x.property) hij,
          DirectSum.decompose_of_mem_ne _ x.property hij, map_zero]

/-- **The vectors of `C(q_A)` are the scalar extension of those of `C(q)`**: `baseChangeFormEquiv`
carries the range of `A ⊗ ι` onto `ι(A^n)`. -/
theorem baseChangeFormEquiv_mem_range_ι_iff (x : A ⊗[R] CliffordAlgebra q) :
    baseChangeFormEquiv q A x ∈ LinearMap.range (ι (baseChangeForm q A)) ↔
      x ∈ LinearMap.range ((ι q).baseChange A) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨∑ i, m i ⊗ₜ[R] Pi.single i 1, (baseChangeFormEquiv q A).injective ?_⟩
    rw [← hm, ι_eq_sum_smul_baseChangeHom]
    simp only [map_sum, LinearMap.baseChange_tmul, baseChangeFormEquiv_tmul]
  · rintro ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simpa only [map_add] using add_mem hx hy
    | tmul a m =>
      rw [LinearMap.baseChange_tmul, baseChangeFormEquiv_tmul, baseChangeHom_ι]
      exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

end CliffordAlgebra
