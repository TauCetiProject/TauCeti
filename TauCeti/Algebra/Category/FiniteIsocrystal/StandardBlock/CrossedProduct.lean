/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
public import TauCeti.Algebra.CrossedProduct.Cyclic

/-!
# Standard-block endomorphisms as a crossed product

The cyclic presentation of the endomorphisms of `D(s,r)` identifies them with a crossed
product, once the restriction of coefficient Frobenius to its `r`-th fixed field generates
the automorphism group with order `r`. The comparison sends the coefficient field to the
diagonal endomorphisms and the cyclic basis to powers of the inverse shift. Its parameter
is `π^(-s)`: in particular the block `D(-d,h)` has cyclic parameter `π^d`.

The comparison uses `TauCeti.TwoCocycle.cyclic` and the unique shift-power coordinates
`TauCeti.FiniteIsocrystal.standardBlockShiftPowEquiv` of standard-block endomorphisms.
No classification or simplicity hypothesis is needed.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Definition 8.2.7 and Proposition 8.2.8.
-/

public noncomputable section

open CategoryTheory IntermediateField

namespace TauCeti.FiniteIsocrystal

universe u

variable {E : Type*} {L : Type u} [Field E] [Field L] [Algebra E L]
  {σ : L ≃ₐ[E] L} {π : L} {hπ : π ≠ 0} {s : ℤ} {r : ℕ} [NeZero r]

variable (τ : fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[E] fixedField (Subgroup.zpowers (σ ^ r)))
  (hg : ∀ a, a ∈ Subgroup.zpowers τ) (ho : orderOf τ = r)

include τ hg ho in
private def exponentEquiv :
    Fin r ≃ (fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[E]
      fixedField (Subgroup.zpowers (σ ^ r))) := by
  have ht : IsOfFinOrder τ := orderOf_pos_iff.mp (ho.symm ▸ NeZero.pos r)
  exact (finCongr ho.symm).trans <| (finEquivZPowers ht).trans
    (Equiv.subtypeUnivEquiv hg)

private theorem exponentEquiv_apply (i : Fin r) : exponentEquiv τ hg ho i = τ ^ (i : ℕ) := rfl

include ho in
private def comparisonLinearEquiv (b : Eˣ) (hσπ : σ π = π) :
    CrossedProduct (TwoCocycle.cyclic hg b) ≃ₗ[E]
      End (standardBlock σ hπ s r) := by
  letI := Fintype.ofEquiv (Fin r) (exponentEquiv τ hg ho)
  exact ((CrossedProduct.basis _).equivFun.restrictScalars E).trans <|
    (LinearEquiv.funCongrLeft E (fixedField (Subgroup.zpowers (σ ^ r)))
      (exponentEquiv τ hg ho)).trans
      (standardBlockShiftPowEquiv hσπ)

private theorem comparisonLinearEquiv_smul_basis (b : Eˣ) (hσπ : σ π = π)
    (i : Fin r) (x : fixedField (Subgroup.zpowers (σ ^ r))) :
    comparisonLinearEquiv (hπ := hπ) (s := s) τ hg ho b hσπ
        (x • CrossedProduct.basis (TwoCocycle.cyclic hg b) (τ ^ (i : ℕ))) =
      standardBlockDiagonal hπ s r x * standardBlockShift hσπ ^ (i : ℕ) := by
  classical
  let := Fintype.ofEquiv (Fin r) (exponentEquiv τ hg ho)
  have he (j : Fin r) : τ ^ (i : ℕ) = τ ^ (j : ℕ) ↔ i = j := by
    simpa only [exponentEquiv_apply] using (exponentEquiv τ hg ho).injective.eq_iff
      (a := i) (b := j)
  simp [comparisonLinearEquiv, LinearEquiv.funCongrLeft_apply, standardBlockShiftPowEquiv_apply,
    Module.Basis.equivFun_apply, exponentEquiv_apply, Finsupp.single_apply, he, apply_ite]

variable (hτ : ∀ x : fixedField (Subgroup.zpowers (σ ^ r)), (τ x : L) = σ x)

include hτ in
private theorem shift_pow_mul_diagonal (hσπ : σ π = π) (n : ℕ)
    (x : fixedField (Subgroup.zpowers (σ ^ r))) :
    standardBlockShift (hπ := hπ) (s := s) hσπ ^ n * standardBlockDiagonal hπ s r x =
      standardBlockDiagonal hπ s r ((τ ^ n) x) * standardBlockShift hσπ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc,
      standardBlockShift_mul_diagonal hσπ (hτ _), mul_assoc, ← pow_succ']
    congr 2
    rw [pow_succ', AlgEquiv.mul_apply]

include ho in
private theorem shift_pow_carry (b : Eˣ) (hb : algebraMap E L (b : E) = π ^ (-s))
    (hσπ : σ π = π) (i j : Fin r) :
    standardBlockShift (hπ := hπ) (s := s) hσπ ^ ((i : ℕ) + j) =
      standardBlockDiagonal hπ s r ((TwoCocycle.cyclic hg b).toFun
        (τ ^ (i : ℕ)) (τ ^ (j : ℕ))) *
      standardBlockShift hσπ ^ (((i : ℕ) + j) % r) := by
  have hc := TwoCocycle.cyclic_toFun_pow hg b (by simpa only [ho] using i.isLt)
    (by simpa only [ho] using j.isLt)
  rw [ho] at hc
  rw [hc]
  split_ifs with hij
  · have hm : ((i : ℕ) + j) % r = (i : ℕ) + j - r := by
      rw [Nat.mod_eq_sub_mod hij, Nat.mod_eq_of_lt (by omega)]
    have hn : (i : ℕ) + j = r + ((i : ℕ) + j - r) := by omega
    rw [hm]
    conv_lhs => rw [hn, pow_add]
    congr 1
    exact standardBlockShift_pow_rank_eq_diagonal hσπ
      (x := algebraMap E (fixedField (Subgroup.zpowers (σ ^ r))) (b : E))
      ((IsScalarTower.algebraMap_apply E (fixedField (Subgroup.zpowers (σ ^ r))) L _).symm.trans hb)
  · simp [Nat.mod_eq_of_lt (by omega : (i : ℕ) + j < r)]

include hτ in
private theorem comparisonLinearEquiv_mul (b : Eˣ)
    (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π)
    (a a' : CrossedProduct (TwoCocycle.cyclic hg b)) :
    comparisonLinearEquiv (hπ := hπ) (s := s) τ hg ho b hσπ (a * a') =
      comparisonLinearEquiv (hπ := hπ) (s := s) τ hg ho b hσπ a *
        comparisonLinearEquiv (hπ := hπ) (s := s) τ hg ho b hσπ a' := by
  induction a using CrossedProduct.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']
  | smul_basis α x =>
    induction a' using CrossedProduct.induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [mul_add, map_add, ha, ha']
    | smul_basis β y =>
      obtain ⟨i, rfl⟩ := (exponentEquiv τ hg ho).surjective α
      obtain ⟨j, rfl⟩ := (exponentEquiv τ hg ho).surjective β
      simp only [exponentEquiv_apply]
      have hp : τ ^ (i : ℕ) * τ ^ (j : ℕ) = τ ^ (((i : ℕ) + j) % r) := by
        rw [← pow_add]
        simpa only [ho] using (pow_mod_orderOf τ ((i : ℕ) + j)).symm
      rw [CrossedProduct.smul_basis_mul_smul_basis, hp,
        comparisonLinearEquiv_smul_basis τ hg ho b hσπ
          ⟨((i : ℕ) + j) % r, Nat.mod_lt _ (NeZero.pos r)⟩,
        comparisonLinearEquiv_smul_basis, comparisonLinearEquiv_smul_basis]
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (standardBlockShift hσπ ^ (i : ℕ)) (standardBlockDiagonal hπ s r y),
        shift_pow_mul_diagonal τ hτ hσπ, mul_assoc, ← pow_add,
        shift_pow_carry τ hg ho b hb hσπ i j]

include ho hτ in
/-- The cyclic crossed product with parameter `π^(-s)` is the endomorphism algebra of
`D(s,r)`. The generator `τ` is the restriction of coefficient Frobenius to the field fixed
by `σ^r`, and has order `r`. -/
def standardBlockCrossedProductEquiv
    (b : Eˣ) (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π) :
    CrossedProduct (TwoCocycle.cyclic hg b) ≃ₐ[E] End (standardBlock σ hπ s r) :=
  AlgEquiv.ofLinearEquiv (comparisonLinearEquiv (hπ := hπ) (s := s) τ hg ho b hσπ)
    (comparisonLinearEquiv_mul τ hg ho hτ b hb hσπ)

/-- The comparison takes `x u_(τ^i)` to the product of the diagonal endomorphism of `x`
and the `i`-th power of the inverse shift, for `0 ≤ i < r`. -/
@[simp]
theorem standardBlockCrossedProductEquiv_smul_basis_pow
    (b : Eˣ) (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π)
    (i : ℕ) (hi : i < r) (x : fixedField (Subgroup.zpowers (σ ^ r))) :
    standardBlockCrossedProductEquiv τ hg ho hτ b hb hσπ
        (x • CrossedProduct.basis (TwoCocycle.cyclic hg b) (τ ^ i)) =
      standardBlockDiagonal hπ s r x * standardBlockShift hσπ ^ i :=
  comparisonLinearEquiv_smul_basis τ hg ho b hσπ ⟨i, hi⟩ x

/-- The comparison sends the cyclic basis element indexed by `τ^i` to the `i`-th
power of the inverse shift, for `0 ≤ i < r`. -/
@[simp]
theorem standardBlockCrossedProductEquiv_basis_pow
    (b : Eˣ) (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π)
    (i : ℕ) (hi : i < r) :
    standardBlockCrossedProductEquiv τ hg ho hτ b hb hσπ
        (CrossedProduct.basis (TwoCocycle.cyclic hg b) (τ ^ i)) =
      standardBlockShift (hπ := hπ) (s := s) hσπ ^ i := by
  simpa using standardBlockCrossedProductEquiv_smul_basis_pow τ hg ho hτ b hb hσπ i hi 1

/-- The crossed-product coefficient embedding agrees with the diagonal embedding into
standard-block endomorphisms. -/
@[simp]
theorem standardBlockCrossedProductEquiv_inc
    (b : Eˣ) (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π)
    (x : fixedField (Subgroup.zpowers (σ ^ r))) :
    standardBlockCrossedProductEquiv τ hg ho hτ b hb hσπ
        (CrossedProduct.inc (TwoCocycle.cyclic hg b) x) = standardBlockDiagonal hπ s r x := by
  have hc : (TwoCocycle.cyclic hg b).toFun 1 1 = 1 := by
    simpa [ho, NeZero.ne r] using TwoCocycle.cyclic_toFun_pow hg b
      (i := 0) (j := 0) (by simpa only [ho] using NeZero.pos r)
      (by simpa only [ho] using NeZero.pos r)
  rw [CrossedProduct.inc_apply, hc]
  simpa using standardBlockCrossedProductEquiv_smul_basis_pow τ hg ho hτ b hb hσπ
    0 (NeZero.pos r) x

end TauCeti.FiniteIsocrystal
