/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
public import TauCeti.Algebra.CrossedProduct.CentralSimple
public import TauCeti.Algebra.CrossedProduct.Cyclic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.FieldTheory.Galois.FixedField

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

If the fixed field is moreover finite and Galois over the base field, the comparison shows that
the endomorphisms of `D(s,r)` form a central simple algebra, also when `s` and `r` are not coprime.

## Main definitions

* `TauCeti.FiniteIsocrystal.standardBlockCrossedProductEquiv`: the crossed product of the cyclic
  cocycle with parameter `π^(-s)` is the endomorphism algebra of `D(s,r)`.

## Main results

* `TauCeti.FiniteIsocrystal.finiteDimensional_end_standardBlock`,
  `TauCeti.FiniteIsocrystal.isSimpleRing_end_standardBlock` and
  `TauCeti.FiniteIsocrystal.isCentral_end_standardBlock`: the endomorphism algebra of `D(s,r)` is
  finite-dimensional, simple and central over the base field.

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

private abbrev comparisonFintype :
    Fintype (fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[E]
      fixedField (Subgroup.zpowers (σ ^ r))) :=
  Fintype.ofEquiv (Fin r) (cyclicPowEquiv τ hg ho)

include ho in
private def comparisonLinearEquiv (b : Eˣ) (hσπ : σ π = π) :
    CrossedProduct (TwoCocycle.cyclic hg b) ≃ₗ[E]
      End (standardBlock σ hπ s r) := by
  letI := comparisonFintype τ hg ho
  exact ((CrossedProduct.basis _).equivFun.restrictScalars E).trans <|
    (LinearEquiv.funCongrLeft E (fixedField (Subgroup.zpowers (σ ^ r)))
      (cyclicPowEquiv τ hg ho)).trans
      (standardBlockShiftPowEquiv hσπ)

private theorem comparisonLinearEquiv_smul_basis (b : Eˣ) (hσπ : σ π = π)
    (i : Fin r) (x : fixedField (Subgroup.zpowers (σ ^ r))) :
    comparisonLinearEquiv (hπ := hπ) (s := s) τ hg ho b hσπ
        (x • CrossedProduct.basis (TwoCocycle.cyclic hg b) (τ ^ (i : ℕ))) =
      standardBlockDiagonal hπ s r x * standardBlockShift hσπ ^ (i : ℕ) := by
  classical
  let := comparisonFintype τ hg ho
  have he (j : Fin r) : τ ^ (j : ℕ) = τ ^ (i : ℕ) ↔ j = i := by
    simpa only [cyclicPowEquiv_apply] using (cyclicPowEquiv τ hg ho).injective.eq_iff
      (a := j) (b := i)
  simp [comparisonLinearEquiv, LinearEquiv.funCongrLeft_apply, standardBlockShiftPowEquiv_apply,
    Module.Basis.equivFun_apply, cyclicPowEquiv_apply, Finsupp.single_apply, he, apply_ite]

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

include ho hτ in
private def comparisonAlgHom (b : Eˣ)
    (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π) :
    CrossedProduct (TwoCocycle.cyclic hg b) →ₐ[E] End (standardBlock σ hπ s r) := by
  let e := cyclicPowEquiv τ hg ho
  refine CrossedProduct.lift ⟨(standardBlockDiagonal hπ s r,
    fun α ↦ standardBlockShift hσπ ^ (e.symm α : ℕ)), ?_, ?_, ?_⟩
  · intro α x
    obtain ⟨i, rfl⟩ := e.surjective α
    dsimp only
    rw [Equiv.symm_apply_apply]
    simpa only [e, cyclicPowEquiv_apply] using
      shift_pow_mul_diagonal (hπ := hπ) (s := s) τ hτ hσπ (i : ℕ) x
  · intro α β
    obtain ⟨i, rfl⟩ := e.surjective α
    obtain ⟨j, rfl⟩ := e.surjective β
    have hp : e i * e j = e ⟨((i : ℕ) + j) % r, Nat.mod_lt _ (NeZero.pos r)⟩ := by
      simp only [e, cyclicPowEquiv_apply, ← pow_add]
      simpa only [ho] using (pow_mod_orderOf τ ((i : ℕ) + j)).symm
    dsimp only
    rw [hp, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← pow_add]
    simpa only [e, cyclicPowEquiv_apply] using
      shift_pow_carry (hπ := hπ) (s := s) τ hg ho b hb hσπ i j
  · have he : (1 : fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[E]
        fixedField (Subgroup.zpowers (σ ^ r))) = e ⟨0, NeZero.pos r⟩ := by
      simp [e]
    dsimp only
    rw [he, Equiv.symm_apply_apply]
    simpa only [e, cyclicPowEquiv_apply, Fin.val_mk, pow_zero, zero_add,
      Nat.zero_mod, mul_one] using
      shift_pow_carry (hπ := hπ) (s := s) τ hg ho b hb hσπ
        ⟨0, NeZero.pos r⟩ ⟨0, NeZero.pos r⟩

private theorem comparisonAlgHom_apply (b : Eˣ)
    (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π)
    (a : CrossedProduct (TwoCocycle.cyclic hg b)) :
    comparisonAlgHom (hπ := hπ) (s := s) τ hg ho hτ b hb hσπ a =
      comparisonLinearEquiv τ hg ho b hσπ a := by
  induction a using CrossedProduct.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, ha, ha']
  | smul_basis α x =>
    obtain ⟨i, rfl⟩ := (cyclicPowEquiv τ hg ho).surjective α
    rw [cyclicPowEquiv_apply, comparisonLinearEquiv_smul_basis]
    rw [comparisonAlgHom, CrossedProduct.lift_smul_basis, ← cyclicPowEquiv_apply τ hg ho i]
    simp only [Equiv.symm_apply_apply]

include ho hτ in
/-- The cyclic crossed product with parameter `π^(-s)` is the endomorphism algebra of
`D(s,r)`. The generator `τ` is the restriction of coefficient Frobenius to the field fixed
by `σ^r`, and has order `r`. -/
def standardBlockCrossedProductEquiv
    (b : Eˣ) (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π) :
    CrossedProduct (TwoCocycle.cyclic hg b) ≃ₐ[E] End (standardBlock σ hπ s r) :=
  AlgEquiv.ofBijective (comparisonAlgHom τ hg ho hτ b hb hσπ) (by
    have he : ⇑(comparisonAlgHom (hπ := hπ) (s := s) τ hg ho hτ b hb hσπ) =
        ⇑(comparisonLinearEquiv τ hg ho b hσπ) :=
      funext (comparisonAlgHom_apply τ hg ho hτ b hb hσπ)
    rw [he]
    exact (comparisonLinearEquiv τ hg ho b hσπ).bijective)

/-- The comparison takes `x u_(τ^i)` to the product of the diagonal endomorphism of `x`
and the `i`-th power of the inverse shift, for `0 ≤ i < r`. -/
@[simp]
theorem standardBlockCrossedProductEquiv_smul_basis_pow
    (b : Eˣ) (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π)
    (i : ℕ) (hi : i < r) (x : fixedField (Subgroup.zpowers (σ ^ r))) :
    standardBlockCrossedProductEquiv τ hg ho hτ b hb hσπ
        (x • CrossedProduct.basis (TwoCocycle.cyclic hg b) (τ ^ i)) =
      standardBlockDiagonal hπ s r x * standardBlockShift hσπ ^ i := by
  rw [standardBlockCrossedProductEquiv, AlgEquiv.ofBijective_apply,
    comparisonAlgHom_apply, comparisonLinearEquiv_smul_basis τ hg ho b hσπ ⟨i, hi⟩]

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
  rw [standardBlockCrossedProductEquiv, AlgEquiv.ofBijective_apply, comparisonAlgHom,
    CrossedProduct.lift_inc]

/-- The comparison sends a coefficient multiple of the cyclic generator to the
corresponding diagonal endomorphism times the inverse shift, when `1 < r`. -/
@[simp]
theorem standardBlockCrossedProductEquiv_smul_basis_generator
    (b : Eˣ) (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π)
    (h1 : 1 < r) (x : fixedField (Subgroup.zpowers (σ ^ r))) :
    standardBlockCrossedProductEquiv τ hg ho hτ b hb hσπ
        (x • CrossedProduct.basis (TwoCocycle.cyclic hg b) τ) =
      standardBlockDiagonal hπ s r x * standardBlockShift hσπ := by
  simpa only [pow_one] using
    standardBlockCrossedProductEquiv_smul_basis_pow τ hg ho hτ b hb hσπ 1 h1 x

/-- The comparison sends the cyclic generator to the inverse shift when `1 < r`. -/
@[simp]
theorem standardBlockCrossedProductEquiv_basis_generator
    (b : Eˣ) (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π) (h1 : 1 < r) :
    standardBlockCrossedProductEquiv τ hg ho hτ b hb hσπ
        (CrossedProduct.basis (TwoCocycle.cyclic hg b) τ) =
      standardBlockShift (hπ := hπ) (s := s) hσπ := by
  simpa only [pow_one] using
    standardBlockCrossedProductEquiv_basis_pow τ hg ho hτ b hb hσπ 1 h1

/-! ### The endomorphism algebra is central simple -/

/-- The endomorphism algebra of `D(s,r)` is finite-dimensional over the base field if the field
fixed by `σ^r` is: it is a free module of rank `r` over that field. -/
theorem finiteDimensional_end_standardBlock
    [FiniteDimensional E (fixedField (Subgroup.zpowers (σ ^ r)))] (hσπ : σ π = π) :
    FiniteDimensional E (End (standardBlock σ hπ s r)) :=
  (standardBlockShiftPowEquiv hσπ).finiteDimensional

omit [NeZero r] in
include hg hτ in
/-- If `τ` generates the Galois group of the field fixed by `σ^r`, then `π` comes from the base
field, because `σ` fixes it. So `π^(-s)` is the image of a unit of the base field. -/
private theorem exists_algebraMap_eq_zpow
    [FiniteDimensional E (fixedField (Subgroup.zpowers (σ ^ r)))]
    [IsGalois E (fixedField (Subgroup.zpowers (σ ^ r)))] (hπ : π ≠ 0) (hσπ : σ π = π) (s : ℤ) :
    ∃ b : Eˣ, algebraMap E L (b : E) = π ^ (-s) := by
  have hmem : π ∈ fixedField (Subgroup.zpowers (σ ^ r)) :=
    (mem_fixedField_zpowers_iff _ _).2 (by rw [AlgEquiv.coe_pow, Function.iterate_fixed hσπ])
  have hτπ : (⟨π, hmem⟩ : fixedField (Subgroup.zpowers (σ ^ r))) ∈
      fixedField (Subgroup.zpowers τ) :=
    (mem_fixedField_zpowers_iff _ _).2 (Subtype.ext ((hτ _).trans hσπ))
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun f ↦
    (mem_fixedField_iff _ _).1 hτπ f (hg f)
  have haπ : algebraMap E L a = π := by
    rw [IsScalarTower.algebraMap_apply E (fixedField (Subgroup.zpowers (σ ^ r))) L, ha,
      IntermediateField.algebraMap_apply]
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hπ (by rw [← haπ, map_zero])
  exact ⟨Units.mk0 a ha0 ^ (-s), by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_mk0, haπ]⟩

include hg ho hτ in
/-- **The endomorphism algebra of `D(s,r)` is a simple ring**, when the restriction `τ` of `σ` to
the field fixed by `σ^r` generates its Galois group over the base field and has order `r`. The
integers `s` and `r` need not be coprime. -/
theorem isSimpleRing_end_standardBlock
    [FiniteDimensional E (fixedField (Subgroup.zpowers (σ ^ r)))]
    [IsGalois E (fixedField (Subgroup.zpowers (σ ^ r)))] (hσπ : σ π = π) :
    IsSimpleRing (End (standardBlock σ hπ s r)) := by
  obtain ⟨b, hb⟩ := exists_algebraMap_eq_zpow τ hg hτ hπ hσπ s
  exact .of_ringEquiv (standardBlockCrossedProductEquiv τ hg ho hτ b hb hσπ).toRingEquiv
    inferInstance

include hg ho hτ in
/-- **The endomorphism algebra of `D(s,r)` is central** over the base field, when the restriction
`τ` of `σ` to the field fixed by `σ^r` generates its Galois group over the base field and has
order `r`. The integers `s` and `r` need not be coprime. -/
theorem isCentral_end_standardBlock
    [FiniteDimensional E (fixedField (Subgroup.zpowers (σ ^ r)))]
    [IsGalois E (fixedField (Subgroup.zpowers (σ ^ r)))] (hσπ : σ π = π) :
    Algebra.IsCentral E (End (standardBlock σ hπ s r)) := by
  obtain ⟨b, hb⟩ := exists_algebraMap_eq_zpow τ hg hτ hπ hσπ s
  exact .of_algEquiv E _ _ (standardBlockCrossedProductEquiv τ hg ho hτ b hb hσπ)

end TauCeti.FiniteIsocrystal
