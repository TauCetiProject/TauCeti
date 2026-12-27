/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
public import TauCeti.Algebra.CrossedProduct.Cyclic.Generator

/-!
# Standard-block endomorphisms as a crossed product

The cyclic presentation of the endomorphisms of `D(s,r)` identifies them with a crossed
product, once the restriction of coefficient Frobenius to its `r`-th fixed field generates
the automorphism group with order `r`. The comparison sends the coefficient field to the
diagonal endomorphisms and the cyclic basis to powers of the inverse shift. Its parameter
is `π^(-s)`: in particular the block `D(-d,h)` has cyclic parameter `π^d`.

The comparison homomorphism is the universal property `TauCeti.CrossedProduct.cyclicLift` of the
cyclic algebra. It is bijective by the unique shift-power coordinates
`TauCeti.FiniteIsocrystal.standardBlockShiftPowEquiv` of standard-block endomorphisms.
No classification or simplicity hypothesis is needed.

## Main definitions

* `TauCeti.FiniteIsocrystal.standardBlockCrossedProductEquiv`: the crossed product of the cyclic
  cocycle with parameter `π^(-s)` is the endomorphism algebra of `D(s,r)`.
* `TauCeti.FiniteIsocrystal.standardBlockCrossedProductEquivOfAlgEquiv`: the same for a field `F`
  identified with the field fixed by `σ^r`.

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

section FixedField

variable (τ : fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[E] fixedField (Subgroup.zpowers (σ ^ r)))
  (hg : ∀ a, a ∈ Subgroup.zpowers τ) (ho : orderOf τ = r)

include ho in
private def comparisonLinearEquiv (b : Eˣ) (hσπ : σ π = π) :
    CrossedProduct (TwoCocycle.cyclic hg b) ≃ₗ[E]
      End (standardBlock σ hπ s r) :=
  ((CrossedProduct.cyclicPowBasis hg (TwoCocycle.cyclic hg b) ho).equivFun.restrictScalars E).trans
    (standardBlockShiftPowEquiv hσπ)

private theorem comparisonLinearEquiv_smul_basis (b : Eˣ) (hσπ : σ π = π)
    (i : Fin r) (x : fixedField (Subgroup.zpowers (σ ^ r))) :
    comparisonLinearEquiv (hπ := hπ) (s := s) τ hg ho b hσπ
        (x • CrossedProduct.basis (TwoCocycle.cyclic hg b) (τ ^ (i : ℕ))) =
      standardBlockDiagonal hπ s r x * standardBlockShift hσπ ^ (i : ℕ) := by
  classical
  rw [← CrossedProduct.cyclicPowBasis_apply hg (TwoCocycle.cyclic hg b) ho i]
  simp only [comparisonLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    Module.Basis.equivFun_apply, map_smul, Module.Basis.repr_self,
    standardBlockShiftPowEquiv_apply]
  simp [Finsupp.single_apply, apply_ite]

variable (hτ : ∀ x : fixedField (Subgroup.zpowers (σ ^ r)), (τ x : L) = σ x)

include ho hτ in
private def comparisonAlgHom (b : Eˣ)
    (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π) :
    CrossedProduct (TwoCocycle.cyclic hg b) →ₐ[E] End (standardBlock σ hπ s r) :=
  CrossedProduct.cyclicLift hg ho (standardBlockDiagonal hπ s r) (standardBlockShift hσπ)
    (fun x ↦ standardBlockShift_mul_diagonal hσπ (hτ x)) <|
    (standardBlockShift_pow_rank_eq_diagonal hσπ
      (x := algebraMap E (fixedField (Subgroup.zpowers (σ ^ r))) (b : E))
      ((IsScalarTower.algebraMap_apply E (fixedField (Subgroup.zpowers (σ ^ r))) L _).symm.trans
        hb)).trans (AlgHom.commutes _ _)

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
    rw [cyclicPowEquiv_apply, comparisonLinearEquiv_smul_basis, comparisonAlgHom,
      ← CrossedProduct.cyclicGenerator_pow_of_lt hg b (i.isLt.trans_eq ho.symm),
      CrossedProduct.smul_def, map_mul, map_pow, CrossedProduct.cyclicLift_inc,
      CrossedProduct.cyclicLift_cyclicGenerator]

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
    CrossedProduct.cyclicLift_inc]

/-- The comparison sends the generator `Π` of the cyclic algebra to the inverse shift. This holds
for every rank `r ≠ 0`, also for `r = 1`, where `Π` is not the basis element `u_τ`. -/
@[simp]
theorem standardBlockCrossedProductEquiv_cyclicGenerator
    (b : Eˣ) (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π) :
    standardBlockCrossedProductEquiv τ hg ho hτ b hb hσπ (CrossedProduct.cyclicGenerator hg b) =
      standardBlockShift (hπ := hπ) (s := s) hσπ := by
  rw [standardBlockCrossedProductEquiv, AlgEquiv.ofBijective_apply, comparisonAlgHom,
    CrossedProduct.cyclicLift_cyclicGenerator]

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

end FixedField

/-! ### The coefficient field up to isomorphism -/

section Transport

variable {F : Type*} [Field F] [Algebra E F] {φ : F ≃ₐ[E] F}
  (hφ : ∀ ρ, ρ ∈ Subgroup.zpowers φ) (ho : orderOf φ = r)
  (e : fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[E] F) (hσ : ∀ x, (e.symm (φ (e x)) : L) = σ x)
  (b : Eˣ) (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π)

/-- **The endomorphism algebra of `D(s,r)` as a cyclic algebra over a given model of the coefficient
field.** Let `e` identify the field fixed by `σ^r` with an extension `F` of the base field `E`, such
that `σ` becomes a generator `φ`, of order `r`, of the group of `E`-automorphisms of `F`. The
crossed product of the cyclic cocycle with parameter `π^(-s)` at `φ` is the endomorphism algebra of
`D(s,r)`. -/
def standardBlockCrossedProductEquivOfAlgEquiv :
    CrossedProduct (TwoCocycle.cyclic hφ b) ≃ₐ[E] End (standardBlock σ hπ s r) :=
  have hg := (Subgroup.eq_top_iff' _).1 (Subgroup.zpowers_apply_eq_top_of_surjective
    e.symm.autCongr.surjective ((Subgroup.eq_top_iff' _).2 hφ))
  (CrossedProduct.congr _ (TwoCocycle.cyclic hg b) e.symm
      fun x y => (TwoCocycle.cyclic_toFun_autCongr hφ e.symm b x y).symm).trans
    (standardBlockCrossedProductEquiv _ hg ((e.symm.autCongr.orderOf_eq φ).trans ho)
      (fun x => by simpa [AlgEquiv.autCongr_apply] using hσ x) b hb hσπ)

/-- The comparison sends the coefficient `x ∈ F` to the diagonal endomorphism of `e⁻¹ x`. -/
@[simp]
theorem standardBlockCrossedProductEquivOfAlgEquiv_inc (x : F) :
    standardBlockCrossedProductEquivOfAlgEquiv (hπ := hπ) hφ ho e hσ b hb hσπ
        (CrossedProduct.inc _ x) = standardBlockDiagonal hπ s r (e.symm x) := by
  simp [standardBlockCrossedProductEquivOfAlgEquiv]

/-- The comparison sends the generator `Π` of the cyclic algebra to the inverse shift, for every
rank `r ≠ 0`. -/
@[simp]
theorem standardBlockCrossedProductEquivOfAlgEquiv_cyclicGenerator :
    standardBlockCrossedProductEquivOfAlgEquiv (hπ := hπ) hφ ho e hσ b hb hσπ
      (CrossedProduct.cyclicGenerator hφ b) = standardBlockShift hσπ := by
  rw [standardBlockCrossedProductEquivOfAlgEquiv, AlgEquiv.trans_apply,
    CrossedProduct.congr_cyclicGenerator, standardBlockCrossedProductEquiv_cyclicGenerator]

/-- The comparison sends the cyclic basis element indexed by `φ^i` to the `i`-th power of the
inverse shift, for `0 ≤ i < r`. -/
@[simp]
theorem standardBlockCrossedProductEquivOfAlgEquiv_basis_pow {i : ℕ} (hi : i < r) :
    standardBlockCrossedProductEquivOfAlgEquiv (hπ := hπ) hφ ho e hσ b hb hσπ
      (CrossedProduct.basis _ (φ ^ i)) = standardBlockShift hσπ ^ i := by
  rw [standardBlockCrossedProductEquivOfAlgEquiv, AlgEquiv.trans_apply, CrossedProduct.congr_basis,
    map_pow, standardBlockCrossedProductEquiv_basis_pow _ _ _ _ _ _ _ _ hi]

/-- The comparison sends the cyclic basis element indexed by `φ` to the inverse shift, when
`1 < r`. -/
@[simp]
theorem standardBlockCrossedProductEquivOfAlgEquiv_basis_generator (h1 : 1 < r) :
    standardBlockCrossedProductEquivOfAlgEquiv (hπ := hπ) hφ ho e hσ b hb hσπ
      (CrossedProduct.basis _ φ) = standardBlockShift hσπ := by
  simpa only [pow_one] using
    standardBlockCrossedProductEquivOfAlgEquiv_basis_pow (hπ := hπ) hφ ho e hσ b hb hσπ h1

/-- The comparison sends the multiple `x • a` by a coefficient `x ∈ F` to the product, in this
order, of the diagonal endomorphism of `e⁻¹ x` and the image of `a`. -/
@[simp]
theorem standardBlockCrossedProductEquivOfAlgEquiv_smul (x : F)
    (a : CrossedProduct (TwoCocycle.cyclic hφ b)) :
    standardBlockCrossedProductEquivOfAlgEquiv (hπ := hπ) hφ ho e hσ b hb hσπ (x • a) =
      standardBlockDiagonal hπ s r (e.symm x) *
        standardBlockCrossedProductEquivOfAlgEquiv hφ ho e hσ b hb hσπ a := by
  rw [CrossedProduct.smul_def, map_mul, standardBlockCrossedProductEquivOfAlgEquiv_inc]

end Transport

end TauCeti.FiniteIsocrystal
