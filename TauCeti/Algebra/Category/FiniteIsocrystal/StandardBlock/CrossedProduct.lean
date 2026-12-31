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
the automorphism group with order `r`. The fixed field is given up to isomorphism, by a field `F`.
The comparison sends the coefficient field to the diagonal endomorphisms and the cyclic basis to
powers of the inverse shift. Its parameter is `π^(-s)`: in particular the block `D(-d,h)` has cyclic
parameter `π^d`.

The comparison homomorphism is the universal property `TauCeti.CrossedProduct.cyclicLift` of the
cyclic algebra. It is bijective by the unique shift-power coordinates
`TauCeti.FiniteIsocrystal.standardBlockShiftPowEquiv` of standard-block endomorphisms.
No classification or simplicity hypothesis is needed.

## Main definitions

* `TauCeti.FiniteIsocrystal.standardBlockCrossedProductEquiv`: the crossed product of the cyclic
  cocycle with parameter `π^(-s)`, over a field `F` identified with the field fixed by `σ^r`, is
  the endomorphism algebra of `D(s,r)`.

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

variable {F : Type*} [Field F] [Algebra E F] {φ : F ≃ₐ[E] F}
  (hφ : ∀ ρ, ρ ∈ Subgroup.zpowers φ) (ho : orderOf φ = r)
  (e : fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[E] F) (hσ : ∀ x, (e.symm (φ (e x)) : L) = σ x)
  (b : Eˣ) (hb : algebraMap E L (b : E) = π ^ (-s)) (hσπ : σ π = π)

include hσ in
private def comparisonAlgHom :
    CrossedProduct (TwoCocycle.cyclic hφ b) →ₐ[E] End (standardBlock σ hπ s r) :=
  CrossedProduct.cyclicLift hφ ho ((standardBlockDiagonal hπ s r).comp e.symm.toAlgHom)
    (standardBlockShift hσπ)
    (fun x ↦ by simpa using
      standardBlockShift_mul_diagonal (hπ := hπ) (s := s) hσπ (hσ (e.symm x))) <|
    (standardBlockShift_pow_rank_eq_diagonal hσπ
      (x := algebraMap E (fixedField (Subgroup.zpowers (σ ^ r))) (b : E))
      ((IsScalarTower.algebraMap_apply E (fixedField (Subgroup.zpowers (σ ^ r))) L _).symm.trans
        hb)).trans (AlgHom.commutes _ _)

private def comparisonLinearEquiv :
    CrossedProduct (TwoCocycle.cyclic hφ b) ≃ₗ[E] End (standardBlock σ hπ s r) :=
  ((CrossedProduct.cyclicPowBasis hφ (TwoCocycle.cyclic hφ b) ho).equivFun.restrictScalars E).trans
    ((LinearEquiv.piCongrRight fun _ ↦ e.symm.toLinearEquiv).trans (standardBlockShiftPowEquiv hσπ))

private theorem comparisonAlgHom_apply (a : CrossedProduct (TwoCocycle.cyclic hφ b)) :
    comparisonAlgHom (hπ := hπ) hφ ho e hσ b hb hσπ a =
      comparisonLinearEquiv hφ ho e b hσπ a := by
  -- Both sides are the sum of the products `e⁻¹ x_i Π^i`, for the coordinates `x_i` of `a`.
  conv_lhs => rw [← (CrossedProduct.cyclicPowBasis hφ (TwoCocycle.cyclic hφ b) ho).sum_repr a]
  simp only [CrossedProduct.cyclicPowBasis_apply_eq_cyclicGenerator_pow, CrossedProduct.smul_def,
    comparisonAlgHom, map_sum, map_mul, map_pow, CrossedProduct.cyclicLift_inc,
    CrossedProduct.cyclicLift_cyclicGenerator]
  simp [comparisonLinearEquiv, standardBlockShiftPowEquiv_apply]

/-- **The endomorphism algebra of `D(s,r)` as a cyclic algebra.** Let `e` identify the field fixed
by `σ^r` with an extension `F` of the base field `E`, such that `σ` becomes a generator `φ`, of
order `r`, of the group of `E`-automorphisms of `F`. The crossed product of the cyclic cocycle with
parameter `π^(-s)` at `φ` is the endomorphism algebra of `D(s,r)`. For the fixed field itself, take
`e` to be `AlgEquiv.refl`. -/
def standardBlockCrossedProductEquiv :
    CrossedProduct (TwoCocycle.cyclic hφ b) ≃ₐ[E] End (standardBlock σ hπ s r) :=
  AlgEquiv.ofBijective (comparisonAlgHom hφ ho e hσ b hb hσπ) <| by
    rw [funext (comparisonAlgHom_apply hφ ho e hσ b hb hσπ)]
    exact (comparisonLinearEquiv hφ ho e b hσπ).bijective

/-- The comparison sends the coefficient `x ∈ F` to the diagonal endomorphism of `e⁻¹ x`. -/
@[simp]
theorem standardBlockCrossedProductEquiv_inc (x : F) :
    standardBlockCrossedProductEquiv (hπ := hπ) hφ ho e hσ b hb hσπ (CrossedProduct.inc _ x) =
      standardBlockDiagonal hπ s r (e.symm x) := by
  rw [standardBlockCrossedProductEquiv, AlgEquiv.ofBijective_apply, comparisonAlgHom,
    CrossedProduct.cyclicLift_inc]
  simp

/-- The comparison sends the generator `Π` of the cyclic algebra to the inverse shift. This holds
for every rank `r ≠ 0`, also for `r = 1`, where `Π` is not the basis element `u_φ`. -/
@[simp]
theorem standardBlockCrossedProductEquiv_cyclicGenerator :
    standardBlockCrossedProductEquiv (hπ := hπ) hφ ho e hσ b hb hσπ
      (CrossedProduct.cyclicGenerator hφ b) = standardBlockShift hσπ := by
  rw [standardBlockCrossedProductEquiv, AlgEquiv.ofBijective_apply, comparisonAlgHom,
    CrossedProduct.cyclicLift_cyclicGenerator]

/-- The comparison sends the cyclic basis element indexed by `φ^i` to the `i`-th power of the
inverse shift, for `0 ≤ i < r`. -/
@[simp]
theorem standardBlockCrossedProductEquiv_basis_pow {i : ℕ} (hi : i < r) :
    standardBlockCrossedProductEquiv (hπ := hπ) hφ ho e hσ b hb hσπ
      (CrossedProduct.basis _ (φ ^ i)) = standardBlockShift hσπ ^ i := by
  rw [← CrossedProduct.cyclicGenerator_pow_of_lt hφ b (hi.trans_eq ho.symm), map_pow,
    standardBlockCrossedProductEquiv_cyclicGenerator]

/-- The comparison sends the cyclic basis element indexed by `φ` to the inverse shift, when
`1 < r`. -/
@[simp]
theorem standardBlockCrossedProductEquiv_basis_generator (h1 : 1 < r) :
    standardBlockCrossedProductEquiv (hπ := hπ) hφ ho e hσ b hb hσπ
      (CrossedProduct.basis _ φ) = standardBlockShift hσπ := by
  simpa only [pow_one] using
    standardBlockCrossedProductEquiv_basis_pow (hπ := hπ) hφ ho e hσ b hb hσπ h1

/-- The comparison sends the multiple `x • a` by a coefficient `x ∈ F` to the product, in this
order, of the diagonal endomorphism of `e⁻¹ x` and the image of `a`. -/
@[simp]
theorem standardBlockCrossedProductEquiv_smul (x : F)
    (a : CrossedProduct (TwoCocycle.cyclic hφ b)) :
    standardBlockCrossedProductEquiv (hπ := hπ) hφ ho e hσ b hb hσπ (x • a) =
      standardBlockDiagonal hπ s r (e.symm x) *
        standardBlockCrossedProductEquiv hφ ho e hσ b hb hσπ a := by
  rw [CrossedProduct.smul_def, map_mul, standardBlockCrossedProductEquiv_inc]

end TauCeti.FiniteIsocrystal
