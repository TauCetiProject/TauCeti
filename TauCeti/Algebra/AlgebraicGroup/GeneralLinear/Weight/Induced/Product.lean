/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Product.Translation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Induced.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
public import Mathlib.RepresentationTheory.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.DominantWeight
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Expansion
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Modules induced from the lower Borel subgroup of a product of general linear groups

Let `G = ∏_τ GL(N_τ)` be a finite product of general linear groups over a commutative ring `R`,
and let `B⁻ ⊆ G` be the product of the subgroups of lower triangular matrices. A family
`d = (d_τ)` of integer vectors gives the character `χ_d(b) = ∏_τ ∏_i (b_τ)ᵢᵢ ^ (d_τ)ᵢ` of `B⁻`. The
module induced from it is the module of the regular functions `F` on `G` with

```text
F(g b) = χ_d(b)⁻¹ F(g)
```

for all points `g` of `G` and `b` of `B⁻` in commutative `R`-algebras
(`TauCeti.GeneralLinear.Product.lowerBorelInduced`), on which `G` acts by
`(a · F)(g) = F(a⁻¹ g)` (`TauCeti.GeneralLinear.Product.lowerBorelInducedRep`).

For a family `μ` of Young diagrams, `μ_τ` with at most `N_τ` rows, and integers `e_τ`, write
`(λ_μ)_τ` for the vector of row lengths of `μ_τ`. This file identifies the module induced from
`χ_{λ_μ + e}` with the multi-place dual Weyl module of `μ`, over every commutative ring, by

```text
p ↦ (g ↦ ∏_τ det(g_τ) ^ (-e_τ) · p(g⁻ᵀ)),
```

and shows that the action of `a` on the left is `p ↦ ∏_τ det(a_τ) ^ e_τ · p(aᵀ X)`. So the induced
module of a family of dominant weights is free of finite rank over every commutative ring, of rank
the product of Weyl's dimensions, on the products of standard bideterminants, and commutes with
base change. In this basis `a` acts by the transpose of the matrix by which `aᵀ` acts on the Weyl
module, and the diagonal torus acts on a basis vector through the contents of its tableaux.

For one general linear group,
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Induced.DualWeylModule` proves the comparison
for the comodule of the functions with `F(b g) = χ_d(b) F(g)`, on which `G` acts by right
translation; `F ↦ (g ↦ F(g⁻¹))` passes from one convention to the other.

## Main declarations

* `TauCeti.GeneralLinear.Product.lowerBorelInduced`: the module induced from the character `χ_d`
  of `B⁻`.
* `TauCeti.GeneralLinear.Product.lowerBorelInducedRep`: the action of `∏_τ GL(N_τ, R)` on it.
* `TauCeti.GeneralLinear.Product.multiDualWeylModuleLowerBorelInducedEquiv`: the comparison with
  the multi-place dual Weyl module, and
  `TauCeti.GeneralLinear.Product.lowerBorelInducedRep_multiDualWeylModuleLowerBorelInducedEquiv`,
  its equivariance.
* `TauCeti.GeneralLinear.Product.lowerBorelInducedBasis`: the basis of products of standard
  bideterminants, with
  `TauCeti.GeneralLinear.Product.toMatrix_lowerBorelInducedRep`, the matrices of the action, and
  `TauCeti.GeneralLinear.Product.lowerBorelInducedRep_diagonal_lowerBorelInducedBasis`, the
  weights.
* `TauCeti.GeneralLinear.Product.finrank_lowerBorelInduced`: the rank for dominant weights.
* `TauCeti.GeneralLinear.Product.isBaseChange_lowerBorelInducedBaseChangeMap`: compatibility with
  base change.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3, II.2.1 and
  Proposition II.2.6.
* J. A. Green, *Polynomial Representations of GLₙ*, Chapter 4.
* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.
-/

public section

open MvPolynomial Matrix

namespace TauCeti.GeneralLinear.Product

universe u v

variable {R : Type u} [CommRing R] {Φ : Type v} [Fintype Φ] {N : Φ → ℕ}

/-! ### The induced module -/

variable (R N) in
/-- **The module induced from a character of the lower Borel subgroup.** For a family `d` of
integer vectors, the regular functions `F` on `∏_τ GL(N_τ)` with
`F(g b) = (∏_τ ∏_i (b_τ)ᵢᵢ ^ (d_τ)ᵢ)⁻¹ F(g)` for all families `g` of invertible matrices and `b` of
invertible lower triangular matrices over every commutative `R`-algebra in the universe of the
coordinate ring. The units `t_τᵢ` are the diagonal entries `(b_τ)ᵢᵢ`. -/
def lowerBorelInduced (d : ∀ τ, Fin (N τ) → ℤ) : Submodule R (CoordinateRing R N) where
  carrier := {F | ∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
    (g b : ∀ τ, GL (Fin (N τ)) A) (t : ∀ τ, Fin (N τ) → Aˣ),
    (∀ τ, (b τ).val.IsLowerTriangular) → (∀ τ i, (t τ i : A) = b τ i i) →
    eval (g * b) F = (((∏ τ, ∏ i, t τ i ^ d τ i)⁻¹ : Aˣ) : A) * eval g F}
  add_mem' hF hF' A _ _ g b t hb ht := by
    rw [map_add, map_add, hF A g b t hb ht, hF' A g b t hb ht, mul_add]
  zero_mem' A _ _ g b t _ _ := by simp
  smul_mem' r F hF A _ _ g b t hb ht := by
    rw [map_smul, map_smul, hF A g b t hb ht, mul_smul_comm]

/-- Membership in the module induced from the character `χ_d` of the lower Borel subgroup. -/
theorem mem_lowerBorelInduced_iff {d : ∀ τ, Fin (N τ) → ℤ} {F : CoordinateRing R N} :
    F ∈ lowerBorelInduced R N d ↔
      ∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
        (g b : ∀ τ, GL (Fin (N τ)) A) (t : ∀ τ, Fin (N τ) → Aˣ),
        (∀ τ, (b τ).val.IsLowerTriangular) → (∀ τ i, (t τ i : A) = b τ i i) →
        eval (g * b) F = (((∏ τ, ∏ i, t τ i ^ d τ i)⁻¹ : Aˣ) : A) * eval g F :=
  Iff.rfl

/-- The inverse transpose of an invertible upper triangular matrix is lower triangular. -/
private theorem isLowerTriangular_inverseTranspose {A : Type*} [CommRing A] {n : ℕ}
    (β : upperTriangularGroup (Fin n) A) :
    (GeneralLinearGroup.inverseTranspose (β : GL (Fin n) A)).val.IsLowerTriangular := by
  rw [GeneralLinearGroup.coe_inverseTranspose]
  exact (UpperTriangularGroup.isUpperTriangular β⁻¹).transpose

/-- An invertible lower triangular matrix with diagonal `t` is the inverse transpose of an
invertible upper triangular matrix with diagonal `t⁻¹`. -/
private theorem exists_inverseTranspose_eq {A : Type*} [CommRing A] {n : ℕ} {b : GL (Fin n) A}
    {t : Fin n → Aˣ} (hb : b.val.IsLowerTriangular) (ht : ∀ i, (t i : A) = b i i) :
    ∃ β : upperTriangularGroup (Fin n) A,
      GeneralLinearGroup.inverseTranspose (β : GL (Fin n) A) = b ∧
        UpperTriangularGroup.diag β = t⁻¹ := by
  let γ : upperTriangularGroup (Fin n) A := ⟨GeneralLinearGroup.inverseTranspose b⁻¹,
    UpperTriangularGroup.mem_iff.mpr (by
      rw [GeneralLinearGroup.coe_inverseTranspose, inv_inv]; exact hb.transpose)⟩
  refine ⟨γ⁻¹, by simp [γ, -GeneralLinearGroup.coe_inverseTranspose], ?_⟩
  rw [map_inv, _root_.inv_inj]
  funext i
  ext
  rw [UpperTriangularGroup.diag_apply_val, ht, GeneralLinearGroup.coe_inverseTranspose, inv_inv,
    transpose_apply]

/-- **From the upper to the lower Borel subgroup.** The pullback of `F` along the inverse transpose
lies in the module induced from the character `χ_d` of the lower Borel subgroup exactly when `F`
has right weight `χ_d` for the upper Borel subgroup. -/
@[simp]
theorem inverseTransposeAlgEquiv_mem_lowerBorelInduced_iff {d : ∀ τ, Fin (N τ) → ℤ}
    {F : CoordinateRing R N} :
    inverseTransposeAlgEquiv R N F ∈ lowerBorelInduced R N d ↔ F ∈ rightWeightSubmodule R N d := by
  rw [mem_lowerBorelInduced_iff, mem_rightWeightSubmodule_iff]
  refine ⟨fun hF A _ _ g β ↦ ?_, fun hF A _ _ g b t hb ht ↦ ?_⟩
  · have h := hF A (fun τ ↦ GeneralLinearGroup.inverseTranspose (g τ))
      (fun τ ↦ GeneralLinearGroup.inverseTranspose (β τ : GL (Fin (N τ)) A))
      (fun τ ↦ UpperTriangularGroup.diag (β τ)⁻¹)
      (fun τ ↦ isLowerTriangular_inverseTranspose (β τ))
      (fun τ i ↦ by
        rw [UpperTriangularGroup.diag_apply_val, GeneralLinearGroup.coe_inverseTranspose,
          transpose_apply, InvMemClass.coe_inv])
    simpa only [eval_inverseTransposeAlgEquiv, Pi.mul_apply, map_mul, map_inv, Pi.inv_apply,
      GeneralLinearGroup.inverseTranspose_inverseTranspose, _root_.inv_zpow,
      Finset.prod_inv_distrib, inv_inv] using h
  · choose β hβ hdiag using fun τ ↦ exists_inverseTranspose_eq (hb τ) (ht τ)
    have h := hF A (fun τ ↦ GeneralLinearGroup.inverseTranspose (g τ)) β
    simp only [eval_inverseTransposeAlgEquiv, Pi.mul_apply, map_mul, ← hβ,
      GeneralLinearGroup.inverseTranspose_inverseTranspose]
    simpa only [hdiag, Pi.inv_apply, _root_.inv_zpow, Finset.prod_inv_distrib] using h

/-! ### The action by left translation -/

/-- Left translation preserves the module induced from a character of the lower Borel subgroup. -/
theorem leftTranslation_mem_lowerBorelInduced (a : ∀ τ, GL (Fin (N τ)) R)
    {d : ∀ τ, Fin (N τ) → ℤ} {F : CoordinateRing R N} (hF : F ∈ lowerBorelInduced R N d) :
    leftTranslation a F ∈ lowerBorelInduced R N d := by
  intro A _ _ g b t hb ht
  rw [eval_leftTranslation, eval_leftTranslation, ← hF A _ b t hb ht]
  simp only [Pi.mul_def, mul_assoc]

variable (R N) in
/-- **The induced representation.** The action `(a · F)(g) = F(a⁻¹ g)` of `∏_τ GL(N_τ, R)` on the
module induced from the character `χ_d` of the lower Borel subgroup. -/
noncomputable def lowerBorelInducedRep (d : ∀ τ, Fin (N τ) → ℤ) :
    Representation R (∀ τ, GL (Fin (N τ)) R) (lowerBorelInduced R N d) where
  toFun a := (leftTranslation a).toLinearMap.restrict
    fun _ hF ↦ leftTranslation_mem_lowerBorelInduced a hF
  map_one' := by ext F; simp
  map_mul' a b := LinearMap.ext fun F ↦ Subtype.ext <|
    DFunLike.congr_fun (map_mul leftTranslation a b) (F : CoordinateRing R N)

/-- The action of `a` on the induced module is left translation by `a`. -/
@[simp]
theorem coe_lowerBorelInducedRep_apply {d : ∀ τ, Fin (N τ) → ℤ} (a : ∀ τ, GL (Fin (N τ)) R)
    (F : lowerBorelInduced R N d) :
    (lowerBorelInducedRep R N d a F : CoordinateRing R N) = leftTranslation a F :=
  (rfl)

/-! ### The comparison with the multi-place dual Weyl modules -/

variable (R) in
/-- Pullback along the inverse transpose, from the functions of right weight `χ_d` for the upper
Borel subgroup to the module induced from the character `χ_d` of the lower Borel subgroup. -/
private noncomputable def rightWeightLowerBorelInducedEquiv (d : ∀ τ, Fin (N τ) → ℤ) :
    rightWeightSubmodule R N d ≃ₗ[R] lowerBorelInduced R N d :=
  (inverseTransposeAlgEquiv R N).toLinearEquiv.ofSubmodules _ _ (by
    ext F
    rw [Submodule.mem_map_equiv, ← inverseTransposeAlgEquiv_mem_lowerBorelInduced_iff]
    exact iff_of_eq (congrArg (· ∈ lowerBorelInduced R N d)
      ((inverseTransposeAlgEquiv R N).apply_symm_apply F)))

section Comparison

variable [DecidableEq Φ] {μ : Φ → YoungDiagram}

variable (R) in
/-- **The dual Weyl module is the module induced from the lower Borel subgroup.** For a family `μ`
of Young diagrams, `μ_τ` with at most `N_τ` rows, and integers `e_τ`, the multi-place dual Weyl
module of the row lengths `λ_μ` is linearly equivalent to the module induced from the character
`χ_{λ_μ + e}` of the lower Borel subgroup of `∏_τ GL(N_τ)`, by
`p ↦ (g ↦ ∏_τ det(g_τ) ^ (-e_τ) · p(g⁻ᵀ))`. -/
noncomputable def multiDualWeylModuleLowerBorelInducedEquiv (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (e : Φ → ℤ) :
    multiDualWeylModule R N (fun τ (s : Fin (N τ)) ↦ (μ τ).rowLen s) ≃ₗ[R]
      lowerBorelInduced R N (fun τ i ↦ (μ τ).rowLen i + e τ) :=
  (multiDualWeylModuleEquiv hμ e).trans (rightWeightLowerBorelInducedEquiv R _)

/-- The comparison `multiDualWeylModuleLowerBorelInducedEquiv` as an element of the coordinate
ring. -/
theorem coe_multiDualWeylModuleLowerBorelInducedEquiv_apply (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (e : Φ → ℤ) (p : multiDualWeylModule R N (fun τ (s : Fin (N τ)) ↦ (μ τ).rowLen s)) :
    (multiDualWeylModuleLowerBorelInducedEquiv R hμ e p : CoordinateRing R N) =
      inverseTransposeAlgEquiv R N (coordinateRingMap R N p) *
        (detZPow R N (-e) : CoordinateRing R N) := by
  rw [← inverseTransposeAlgEquiv_detZPow, ← map_mul, ← coe_multiDualWeylModuleEquiv_apply hμ]
  rfl

/-- The comparison `multiDualWeylModuleLowerBorelInducedEquiv` sends `p` to the function
`g ↦ p(g⁻ᵀ) · ∏_τ det(g_τ) ^ (-e_τ)`. -/
@[simp]
theorem eval_multiDualWeylModuleLowerBorelInducedEquiv {A : Type*} [CommRing A] [Algebra R A]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (p : multiDualWeylModule R N (fun τ (s : Fin (N τ)) ↦ (μ τ).rowLen s))
    (g : ∀ τ, GL (Fin (N τ)) A) :
    eval g (multiDualWeylModuleLowerBorelInducedEquiv R hμ e p : CoordinateRing R N) =
      aeval (fun q : Σ τ, Fin (N τ) × Fin (N τ) ↦ (g q.1)⁻¹.val q.2.2 q.2.1)
          (p : MvPolynomial (Σ τ, Fin (N τ) × Fin (N τ)) R) *
        ((∏ τ, GeneralLinearGroup.det (g τ) ^ (-e τ) : Aˣ) : A) := by
  rw [coe_multiDualWeylModuleLowerBorelInducedEquiv_apply, map_mul, eval_detZPow,
    eval_inverseTransposeAlgEquiv, eval_coordinateRingMap]
  simp only [GeneralLinearGroup.coe_inverseTranspose, transpose_apply, Pi.neg_apply]

/-- The inverse of `multiDualWeylModuleLowerBorelInducedEquiv` sends `F` to the polynomial whose
function is `g ↦ F(g⁻ᵀ) · ∏_τ det(g_τ) ^ (-e_τ)`. -/
@[simp]
theorem coordinateRingMap_multiDualWeylModuleLowerBorelInducedEquiv_symm_apply
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (F : lowerBorelInduced R N (fun τ i ↦ (μ τ).rowLen i + e τ)) :
    coordinateRingMap R N ((multiDualWeylModuleLowerBorelInducedEquiv R hμ e).symm F) =
      inverseTransposeAlgEquiv R N F * (detZPow R N (-e) : CoordinateRing R N) := by
  obtain ⟨p, rfl⟩ := (multiDualWeylModuleLowerBorelInducedEquiv R hμ e).surjective F
  rw [LinearEquiv.symm_apply_apply, coe_multiDualWeylModuleLowerBorelInducedEquiv_apply, map_mul,
    inverseTransposeAlgEquiv_inverseTransposeAlgEquiv, inverseTransposeAlgEquiv_detZPow, neg_neg,
    detZPow_neg, Units.mul_inv_cancel_right]

/-- **Equivariance of the comparison.** Under `multiDualWeylModuleLowerBorelInducedEquiv`, the
action of `a` on the induced module by `(a · F)(g) = F(a⁻¹ g)` is the action
`p ↦ ∏_τ det(a_τ) ^ e_τ · p(aᵀ X)` on the multi-place dual Weyl module. -/
theorem lowerBorelInducedRep_multiDualWeylModuleLowerBorelInducedEquiv
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) (a : ∀ τ, GL (Fin (N τ)) R)
    (p : multiDualWeylModule R N (fun τ (s : Fin (N τ)) ↦ (μ τ).rowLen s)) :
    lowerBorelInducedRep R N _ a (multiDualWeylModuleLowerBorelInducedEquiv R hμ e p) =
      ((∏ τ, GeneralLinearGroup.det (a τ) ^ e τ : Rˣ) : R) •
        multiDualWeylModuleLowerBorelInducedEquiv R hμ e
          ⟨prodMvPolynomialMulLeft (fun τ ↦ (a τ).valᵀ) p,
            DualWeylModule.prodMvPolynomialMulLeft_mem_multiDualWeylModule _ p.property⟩ := by
  have key := inverseTransposeAlgEquiv_leftTranslation
    (fun τ ↦ GeneralLinearGroup.inverseTranspose (a τ)) (coordinateRingMap R N p)
  simp only [GeneralLinearGroup.inverseTranspose_inverseTranspose,
    leftTranslation_coordinateRingMap, GeneralLinearGroup.coe_inv_inverseTranspose] at key
  ext
  rw [coe_lowerBorelInducedRep_apply, Submodule.coe_smul,
    coe_multiDualWeylModuleLowerBorelInducedEquiv_apply,
    coe_multiDualWeylModuleLowerBorelInducedEquiv_apply, map_mul, ← key, leftTranslation_detZPow,
    mul_smul_comm]
  simp only [Pi.neg_apply, neg_neg]

/-! ### The basis of products of standard bideterminants -/

variable (R) in
/-- **The standard basis of the module induced from the lower Borel subgroup**, over every
commutative ring: the products over the places of the standard bideterminants of the families of
bounded semistandard tableaux of shapes `μ_τ`, at `g⁻ᵀ`, times `∏_τ det(g_τ) ^ (-e_τ)`. -/
noncomputable def lowerBorelInducedBasis (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) :
    Module.Basis (∀ τ, BoundedSSYT (N τ) (μ τ)) R
      (lowerBorelInduced R N (fun τ i ↦ (μ τ).rowLen i + e τ)) :=
  (DualWeylModule.multiStandardBasis R N hμ).map
    (multiDualWeylModuleLowerBorelInducedEquiv R hμ e)

/-- The basis `lowerBorelInducedBasis` corresponds to the standard basis of the multi-place dual
Weyl module. -/
theorem lowerBorelInducedBasis_apply (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    lowerBorelInducedBasis R hμ e T = multiDualWeylModuleLowerBorelInducedEquiv R hμ e
      (DualWeylModule.multiStandardBasis R N hμ T) :=
  Module.Basis.map_apply _ _ _

/-- The basis vector of `lowerBorelInducedBasis` at a family `T` of tableaux, as an element of the
coordinate ring. -/
theorem coe_lowerBorelInducedBasis (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    (lowerBorelInducedBasis R hμ e T : CoordinateRing R N) =
      inverseTransposeAlgEquiv R N (coordinateRingMap R N (∏ τ, rename (Sigma.mk τ)
        (DualWeylModule.bideterminant R (μ τ) (hμ τ) (DualWeylModule.ssytFilling (T τ))))) *
        (detZPow R N (-e) : CoordinateRing R N) := by
  rw [lowerBorelInducedBasis_apply, coe_multiDualWeylModuleLowerBorelInducedEquiv_apply,
    DualWeylModule.coe_multiStandardBasis]

variable [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

/-- **The matrices of the induced representation.** In the standard basis, `a` acts on the module
induced from `χ_{λ_μ + e}` through the entries of the matrix by which `aᵀ` acts on the Weyl module
of highest weight `λ_μ + e`. -/
theorem lowerBorelInducedRep_lowerBorelInducedBasis (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (a : ∀ τ, GL (Fin (N τ)) R) (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    lowerBorelInducedRep R N _ a (lowerBorelInducedBasis R hμ e T) =
      ∑ U, (DualWeylModule.prodSchurRep μ e
        fun τ ↦ (GeneralLinearGroup.transposeMulEquiv _ (a τ)).unop).val T U •
          lowerBorelInducedBasis R hμ e U := by
  have hexp : (⟨prodMvPolynomialMulLeft (fun τ ↦ (a τ).valᵀ)
        (DualWeylModule.multiStandardBasis R N hμ T),
      DualWeylModule.prodMvPolynomialMulLeft_mem_multiDualWeylModule _
        (DualWeylModule.multiStandardBasis R N hμ T).property⟩ :
      multiDualWeylModule R N (fun τ (s : Fin (N τ)) ↦ (μ τ).rowLen s)) =
      ∑ U, DualWeylModule.prodSchurMatrix μ (fun τ ↦ (a τ).valᵀ) T U •
        DualWeylModule.multiStandardBasis R N hμ U := by
    ext1
    simp only [DualWeylModule.coe_multiStandardBasis,
      DualWeylModule.prodMvPolynomialMulLeft_prod_rename_bideterminant, Submodule.coe_sum,
      Submodule.coe_smul]
  rw [lowerBorelInducedBasis_apply, lowerBorelInducedRep_multiDualWeylModuleLowerBorelInducedEquiv,
    hexp, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [map_smul, smul_smul, lowerBorelInducedBasis_apply, DualWeylModule.coe_prodSchurRep_apply]
  simp only [GeneralLinearGroup.det_unop_transposeMulEquiv,
    GeneralLinearGroup.coe_unop_transposeMulEquiv, Matrix.smul_apply, smul_eq_mul, Units.coe_prod]

/-- In the standard basis, the matrix of `a` on the module induced from `χ_{λ_μ + e}` is the
transpose of the matrix of `aᵀ` on the Weyl module of highest weight `λ_μ + e`, as for a
contravariant dual. -/
theorem toMatrix_lowerBorelInducedRep (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (a : ∀ τ, GL (Fin (N τ)) R) :
    LinearMap.toMatrix (lowerBorelInducedBasis R hμ e) (lowerBorelInducedBasis R hμ e)
        (lowerBorelInducedRep R N _ a) =
      (DualWeylModule.prodSchurRep μ e
        fun τ ↦ (GeneralLinearGroup.transposeMulEquiv _ (a τ)).unop).valᵀ := by
  ext U T
  rw [LinearMap.toMatrix_apply, lowerBorelInducedRep_lowerBorelInducedBasis, transpose_apply,
    Module.Basis.repr_sum_self]

omit [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] in
/-- **The weights of the standard basis.** The diagonal matrices `diag(t_τ)` act on the basis
vector at a family `T` of tableaux by `∏_τ ∏_i t_τᵢ ^ (cᵢ(T_τ) + e_τ)`, `cᵢ(T_τ)` the number of
entries `i` of `T_τ`. -/
theorem lowerBorelInducedRep_diagonal_lowerBorelInducedBasis (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (e : Φ → ℤ) (t : ∀ τ, Fin (N τ) → Rˣ) (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    lowerBorelInducedRep R N _ (fun τ ↦ GeneralLinearGroup.diagonal (t τ))
        (lowerBorelInducedBasis R hμ e T) =
      ((∏ τ, ∏ i, t τ i ^ ((T τ).weight i + e τ) : Rˣ) : R) • lowerBorelInducedBasis R hμ e T := by
  classical
  have hdiag (τ : Φ) : (GeneralLinearGroup.transposeMulEquiv _
      (GeneralLinearGroup.diagonal (t τ))).unop.val = diagonal fun i ↦ (t τ i : R) := by
    rw [GeneralLinearGroup.coe_unop_transposeMulEquiv, GeneralLinearGroup.coe_diagonal_apply,
      diagonal_transpose]
  have hdet (τ : Φ) : GeneralLinearGroup.det (GeneralLinearGroup.transposeMulEquiv _
      (GeneralLinearGroup.diagonal (t τ))).unop = ∏ i, t τ i := by
    ext
    rw [GeneralLinearGroup.val_det_apply, hdiag, det_diagonal, Units.coe_prod]
  rw [lowerBorelInducedRep_lowerBorelInducedBasis, Finset.sum_eq_single T]
  · rw [DualWeylModule.coe_prodSchurRep_apply, funext hdiag,
      DualWeylModule.prodSchurMatrix_diagonal, Matrix.smul_apply, diagonal_apply_eq]
    simp only [hdet, _root_.zpow_add, zpow_natCast, Finset.prod_mul_distrib, Units.val_mul,
      Finset.prod_zpow, Units.coe_prod, Units.val_pow_eq_pow_val, smul_eq_mul]
    rw [mul_comm]
  · intro U _ hU
    rw [DualWeylModule.coe_prodSchurRep_apply, funext hdiag,
      DualWeylModule.prodSchurMatrix_diagonal, Matrix.smul_apply, diagonal_apply_ne _ hU.symm,
      smul_zero, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ T) h

end Comparison

/-! ### Dominant weights -/

section Dominant

omit [Fintype Φ] in
/-- A dominant weight is the vector of row lengths of its normalized shape plus its determinant
exponent. -/
private theorem val_eq_rowLen_add (l : ∀ τ, DominantWeight (N τ)) :
    (fun τ ↦ (l τ).val) =
      fun τ (i : Fin (N τ)) ↦ ((l τ).detShiftShape.rowLen i : ℤ) + (l τ).detShift :=
  funext fun τ ↦ funext fun i ↦ ((l τ).natCast_rowLen_detShiftShape_add_detShift i).symm

variable (R) in
/-- **The standard basis for dominant weights.** The basis `lowerBorelInducedBasis` of the module
induced from the character of the lower Borel subgroup of a family `l` of dominant weights, indexed
by the families of semistandard tableaux of the normalized shapes of the `l_τ`. -/
noncomputable def lowerBorelInducedDominantBasis (l : ∀ τ, DominantWeight (N τ)) :
    Module.Basis (∀ τ, BoundedSSYT (N τ) (l τ).detShiftShape) R
      (lowerBorelInduced R N fun τ ↦ (l τ).val) := by
  classical
  exact (lowerBorelInducedBasis R (fun τ ↦ (l τ).colLen_zero_detShiftShape_le)
    fun τ ↦ (l τ).detShift).map
      (LinearEquiv.ofEq _ _ (congrArg (lowerBorelInduced R N) (val_eq_rowLen_add l).symm))

/-- The vectors of `lowerBorelInducedDominantBasis` as elements of the coordinate ring. -/
theorem coe_lowerBorelInducedDominantBasis (l : ∀ τ, DominantWeight (N τ))
    (T : ∀ τ, BoundedSSYT (N τ) (l τ).detShiftShape) :
    (lowerBorelInducedDominantBasis R l T : CoordinateRing R N) =
      inverseTransposeAlgEquiv R N (coordinateRingMap R N (∏ τ, rename (Sigma.mk τ)
        (DualWeylModule.bideterminant R _ (l τ).colLen_zero_detShiftShape_le
          (DualWeylModule.ssytFilling (T τ))))) *
        (detZPow R N (-fun τ ↦ (l τ).detShift) : CoordinateRing R N) := by
  classical
  rw [lowerBorelInducedDominantBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    coe_lowerBorelInducedBasis]

variable (R) in
/-- The module induced from the character of the lower Borel subgroup of a family of dominant
weights is free over every commutative ring. -/
theorem free_lowerBorelInduced (l : ∀ τ, DominantWeight (N τ)) :
    Module.Free R (lowerBorelInduced R N fun τ ↦ (l τ).val) :=
  .of_basis (lowerBorelInducedDominantBasis R l)

variable (R) in
/-- The module induced from the character of the lower Borel subgroup of a family of dominant
weights is finitely generated over every commutative ring. -/
theorem finite_lowerBorelInduced (l : ∀ τ, DominantWeight (N τ)) :
    Module.Finite R (lowerBorelInduced R N fun τ ↦ (l τ).val) := by
  classical
  exact .of_basis (lowerBorelInducedDominantBasis R l)

/-- **The rank of the induced module.** The module induced from the character of the lower Borel
subgroup of `∏_τ GL(N_τ)` of a family `l` of dominant weights has rank the product of Weyl's
dimensions of the `l_τ`. -/
theorem finrank_lowerBorelInduced [StrongRankCondition R] (l : ∀ τ, DominantWeight (N τ)) :
    Module.finrank R (lowerBorelInduced R N fun τ ↦ (l τ).val) = ∏ τ, weylDimension (l τ) := by
  classical
  rw [Module.finrank_eq_card_basis (lowerBorelInducedDominantBasis R l), Fintype.card_pi]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [← dualWeylLattice.finrank_eq_weylDimension (R := R),
    Module.finrank_eq_card_basis (dualWeylLattice.standardBasis R (l τ))]

end Dominant

/-! ### Base change -/

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S]

/-- The base change of a function in the module induced from `χ_d` over `R` lies in the module
induced from `χ_d` over `S`. -/
theorem baseChangeMap_mem_lowerBorelInduced {d : ∀ τ, Fin (N τ) → ℤ} {F : CoordinateRing R N}
    (hF : F ∈ lowerBorelInduced R N d) : baseChangeMap R N S F ∈ lowerBorelInduced S N d := by
  intro A _ _ g b t hb ht
  let := Algebra.compHom A (algebraMap R S)
  have : IsScalarTower R S A := .of_algebraMap_eq fun _ ↦ rfl
  rw [eval_baseChangeMap, eval_baseChangeMap, hF A g b t hb ht]

variable (R) in
/-- Base change of the module induced from the character `χ_d` of the lower Borel subgroup. -/
noncomputable def lowerBorelInducedBaseChangeMap (d : ∀ τ, Fin (N τ) → ℤ) :
    lowerBorelInduced R N d →ₗ[R] lowerBorelInduced S N d :=
  (baseChangeMap R N S).toLinearMap.restrict
    (q := (lowerBorelInduced S N d).restrictScalars R)
    fun _ hF ↦ baseChangeMap_mem_lowerBorelInduced S hF

/-- The map `lowerBorelInducedBaseChangeMap` is base change of regular functions. -/
@[simp]
theorem coe_lowerBorelInducedBaseChangeMap_apply {d : ∀ τ, Fin (N τ) → ℤ}
    (F : lowerBorelInduced R N d) :
    (lowerBorelInducedBaseChangeMap R S d F : CoordinateRing S N) = baseChangeMap R N S F :=
  (rfl)

/-- Base change of the induced modules is equivariant for `∏_τ GL(N_τ, R)`. -/
theorem lowerBorelInducedBaseChangeMap_lowerBorelInducedRep {d : ∀ τ, Fin (N τ) → ℤ}
    (a : ∀ τ, GL (Fin (N τ)) R) (F : lowerBorelInduced R N d) :
    lowerBorelInducedBaseChangeMap R S d (lowerBorelInducedRep R N d a F) =
      lowerBorelInducedRep S N d (fun τ ↦ GeneralLinearGroup.map (algebraMap R S) (a τ))
        (lowerBorelInducedBaseChangeMap R S d F) := by
  ext
  simp [baseChangeMap_leftTranslation]

/-- Base change carries the standard basis over `R` to the standard basis over `S`. -/
@[simp]
theorem lowerBorelInducedBaseChangeMap_lowerBorelInducedDominantBasis
    (l : ∀ τ, DominantWeight (N τ)) (T : ∀ τ, BoundedSSYT (N τ) (l τ).detShiftShape) :
    lowerBorelInducedBaseChangeMap R S _ (lowerBorelInducedDominantBasis R l T) =
      lowerBorelInducedDominantBasis S l T := by
  ext
  rw [coe_lowerBorelInducedBaseChangeMap_apply, coe_lowerBorelInducedDominantBasis,
    coe_lowerBorelInducedDominantBasis, map_mul, baseChangeMap_detZPow,
    baseChangeMap_inverseTransposeAlgEquiv, baseChangeMap_coordinateRingMap]
  simp only [map_prod, map_rename, DualWeylModule.map_bideterminant]

/-- **The induced modules commute with base change.** For a family `l` of dominant weights, the
module induced over `S` is the base change of the module induced over `R`. -/
theorem isBaseChange_lowerBorelInducedBaseChangeMap (l : ∀ τ, DominantWeight (N τ)) :
    IsBaseChange S (lowerBorelInducedBaseChangeMap R S (N := N) fun τ ↦ (l τ).val) :=
  (lowerBorelInducedDominantBasis R l).isBaseChange_of_map_basis
    (lowerBorelInducedDominantBasis S l) _
    (lowerBorelInducedBaseChangeMap_lowerBorelInducedDominantBasis S l)

end BaseChange

end TauCeti.GeneralLinear.Product
