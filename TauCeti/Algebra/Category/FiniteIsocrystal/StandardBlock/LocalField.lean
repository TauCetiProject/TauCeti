/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Classification.LocalField
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Invariant
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.CrossedProduct
import TauCeti.CategoryTheory.Endomorphism
import TauCeti.CategoryTheory.Linear.Conj
import TauCeti.FieldTheory.Galois.Cyclic

/-!
# The endomorphism algebra of a simple isocrystal over `Breve E`

Let `E` be a nonarchimedean local field with uniformizer `π`, `Breve E` the completion of its
maximal unramified extension, and `σ` the arithmetic Frobenius of `Breve E`. The simple finite
isocrystals over `(Breve E, σ)` are the standard blocks `D(s, r)` with `s` and `r > 0` coprime
(`TauCeti.MaxUnramifiedCompletion.simple_iff_existsUnique_hasBlockSlopes`). By Schur's lemma the
endomorphism algebra of a simple isocrystal is a division ring; this is the `DivisionRing (End X)`
instance of `Mathlib.CategoryTheory.Preadditive.Schur`. This file identifies it. For a simple
isocrystal `D` of slope `q`, the algebra `End D` is the central division algebra over `E` of
dimension `q.den ^ 2` with local invariant `-q` mod `ℤ`.

The field fixed by `σ ^ r` is the unramified extension `E_r` of `E` of degree `r`, and `σ` restricts
to its arithmetic Frobenius. So for every `s` and `r > 0`, coprime or not,
`End D(s, r) = ⊕_(i < r) E_r Π ^ i` with `Π ^ r = π ^ (-s)` and `Π x = σ(x) Π`, a central simple
algebra over `E` of dimension `r ^ 2` and invariant `-s / r`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.crossedProductEquivEndStandardBlock`: the cyclic algebra over
  `E_r` with parameter `π ^ (-s)` is the endomorphism algebra of `D(s, r)`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.isSimpleRing_end_standardBlock`,
  `TauCeti.MaxUnramifiedCompletion.isCentral_end_standardBlock`,
  `TauCeti.MaxUnramifiedCompletion.finrank_end_standardBlock`,
  `TauCeti.MaxUnramifiedCompletion.invMap_brauerGroupEquivBr_mk_end_standardBlock`: the algebra
  `End D(s, r)` is central simple over `E`, of dimension `r ^ 2` and invariant `-s / r`.
* `TauCeti.MaxUnramifiedCompletion.finiteDimensional_end`: the algebra `End D` of every isocrystal
  `D` is finite-dimensional over `E`.
* `TauCeti.MaxUnramifiedCompletion.isCentral_end`: the division algebra `End D` of a simple
  isocrystal `D` is central over `E`.
* `TauCeti.MaxUnramifiedCompletion.finrank_end_of_hasBlockSlopes`,
  `TauCeti.MaxUnramifiedCompletion.invMap_brauerGroupEquivBr_mk_end_of_hasBlockSlopes`: for a simple
  isocrystal `D` of slope `q`, the dimension of `End D` is `q.den ^ 2` and its invariant is `-q`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Definition 8.2.7 and Proposition 8.2.8.
-/

public section

noncomputable section

open CategoryTheory IntermediateField ValuativeRel

universe u v

namespace TauCeti.MaxUnramifiedCompletion

open FiniteIsocrystal

section Presentation

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {π : Eˣ} {r : ℕ} [NeZero r]

/-- The endomorphism algebra of the standard block `D(s, r)` over `Breve E`, for the image of the
unit `π` of `E`. -/
local notation "End_D(" s ", " r ")" => End (standardBlock (frobenius E)
  (IsUnit.ne_zero (IsUnit.map (algebraMap E (Breve E)) (Units.isUnit π))) s r)

variable (π r) in
/-- **The cyclic presentation of `End D(s, r)` over `Breve E`.** Let `E_r` be the unramified
extension of `E` of degree `r`, with its arithmetic Frobenius. The crossed product of the cyclic
cocycle with parameter `π ^ (-s)` over `E_r` is the endomorphism algebra of the standard block
`D(s, r)` over `Breve E`. So `End D(s, r) = ⊕_(i < r) E_r Π ^ i` with `Π ^ r = π ^ (-s)` and
`Π x = σ(x) Π`. The integers `s` and `r > 0` need not be coprime, and `π` need not be a
uniformizer. -/
def crossedProductEquivEndStandardBlock (s : ℤ) :
    CrossedProduct (TwoCocycle.cyclic
      (mem_zpowers_unramifiedExtensionFrobenius E (AlgebraicClosure E) r) (π ^ (-s))) ≃ₐ[E]
        End_D(s, r) :=
  standardBlockCrossedProductEquivOfAlgEquiv
    (mem_zpowers_unramifiedExtensionFrobenius E (AlgebraicClosure E) r)
    (orderOf_unramifiedExtensionFrobenius E (AlgebraicClosure E) (NeZero.ne r))
    (fixedFieldFrobeniusPowEquiv E (NeZero.ne r))
    (coe_fixedFieldFrobeniusPowEquiv_symm_unramifiedExtensionFrobenius (NeZero.ne r)) (π ^ (-s))
    (by rw [Units.val_zpow_eq_zpow_val, map_zpow₀]) ((frobenius E).commutes _)

/-- The presentation sends `x ∈ E_r` to the diagonal endomorphism of its image in `Breve E`. -/
@[simp]
theorem crossedProductEquivEndStandardBlock_inc (s : ℤ)
    (x : unramifiedExtension E (AlgebraicClosure E) r) :
    crossedProductEquivEndStandardBlock π r s (CrossedProduct.inc _ x) =
      standardBlockDiagonal _ s r ((fixedFieldFrobeniusPowEquiv E (NeZero.ne r)).symm x) :=
  standardBlockCrossedProductEquivOfAlgEquiv_inc ..

/-- The presentation sends the generator `Π` of the cyclic algebra to the inverse shift, for every
rank `r > 0`. -/
@[simp]
theorem crossedProductEquivEndStandardBlock_cyclicGenerator (s : ℤ) :
    crossedProductEquivEndStandardBlock π r s (CrossedProduct.cyclicGenerator _ _) =
      standardBlockShift ((frobenius E).commutes _) :=
  standardBlockCrossedProductEquivOfAlgEquiv_cyclicGenerator ..

/-- The presentation sends the basis element of the `i`-th power of the arithmetic Frobenius of
`E_r / E` to `Π ^ i`, where `Π` is the inverse shift, for `i < r`. -/
@[simp]
theorem crossedProductEquivEndStandardBlock_basis_pow (s : ℤ) {i : ℕ} (hi : i < r) :
    crossedProductEquivEndStandardBlock π r s (CrossedProduct.basis _
      (unramifiedExtensionFrobenius E (AlgebraicClosure E) r ^ i)) =
        standardBlockShift ((frobenius E).commutes _) ^ i :=
  standardBlockCrossedProductEquivOfAlgEquiv_basis_pow (hi := hi) ..

/-- The presentation sends the basis element of the arithmetic Frobenius of `E_r / E` to the inverse
shift `Π`, when `1 < r`. -/
@[simp]
theorem crossedProductEquivEndStandardBlock_basis_generator (s : ℤ) (h1 : 1 < r) :
    crossedProductEquivEndStandardBlock π r s (CrossedProduct.basis _
      (unramifiedExtensionFrobenius E (AlgebraicClosure E) r)) =
        standardBlockShift ((frobenius E).commutes _) :=
  standardBlockCrossedProductEquivOfAlgEquiv_basis_generator (h1 := h1) ..

/-- The presentation sends the multiple `x • a` by `x ∈ E_r` to the product, in this order, of the
diagonal endomorphism of the image of `x` in `Breve E` and the image of `a`. -/
@[simp]
theorem crossedProductEquivEndStandardBlock_smul (s : ℤ)
    (x : unramifiedExtension E (AlgebraicClosure E) r)
    (a : CrossedProduct (TwoCocycle.cyclic
      (mem_zpowers_unramifiedExtensionFrobenius E (AlgebraicClosure E) r) (π ^ (-s)))) :
    crossedProductEquivEndStandardBlock π r s (x • a) =
      standardBlockDiagonal _ s r ((fixedFieldFrobeniusPowEquiv E (NeZero.ne r)).symm x) *
        crossedProductEquivEndStandardBlock π r s a :=
  standardBlockCrossedProductEquivOfAlgEquiv_smul ..

end Presentation

section EndomorphismAlgebra

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

private theorem isSimpleRing_and_isCentral_end_standardBlock {π : E}
    {hπ₀ : algebraMap E (Breve E) π ≠ 0} {s : ℤ} {r : ℕ} [NeZero r] :
    IsSimpleRing (End (standardBlock (frobenius E) hπ₀ s r)) ∧
      Algebra.IsCentral E (End (standardBlock (frobenius E) hπ₀ s r)) :=
  have h := FiniteIsocrystal.isSimpleRing_isCentral_finiteDimensional_end_standardBlock
    (mem_zpowers_unramifiedExtensionFrobenius E (AlgebraicClosure E) r)
    (finrank_unramifiedExtension (NeZero.ne r)) (fixedFieldFrobeniusPowEquiv E (NeZero.ne r))
    (coe_fixedFieldFrobeniusPowEquiv_symm_unramifiedExtensionFrobenius (NeZero.ne r))
    ((frobenius E).commutes _)
  ⟨h.1, h.2.1⟩

/-- **The endomorphism algebra of `D(s, r)` over `Breve E` is simple**, for all integers `s` and
`r > 0`, coprime or not. -/
instance isSimpleRing_end_standardBlock {π : E} {hπ₀ : algebraMap E (Breve E) π ≠ 0} {s : ℤ}
    {r : ℕ} [NeZero r] : IsSimpleRing (End (standardBlock (frobenius E) hπ₀ s r)) :=
  isSimpleRing_and_isCentral_end_standardBlock.1

/-- **The endomorphism algebra of `D(s, r)` over `Breve E` has centre `E`**, for all integers `s`
and `r > 0`, coprime or not. -/
instance isCentral_end_standardBlock {π : E} {hπ₀ : algebraMap E (Breve E) π ≠ 0} {s : ℤ}
    {r : ℕ} [NeZero r] : Algebra.IsCentral E (End (standardBlock (frobenius E) hπ₀ s r)) :=
  isSimpleRing_and_isCentral_end_standardBlock.2

/-- The endomorphism algebra of `D(s, r)` over `Breve E` has dimension `r ^ 2` over `E`. -/
@[simp]
theorem finrank_end_standardBlock {π : E} {hπ₀ : algebraMap E (Breve E) π ≠ 0} {s : ℤ} {r : ℕ} :
    Module.finrank E (End (standardBlock (frobenius E) hπ₀ s r)) = r ^ 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- `D(s, 0)` is zero, and so is its endomorphism algebra.
    have := ((isZero_iff_subsingleton (standardBlock (frobenius E) hπ₀ s 0)).2
      (Module.finrank_zero_iff.1 (finrank_standardBlock ..))).subsingleton_end
    exact Module.finrank_zero_of_subsingleton
  have : NeZero r := ⟨hr.ne'⟩
  rw [FiniteIsocrystal.finrank_end_standardBlock ((frobenius E).commutes _),
    (fixedFieldFrobeniusPowEquiv E (NeZero.ne r)).toLinearEquiv.finrank_eq,
    finrank_unramifiedExtension (NeZero.ne r), sq]

variable {D : FiniteIsocrystal.{u} (frobenius E)}

/-- An isocrystal over `Breve E` with a single block slope `q` has an endomorphism algebra of
dimension `q.den ^ 2` over `E`. For a uniformizer `π` these are the simple isocrystals
(`simple_iff_existsUnique_hasBlockSlopes`). -/
theorem finrank_end_of_hasBlockSlopes {π : E} {q : ℚ}
    (hD : D.frobenius.HasBlockSlopes (algebraMap E (Breve E) π) {q}) :
    Module.finrank E (End D) = q.den ^ 2 := by
  wlog hπ₀ : algebraMap E (Breve E) π ≠ 0 generalizing π
  · rw [not_not.1 hπ₀] at hD
    exact this (hD.of_zero D.frobenius_injective (algebraMap E (Breve E) 1)) (by simp)
  obtain ⟨e⟩ := (nonempty_iso_standardBlock_iff (hπ := hπ₀)).2 hD
  rw [(e.conjAlgEquiv E).toLinearEquiv.finrank_eq, finrank_end_standardBlock]

/-- **The centre of the division algebra `End D` of a simple isocrystal `D` over `Breve E` is `E`.**
The division ring structure is the `DivisionRing (End X)` instance of
`Mathlib.CategoryTheory.Preadditive.Schur`. -/
instance isCentral_end [Simple D] : Algebra.IsCentral E (End D) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  obtain ⟨q, hq, _⟩ := (simple_iff_existsUnique_hasBlockSlopes hπ D).1 inferInstance
  obtain ⟨e⟩ := (nonempty_iso_standardBlock_iff (hπ := hπ.algebraMap_breve_ne_zero)).2 hq
  have : NeZero q.den := ⟨q.den_ne_zero⟩
  exact .of_algEquiv E _ _ (e.symm.conjAlgEquiv E)

/-- The endomorphism algebra of every finite isocrystal over `Breve E`, simple or not, is
finite-dimensional over `E`. -/
instance finiteDimensional_end {D : FiniteIsocrystal.{v} (frobenius E)} :
    FiniteDimensional E (End D) :=
  FiniteIsocrystal.finiteDimensional_end
    (fun _ hx => RingHom.mem_range.2 ((frobenius_eq_self_iff (E := E)).1 hx)) D

end EndomorphismAlgebra

section Invariant

open ClassFieldTheory

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {π : Eˣ}

/-- The endomorphism algebra of the standard block `D(s, r)` over `Breve E`, for the image of the
unit `π` of `E`. -/
local notation "End_D(" s ", " r ")" => End (standardBlock (frobenius E)
  (IsUnit.ne_zero (IsUnit.map (algebraMap E (Breve E)) (Units.isUnit π))) s r)

/-- **The local invariant of `End D(s, r)` over `Breve E` is `-s / r`**, for a uniformizer `π` of
`E` and all integers `s` and `r > 0`, coprime or not. -/
theorem invMap_brauerGroupEquivBr_mk_end_standardBlock (hπ : IsUniformizer E π) (s : ℤ) (r : ℕ)
    [NeZero r] :
    invMap E (brauerGroupEquivBr E (Additive.ofMul (BrauerGroup.mk (CSA.of E End_D(s, r))))) =
      ((-s / r : ℚ) : AddCircle (1 : ℚ)) := by
  let F := unramifiedExtension E (AlgebraicClosure E) r
  let := finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) F
  let := finiteIntermediateFieldTopology E (AlgebraicClosure E) F
  have := finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E) F
  have := finiteIntermediateField_valuativeExtension E (AlgebraicClosure E) F
  have : IsUnramified E F := isUnramified_unramifiedExtension
  exact FiniteIsocrystal.invMap_brauerGroupEquivBr_mk_end_standardBlock
    (fixedFieldFrobeniusPowEquiv E (NeZero.ne r))
    hπ s
    (coe_fixedFieldFrobeniusPowEquiv_symm_frobeniusAlgEquiv (NeZero.ne r))
    (finrank_unramifiedExtension (NeZero.ne r))

/-- **The local invariant of the endomorphism algebra of an isocrystal of slope `q` is `-q`.** Let
`D` be an isocrystal over `Breve E` with the single block slope `q`; these are the simple
isocrystals (`simple_iff_existsUnique_hasBlockSlopes`). The Brauer class of the central division
algebra `End D` has invariant `-q` mod `ℤ`. -/
theorem invMap_brauerGroupEquivBr_mk_end_of_hasBlockSlopes (hπ : IsUniformizer E π)
    {D : FiniteIsocrystal.{0} (frobenius E)} {q : ℚ}
    (hD : D.frobenius.HasBlockSlopes (algebraMap E (Breve E) π) {q})
    [IsSimpleRing (End D)] [Algebra.IsCentral E (End D)] :
    invMap E (brauerGroupEquivBr E (Additive.ofMul (BrauerGroup.mk (CSA.of E (End D))))) =
      ((-q : ℚ) : AddCircle (1 : ℚ)) := by
  have hπ₀ : algebraMap E (Breve E) π ≠ 0 := by simp
  obtain ⟨e⟩ := (nonempty_iso_standardBlock_iff (hπ := hπ₀)).2 hD
  have : NeZero q.den := ⟨q.den_ne_zero⟩
  rw [BrauerGroup.mk_eq_mk_of_algEquiv (A := CSA.of E (End D))
      (B := CSA.of E (End (standardBlock (frobenius E) hπ₀ q.num q.den)))
      (e.conjAlgEquiv E),
    invMap_brauerGroupEquivBr_mk_end_standardBlock hπ, neg_div, Rat.num_div_den]

/-- Sign check: the block `D(-1, 3)` over `Breve E` is simple of slope `-1/3`, and its endomorphism
algebra is a central division algebra of dimension `9` and invariant `1/3`, which is not `-1/3` mod
`ℤ`. -/
example (hπ : IsUniformizer E π) :
    Simple (standardBlock (frobenius E)
      (IsUnit.ne_zero (IsUnit.map (algebraMap E (Breve E)) (Units.isUnit π))) (-1) 3) ∧
      Module.finrank E End_D(-1, 3) = 9 ∧
        invMap E (brauerGroupEquivBr E (Additive.ofMul (BrauerGroup.mk
          (CSA.of E End_D(-1, 3))))) = ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨ϖ, hϖ, h⟩ := (isUniformizer_iff_exists_irreducible E π).1 hπ
  refine ⟨?_, finrank_end_standardBlock, by
    simpa using invMap_brauerGroupEquivBr_mk_end_standardBlock hπ (-1) 3⟩
  simp only [← h]
  exact (simple_standardBlock_iff hϖ).2 (by decide)

end Invariant

end TauCeti.MaxUnramifiedCompletion
