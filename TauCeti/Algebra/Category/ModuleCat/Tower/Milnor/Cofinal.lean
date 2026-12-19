/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Subsequence
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Cofinal compatibility of the Milnor injection

The left square of the Milnor sequence compares the connecting maps from `lim¹`
before and after passage to a cofinal subsequence. In the short exact sequence
of complexes defining the connecting map, the middle product restricts to the
selected indices, while the right product sums over the intervening blocks.
The latter operation induces `ModuleTower.limOneSubsequenceEquiv` on homology
modulo the image of the shift, including when the indices repeat.

We use the connecting-map naturality argument of
`TauCeti.ComplexTower.limOneToHomology_naturality` with these two distinct maps.
-/

public section

noncomputable section

namespace TauCeti.ComplexTower

open CategoryTheory Limits Opposite

universe v u w

variable {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
  (C : ComplexTower.{v} R c) (φ : ℕ →o ℕ)

private def restrictProduct : C.productComplex ⟶ (C.subsequence φ).productComplex :=
  (C.subsequence φ).isLimitProductComplexFan.lift
    (Fan.mk C.productComplex fun n ↦ C.productComplexπ (φ n))

private theorem restrictProduct_π (n : ℕ) :
    C.restrictProduct φ ≫ (C.subsequence φ).productComplexπ n = C.productComplexπ (φ n) :=
  (C.subsequence φ).isLimitProductComplexFan.fac _ ⟨n⟩

private def sumProduct : C.productComplex ⟶ (C.subsequence φ).productComplex :=
  (C.subsequence φ).isLimitProductComplexFan.lift
    (Fan.mk C.productComplex fun n ↦ ∑ k ∈ Finset.range (φ (n + 1) - φ n),
      C.productComplexπ (φ n + k) ≫ C.map (homOfLE (Nat.le_add_right (φ n) k)).op)

private theorem sumProduct_π (n : ℕ) :
    C.sumProduct φ ≫ (C.subsequence φ).productComplexπ n =
      ∑ k ∈ Finset.range (φ (n + 1) - φ n),
        C.productComplexπ (φ n + k) ≫ C.map (homOfLE (Nat.le_add_right (φ n) k)).op :=
  (C.subsequence φ).isLimitProductComplexFan.fac _ ⟨n⟩

private theorem productMap_f_ext (i : ι)
    {f : C.productComplex ⟶ (C.subsequence φ).productComplex}
    {g : (C.term i).Product →ₗ[R] ((C.subsequence φ).term i).Product}
    (h : ∀ x n, ((f ≫ (C.subsequence φ).productComplexπ n).f i).hom x = g x n) :
    (f.f i).hom = g := by
  refine LinearMap.ext fun x ↦ funext fun n ↦ ?_
  specialize h x n
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, productComplexπ_f_hom] at h
  exact h

private theorem restrictProduct_f (i : ι) :
    ((C.restrictProduct φ).f i).hom = (C.term i).subsequenceRestriction φ := by
  refine C.productMap_f_ext φ i fun x n ↦ ?_
  rw [restrictProduct_π, productComplexπ_f_hom]
  exact ((C.term i).subsequenceRestriction_apply φ x n).symm

private theorem sumProduct_f (i : ι) :
    ((C.sumProduct φ).f i).hom = (C.term i).subsequenceSum φ := by
  refine C.productMap_f_ext φ i fun x n ↦ ?_
  rw [sumProduct_π]
  simp only [HomologicalComplex.comp_f, HomologicalComplex.sum_f, ModuleCat.hom_sum,
    ModuleCat.hom_comp, productComplexπ_f_hom, LinearMap.sum_apply]
  have e := (C.term i).subsequenceSum_apply φ x n
  simp only [ModuleTower.transitionOfLE_def] at e
  exact e.symm

private theorem restrictProduct_shift :
    C.restrictProduct φ ≫ (C.subsequence φ).productComplexShift =
      C.productComplexShift ≫ C.sumProduct φ := by
  ext i : 1
  apply ModuleCat.hom_ext
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, productComplexShift_f_hom,
    restrictProduct_f, sumProduct_f]
  exact ((C.term i).subsequenceSum_comp_shift φ).symm

private theorem homologyMap_sumProduct (i : ι) (x : (C.homology i).Product) :
    HomologicalComplex.homologyMap (C.sumProduct φ) i ((C.productHomologyEquiv i).symm x) =
      ((C.subsequence φ).productHomologyEquiv i).symm ((C.homology i).subsequenceSum φ x) := by
  apply ((C.subsequence φ).productHomologyEquiv i).eq_symm_apply.mpr
  obtain ⟨y, rfl⟩ := (C.productHomologyEquiv i).surjective x
  rw [LinearEquiv.symm_apply_apply]
  funext n
  rw [productHomologyEquiv_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
    sumProduct_π, HomologicalComplex.homologyMap_sum, ModuleTower.subsequenceSum_apply]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, HomologicalComplex.homologyMap_comp,
    productHomologyEquiv_apply, ModuleTower.transitionOfLE_def]
  -- The homology tower maps each order arrow to homologyMap of the corresponding C.map.
  rfl

variable (hφ : ∀ n, ∃ m, n ≤ φ m)

/-- The Milnor injection commutes with cofinal restriction on the limit complex
and the block-sum equivalence on the first derived limit of homology. -/
theorem limOneToHomology_subsequence
    (hC : ∀ i, Function.Surjective (C.term i).shift)
    (hD : ∀ k, Function.Surjective ((C.subsequence φ).term k).shift)
    {i j : ι} (hij : c.Rel i j) :
    (HomologicalComplex.homologyMap (C.limComplexSubsequenceIso φ hφ).hom j).hom ∘ₗ
        C.limOneToHomology hC hij =
      (C.subsequence φ).limOneToHomology hD hij ∘ₗ
        ((C.homology i).limOneSubsequenceEquiv φ hφ).toLinearMap := by
  let f : C.shortComplex ⟶ (C.subsequence φ).shortComplex :=
    ShortComplex.homMk (C.limComplexSubsequenceIso φ hφ).hom (C.restrictProduct φ)
      (C.sumProduct φ) (by
        apply (C.subsequence φ).isLimitProductComplexFan.hom_ext
        rintro ⟨n⟩
        simp [restrictProduct_π]) (C.restrictProduct_shift φ)
  have hδ := HomologicalComplex.HomologySequence.δ_naturality f
    (C.shortComplex_shortExact hC) ((C.subsequence φ).shortComplex_shortExact hD) i j hij
  apply Submodule.linearMap_qext
  ext x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, limOneToHomology_mk,
    LinearEquiv.coe_toLinearMap, ModuleTower.limOneSubsequenceEquiv_mk]
  -- Evaluate the naturality square on the product class before comparing block sums.
  refine (congrArg (fun g ↦ g.hom ((C.productHomologyEquiv i).symm x)) hδ).trans ?_
  exact congrArg (((C.subsequence φ).shortComplex_shortExact hD).δ i j hij)
    (C.homologyMap_sumProduct φ i x)

end TauCeti.ComplexTower
