/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Naturality
public import TauCeti.Algebra.Category.ModuleCat.Tower.Subsequence.LimOne
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Cofinal restriction of limit complexes

Sampling a tower of complexes along a cofinal monotone sequence leaves its limit complex
unchanged, up to the canonical isomorphism given by restriction of compatible families.
The isomorphism commutes with the actual projections and is natural in maps of towers.
On homology it commutes with the Milnor projection to the inverse limit of homology.

The statements apply to every complex shape, including integer-graded chains and cochains.
The limit and projection comparisons require no surjectivity of the transitions.
For the Milnor injection we assume surjectivity of the degreewise shifts.

The left square of the Milnor sequence compares the connecting maps from `lim¹`
before and after passage to a cofinal subsequence. In the short exact sequence
of complexes defining the connecting map, the middle product restricts to the
selected indices, while the right product sums over the intervening blocks.
The latter operation induces `ModuleTower.limOneSubsequenceEquiv` on homology
modulo the image of the shift, including when the indices repeat.

We use the connecting-map naturality argument of
`TauCeti.ComplexTower.limOneToHomology_naturality` with these two distinct maps.

The construction uses `ComplexTower.isLimitLimComplexCone` and Mathlib's
`Functor.Initial.isLimitWhiskerEquiv`; the module-valued comparison is
`ModuleTower.limSubsequenceEquiv`.

## References

* C. A. Weibel, *An introduction to homological algebra*, §3.5.
* J. Milnor, *On axiomatic homology theory*, Pacific J. Math. 12 (1962), 337–341.
-/

public section

noncomputable section

namespace TauCeti.ComplexTower

open CategoryTheory Limits Opposite

universe v u w

variable {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}

/-- The tower of complexes sampled along a monotone sequence of indices. -/
abbrev subsequence (C : ComplexTower.{v} R c) (φ : ℕ →o ℕ) : ComplexTower.{v} R c :=
  φ.monotone.functor.op ⋙ C

variable (C : ComplexTower.{v} R c) (φ : ℕ →o ℕ) (hφ : ∀ n, ∃ m, n ≤ φ m)

/-- Restriction to cofinally many levels is an isomorphism of limit complexes. -/
def limComplexSubsequenceIso : C.limComplex ≅ (C.subsequence φ).limComplex :=
  (C.isLimitLimComplexCone.whiskerOfCofinal φ hφ).conePointUniqueUpToIso
    (C.subsequence φ).isLimitLimComplexCone

/-- The restriction isomorphism commutes with each selected projection. -/
@[reassoc (attr := simp)]
theorem limComplexSubsequenceIso_hom_comp_π (n : ℕ) :
    (C.limComplexSubsequenceIso φ hφ).hom ≫ (C.subsequence φ).limComplexπ n =
      C.limComplexπ (φ n) := by
  have h := IsLimit.conePointUniqueUpToIso_hom_comp
    (C.isLimitLimComplexCone.whiskerOfCofinal φ hφ)
    (C.subsequence φ).isLimitLimComplexCone (op n)
  simp only [Cone.whisker_π, Functor.whiskerLeft_app] at h
  -- The cone point is definitionally the concrete limit complex.
  erw [(C.subsequence φ).limComplexCone_π_app n, C.limComplexCone_π_app (φ n)] at h
  exact h

/-- In each degree, restriction of limit complexes is the module-level cofinal comparison. -/
@[simp]
theorem limComplexSubsequenceIso_hom_f_hom (i : ι) :
    ((C.limComplexSubsequenceIso φ hφ).hom.f i).hom =
      ((C.term i).limSubsequenceEquiv φ hφ).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  have h := congrArg (fun f ↦ (f.f i).hom x)
    (C.limComplexSubsequenceIso_hom_comp_π φ hφ n)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, limComplexπ_f_hom] at h
  -- Degree objects are concrete module limits; erw aligns their dependent source types.
  erw [LinearMap.comp_apply, ModuleTower.limπ_apply, ModuleTower.limπ_apply] at h
  erw [ModuleTower.coe_limSubsequenceEquiv_apply]
  exact h

/-- In each degree, reconstruction of limit complexes is the inverse module comparison. -/
@[simp]
theorem limComplexSubsequenceIso_inv_f_hom (i : ι) :
    ((C.limComplexSubsequenceIso φ hφ).inv.f i).hom =
      ((C.term i).limSubsequenceEquiv φ hφ).symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply ((C.term i).limSubsequenceEquiv φ hφ).eq_symm_apply.mpr
  have h := congrArg (fun f ↦ (f.f i).hom x) (C.limComplexSubsequenceIso φ hφ).inv_hom_id
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
    ModuleCat.hom_id, LinearMap.id_apply, limComplexSubsequenceIso_hom_f_hom] at h
  -- As in the forward formula, evaluation aligns the dependent degree objects.
  erw [LinearMap.comp_apply] at h
  exact h

/-- Reconstruction commutes with the projections at the selected indices. -/
@[reassoc (attr := simp)]
theorem limComplexSubsequenceIso_inv_comp_π (n : ℕ) :
    (C.limComplexSubsequenceIso φ hφ).inv ≫ C.limComplexπ (φ n) =
      (C.subsequence φ).limComplexπ n := by
  rw [← C.limComplexSubsequenceIso_hom_comp_π φ hφ n, Iso.inv_hom_id_assoc]

/-- The inverse comparison at any original index is transition from any later selected
index. Thus the inverse requires neither a section of a transition nor a choice of index. -/
@[reassoc]
theorem limComplexSubsequenceIso_inv_comp_π_eq {n m : ℕ} (hnm : n ≤ φ m) :
    (C.limComplexSubsequenceIso φ hφ).inv ≫ C.limComplexπ n =
      (C.subsequence φ).limComplexπ m ≫ C.map (homOfLE hnm).op := by
  rw [← C.limComplexπ_comp_map (homOfLE hnm).op, ← Category.assoc,
    limComplexSubsequenceIso_inv_comp_π]

variable {C} {D : ComplexTower.{v} R c}

/-- Cofinal restriction of limit complexes is natural in maps of towers. -/
@[reassoc]
theorem limComplexSubsequenceIso_hom_naturality (f : C ⟶ D) :
    limComplexMap f ≫ (D.limComplexSubsequenceIso φ hφ).hom =
      (C.limComplexSubsequenceIso φ hφ).hom ≫
        limComplexMap (Functor.whiskerLeft φ.monotone.functor.op f) := by
  apply (D.subsequence φ).isLimitLimComplexCone.hom_ext
  rintro ⟨n⟩
  rw [limComplexCone_π_app]
  -- State the sources as named limit complexes so simp can infer the category instances
  -- without unfolding the cone point, as in limComplexMap_id.
  have h : (limComplexMap f ≫ (D.limComplexSubsequenceIso φ hφ).hom) ≫
        (D.subsequence φ).limComplexπ n =
      ((C.limComplexSubsequenceIso φ hφ).hom ≫
        limComplexMap (Functor.whiskerLeft φ.monotone.functor.op f)) ≫
          (D.subsequence φ).limComplexπ n := by simp
  exact h

variable (C)

/-- Cofinal restriction commutes with the Milnor projection from limit-complex homology
to the limit of homology modules. This holds without the surjectivity assumptions used
to extend that projection to a short exact Milnor sequence. -/
theorem homologyToLim_limComplexSubsequenceIso (j : ι) :
    (C.subsequence φ).homologyToLim j ∘ₗ
        (HomologicalComplex.homologyMap (C.limComplexSubsequenceIso φ hφ).hom j).hom =
      ((C.homology j).limSubsequenceEquiv φ hφ).toLinearMap ∘ₗ C.homologyToLim j := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  simp only [LinearMap.comp_apply, coe_homologyToLim_apply,
    LinearEquiv.coe_toLinearMap, ModuleTower.coe_limSubsequenceEquiv_apply]
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
    limComplexSubsequenceIso_hom_comp_π]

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
    productHomologyEquiv_apply, ModuleTower.transitionOfLE_def, homology, Functor.comp_map,
    HomologicalComplex.homologyFunctor_map, ModuleCat.hom_comp, LinearMap.comp_apply]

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
