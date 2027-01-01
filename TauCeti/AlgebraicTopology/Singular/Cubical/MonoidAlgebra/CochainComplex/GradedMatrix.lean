/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CochainComplex

/-!
# Maps from complexes of graded matrices to cubical chains

Let `D` be a matrix on a finite set of generators graded by `e`, raising degrees by one, with
`D * D = 0`. Chains `c x` of a space `Z` of cohomological degree `e x`, that is of dimension
`-e x`, one for each generator `x`, with boundaries `∂ c x = Σ_y D x y • c y`, define a cochain map
from the complex of free modules given by `D` (`TauCeti.gradedMatrixComplex`) to the normalized
cubical chain complex of `Z`, reindexed as a cochain complex in nonpositive degrees. It sends the
generator `x` to `c x`.

## Main definitions

* `TauCeti.gradedMatrixComplexToCubicalChains`: the map given by the chains `c x`.

## Main results

* `TauCeti.cubicalChainModuleLof_gradedMatrixComplexToCubicalChains_f_basis`,
  `TauCeti.cubicalChainModuleLof_gradedMatrixComplexToCubicalChains_f_sum`: its values on the
  generators and on their combinations.
* `TauCeti.gradedMatrixComplexIsoOfEquiv_hom_comp_gradedMatrixComplexToCubicalChains`: its
  compatibility with relabellings of the generators.
* `TauCeti.gradedMatrixComplexToCubicalChains_comp_extendMap`: its naturality in the space.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace TauCeti

universe u

variable {Z : Type u} [TopologicalSpace Z] {K : Type*} {R : Type u}
  [CommRing R] {P : Type u} [Fintype P] {e : P → ℤ} (D : Matrix P P R)
  (hD : ∀ x y, D x y ≠ 0 → e y = e x + 1) (hDD : D * D = 0)
  {c : P → cubicalChainModule Z K R} (hdeg : ∀ x, c x ∈ cubicalChainModuleGrading Z K R (e x))
  (hc : ∀ x, cubicalChainModuleDifferential Z K R (c x) = ∑ y, D x y • c y)

/-- The chain `c x` as an element of the term of degree `e x` of the cochain complex of the cubical
chain module. -/
private def cubicalChainTerm (a : ℤ) (x : {x // e x = a}) :
    (cubicalChainModuleCochainComplex Z K R).X a :=
  (gradedCochainComplexXEquiv a).symm ⟨c x, by
    have := hdeg x
    rwa [x.property] at this⟩

omit [Fintype P] in
private theorem gradedCochainComplexXEquiv_cubicalChainTerm (a : ℤ) (x : {x // e x = a}) :
    (gradedCochainComplexXEquiv a (cubicalChainTerm hdeg a x) : cubicalChainModule Z K R) = c x :=
  congrArg Subtype.val ((gradedCochainComplexXEquiv a).apply_symm_apply _)

include hD hc in
private theorem d_cubicalChainTerm (a a' : ℤ) (x : {x // e x = a}) :
    ((cubicalChainModuleCochainComplex Z K R).d a a').hom (cubicalChainTerm hdeg a x) =
      ∑ y : {y // e y = a'}, D x y • cubicalChainTerm hdeg a' y := by
  by_cases ha : a + 1 = a'
  · refine (gradedCochainComplexXEquiv a').injective (Subtype.ext ?_)
    rw [gradedCochainComplexXEquiv_d_of_add_one_eq ha,
      gradedCochainComplexXEquiv_cubicalChainTerm, hc]
    simp only [map_sum, Submodule.coe_sum, map_smul, Submodule.coe_smul,
      gradedCochainComplexXEquiv_cubicalChainTerm]
    refine (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun y hy ↦ ?_)
      fun _ ↦ rfl).symm
    rw [show D x y = 0 by
      by_contra h
      exact hy ⟨⟨y, by rw [hD _ _ h, x.property, ha]⟩, rfl⟩, zero_smul]
  · rw [HomologicalComplex.shape _ _ _ (by simpa using ha)]
    refine (Finset.sum_eq_zero fun y _ ↦ ?_).symm
    rw [show D x y = 0 by
      by_contra h
      exact ha (by rw [← x.property, ← y.property, hD _ _ h]), zero_smul]

/-- **The map from the complex of a graded matrix to cubical chains given by a family of chains.**
Chains `c x` of `Z` of degree `e x`, that is of dimension `-e x`, one for each generator `x`, whose
boundaries are given by the rows of the matrix `D`, define a cochain map from the complex of `D` to
the normalized cubical chain complex of `Z`, reindexed as a cochain complex in nonpositive degrees.
It sends the generator `x` to `c x`
(`TauCeti.cubicalChainModuleLof_gradedMatrixComplexToCubicalChains_f_basis`). -/
def gradedMatrixComplexToCubicalChains :
    gradedMatrixComplex e D hD hDD ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).extend
        ComplexShape.embeddingDownNat :=
  gradedMatrixComplexDesc D hD hDD (cubicalChainTerm hdeg) (d_cubicalChainTerm D hD hdeg hc) ≫
    (cubicalChainModuleCochainComplexIso Z K R).hom

/-- The map `gradedMatrixComplexToCubicalChains` sends the generator `x` to the chain `c x`. -/
theorem cubicalChainModuleLof_gradedMatrixComplexToCubicalChains_f_basis {n : ℕ} {i : ℤ}
    (h : ComplexShape.embeddingDownNat.f n = i) (x : {x // e x = i}) :
    cubicalChainModuleLof Z K R n
      ((((normalizedCubicalChainComplex R).obj (TopCat.of Z)).extendXIso
        ComplexShape.embeddingDownNat h).hom
          (((gradedMatrixComplexToCubicalChains D hD hDD hdeg hc).f i).hom
            (gradedMatrixComplexBasis e D hD hDD i x))) = c x := by
  rw [gradedMatrixComplexToCubicalChains, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, gradedMatrixComplexDesc_f_basis,
    cubicalChainModuleCochainComplexIso_hom_f_apply, gradedCochainComplexXEquiv_cubicalChainTerm]

/-- The map `gradedMatrixComplexToCubicalChains` sends a combination `∑ₓ r x • x` of generators to
the combination `∑ₓ r x • c x` of chains. -/
theorem cubicalChainModuleLof_gradedMatrixComplexToCubicalChains_f_sum {n : ℕ} {i : ℤ}
    (h : ComplexShape.embeddingDownNat.f n = i) (r : {x // e x = i} → R) :
    cubicalChainModuleLof Z K R n
      ((((normalizedCubicalChainComplex R).obj (TopCat.of Z)).extendXIso
        ComplexShape.embeddingDownNat h).hom
          (((gradedMatrixComplexToCubicalChains D hD hDD hdeg hc).f i).hom
            (∑ x, r x • gradedMatrixComplexBasis e D hD hDD i x))) = ∑ x, r x • c x := by
  let L : (gradedMatrixComplex e D hD hDD).X i →ₗ[R] cubicalChainModule Z K R :=
    cubicalChainModuleLof Z K R n ∘ₗ (((normalizedCubicalChainComplex R).obj
      (TopCat.of Z)).extendXIso ComplexShape.embeddingDownNat h).hom.hom ∘ₗ
        ((gradedMatrixComplexToCubicalChains D hD hDD hdeg hc).f i).hom
  refine (map_sum L _ _).trans (Finset.sum_congr rfl fun x _ ↦ (map_smul L _ _).trans ?_)
  exact congrArg _
    (cubicalChainModuleLof_gradedMatrixComplexToCubicalChains_f_basis D hD hDD hdeg hc h x)

/-- **Relabelling the generators**: the map given by the chains `c' (σ x)` is the relabelling of the
generators along `σ` followed by the map given by the chains `c'`. -/
theorem gradedMatrixComplexIsoOfEquiv_hom_comp_gradedMatrixComplexToCubicalChains
    {Q : Type u} [Fintype Q] {e' : Q → ℤ} {D' : Matrix Q Q R}
    (hD' : ∀ x y, D' x y ≠ 0 → e' y = e' x + 1) (hDD' : D' * D' = 0)
    {c' : Q → cubicalChainModule Z K R}
    (hdeg' : ∀ x, c' x ∈ cubicalChainModuleGrading Z K R (e' x))
    (hc' : ∀ x, cubicalChainModuleDifferential Z K R (c' x) = ∑ y, D' x y • c' y)
    (σ : P ≃ Q) (he : ∀ x, e' (σ x) = e x) (hσD : D'.submatrix σ σ = D)
    (hcσ : ∀ x, c' (σ x) = c x) :
    (gradedMatrixComplexIsoOfEquiv (hD := hD) (hDD := hDD) (hD' := hD') (hDD' := hDD') σ he
        hσD).hom ≫ gradedMatrixComplexToCubicalChains D' hD' hDD' hdeg' hc' =
      gradedMatrixComplexToCubicalChains D hD hDD hdeg hc := by
  rw [gradedMatrixComplexToCubicalChains, gradedMatrixComplexToCubicalChains,
    gradedMatrixComplexIsoOfEquiv_hom_comp_gradedMatrixComplexDesc_assoc σ he hσD
      (d_cubicalChainTerm D hD hdeg hc)]
  intro a x
  refine (gradedCochainComplexXEquiv a).injective (Subtype.ext ?_)
  rw [gradedCochainComplexXEquiv_cubicalChainTerm, gradedCochainComplexXEquiv_cubicalChainTerm, hcσ]

/-- **Naturality in the space**: the map given by the chains `c x` of `Z`, followed by the
push-forward along `g : Z → Z'`, is the map given by the chains `g_* (c x)` of `Z'`. -/
@[reassoc]
theorem gradedMatrixComplexToCubicalChains_comp_extendMap {Z' : Type u} [TopologicalSpace Z']
    {c' : P → cubicalChainModule Z' K R}
    (hdeg' : ∀ x, c' x ∈ cubicalChainModuleGrading Z' K R (e x))
    (hc' : ∀ x, cubicalChainModuleDifferential Z' K R (c' x) = ∑ y, D x y • c' y) (g : C(Z, Z'))
    (hcg : ∀ x, cubicalChainModuleLinearMap R g (c x) = c' x) :
    gradedMatrixComplexToCubicalChains D hD hDD hdeg hc ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom g))
          ComplexShape.embeddingDownNat =
      gradedMatrixComplexToCubicalChains D hD hDD hdeg' hc' := by
  rw [gradedMatrixComplexToCubicalChains, gradedMatrixComplexToCubicalChains, Category.assoc,
    ← cubicalChainModuleCochainComplexHom_comp_cubicalChainModuleCochainComplexIso_hom,
    gradedMatrixComplexDesc_comp_assoc]
  refine congrArg (· ≫ _) (gradedMatrixComplex_hom_ext fun a x ↦ ?_)
  rw [gradedMatrixComplexDesc_f_basis, gradedMatrixComplexDesc_f_basis]
  refine (gradedCochainComplexXEquiv a).injective (Subtype.ext ?_)
  rw [gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
    gradedCochainComplexXEquiv_cubicalChainTerm, gradedCochainComplexXEquiv_cubicalChainTerm, hcg]

end TauCeti
