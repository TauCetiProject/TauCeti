/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Module.Filtration.Exact

/-!
# Strict exactness of the weight filtration of a cocharacter

Let `l` be a cocharacter with coordinate map `H →ₐc[R] LaurentPolynomial R` and let `f : V → W` be
a morphism of right `H`-comodules. Then `f` is strict for the weight filtration in the sense of
`LinearMap.IsStrict`: the image of `Fᵃ V` is the intersection of the image of `V` with `Fᵃ W`
(`BialgHom.isStrict_weightFiltration`). Likewise the image of a weight space of `V` is the
intersection of the image of `V` with that weight space of `W`
(`BialgHom.isStrict_cocharacterWeightSpace`). Both are cases of strictness for the sum of the
weight spaces in a set of characters, `TauCeti.DiagonalizableGroup.isStrict_iSup_weightSpace`.

By strictness a vector of `Fᵃ W` lifts to `Fᵃ V` as soon as it lifts to `V`
(`BialgHom.mem_range_weightFiltrationMap_iff`). So the induced maps `Fᵃ V → Fᵃ W`
(`BialgHom.weightFiltrationMap`) preserve surjections (`BialgHom.weightFiltrationMap_surjective`)
and exact pairs (`BialgHom.exact_weightFiltrationMap`). A subrepresentation has the induced
filtration (`BialgHom.weightFiltration_eq_comap_of_injective`) and the induced weight spaces
(`BialgHom.cocharacterWeightSpace_eq_comap_of_injective`), and a quotient has the quotient
filtration (`BialgHom.weightFiltration_eq_map_of_surjective`) and the images of the weight spaces
(`BialgHom.cocharacterWeightSpace_eq_map_of_surjective`).

On the weight spaces, surjectivity and exactness follow from
`BialgHom.isStrict_cocharacterWeightSpace` in the same way, by
`LinearMap.IsStrict.surjective_restrict` and `LinearMap.IsStrict.exact_restrict`.

All results hold for bialgebras over commutative semirings, with no finiteness or flatness
hypothesis.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  arXiv:1111.1981v4, §4.1, for the exact structure on filtered modules. Strict morphisms are
  called admissible there.
-/

public section

open TauCeti DiagonalizableGroup

namespace BialgHom

variable {R H V W X : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]
  [AddCommMonoid W] [Module R W] [Comodule R H W]
  [AddCommMonoid X] [Module R X] [Comodule R H X]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- **Comodule morphisms are strict for the weight grading.** The image of the weight-`a` space of
`V` is the intersection of the image of `V` with the weight-`a` space of `W`, for every `a`. -/
theorem isStrict_cocharacterWeightSpace (f : Comodule.Hom R H V W) :
    f.toLinearMap.IsStrict (l.cocharacterWeightSpace V) (l.cocharacterWeightSpace W) := by
  refine LinearMap.isStrict_iff.mpr fun a ↦ ?_
  rw [cocharacterWeightSpace_def, cocharacterWeightSpace_def]
  exact LinearMap.isStrict_iff.mp (isStrict_weightSpace _ f) _

/-- For an injective comodule morphism `V → W`, the weight-`a` space of `V` is the preimage of that
of `W`. -/
theorem cocharacterWeightSpace_eq_comap_of_injective (f : Comodule.Hom R H V W)
    (hf : Function.Injective f) (a : ℤ) :
    l.cocharacterWeightSpace V a = (l.cocharacterWeightSpace W a).comap f.toLinearMap :=
  ((l.isStrict_cocharacterWeightSpace f).comap_eq_of_injective hf a).symm

/-- For a surjective comodule morphism `V → W`, the weight-`a` space of `W` is the image of that
of `V`. -/
theorem cocharacterWeightSpace_eq_map_of_surjective (f : Comodule.Hom R H V W)
    (hf : Function.Surjective f) (a : ℤ) :
    l.cocharacterWeightSpace W a = (l.cocharacterWeightSpace V a).map f.toLinearMap :=
  ((l.isStrict_cocharacterWeightSpace f).map_eq_of_surjective hf a).symm

/-- Isomorphic comodules have the same weights. -/
theorem cocharacterWeightSpace_eq_bot_iff_of_bijective (f : Comodule.Hom R H V W)
    (hf : Function.Bijective f) (a : ℤ) :
    l.cocharacterWeightSpace V a = ⊥ ↔ l.cocharacterWeightSpace W a = ⊥ := by
  rw [l.cocharacterWeightSpace_eq_map_of_surjective f hf.surjective,
    ← (Submodule.map_injective_of_injective (f := f.toLinearMap) hf.injective).eq_iff,
    Submodule.map_bot]

-- A filtration step is a sum of weight submodules over a set of characters.
private theorem weightFiltration_eq_iSup_mem (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R H V] (a : ℤ) :
    l.weightFiltration V a = ⨆ x ∈ {x : Multiplicative ℤ | a ≤ x.toAdd}, weightSpace V
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom x := by
  rw [weightFiltration_def, ← Multiplicative.ofAdd.iSup_comp]
  simp only [cocharacterWeightSpace_def, Set.mem_ofPred_eq, toAdd_ofAdd, ge_iff_le]

/-- **Comodule morphisms are strict for the weight filtration.** The image of `Fᵃ V` is the
intersection of the image of `V` with `Fᵃ W`, for every cutoff `a`. -/
theorem isStrict_weightFiltration (f : Comodule.Hom R H V W) :
    f.toLinearMap.IsStrict (l.weightFiltration V) (l.weightFiltration W) := by
  refine LinearMap.isStrict_iff.mpr fun a ↦ ?_
  rw [weightFiltration_eq_iSup_mem, weightFiltration_eq_iSup_mem]
  exact LinearMap.isStrict_iff.mp (isStrict_iSup_weightSpace _ f) _

/-- For an injective comodule morphism `V → W`, the step `Fᵃ V` is the preimage of `Fᵃ W`. In
particular, the filtration of a subrepresentation is the one induced from the ambient
representation. -/
theorem weightFiltration_eq_comap_of_injective (f : Comodule.Hom R H V W)
    (hf : Function.Injective f) (a : ℤ) :
    l.weightFiltration V a = (l.weightFiltration W a).comap f.toLinearMap :=
  ((l.isStrict_weightFiltration f).comap_eq_of_injective hf a).symm

/-- For a surjective comodule morphism `V → W`, the step `Fᵃ W` is the image of `Fᵃ V`. In
particular, the filtration of a quotient representation is the quotient filtration. -/
theorem weightFiltration_eq_map_of_surjective (f : Comodule.Hom R H V W)
    (hf : Function.Surjective f) (a : ℤ) :
    l.weightFiltration W a = (l.weightFiltration V a).map f.toLinearMap :=
  ((l.isStrict_weightFiltration f).map_eq_of_surjective hf a).symm

/-- A vector of `Fᵃ W` is the image of a vector of `Fᵃ V` exactly when it is the image of a
vector of `V`. -/
theorem mem_range_weightFiltrationMap_iff (f : Comodule.Hom R H V W) (a : ℤ)
    (w : l.weightFiltration W a) :
    w ∈ LinearMap.range (l.weightFiltrationMap f a) ↔ (w : W) ∈ LinearMap.range f.toLinearMap := by
  rw [weightFiltrationMap_def]
  exact (l.isStrict_weightFiltration f).mem_range_restrict_iff a w

/-- A surjective comodule morphism is surjective on each filtration step. -/
theorem weightFiltrationMap_surjective {f : Comodule.Hom R H V W} (hf : Function.Surjective f)
    (a : ℤ) : Function.Surjective (l.weightFiltrationMap f a) := by
  rw [weightFiltrationMap_def]
  exact (l.isStrict_weightFiltration f).surjective_restrict hf a

/-- An exact pair of comodule morphisms is exact on each filtration step. Together with
`weightFiltrationMap_injective` and `weightFiltrationMap_surjective`, this says that each step
preserves short exact sequences. -/
theorem exact_weightFiltrationMap {f : Comodule.Hom R H V W} {g : Comodule.Hom R H W X}
    (h : Function.Exact f g) (a : ℤ) :
    Function.Exact (l.weightFiltrationMap f a) (l.weightFiltrationMap g a) := by
  rw [weightFiltrationMap_def, weightFiltrationMap_def]
  exact (l.isStrict_weightFiltration f).exact_restrict h a fun _ ↦ l.map_mem_weightFiltration g

end BialgHom
