/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SerreTorus.Basic
public import TauCeti.NumberTheory.NumberField.CMField.Basic

import TauCeti.Algebra.MonoidAlgebra.ComapDomain

/-!
# The norm maps between Serre tori

Let `i : L → L'` be an embedding of CM fields. Restriction of embeddings `ψ ↦ ψ ∘ i` maps
`Hom(L', ℚ^al)` onto `Hom(L, ℚ^al)`, and the dual map of permutation lattices
```
ℤ[Hom(L, ℚ^al)] → ℤ[Hom(L', ℚ^al)],   [φ] ↦ ∑_{ψ ∘ i = φ} [ψ],
```
which sends `χ` to `ψ ↦ χ(ψ ∘ i)`, is the map on characters of the norm
`Res_{L'/ℚ} 𝔾ₘ → Res_{L/ℚ} 𝔾ₘ`. Complex conjugation of `L'` restricts to that of `L`, so this map
carries the Serre character lattice `X^*(S^L)` into `X^*(S^{L'})`, preserving weights. Through the
anti-equivalence between tori and Galois lattices it is the **norm map** `S^{L'} → S^L`, which on
coordinate Hopf algebras is a morphism `O(S^L) → O(S^{L'})`.

The norm map sends the universal cocharacter `μ^{L'}` attached to an embedding `ι : L' → ℚ^al` to
the universal cocharacter `μ^L` attached to `ι ∘ i`, and it is the only morphism of tori doing
so. The norm maps are functorial: the norm along the identity is the identity, and the norm along
`L → L' → L''` is the composite of the two norms. These are the transition maps of the inverse
system whose limit is the Serre protorus.

## Main definitions

* `TauCeti.SerreTorus.characterMap L i`: the equivariant map `X^*(S^L) → X^*(S^{L'})`,
  `χ ↦ (ψ ↦ χ(ψ ∘ i))`.
* `TauCeti.SerreTorus.normMap L L' i`: the norm map `S^{L'} → S^L`, as a morphism
  `torus L ⟶ torus L'` of coordinate Hopf algebras.

## Main results

* `TauCeti.SerreTorus.conjEmbedding_comp`: conjugation of embeddings commutes with restriction.
* `TauCeti.SerreTorus.weight_characterMap`: the norm map preserves weights.
* `TauCeti.SerreTorus.universalCocharacter_comp_characterMap`: on character lattices, the norm
  map sends `μ^{L'}` at `ι` to `μ^L` at `ι ∘ i`.
* `TauCeti.SerreTorus.homEquiv_comp_normMap`: composing a morphism `S^L → T` with the norm map
  composes its equivariant map with `characterMap L i`.
* `TauCeti.SerreTorus.universalCocharacter_comp_homEquiv_comp_normMap`: the norm map sends the
  universal cocharacter of `S^{L'}` to that of `S^L`.
* `TauCeti.SerreTorus.characterMap_injective`: the norm map is injective on characters.
* `TauCeti.SerreTorus.eq_normMap_iff`: the norm map is the unique morphism `S^{L'} → S^L` sending
  the universal cocharacter of `S^{L'}` to that of `S^L`.
* `TauCeti.SerreTorus.normMap_id` and `TauCeti.SerreTorus.normMap_comp`: functoriality.

## References

* J. S. Milne and K.-y. Shih, *Langlands's construction of the Taniyama group*, in *Hodge cycles,
  motives, and Shimura varieties*, Lecture Notes in Math. 900 (1982), §1, pp. 230–232.
* J. S. Milne, *Complex multiplication* (2006), Chapter I, §5, *The Serre group*.
-/

public section

open CategoryTheory NumberField MonoidAlgebra

namespace TauCeti.SerreTorus

variable {L L' L'' : Type} [Field L] [NumberField L] [IsCMField L] [Field L'] [NumberField L']
  [IsCMField L'] [Field L''] [NumberField L''] [IsCMField L'']

/-- Conjugation of embeddings commutes with restriction along an embedding of CM fields: complex
conjugation of `L'` restricts to complex conjugation of `L`. -/
@[simp]
theorem conjEmbedding_comp (i : L →ₐ[ℚ] L') (ψ : L' →ₐ[ℚ] AlgebraicClosure ℚ) :
    (conjEmbedding L' ψ).comp i = conjEmbedding L (ψ.comp i) := by
  let := i.toRingHom.toAlgebra
  ext x
  simp only [AlgHom.comp_apply, conjEmbedding_apply]
  exact congrArg ψ (IsCMField.complexConj_algebraMap L L' x)

variable (L) in
/-- **The norm map on characters**: the equivariant map `X^*(S^L) → X^*(S^{L'})` sending `χ` to
`ψ ↦ χ(ψ ∘ i)` (`coeff_characterMap`). On the permutation lattices this map sends `[φ]` to
`∑_{ψ ∘ i = φ} [ψ]`, the map on characters of the norm `Res_{L'/ℚ} 𝔾ₘ → Res_{L/ℚ} 𝔾ₘ`. -/
noncomputable def characterMap (i : L →ₐ[ℚ] L') :
    (characterSubrep L).toRepresentation.IntertwiningMap (characterSubrep L').toRepresentation :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (LinearMap.codRestrict (characterSubrep L').toSubmodule
      (comapDomainOfFinite ℤ (fun ψ : L' →ₐ[ℚ] AlgebraicClosure ℚ ↦ ψ.comp i) ∘ₗ
        (characterSubrep L).toSubmodule.subtype)
      fun χ ↦ mem_characterSubrep_iff.2 ⟨weight L χ, fun ψ ↦ by
        simp [conjEmbedding_comp, coeff_add_coeff_conjEmbedding]⟩)
    fun σ χ ↦ Subtype.ext <| comapDomainOfFinite_ofMulAction _
      (fun σ ψ ↦ (Field.absoluteGaloisGroup.smul_algHom_comp σ ψ i).symm) σ χ.val

/-- The coefficient of `characterMap L i χ` at `ψ` is the coefficient of `χ` at `ψ ∘ i`. -/
@[simp]
theorem coeff_characterMap (i : L →ₐ[ℚ] L') (χ : (characterSubrep L).toSubmodule)
    (ψ : L' →ₐ[ℚ] AlgebraicClosure ℚ) :
    (characterMap L i χ).val.coeff ψ = χ.val.coeff (ψ.comp i) :=
  coeff_comapDomainOfFinite _ χ.val ψ

/-- The norm map is injective on characters, since every embedding of `L` extends to `L'`. -/
theorem characterMap_injective (i : L →ₐ[ℚ] L') : Function.Injective (characterMap L i) := by
  intro χ χ' h
  ext φ
  let := i.toRingHom.toAlgebra
  have : IsScalarTower ℚ L L' := .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  have : Algebra.IsAlgebraic L L' := .tower_top (K := ℚ) L
  obtain ⟨ψ, hψ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ℚ) (E := L') φ
  have hφ : ψ.comp i = φ := AlgHom.ext fun x ↦ DFunLike.congr_fun hψ x
  rw [← hφ, ← coeff_characterMap, h, coeff_characterMap]

/-- The norm map along the identity is the identity on characters. -/
@[simp]
theorem characterMap_id :
    characterMap L (AlgHom.id ℚ L) = Representation.IntertwiningMap.id _ := by
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun χ ↦ Subtype.ext ?_)
  ext φ
  simp

/-- The norm map on characters along `L → L' → L''` is the composite of the two norm maps. -/
theorem characterMap_comp (i : L →ₐ[ℚ] L') (j : L' →ₐ[ℚ] L'') :
    characterMap L (j.comp i) = (characterMap L' j).comp (characterMap L i) := by
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun χ ↦ Subtype.ext ?_)
  ext ψ
  simp [AlgHom.comp_assoc]

/-- **The norm map preserves weights.** -/
@[simp]
theorem weight_characterMap (i : L →ₐ[ℚ] L') (χ : (characterSubrep L).toSubmodule) :
    weight L' (characterMap L i χ) = weight L χ := by
  obtain ⟨ψ⟩ := (inferInstance : Nonempty (L' →ₐ[ℚ] AlgebraicClosure ℚ))
  rw [← coeff_add_coeff_conjEmbedding _ ψ, ← coeff_add_coeff_conjEmbedding _ (ψ.comp i),
    coeff_characterMap, coeff_characterMap, conjEmbedding_comp]

/-- **The norm map sends the universal cocharacter to the universal cocharacter**, on character
lattices: `μ^{L'}` at `ι` composed with `characterMap L i` is `μ^L` at `ι ∘ i`. -/
@[simp]
theorem universalCocharacter_comp_characterMap (i : L →ₐ[ℚ] L')
    (ι : L' →ₐ[ℚ] AlgebraicClosure ℚ) :
    universalCocharacter L' ι ∘ₗ (characterMap L i).toLinearMap =
      universalCocharacter L (ι.comp i) := by
  ext χ
  simp

variable (L L') in
/-- **The norm map** `S^{L'} → S^L` of Serre tori along an embedding `i : L → L'` of CM fields,
as a morphism `O(S^L) → O(S^{L'})` of coordinate Hopf algebras: the morphism of tori whose map on
character lattices is `characterMap L i`; see `homEquiv_comp_normMap`. -/
noncomputable def normMap (i : L →ₐ[ℚ] L') : torus L ⟶ torus L' :=
  (homEquiv L' (torus L)).symm ((characterMap L i).comp (homEquiv L (torus L) (𝟙 _)))

/-- The equivariant map of the norm map is `characterMap L i` composed with the identification
of the character lattice of `torus L` with `X^*(S^L)`. -/
theorem homEquiv_normMap (i : L →ₐ[ℚ] L') :
    homEquiv L' (torus L) (normMap L L' i) =
      (characterMap L i).comp (homEquiv L (torus L) (𝟙 _)) :=
  (homEquiv L' (torus L)).apply_symm_apply _

/-- **The norm map on character lattices.** Composing a morphism `f : S^L → T` with the norm map
`S^{L'} → S^L` composes its equivariant map `X^*(T) → X^*(S^L)` with `characterMap L i`. -/
theorem homEquiv_comp_normMap (i : L →ₐ[ℚ] L') {T : TorusCommHopfAlgCat ℚ} (f : T ⟶ torus L) :
    homEquiv L' T (f ≫ normMap L L' i) = (characterMap L i).comp (homEquiv L T f) := by
  rw [homEquiv_comp, homEquiv_normMap, ← Category.comp_id f, homEquiv_comp, Category.comp_id]
  -- Composition of intertwining maps is associative by definition.
  rfl

/-- **The norm map sends the universal cocharacter to the universal cocharacter.** For a morphism
`f : S^L → T`, the cocharacter of `T` obtained from `f` composed with the norm map
`normMap L L' i` and the universal cocharacter of `S^{L'}` at `ι` is the cocharacter obtained
from `f` and the universal cocharacter of `S^L` at `ι ∘ i`. -/
theorem universalCocharacter_comp_homEquiv_comp_normMap (i : L →ₐ[ℚ] L')
    (ι : L' →ₐ[ℚ] AlgebraicClosure ℚ) {T : TorusCommHopfAlgCat ℚ} (f : T ⟶ torus L) :
    universalCocharacter L' ι ∘ₗ (homEquiv L' T (f ≫ normMap L L' i)).toLinearMap =
      universalCocharacter L (ι.comp i) ∘ₗ (homEquiv L T f).toLinearMap := by
  rw [homEquiv_comp_normMap, Representation.IntertwiningMap.comp_toLinearMap,
    ← LinearMap.comp_assoc, universalCocharacter_comp_characterMap]

/-- **The norm map preserves weights**: for a morphism `f : S^L → T`, the weight of `S^{L'}`
composed with the equivariant map of `f` composed with the norm map `normMap L L' i` is the
weight of `S^L` composed with that of `f`. -/
theorem weight_comp_homEquiv_comp_normMap (i : L →ₐ[ℚ] L') {T : TorusCommHopfAlgCat ℚ}
    (f : T ⟶ torus L) :
    weight L' ∘ₗ (homEquiv L' T (f ≫ normMap L L' i)).toLinearMap =
      weight L ∘ₗ (homEquiv L T f).toLinearMap := by
  ext x
  simp [homEquiv_comp_normMap]

/-- **The norm map is characterized by the universal cocharacters.** A morphism `g : S^{L'} → S^L`
is the norm map exactly when it sends the universal cocharacter of `S^{L'}` at `ι` to the
universal cocharacter of `S^L` at `ι ∘ i`. -/
theorem eq_normMap_iff (i : L →ₐ[ℚ] L') (ι : L' →ₐ[ℚ] AlgebraicClosure ℚ)
    (g : torus L ⟶ torus L') :
    g = normMap L L' i ↔
      universalCocharacter L' ι ∘ₗ (homEquiv L' (torus L) g).toLinearMap =
        universalCocharacter L (ι.comp i) ∘ₗ (homEquiv L (torus L) (𝟙 _)).toLinearMap := by
  have hn := universalCocharacter_comp_homEquiv_comp_normMap i ι (𝟙 (torus L))
  rw [Category.id_comp] at hn
  refine ⟨fun h ↦ h ▸ hn, fun h ↦ (homEquiv L' (torus L)).injective ?_⟩
  exact eq_of_universalCocharacter_comp_eq _ (h.trans hn.symm)

/-- The norm map along the identity is the identity. -/
@[simp]
theorem normMap_id : normMap L L (AlgHom.id ℚ L) = 𝟙 (torus L) := by
  apply (homEquiv L (torus L)).injective
  rw [homEquiv_normMap, characterMap_id]
  -- The identity intertwining map is a left unit for composition by definition.
  rfl

/-- **Transitivity of the norm maps.** The norm map along `L → L' → L''` is the composite
`S^{L''} → S^{L'} → S^L` of the two norm maps. -/
theorem normMap_comp (i : L →ₐ[ℚ] L') (j : L' →ₐ[ℚ] L'') :
    normMap L L'' (j.comp i) = normMap L L' i ≫ normMap L' L'' j := by
  apply (homEquiv L'' (torus L)).injective
  rw [homEquiv_comp_normMap, homEquiv_normMap, homEquiv_normMap, characterMap_comp]
  -- Composition of intertwining maps is associative by definition.
  rfl

end TauCeti.SerreTorus
