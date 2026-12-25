/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SerreTorus.Norm

/-!
# The universal cocharacter of the Serre torus on geometric characters

The Serre torus `S^L` of a CM field `L` is constructed from its character lattice, so its geometric
characters are identified with the lattice of `χ ∈ ℤ[Hom(L, ℚ^al)]` with constant sums
`χ(φ) + χ(φ ∘ c)`. This file makes the identification explicit on the group
`TauCeti.CommHopfAlgCat.additiveCharacterGroup` of geometric characters of the coordinate Hopf
algebra, and transports the universal cocharacters, the weight and the universal property of `S^L`
to it. Cocharacters are read as integral functionals on geometric characters, on which the absolute
Galois group acts by `TauCeti.CommHopfAlgCat.characterDualRepresentation`.

In this form the statements involve no choice of character lattice and only the functoriality of
geometric characters, so that they pass to inverse limits of tori.

## Main definitions

* `TauCeti.SerreTorus.characterEquiv L`: the geometric characters of `S^L`.
* `TauCeti.SerreTorus.cocharacter L ι`: the universal cocharacter attached to `ι : L → ℚ^al`.
* `TauCeti.SerreTorus.weightCocharacter L`: the weight of `S^L`.

## Main results

* `TauCeti.SerreTorus.characterDualRepresentation_cocharacter`: the Galois group permutes the
  universal cocharacters as it permutes the embeddings of `L`.
* `TauCeti.SerreTorus.cocharacter_add_cocharacter_conjEmbedding`: conjugate universal cocharacters
  add up to the weight.
* `TauCeti.SerreTorus.cocharacter_comp_additiveCharacterMap_normMap`: the norm maps preserve the
  universal cocharacters.
* `TauCeti.SerreTorus.characterEquiv_additiveCharacterMap`: the comparison of the maps on geometric
  characters with `TauCeti.SerreTorus.homEquiv`.
* `TauCeti.SerreTorus.characterEquiv_additiveCharacterMap_normMap`: the norm maps on geometric
  characters.
* `TauCeti.SerreTorus.existsUnique_cocharacter_comp_additiveCharacterMap`: the universal property.

## References

* J. S. Milne and K.-y. Shih, *Langlands's construction of the Taniyama group*, in *Hodge cycles,
  motives, and Shimura varieties*, Lecture Notes in Math. 900 (1982), §1, pp. 230–232.
* J. S. Milne, *Complex multiplication* (2006), Chapter I, §5, *The Serre group*.
-/

public section

open CategoryTheory NumberField TauCeti.CommHopfAlgCat TauCeti.TorusCommHopfAlgCat

namespace TauCeti.SerreTorus

/-- Functionals on the character lattice of a torus are functionals on its geometric characters. -/
private noncomputable def dualEquiv (T : TorusCommHopfAlgCat ℚ) :
    Module.Dual ℤ (characterLatticeFunctor.obj T).obj ≃ₗ[ℤ]
      Module.Dual ℤ (additiveCharacterGroup T.obj.obj) :=
  (Representation.equivOfIso (eqToIso (characterLatticeFunctor_obj_obj T))).dual.toLinearEquiv

private theorem dualEquiv_apply (T : TorusCommHopfAlgCat ℚ)
    (μ : Module.Dual ℤ (characterLatticeFunctor.obj T).obj)
    (x : additiveCharacterGroup T.obj.obj) :
    dualEquiv T μ x = μ ((eqToHom (characterLatticeFunctor_obj_obj T).symm).hom x) :=
  (Representation.equivOfIso (eqToIso (characterLatticeFunctor_obj_obj T))).dual_apply_apply μ x

private theorem characterDualRepresentation_dualEquiv (T : TorusCommHopfAlgCat ℚ)
    (σ : Field.absoluteGaloisGroup ℚ) (μ : Module.Dual ℤ (characterLatticeFunctor.obj T).obj) :
    characterDualRepresentation T.obj.obj σ (dualEquiv T μ) =
      dualEquiv T ((characterLatticeFunctor.obj T).obj.ρ.dual σ μ) := by
  rw [characterDualRepresentation_eq_dual]
  exact (Representation.IntertwiningMap.isIntertwining _ _
    (Representation.equivOfIso (eqToIso (characterLatticeFunctor_obj_obj T))).dual.toIntertwiningMap
      σ μ).symm

variable (L : Type) [Field L] [NumberField L] [IsCMField L]

/-- The geometric characters of the Serre torus `S^L`, with their Galois action, are
`characterSubrep L`. -/
private noncomputable def geometricCharacterIso :
    geometricCharacterRepresentation (torus L).obj.obj ≅ (characterLattice L).obj :=
  eqToIso (characterLatticeFunctor_obj_obj (torus L)).symm ≪≫
    ((galoisLatticeProperty ℚ).ι.mapIso (characterLatticeIso L) :)

private theorem geometricCharacterIso_hom : (geometricCharacterIso L).hom =
    eqToHom (characterLatticeFunctor_obj_obj (torus L)).symm ≫ (characterLatticeIso L).hom.hom :=
  (rfl)

/-- **The geometric characters of the Serre torus.** The group `X^*(S^L)` of geometric characters is
the group of `χ ∈ ℤ[Hom(L, ℚ^al)]` with constant sums `χ(φ) + χ(φ ∘ c)`. The identification is
Galois equivariant (`characterEquiv_smul`). -/
noncomputable def characterEquiv :
    additiveCharacterGroup (torus L).obj.obj ≃ₗ[ℤ] (characterSubrep L).toSubmodule :=
  (Representation.equivOfIso (geometricCharacterIso L)).toLinearEquiv

private theorem characterEquiv_apply (x : additiveCharacterGroup (torus L).obj.obj) :
    characterEquiv L x = (geometricCharacterIso L).hom.hom x :=
  (rfl)

/-- **The universal cocharacter** of `S^L` attached to an embedding `ι : L → ℚ^al`, as the
functional on the geometric characters of `S^L` sending `χ` to its coefficient at `ι`. -/
noncomputable def cocharacter (ι : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    Module.Dual ℤ (additiveCharacterGroup (torus L).obj.obj) :=
  universalCocharacter L ι ∘ₗ (characterEquiv L).toLinearMap

/-- **The weight** of `S^L`, as the functional on the geometric characters of `S^L` sending `χ` to
the common value of the sums `χ(φ) + χ(φ ∘ c)`. -/
noncomputable def weightCocharacter :
    Module.Dual ℤ (additiveCharacterGroup (torus L).obj.obj) :=
  weight L ∘ₗ (characterEquiv L).toLinearMap

variable {L}

/-- The universal cocharacter at `ι` reads off the coefficient at `ι`. -/
@[simp]
theorem cocharacter_apply (ι : L →ₐ[ℚ] AlgebraicClosure ℚ)
    (x : additiveCharacterGroup (torus L).obj.obj) :
    cocharacter L ι x = (characterEquiv L x).val.coeff ι := by
  rw [cocharacter, LinearMap.comp_apply, universalCocharacter_apply, LinearEquiv.coe_toLinearMap]

/-- The weight of `S^L` on geometric characters is the weight of the character lattice. -/
@[simp]
theorem weightCocharacter_apply (x : additiveCharacterGroup (torus L).obj.obj) :
    weightCocharacter L x = weight L (characterEquiv L x) :=
  (rfl)

/-- The identification of the geometric characters of `S^L` is Galois equivariant. -/
@[simp]
theorem characterEquiv_smul (σ : Field.absoluteGaloisGroup ℚ)
    (x : additiveCharacterGroup (torus L).obj.obj) :
    characterEquiv L (σ • x) = (characterSubrep L).toRepresentation σ (characterEquiv L x) := by
  rw [characterEquiv_apply, characterEquiv_apply,
    ← (Rep.of_ρ _ _ : (characterLattice L).obj.ρ = (characterSubrep L).toRepresentation),
    ← ofMulDistribMulAction_geometricCharacterGroup_apply_apply]
  exact Rep.hom_comm_apply (geometricCharacterIso L).hom σ x

/-- **Comparison with `homEquiv`.** For a homomorphism `f : S^L → T`, the map induced by `f` on
geometric characters is the equivariant map `homEquiv L T f` on character lattices, after the
identification of the character lattice of `T` with its group of geometric characters. -/
theorem characterEquiv_additiveCharacterMap {T : TorusCommHopfAlgCat ℚ} (f : T ⟶ torus L)
    (x : additiveCharacterGroup T.obj.obj) :
    characterEquiv L (additiveCharacterMap f.hom.hom x) =
      homEquiv L T f ((eqToHom (characterLatticeFunctor_obj_obj T).symm).hom x) := by
  have h : eqToHom (characterLatticeFunctor_obj_obj T).symm ≫
      (characterLatticeFunctor.map f).hom ≫ (characterLatticeIso L).hom.hom =
        geometricCharacterRepresentationMap f.hom.hom ≫ (geometricCharacterIso L).hom := by
    rw [characterLatticeFunctor_map_hom, geometricCharacterIso_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [homEquiv_apply, characterEquiv_apply, ← geometricCharacterRepresentationMap_hom_apply,
    ObjectProperty.FullSubcategory.comp_hom]
  -- The carrier of `geometricCharacterRepresentation H` is by definition the type
  -- `additiveCharacterGroup H` of `x`.
  exact ((Rep.comp_apply _ _ _).symm.trans (congr(($h).hom x).trans (Rep.comp_apply _ _ _))).symm

/-- The image of the universal cocharacter under `f`, computed on character lattices. -/
private theorem cocharacter_comp_additiveCharacterMap (ι₀ : L →ₐ[ℚ] AlgebraicClosure ℚ)
    {T : TorusCommHopfAlgCat ℚ} (f : T ⟶ torus L) :
    cocharacter L ι₀ ∘ₗ additiveCharacterMap f.hom.hom =
      dualEquiv T (universalCocharacter L ι₀ ∘ₗ (homEquiv L T f).toLinearMap) :=
  LinearMap.ext fun x ↦ by
    rw [dualEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply, cocharacter,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, characterEquiv_additiveCharacterMap,
      Representation.IntertwiningMap.coe_toLinearMap]

/-- The norm map `S^{L'} → S^L` along `i : L → L'` sends the universal cocharacter at `ι` to the one
at `ι ∘ i`. -/
@[simp]
theorem cocharacter_comp_additiveCharacterMap_normMap {L' : Type} [Field L'] [NumberField L']
    [IsCMField L'] (i : L →ₐ[ℚ] L') (ι : L' →ₐ[ℚ] AlgebraicClosure ℚ) :
    cocharacter L' ι ∘ₗ additiveCharacterMap (normMap L L' i).hom.hom =
      cocharacter L (ι.comp i) := by
  have h := universalCocharacter_comp_homEquiv_comp_normMap i ι (𝟙 (torus L))
  rw [Category.id_comp] at h
  rw [cocharacter_comp_additiveCharacterMap, h, ← cocharacter_comp_additiveCharacterMap]
  rw [ObjectProperty.FullSubcategory.id_hom, ObjectProperty.FullSubcategory.id_hom,
    additiveCharacterMap_id, LinearMap.comp_id]

/-- On geometric characters, the norm map `S^{L'} → S^L` along `i : L → L'` is
`characterMap L i`. -/
@[simp]
theorem characterEquiv_additiveCharacterMap_normMap {L' : Type} [Field L'] [NumberField L']
    [IsCMField L'] (i : L →ₐ[ℚ] L') (x : additiveCharacterGroup (torus L).obj.obj) :
    characterEquiv L' (additiveCharacterMap (normMap L L' i).hom.hom x) =
      characterMap L i (characterEquiv L x) := by
  ext ι
  rw [coeff_characterMap, ← cocharacter_apply, ← cocharacter_apply, ← LinearMap.comp_apply,
    cocharacter_comp_additiveCharacterMap_normMap]

/-- A homomorphism from the Serre torus to a torus is determined by the image of the universal
cocharacter. -/
theorem eq_of_cocharacter_comp_additiveCharacterMap_eq {T : TorusCommHopfAlgCat ℚ}
    {ι : L →ₐ[ℚ] AlgebraicClosure ℚ} {f g : T ⟶ torus L}
    (h : cocharacter L ι ∘ₗ additiveCharacterMap f.hom.hom =
      cocharacter L ι ∘ₗ additiveCharacterMap g.hom.hom) : f = g := by
  rw [cocharacter_comp_additiveCharacterMap, cocharacter_comp_additiveCharacterMap] at h
  exact (homEquiv L T).injective (eq_of_universalCocharacter_comp_eq _ ((dualEquiv T).injective h))

/-- **The universal property of the Serre torus**, on geometric characters. Let `τ` restrict to
complex conjugation on `ι₀(L)`. A cocharacter `μ` of a `ℚ`-torus `T` which is defined over
`ι₀(L)` and satisfies `(σ - 1)(τ + 1) μ = 0` for all `σ` is the image of the universal cocharacter
at `ι₀` under a unique homomorphism `S^L → T`. -/
theorem existsUnique_cocharacter_comp_additiveCharacterMap (T : TorusCommHopfAlgCat ℚ)
    {ι₀ : L →ₐ[ℚ] AlgebraicClosure ℚ} {τ : Field.absoluteGaloisGroup ℚ}
    (hτ : τ • ι₀ = conjEmbedding L ι₀)
    {μ : Module.Dual ℤ (additiveCharacterGroup T.obj.obj)}
    (hstab : ∀ σ, σ • ι₀ = ι₀ → characterDualRepresentation T.obj.obj σ μ = μ)
    (hrel : ∀ σ, characterDualRepresentation T.obj.obj σ
      (μ + characterDualRepresentation T.obj.obj τ μ) =
        μ + characterDualRepresentation T.obj.obj τ μ) :
    ∃! f : T ⟶ torus L, cocharacter L ι₀ ∘ₗ additiveCharacterMap f.hom.hom = μ := by
  obtain ⟨μ, rfl⟩ := (dualEquiv T).surjective μ
  simp only [characterDualRepresentation_dualEquiv, ← map_add, EmbeddingLike.apply_eq_iff_eq]
    at hstab hrel
  simp only [cocharacter_comp_additiveCharacterMap, EmbeddingLike.apply_eq_iff_eq]
  exact existsUnique_universalCocharacter_comp_homEquiv T hτ hstab hrel

/-- The Galois group permutes the universal cocharacters of `S^L` as it permutes the embeddings
of `L`. -/
@[simp]
theorem characterDualRepresentation_cocharacter (σ : Field.absoluteGaloisGroup ℚ)
    (ι : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    characterDualRepresentation (torus L).obj.obj σ (cocharacter L ι) = cocharacter L (σ • ι) := by
  ext x
  rw [characterDualRepresentation_apply_apply, cocharacter_apply, cocharacter_apply,
    characterEquiv_smul, coeff_toRepresentation_apply, inv_inv]

/-- Conjugate universal cocharacters add up to the weight. -/
theorem cocharacter_add_cocharacter_conjEmbedding (ι : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    cocharacter L ι + cocharacter L (conjEmbedding L ι) = weightCocharacter L := by
  ext x
  rw [LinearMap.add_apply, cocharacter_apply, cocharacter_apply, weightCocharacter_apply,
    coeff_add_coeff_conjEmbedding]

/-- The weight of `S^L` is defined over `ℚ`. -/
@[simp]
theorem characterDualRepresentation_weightCocharacter (σ : Field.absoluteGaloisGroup ℚ) :
    characterDualRepresentation (torus L).obj.obj σ (weightCocharacter L) =
      weightCocharacter L := by
  obtain ⟨ι⟩ := (inferInstance : Nonempty (L →ₐ[ℚ] AlgebraicClosure ℚ))
  rw [← cocharacter_add_cocharacter_conjEmbedding ι, map_add,
    characterDualRepresentation_cocharacter, characterDualRepresentation_cocharacter,
    ← conjEmbedding_smul, cocharacter_add_cocharacter_conjEmbedding,
    cocharacter_add_cocharacter_conjEmbedding]

/-- The norm maps preserve the weights. -/
@[simp]
theorem weightCocharacter_comp_additiveCharacterMap_normMap {L' : Type} [Field L'] [NumberField L']
    [IsCMField L'] (i : L →ₐ[ℚ] L') :
    weightCocharacter L' ∘ₗ additiveCharacterMap (normMap L L' i).hom.hom =
      weightCocharacter L := by
  obtain ⟨ι⟩ := (inferInstance : Nonempty (L' →ₐ[ℚ] AlgebraicClosure ℚ))
  rw [← cocharacter_add_cocharacter_conjEmbedding ι, LinearMap.add_comp,
    cocharacter_comp_additiveCharacterMap_normMap, cocharacter_comp_additiveCharacterMap_normMap,
    conjEmbedding_comp, cocharacter_add_cocharacter_conjEmbedding]

end TauCeti.SerreTorus
