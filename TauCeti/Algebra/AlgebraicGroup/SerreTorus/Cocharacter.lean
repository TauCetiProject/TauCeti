/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SerreTorus.Norm
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ComplexConjugation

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
* `TauCeti.SerreTorus.cocharacterWeight L`: the weight of `S^L`.

## Main results

* `TauCeti.SerreTorus.characterDualRepresentation_cocharacter`: the Galois group permutes the
  universal cocharacters as it permutes the embeddings of `L`.
* `TauCeti.SerreTorus.cocharacter_add_cocharacter_conjEmbedding`: conjugate universal cocharacters
  add up to the weight.
* `TauCeti.SerreTorus.cocharacter_comp_additiveCharacterMap_normMap`: the norm maps preserve the
  universal cocharacters.
* `TauCeti.SerreTorus.existsUnique_cocharacter_comp_additiveCharacterMap`: the universal property.

## References

* J. S. Milne and K.-y. Shih, *Langlands's construction of the Taniyama group*, in *Hodge cycles,
  motives, and Shimura varieties*, Lecture Notes in Math. 900 (1982), §1, pp. 230–232.
* J. S. Milne, *Complex multiplication* (2006), Chapter I, §5, *The Serre group*.
-/

public section

open CategoryTheory NumberField TauCeti.CommHopfAlgCat TauCeti.TorusCommHopfAlgCat

namespace TauCeti.SerreTorus

section Transport

variable {G : Type} [Group G] {M N : Rep.{0} ℤ G}

/-- Functionals transported along an equality of representations. -/
private noncomputable def transport (h : M = N) : Module.Dual ℤ M ≃ Module.Dual ℤ N where
  toFun μ := μ ∘ₗ (eqToHom h.symm).hom.toLinearMap
  invFun ν := ν ∘ₗ (eqToHom h).hom.toLinearMap
  left_inv μ := by subst h; rfl
  right_inv μ := by subst h; rfl

private theorem transport_dual (h : M = N) (σ : G) (μ : Module.Dual ℤ M) :
    N.ρ.dual σ (transport h μ) = transport h (M.ρ.dual σ μ) := by
  subst h; rfl

private theorem transport_add (h : M = N) (μ ν : Module.Dual ℤ M) :
    transport h (μ + ν) = transport h μ + transport h ν := by
  subst h; rfl

end Transport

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
  .ofLinearMap (geometricCharacterIso L).hom.hom.toLinearMap
    (geometricCharacterIso L).inv.hom.toLinearMap
    (LinearMap.ext fun x ↦ congr(($((geometricCharacterIso L).inv_hom_id)).hom x))
    (LinearMap.ext fun x ↦ congr(($((geometricCharacterIso L).hom_inv_id)).hom x))

/-- **The universal cocharacter** of `S^L` attached to an embedding `ι : L → ℚ^al`, as the
functional on the geometric characters of `S^L` sending `χ` to its coefficient at `ι`. -/
noncomputable def cocharacter (ι : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    Module.Dual ℤ (additiveCharacterGroup (torus L).obj.obj) :=
  universalCocharacter L ι ∘ₗ (characterEquiv L).toLinearMap

/-- **The weight** of `S^L`, as the functional on the geometric characters of `S^L` sending `χ` to
the common value of the sums `χ(φ) + χ(φ ∘ c)`. -/
noncomputable def cocharacterWeight :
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
theorem cocharacterWeight_apply (x : additiveCharacterGroup (torus L).obj.obj) :
    cocharacterWeight L x = weight L (characterEquiv L x) :=
  (rfl)

/-- The identification of the geometric characters of `S^L` is Galois equivariant. -/
@[simp]
theorem characterEquiv_smul (σ : Field.absoluteGaloisGroup ℚ)
    (x : additiveCharacterGroup (torus L).obj.obj) :
    characterEquiv L (σ • x) = (characterSubrep L).toRepresentation σ (characterEquiv L x) := by
  rw [← ofMulDistribMulAction_geometricCharacterGroup_apply_apply]
  exact Representation.IntertwiningMap.isIntertwining _ _ (geometricCharacterIso L).hom.hom σ x

/-- A complex conjugation of `ℚ^al` acts on the embeddings of a CM field as `conjEmbedding`. -/
theorem smul_eq_conjEmbedding {v : InfinitePlace ℚ} {τ : Field.absoluteGaloisGroup ℚ}
    (hτ : GaloisRep.IsComplexConjugation v τ) (ι : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    τ • ι = conjEmbedding L ι :=
  AlgHom.ext fun x ↦ by
    rw [Field.absoluteGaloisGroup.smul_algHom_apply, conjEmbedding_apply]
    exact NumberField.apply_eq_complexConj_of_isCMField
      (GaloisRep.isComplexConjugation_iff_mem_complexConjugations.1 hτ) (ι : L →+* _) x

/-- `homEquiv L T f` is the map induced by `f` on geometric characters, up to the identifications of
the two character lattices with groups of geometric characters. -/
private theorem homEquiv_eqToHom_apply {T : TorusCommHopfAlgCat ℚ} (f : T ⟶ torus L)
    (x : additiveCharacterGroup T.obj.obj) :
    homEquiv L T f ((eqToHom (characterLatticeFunctor_obj_obj T).symm).hom x) =
      characterEquiv L (additiveCharacterMap f.hom.hom x) := by
  have h : eqToHom (characterLatticeFunctor_obj_obj T).symm ≫
      (characterLatticeFunctor.map f).hom ≫ (characterLatticeIso L).hom.hom =
        geometricCharacterRepresentationMap f.hom.hom ≫ (geometricCharacterIso L).hom := by
    rw [characterLatticeFunctor_map_hom, geometricCharacterIso_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [homEquiv_apply, ← geometricCharacterRepresentationMap_hom_apply]
  exact congr(($h).hom x)

/-- The image of the universal cocharacter under `f`, computed on character lattices. -/
private theorem cocharacter_comp_additiveCharacterMap (ι₀ : L →ₐ[ℚ] AlgebraicClosure ℚ)
    {T : TorusCommHopfAlgCat ℚ} (f : T ⟶ torus L) :
    cocharacter L ι₀ ∘ₗ additiveCharacterMap f.hom.hom =
      transport (characterLatticeFunctor_obj_obj T)
        (universalCocharacter L ι₀ ∘ₗ (homEquiv L T f).toLinearMap) :=
  LinearMap.ext fun x ↦ congr(universalCocharacter L ι₀ $(homEquiv_eqToHom_apply f x)).symm

/-- The norm map `S^{L'} → S^L` along `i : L → L'` sends the universal cocharacter at `ι` to the one
at `ι ∘ i`. -/
theorem cocharacter_comp_additiveCharacterMap_normMap {L' : Type} [Field L'] [NumberField L']
    [IsCMField L'] (i : L →ₐ[ℚ] L') (ι : L' →ₐ[ℚ] AlgebraicClosure ℚ) :
    cocharacter L' ι ∘ₗ additiveCharacterMap (normMap L L' i).hom.hom =
      cocharacter L (ι.comp i) := by
  have h := universalCocharacter_comp_homEquiv_comp_normMap i ι (𝟙 (torus L))
  rw [Category.id_comp] at h
  rw [cocharacter_comp_additiveCharacterMap, h, ← cocharacter_comp_additiveCharacterMap]
  rw [ObjectProperty.FullSubcategory.id_hom, ObjectProperty.FullSubcategory.id_hom,
    additiveCharacterMap_id, LinearMap.comp_id]

/-- A homomorphism from the Serre torus to a torus is determined by the image of the universal
cocharacter. -/
theorem eq_of_cocharacter_comp_additiveCharacterMap_eq {T : TorusCommHopfAlgCat ℚ}
    {ι : L →ₐ[ℚ] AlgebraicClosure ℚ} {f g : T ⟶ torus L}
    (h : cocharacter L ι ∘ₗ additiveCharacterMap f.hom.hom =
      cocharacter L ι ∘ₗ additiveCharacterMap g.hom.hom) : f = g := by
  rw [cocharacter_comp_additiveCharacterMap, cocharacter_comp_additiveCharacterMap] at h
  exact (homEquiv L T).injective (eq_of_universalCocharacter_comp_eq _ ((transport _).injective h))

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
  let e : Module.Dual ℤ (characterLatticeFunctor.obj T).obj ≃
    Module.Dual ℤ (additiveCharacterGroup T.obj.obj) :=
      transport (characterLatticeFunctor_obj_obj T)
  obtain ⟨μ, rfl⟩ := e.surjective μ
  have he (σ ν) : characterDualRepresentation T.obj.obj σ (e ν) =
      e ((characterLatticeFunctor.obj T).obj.ρ.dual σ ν) := by
    rw [characterDualRepresentation_eq_dual]
    exact transport_dual _ σ ν
  have hadd (ν ν') : e ν + e ν' = e (ν + ν') := (transport_add _ ν ν').symm
  have hf (f : T ⟶ torus L) : cocharacter L ι₀ ∘ₗ additiveCharacterMap f.hom.hom =
    e (universalCocharacter L ι₀ ∘ₗ (homEquiv L T f).toLinearMap) :=
      cocharacter_comp_additiveCharacterMap ι₀ f
  simp only [he, hadd, e.apply_eq_iff_eq] at hstab hrel
  simp only [hf, e.apply_eq_iff_eq]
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
    cocharacter L ι + cocharacter L (conjEmbedding L ι) = cocharacterWeight L := by
  ext x
  rw [LinearMap.add_apply, cocharacter_apply, cocharacter_apply, cocharacterWeight_apply,
    coeff_add_coeff_conjEmbedding]

/-- The weight of `S^L` is defined over `ℚ`. -/
@[simp]
theorem characterDualRepresentation_cocharacterWeight (σ : Field.absoluteGaloisGroup ℚ) :
    characterDualRepresentation (torus L).obj.obj σ (cocharacterWeight L) =
      cocharacterWeight L := by
  obtain ⟨ι⟩ := (inferInstance : Nonempty (L →ₐ[ℚ] AlgebraicClosure ℚ))
  rw [← cocharacter_add_cocharacter_conjEmbedding ι, map_add,
    characterDualRepresentation_cocharacter, characterDualRepresentation_cocharacter,
    ← conjEmbedding_smul, cocharacter_add_cocharacter_conjEmbedding,
    cocharacter_add_cocharacter_conjEmbedding]

/-- The norm maps preserve the weights. -/
theorem cocharacterWeight_comp_additiveCharacterMap_normMap {L' : Type} [Field L'] [NumberField L']
    [IsCMField L'] (i : L →ₐ[ℚ] L') :
    cocharacterWeight L' ∘ₗ additiveCharacterMap (normMap L L' i).hom.hom =
      cocharacterWeight L := by
  obtain ⟨ι⟩ := (inferInstance : Nonempty (L' →ₐ[ℚ] AlgebraicClosure ℚ))
  rw [← cocharacter_add_cocharacter_conjEmbedding ι, LinearMap.add_comp,
    cocharacter_comp_additiveCharacterMap_normMap, cocharacter_comp_additiveCharacterMap_normMap,
    conjEmbedding_comp, cocharacter_add_cocharacter_conjEmbedding]

end TauCeti.SerreTorus
