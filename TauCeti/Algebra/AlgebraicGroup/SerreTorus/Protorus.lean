/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.DirectLimit
public import TauCeti.Algebra.AlgebraicGroup.SerreTorus.Cocharacter
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.FiniteGaloisCMIntermediateField
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Faithful
import TauCeti.FieldTheory.IntermediateField.Inclusion

/-!
# The Serre protorus

Let `ℚ^al` be an algebraic closure of `ℚ`. The finite Galois CM subfields `L` of `ℚ^al` form a
directed set, and for `L ⊆ L'` there is a norm map `S^{L'} → S^L` between the Serre tori. The
**Serre protorus** is the affine group `S = lim S^L`, whose coordinate Hopf algebra is the directed
colimit of the coordinate Hopf algebras of the `S^L`. As everywhere in this development, a
homomorphism of affine groups `G → H` is written as the morphism `O(H) ⟶ O(G)` of coordinate Hopf
algebras.

The geometric characters of `S` are the directed colimit of the lattices `X^*(S^L)`, so the
universal cocharacters `μ^L`, attached to the inclusions `L ⊆ ℚ^al`, define the **universal
cocharacter** `μ` of `S`, read as an integral functional on the geometric characters. In the same
way the weights of the `S^L` define the weight of `S`. It is fixed by the Galois group, and it
is equal to `σμ + τσμ` for every `σ ∈ Gal(ℚ^al/ℚ)` and every complex conjugation `τ`.

Every homomorphism from `S` to an affine group of finite type over `ℚ` factors through some `S^L`.
For `ℚ`-tori `T` this gives the universal property of `(S, μ)`: a cocharacter `μ_T` of `T` is the
image of `μ` under a homomorphism `S → T`, necessarily unique, if and only if
```
(σ - 1)(τ + 1) μ_T = 0 = (τ + 1)(σ - 1) μ_T   for all σ ∈ Gal(ℚ^al/ℚ).
```
The two relations imply that `στ μ_T = τσ μ_T` for all `σ`, and this weaker condition already forces
`μ_T` to be defined over a finite Galois CM field `L`, since the stabilizer of `μ_T` is open and
contains all products of two complex conjugations
(`TauCeti.NumberField.cmSubgroup_le_iff_forall_commutatorElement_mem`,
`TauCeti.NumberField.FiniteGaloisCMIntermediateField.exists_fixingSubgroup_le`). The universal
property of `S` thus follows from that of the `(S^L, μ^L)`.

## Main definitions

* `TauCeti.SerreProtorus.protorus`: the coordinate Hopf algebra of the Serre protorus `S`.
* `TauCeti.SerreProtorus.proj L`: the projection `S → S^L`.
* `TauCeti.SerreProtorus.protorusIso`: the coordinate Hopf algebra of `S` is the directed colimit of
  those of the `S^L`. Through it the results on directed colimits of Hopf algebras, for instance the
  description `DirectLimit.pointsMulEquiv` of the points, apply to `S`.
* `TauCeti.SerreProtorus.lift`: the homomorphism into `S` attached to a compatible family of
  homomorphisms into the `S^L`.
* `TauCeti.SerreProtorus.cocharacter` and `TauCeti.SerreProtorus.weightCocharacter`: the
  universal cocharacter and the weight of `S`.

## Main results

* `TauCeti.SerreProtorus.exists_additiveCharacterMap_proj_eq` and
  `TauCeti.SerreProtorus.additiveCharacterMap_proj_injective`: every geometric character of `S`
  comes from some `S^L`, and from at most one character of a given `S^L`.
* `TauCeti.SerreProtorus.exists_comp_proj_eq` and
  `TauCeti.SerreProtorus.exists_torusHom_comp_proj_eq`: a homomorphism from `S` to an affine group
  of finite type, or to a `ℚ`-torus, factors through some `S^L`.
* `TauCeti.SerreProtorus.proj_injective`: the projections `S → S^L` are injective on coordinate Hopf
  algebras, so that the factorization through a given `S^L` is unique
  (`TauCeti.SerreProtorus.mono_proj`).
* `characterDualRepresentation_cocharacter_add_characterDualRepresentation_eq_weightCocharacter`:
  `σμ + τσμ` is the weight.
* `TauCeti.SerreProtorus.exists_cocharacter_comp_additiveCharacterMap_iff` and
  `TauCeti.SerreProtorus.existsUnique_cocharacter_comp_additiveCharacterMap`: the universal property
  of `(S, μ)`.

## References

* J. S. Milne and K.-y. Shih, *Langlands's construction of the Taniyama group*, in *Hodge cycles,
  motives, and Shimura varieties*, Lecture Notes in Math. 900 (1982), §1, pp. 230–232.
* J. S. Milne, *Complex multiplication* (2006), Chapter I, §5, *The Serre group*.
-/

public section

open CategoryTheory NumberField TauCeti.CommHopfAlgCat TauCeti.NumberField

namespace TauCeti.SerreProtorus

open SerreTorus hiding cocharacter weightCocharacter lift

/-- The norm map `S^{L'} → S^L` for finite Galois CM subfields `L ⊆ L'` of `ℚ^al`. -/
noncomputable def levelMap (L L' : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ))
    (h : L ≤ L') :
    torus L.val ⟶ torus L'.val :=
  normMap L.val L'.val (IntermediateField.inclusion h)

/-- `levelMap` is the norm map along the inclusion `L ⊆ L'`. -/
theorem levelMap_eq_normMap {L L' : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)}
    (h : L ≤ L') :
    levelMap L L' h = normMap L.val L'.val (IntermediateField.inclusion h) :=
  (rfl)

/-- The norm map from `S^L` to itself is the identity. -/
@[simp]
theorem levelMap_self (L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)) :
    levelMap L L le_rfl = 𝟙 _ := by
  rw [levelMap, IntermediateField.inclusion_self, normMap_id]

/-- The norm maps `S^{L''} → S^{L'} → S^L` compose to the norm map `S^{L''} → S^L`. -/
@[reassoc (attr := simp)]
theorem levelMap_comp_levelMap {L L' L'' : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)}
    (h : L ≤ L') (h' : L' ≤ L'') :
    levelMap L L' h ≫ levelMap L' L'' h' = levelMap L L'' (h.trans h') := by
  rw [levelMap, levelMap, levelMap, ← normMap_comp, IntermediateField.inclusion_comp_inclusion]

/-- The norm map `S^{L'} → S^L` sends the universal cocharacter attached to `L' ⊆ ℚ^al` to the one
attached to `L ⊆ ℚ^al`. -/
@[simp]
theorem cocharacter_comp_additiveCharacterMap_levelMap
    {L L' : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)} (h : L ≤ L') :
    SerreTorus.cocharacter L'.val L'.embedding ∘ₗ additiveCharacterMap (levelMap L L' h).hom.hom =
      SerreTorus.cocharacter L.val L.embedding := by
  rw [levelMap_eq_normMap, cocharacter_comp_additiveCharacterMap_normMap,
    IntermediateField.val_comp_inclusion]

/-- On geometric characters, the norm map `S^{L'} → S^L` is `characterMap` along the inclusion
`L ⊆ L'`. -/
@[simp]
theorem characterEquiv_additiveCharacterMap_levelMap
    {L L' : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)} (h : L ≤ L')
    (x : additiveCharacterGroup (torus L.val).obj.obj) :
    characterEquiv L'.val (additiveCharacterMap (levelMap L L' h).hom.hom x) =
      characterMap L.val (IntermediateField.inclusion h) (characterEquiv L.val x) := by
  rw [levelMap_eq_normMap, characterEquiv_additiveCharacterMap_normMap]

/-- The norm map `S^{L'} → S^L` sends the weight of `S^{L'}` to that of `S^L`. -/
@[simp]
theorem weightCocharacter_comp_additiveCharacterMap_levelMap
    {L L' : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)} (h : L ≤ L') :
    SerreTorus.weightCocharacter L'.val ∘ₗ additiveCharacterMap (levelMap L L' h).hom.hom =
      SerreTorus.weightCocharacter L.val := by
  rw [levelMap_eq_normMap, weightCocharacter_comp_additiveCharacterMap_normMap]

/-- The coordinate Hopf algebras of the Serre tori form a directed system along the norm maps. -/
instance : DirectedSystem
    (fun L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ) ↦ (torus L.val).obj.obj)
    fun L L' h ↦ (levelMap L L' h).hom.hom.hom where
  map_self L x := by
    rw [levelMap_self, ObjectProperty.FullSubcategory.id_hom, ObjectProperty.FullSubcategory.id_hom,
      _root_.CommHopfAlgCat.id_apply]
  map_map L'' L' L h h' x := by
    rw [← levelMap_comp_levelMap h h', ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.comp_hom, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]

/-- **The Serre protorus** `S = lim S^L`, over the finite Galois CM subfields `L` of `ℚ^al`, as its
coordinate Hopf algebra. -/
noncomputable def protorus : _root_.CommHopfAlgCat.{0} ℚ :=
  .of ℚ (DirectLimit
    (fun L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ) ↦ (torus L.val).obj.obj)
    fun L L' h ↦ (levelMap L L' h).hom.hom.hom)

/-- The projection `S → S^L` from the Serre protorus to the Serre torus of `L`. -/
noncomputable def proj (L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)) :
    (torus L.val).obj.obj ⟶ protorus :=
  directLimitι (fun L L' h ↦ (levelMap L L' h).hom.hom.hom) L

/-- The coordinate Hopf algebra of the Serre protorus is the directed colimit of the coordinate Hopf
algebras of the Serre tori `S^L` along the norm maps. The bodies of `protorus` and `proj` are not
exposed, so outside this file the results on `DirectLimit` apply to them only through this
isomorphism. -/
noncomputable def protorusIso : protorus ≅
    .of ℚ (DirectLimit
      (fun L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ) ↦ (torus L.val).obj.obj)
      fun L L' h ↦ (levelMap L L' h).hom.hom.hom) :=
  Iso.refl _

/-- `protorusIso` identifies the projection `S → S^L` with the coprojection of the colimit. -/
@[reassoc (attr := simp)]
theorem proj_comp_protorusIso_hom (L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)) :
    proj L ≫ protorusIso.hom = directLimitι (fun L L' h ↦ (levelMap L L' h).hom.hom.hom) L :=
  Category.comp_id _

/-- The inverse of `protorusIso` identifies the coprojection of the colimit with the projection
`S → S^L`. -/
@[reassoc (attr := simp)]
theorem directLimitι_comp_protorusIso_inv
    (L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)) :
    directLimitι (fun L L' h ↦ (levelMap L L' h).hom.hom.hom) L ≫ protorusIso.inv = proj L := by
  rw [Iso.comp_inv_eq, proj_comp_protorusIso_hom]

/- `protorus` and `proj` are by definition the colimit and the coprojections of the directed system
of the `levelMap`s, so in this file, where their bodies are visible, the general results on inverse
limits of affine groups are applied to them directly. Other files use `protorusIso`. -/

/-- The projections from the Serre protorus are compatible with the norm maps. -/
@[reassoc (attr := simp)]
theorem levelMap_comp_proj {L L' : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)}
    (h : L ≤ L') :
    (levelMap L L' h).hom.hom ≫ proj L' = proj L :=
  ofHom_comp_directLimitι (fun L L' h ↦ (levelMap L L' h).hom.hom.hom) h

section Lift

variable {H : _root_.CommHopfAlgCat.{0} ℚ}

/-- Homomorphisms into the Serre protorus agree when their composites with all projections agree. -/
@[ext]
theorem hom_ext {φ ψ : protorus ⟶ H} (h : ∀ L, proj L ≫ φ = proj L ≫ ψ) : φ = ψ :=
  directLimit_hom_ext h

/-- The homomorphism into the Serre protorus attached to a compatible family of homomorphisms into
the Serre tori `S^L`. -/
noncomputable def lift
    (g : ∀ L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ), (torus L.val).obj.obj ⟶ H)
    (hg : ∀ L L' (h : L ≤ L'), (levelMap L L' h).hom.hom ≫ g L' = g L) : protorus ⟶ H :=
  directLimitDesc (fun L L' h ↦ (levelMap L L' h).hom.hom.hom) g hg

@[reassoc (attr := simp)]
theorem proj_lift
    (g : ∀ L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ), (torus L.val).obj.obj ⟶ H)
    (hg : ∀ L L' (h : L ≤ L'), (levelMap L L' h).hom.hom ≫ g L' = g L)
    (L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)) : proj L ≫ lift g hg = g L :=
  directLimitι_comp_directLimitDesc _ g hg L

end Lift

/-- **Finite-level factorization.** Every homomorphism from the Serre protorus to an affine group of
finite type over `ℚ`, for instance a torus or `GLₙ`, factors through some `S^L`. -/
theorem exists_comp_proj_eq {H : _root_.CommHopfAlgCat.{0} ℚ} [Algebra.FiniteType ℚ H]
    (φ : H ⟶ protorus) : ∃ L, ∃ f : H ⟶ (torus L.val).obj.obj, f ≫ proj L = φ :=
  have : Algebra.FinitePresentation ℚ H := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  exists_comp_directLimitι_eq φ

/-- **Finite-level factorization for tori.** Every homomorphism from the Serre protorus to a
`ℚ`-torus factors through a morphism of tori from some `S^L`. -/
theorem exists_torusHom_comp_proj_eq {T : TorusCommHopfAlgCat ℚ} (φ : T.obj.obj ⟶ protorus) :
    ∃ L, ∃ f : T ⟶ torus L.val, f.hom.hom ≫ proj L = φ := by
  have : Algebra.FiniteType ℚ T.obj.obj :=
    (finiteTypeCommHopfAlgProperty_iff _).1 T.obj.property
  obtain ⟨L, f, hf⟩ := exists_comp_proj_eq φ
  -- A morphism of the underlying Hopf algebras is a morphism of tori.
  exact ⟨L, ObjectProperty.homMk (ObjectProperty.homMk f), hf⟩

/-- Every geometric character of the Serre protorus comes from some `S^L`. -/
theorem exists_additiveCharacterMap_proj_eq (x : additiveCharacterGroup protorus) :
    ∃ L, ∃ y : additiveCharacterGroup (torus L.val).obj.obj,
      additiveCharacterMap (proj L) y = x :=
  exists_additiveCharacterMap_directLimitι_eq (fun L L' h ↦ (levelMap L L' h).hom.hom.hom) x

/-- The projection `S → S^L` is injective on geometric characters. -/
theorem additiveCharacterMap_proj_injective
    (L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)) :
    Function.Injective (additiveCharacterMap (proj L)) := by
  intro x y h
  obtain ⟨L', hL, h'⟩ := exists_additiveCharacterMap_eq_of_directLimitι_eq
    (fun L L' h ↦ (levelMap L L' h).hom.hom.hom) h
  rw [_root_.CommHopfAlgCat.ofHom_hom] at h'
  have h'' := congr(characterEquiv L'.val $h')
  rw [characterEquiv_additiveCharacterMap_levelMap,
    characterEquiv_additiveCharacterMap_levelMap] at h''
  exact (characterEquiv L.val).injective (characterMap_injective _ h'')

/-- The projection `S → S^L` is injective on coordinate Hopf algebras. -/
theorem proj_injective (L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)) :
    Function.Injective (proj L).hom := by
  refine (torusCommHopfAlgProperty.multiplicativeType ℚ (torus L.val).obj
    (torus L.val).property).hom_injective_of_geometricCharacterMap_injective fun x y h ↦ ?_
  refine Additive.ofMul.injective (additiveCharacterMap_proj_injective L ?_)
  exact Additive.toMul.injective (by simpa only [toMul_additiveCharacterMap, toMul_ofMul] using h)

/-- A homomorphism from `S^L` to an affine group is determined by its composite with the projection
`S → S^L`. In particular the factorizations of `exists_comp_proj_eq` and
`exists_torusHom_comp_proj_eq` are unique at every level at which they exist. -/
instance mono_proj (L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)) : Mono (proj L) :=
  ConcreteCategory.mono_of_injective _ (proj_injective L)

/-- **The universal cocharacter** of the Serre protorus, as a functional on its geometric
characters. On the characters of `S^L` it is the universal cocharacter attached to the inclusion
`L ⊆ ℚ^al`. -/
noncomputable def cocharacter : Module.Dual ℤ (additiveCharacterGroup protorus) :=
  additiveCharacterDirectLimitLift _ (fun L ↦ SerreTorus.cocharacter L.val L.embedding)
    fun _ _ h ↦ by
      rw [_root_.CommHopfAlgCat.ofHom_hom, cocharacter_comp_additiveCharacterMap_levelMap h]

/-- On the characters of `S^L`, the universal cocharacter of `S` is that of `S^L`. -/
@[simp]
theorem cocharacter_additiveCharacterMap_proj
    (L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ))
    (x : additiveCharacterGroup (torus L.val).obj.obj) :
    cocharacter (additiveCharacterMap (proj L) x) = SerreTorus.cocharacter L.val L.embedding x :=
  additiveCharacterDirectLimitLift_directLimitι (fun L L' h ↦ (levelMap L L' h).hom.hom.hom)
    _ _ L x

/-- The projection `S → S^L` sends the universal cocharacter to the universal cocharacter `μ^L`. -/
@[simp]
theorem cocharacter_comp_additiveCharacterMap_proj
    (L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)) :
    cocharacter ∘ₗ additiveCharacterMap (proj L) = SerreTorus.cocharacter L.val L.embedding :=
  LinearMap.ext (cocharacter_additiveCharacterMap_proj L)

/-- **The weight** of the Serre protorus, as a functional on its geometric characters. On the
characters of `S^L` it is the weight of `S^L`. -/
noncomputable def weightCocharacter : Module.Dual ℤ (additiveCharacterGroup protorus) :=
  additiveCharacterDirectLimitLift _ (fun L ↦ SerreTorus.weightCocharacter L.val) fun _ _ h ↦ by
    rw [_root_.CommHopfAlgCat.ofHom_hom, weightCocharacter_comp_additiveCharacterMap_levelMap h]

/-- On the characters of `S^L`, the weight of `S` is that of `S^L`. -/
@[simp]
theorem weightCocharacter_additiveCharacterMap_proj
    (L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ))
    (x : additiveCharacterGroup (torus L.val).obj.obj) :
    weightCocharacter (additiveCharacterMap (proj L) x) = SerreTorus.weightCocharacter L.val x :=
  additiveCharacterDirectLimitLift_directLimitι (fun L L' h ↦ (levelMap L L' h).hom.hom.hom)
    _ _ L x

/-- The projection `S → S^L` sends the weight of `S` to the weight of `S^L`. -/
@[simp]
theorem weightCocharacter_comp_additiveCharacterMap_proj
    (L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)) :
    weightCocharacter ∘ₗ additiveCharacterMap (proj L) = SerreTorus.weightCocharacter L.val :=
  LinearMap.ext (weightCocharacter_additiveCharacterMap_proj L)

/-- Two functionals on the geometric characters of the Serre protorus agree when they agree on the
characters of every `S^L`. -/
@[ext]
theorem dual_ext {μ ν : Module.Dual ℤ (additiveCharacterGroup protorus)}
    (h : ∀ L, μ ∘ₗ additiveCharacterMap (proj L) = ν ∘ₗ additiveCharacterMap (proj L)) : μ = ν :=
  additiveCharacter_directLimit_hom_ext h

/-- The weight of the Serre protorus is defined over `ℚ`. -/
@[simp]
theorem characterDualRepresentation_weightCocharacter (σ : Field.absoluteGaloisGroup ℚ) :
    characterDualRepresentation protorus σ weightCocharacter = weightCocharacter :=
  dual_ext fun L ↦ by
    rw [← characterDualRepresentation_comp_additiveCharacterMap,
      weightCocharacter_comp_additiveCharacterMap_proj,
      SerreTorus.characterDualRepresentation_weightCocharacter]

/-- On the characters of `S^L`, the conjugate of the universal cocharacter by `σ` is the universal
cocharacter of `S^L` attached to the restriction of `σ` to `L`. -/
@[simp]
theorem characterDualRepresentation_cocharacter_comp_additiveCharacterMap_proj
    (σ : Field.absoluteGaloisGroup ℚ) (L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ)) :
    characterDualRepresentation protorus σ cocharacter ∘ₗ additiveCharacterMap (proj L) =
      SerreTorus.cocharacter L.val (σ • L.embedding) := by
  rw [← characterDualRepresentation_comp_additiveCharacterMap,
    cocharacter_comp_additiveCharacterMap_proj, characterDualRepresentation_cocharacter]

variable {v : InfinitePlace ℚ} {τ : Field.absoluteGaloisGroup ℚ}

/-- **The weight relation.** Every Galois conjugate of the universal cocharacter and its complex
conjugate add up to the weight. -/
theorem characterDualRepresentation_cocharacter_add_characterDualRepresentation_eq_weightCocharacter
    (hτ : GaloisRep.IsComplexConjugation v τ)
    (σ : Field.absoluteGaloisGroup ℚ) :
    characterDualRepresentation protorus σ cocharacter +
      characterDualRepresentation protorus τ (characterDualRepresentation protorus σ cocharacter) =
        weightCocharacter :=
  dual_ext fun L ↦ by
    rw [LinearMap.add_comp, ← characterDualRepresentation_comp_additiveCharacterMap _ τ,
      characterDualRepresentation_cocharacter_comp_additiveCharacterMap_proj,
      characterDualRepresentation_cocharacter, smul_eq_conjEmbedding hτ,
      cocharacter_add_cocharacter_conjEmbedding,
      weightCocharacter_comp_additiveCharacterMap_proj]

/-- Let `τ` be a complex conjugation. A cocharacter `μ` of a `ℚ`-torus with `στ μ = τσ μ` for all
`σ` is defined over some finite Galois CM field `L`: it is fixed by every `σ` that fixes `L`. -/
private theorem exists_characterDualRepresentation_eq_of_smul_embedding_eq
    {T : TorusCommHopfAlgCat ℚ} (hτ : GaloisRep.IsComplexConjugation v τ)
    {μ : Module.Dual ℤ (additiveCharacterGroup T.obj.obj)}
    (hcomm : ∀ σ, characterDualRepresentation T.obj.obj σ
      (characterDualRepresentation T.obj.obj τ μ) =
        characterDualRepresentation T.obj.obj τ (characterDualRepresentation T.obj.obj σ μ)) :
    ∃ L : FiniteGaloisCMIntermediateField (AlgebraicClosure ℚ), ∀ σ : Field.absoluteGaloisGroup ℚ,
      σ • L.embedding = L.embedding → characterDualRepresentation T.obj.obj σ μ = μ := by
  -- `Field.absoluteGaloisGroup ℚ` is by definition `Gal(ℚ^al/ℚ)`; work with the latter.
  let ρ : Representation ℤ Gal(AlgebraicClosure ℚ/ℚ)
    (Module.Dual ℤ (additiveCharacterGroup T.obj.obj)) := characterDualRepresentation T.obj.obj
  let t : Gal(AlgebraicClosure ℚ/ℚ) := τ
  have ht : t ∈ complexConjugations (AlgebraicClosure ℚ) :=
    GaloisRep.isComplexConjugation_iff_mem_complexConjugations.1 hτ
  have ht2 : t * t = 1 := mul_self_eq_one_of_mem_complexConjugations ht
  have hρt : ρ t (ρ t μ) = μ := by
    rw [← mul_apply_eq_comp, ← map_mul, ht2, map_one, one_apply_eq_self]
  replace hcomm (σ) : ρ σ (ρ t μ) = ρ t (ρ σ μ) := hcomm σ
  -- The stabilizer of `μ` contains the products of two complex conjugations, since `τ` commutes
  -- with the Galois group on `μ`.
  have hcm : cmSubgroup (AlgebraicClosure ℚ) ≤ ρ.stabilizer μ := by
    refine (cmSubgroup_le_iff_forall_commutatorElement_mem ht).2 fun σ ↦
      Representation.mem_stabilizer.2 ?_
    simp only [commutatorElement_def, inv_eq_of_mul_eq_one_left ht2, map_mul, mul_apply_eq_comp]
    rw [← hcomm, Representation.self_inv_apply, hρt]
  obtain ⟨L, hL⟩ := FiniteGaloisCMIntermediateField.exists_fixingSubgroup_le
    (isOpen_stabilizer_characterDualRepresentation T.obj.obj μ) hcm
  refine ⟨L, fun σ hσ ↦ Representation.mem_stabilizer.1
    (hL <| (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx ↦ ?_)⟩
  have h := congr($hσ ⟨x, hx⟩)
  rwa [Field.absoluteGaloisGroup.smul_algHom_apply, IntermediateField.coe_val] at h

/-- **The cocharacters coming from the Serre protorus.** Let `τ` be a complex conjugation. A
cocharacter `μ` of a `ℚ`-torus `T` is the image of the universal cocharacter under a homomorphism
`S → T` if and only if `(σ - 1)(τ + 1) μ = 0` and `(τ + 1)(σ - 1) μ = 0` for all `σ`. -/
theorem exists_cocharacter_comp_additiveCharacterMap_iff (T : TorusCommHopfAlgCat ℚ)
    (hτ : GaloisRep.IsComplexConjugation v τ)
    (μ : Module.Dual ℤ (additiveCharacterGroup T.obj.obj)) :
    (∃ φ : T.obj.obj ⟶ protorus, cocharacter ∘ₗ additiveCharacterMap φ = μ) ↔
      ∀ σ, characterDualRepresentation T.obj.obj σ
        (μ + characterDualRepresentation T.obj.obj τ μ) =
          μ + characterDualRepresentation T.obj.obj τ μ ∧
        characterDualRepresentation T.obj.obj σ μ +
          characterDualRepresentation T.obj.obj τ (characterDualRepresentation T.obj.obj σ μ) =
            μ + characterDualRepresentation T.obj.obj τ μ := by
  constructor
  · rintro ⟨φ, rfl⟩ σ
    have h (σ) :=
      characterDualRepresentation_cocharacter_add_characterDualRepresentation_eq_weightCocharacter
        hτ σ
    have h1 := h 1
    rw [map_one, one_apply_eq_self] at h1
    simp only [characterDualRepresentation_comp_additiveCharacterMap, ← LinearMap.add_comp, h, h1,
      characterDualRepresentation_weightCocharacter, and_self]
  · intro h
    have hcomm (σ) : characterDualRepresentation T.obj.obj σ
        (characterDualRepresentation T.obj.obj τ μ) =
          characterDualRepresentation T.obj.obj τ (characterDualRepresentation T.obj.obj σ μ) := by
      have := (h σ).1.trans (h σ).2.symm
      rwa [map_add, add_right_inj] at this
    obtain ⟨L, hstab⟩ :=
      exists_characterDualRepresentation_eq_of_smul_embedding_eq hτ hcomm
    obtain ⟨f, hf, -⟩ := existsUnique_cocharacter_comp_additiveCharacterMap T
      (smul_eq_conjEmbedding hτ L.embedding) hstab fun σ ↦ (h σ).1
    exact ⟨f.hom.hom ≫ proj L, by
      rw [additiveCharacterMap_comp, ← LinearMap.comp_assoc,
        cocharacter_comp_additiveCharacterMap_proj, hf]⟩

/-- A homomorphism from the Serre protorus to a `ℚ`-torus is determined by the image of the
universal cocharacter. -/
theorem eq_of_cocharacter_comp_additiveCharacterMap_eq {T : TorusCommHopfAlgCat ℚ}
    {φ ψ : T.obj.obj ⟶ protorus}
    (h : cocharacter ∘ₗ additiveCharacterMap φ = cocharacter ∘ₗ additiveCharacterMap ψ) :
    φ = ψ := by
  obtain ⟨L₁, f₁, rfl⟩ := exists_torusHom_comp_proj_eq φ
  obtain ⟨L₂, f₂, rfl⟩ := exists_torusHom_comp_proj_eq ψ
  obtain ⟨L, h₁, h₂⟩ := exists_ge_ge L₁ L₂
  -- Move both factorizations to a common level.
  rw [← levelMap_comp_proj h₁, ← levelMap_comp_proj h₂] at h ⊢
  have hf : f₁ ≫ levelMap L₁ L h₁ = f₂ ≫ levelMap L₂ L h₂ := by
    refine SerreTorus.eq_of_cocharacter_comp_additiveCharacterMap_eq (ι := L.embedding) ?_
    simp only [← Category.assoc, additiveCharacterMap_comp _ (proj L), ← LinearMap.comp_assoc,
      cocharacter_comp_additiveCharacterMap_proj] at h
    simpa only [ObjectProperty.FullSubcategory.comp_hom] using h
  simpa only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc] using
    congr(($hf).hom.hom ≫ proj L)

/-- **The universal property of the Serre protorus.** Let `τ` be a complex conjugation. A
cocharacter `μ` of a `ℚ`-torus `T` with `(σ - 1)(τ + 1) μ = 0 = (τ + 1)(σ - 1) μ` for all `σ` is the
image of the universal cocharacter under a unique homomorphism `S → T`. -/
theorem existsUnique_cocharacter_comp_additiveCharacterMap (T : TorusCommHopfAlgCat ℚ)
    (hτ : GaloisRep.IsComplexConjugation v τ)
    {μ : Module.Dual ℤ (additiveCharacterGroup T.obj.obj)}
    (h : ∀ σ, characterDualRepresentation T.obj.obj σ
        (μ + characterDualRepresentation T.obj.obj τ μ) =
          μ + characterDualRepresentation T.obj.obj τ μ ∧
        characterDualRepresentation T.obj.obj σ μ +
          characterDualRepresentation T.obj.obj τ (characterDualRepresentation T.obj.obj σ μ) =
            μ + characterDualRepresentation T.obj.obj τ μ) :
    ∃! φ : T.obj.obj ⟶ protorus, cocharacter ∘ₗ additiveCharacterMap φ = μ := by
  obtain ⟨φ, hφ⟩ := (exists_cocharacter_comp_additiveCharacterMap_iff T hτ μ).2 h
  exact ⟨φ, hφ, fun ψ hψ ↦ eq_of_cocharacter_comp_additiveCharacterMap_eq (hψ.trans hφ.symm)⟩

end TauCeti.SerreProtorus
