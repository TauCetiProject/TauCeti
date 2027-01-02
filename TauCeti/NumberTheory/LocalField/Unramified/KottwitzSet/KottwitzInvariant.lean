/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.ZExtension.KottwitzHom
public import TauCeti.NumberTheory.LocalField.Unramified.Torus.KottwitzHom
import TauCeti.FieldTheory.Galois.Compositum

/-!
# The Kottwitz invariant of a reductive group over a local field

Let `G` be a reductive group over a nonarchimedean local field `E`, with a z-extension
`1 → Z → Gt → G → 1` such that the abelianization `Gt^ab` of `Gt` splits over the finite normal
extension `M` of `E`, and let `π₁(G) = X_*(Gt^ab) / X_*(Z)` be the algebraic fundamental
group of `G`. Let `L` be a finite Galois extension of `Breve E`, the completion of the maximal
unramified extension of `E`, that contains `M`. If `M` is a finite Galois extension of `E`, such an
`L` exists by `TauCeti.MaxUnramifiedCompletion.exists_isGalois_algEquiv_frobenius`. In
characteristic zero, `Gt^ab` splits over some finite Galois extension of `E` by
`TauCeti.IsZExtension.exists_finiteGalois_splitsOver`.

This file defines the **Kottwitz invariant** `κ_G : B(G) → π₁(G)_{Gal(M/E)}` on the set of
Frobenius-twisted conjugacy classes in `G(Breve E)`. It is the case of
`TauCeti.IsZExtension.kottwitzInvariant` for the normalized valuation and the Frobenius of
`Breve E`, where the norms from `L` are surjective. It is compared with Kottwitz's isomorphism
`B(T) ≃ X_*(T)_{Gal(M/E)}` for tori, `TauCeti.MaxUnramifiedCompletion.torusNormKottwitzMulEquiv`.

## Main definitions

* `TauCeti.IsZExtension.kottwitzSetInvariant`: the map `κ_G : B(G) → π₁(G)_{Gal(M/E)}`.

## Main results

* `TauCeti.IsZExtension.kottwitzSetInvariant_mapDomain_cover`: on the image of `B(Gt)`, which is
  all of `B(G)`, the map `κ_G` is induced by the isomorphism for the torus `Gt^ab`.
* `TauCeti.IsZExtension.torusNormKottwitzMulEquiv_mapDomain`: for a homomorphism from `G` to a
  torus `S`, the map `κ_G` and the isomorphism for `S` are compatible.
* `TauCeti.IsZExtension.kottwitzSetInvariant_mapDomain`: naturality for morphisms of z-extensions.
* `TauCeti.IsZExtension.kottwitzSetInvariant_bijective_of_isCocomm`: `κ_G` is bijective if `Gt` is a
  torus, and then `G` is one.
* `TauCeti.IsZExtension.kottwitzSetInvariant_eq_of_tower`: independence of `L`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  255–339, §§4 and 7.
-/

public section

open CategoryTheory Function IntermediateField Representation ValuativeRel WithConv
open TauCeti.MultiplicativeType TauCeti.MaxUnramifiedCompletion

namespace TauCeti.IsZExtension

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
  {M L : Type u} [Field M] [Algebra E M] [Normal E M]
  [Field L] [Algebra E L] [Algebra (Breve E) L] [IsScalarTower E (Breve E) L]
  [FiniteDimensional (Breve E) L] [IsGalois (Breve E) L] [Algebra M L] [IsScalarTower E M L]
  {G Gt G' Gt' : FiniteTypeCommHopfAlgCat.{u, u} E} {f : G ⟶ Gt} {f' : G' ⟶ Gt'}
  (h : IsZExtension f) (hab : SplitsOver E M h.coverAbelianization)

variable (L) in
/-- **The Kottwitz invariant of a reductive group** `G` over a nonarchimedean local field `E`: the
map from `B(G)` to the coinvariants of `Gal(M/E)` on the algebraic fundamental group
`π₁(G) = X_*(Gt^ab) / X_*(Z)` which sends the class of `b` to the image of `κ_G(b)`, for the
homomorphism `κ_G` on `G(Breve E)` defined by the normalized valuation. -/
noncomputable def kottwitzSetInvariant :
    KottwitzSet E G.obj → Multiplicative (h.fundamentalGroupRepresentation M).Coinvariants :=
  h.kottwitzInvariant hab
    (fun F ↦ norm_surjective_of_isAlgClosed_residueField_of_tower 𝒪[Breve E] (Breve E) F L)
    normalizedValuation_comp_frobenius

/-- The Kottwitz invariant of the class of `b` is the image of `κ_G(b)`. -/
@[simp]
theorem kottwitzSetInvariant_mk (b : WithConv (G.obj →ₐ[E] Breve E)) :
    h.kottwitzSetInvariant L hab (.mk _ b) =
      .ofAdd (Coinvariants.compMap (h.fundamentalGroupRepresentation M)
        (restrictRestrictAlgEquivMapHom E M (Breve E) L) rfl (h.kottwitzHom hab
          (fun F ↦ norm_surjective_of_isAlgClosed_residueField_of_tower 𝒪[Breve E] (Breve E) F L)
          (valuation (Breve E)).normalizedValuation b).toAdd) :=
  h.kottwitzInvariant_mk hab _ _ b

/-- The Kottwitz invariant of the class of `1` is trivial. -/
theorem kottwitzSetInvariant_mk_one :
    h.kottwitzSetInvariant L hab (.mk _ (1 : WithConv (G.obj →ₐ[E] Breve E))) = 1 := by
  rw [kottwitzSetInvariant_mk, map_one, toAdd_one, map_zero, ofAdd_zero]

/-- **Naturality of the Kottwitz invariant** for morphisms of z-extensions. -/
theorem kottwitzSetInvariant_mapDomain (h' : IsZExtension f')
    (hab' : SplitsOver E M h'.coverAbelianization)
    {p : G' ⟶ G} {q : Gt' ⟶ Gt} (w : f' ≫ q = p ≫ f) (c : KottwitzSet E G.obj) :
    h'.kottwitzSetInvariant L hab'
        (AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E) p.hom.hom c) =
      .ofAdd (Coinvariants.map _ _ (h.fundamentalGroupMap M h' w)
        (h.kottwitzSetInvariant L hab c).toAdd) :=
  h.kottwitzInvariant_mapDomain hab _ _ h' hab' w c

/-- The Kottwitz invariant does not change if the auxiliary extension `L` of `Breve E` is replaced
by a larger one. -/
theorem kottwitzSetInvariant_eq_of_tower {L' : Type u} [Field L'] [Algebra E L']
    [Algebra (Breve E) L'] [IsScalarTower E (Breve E) L'] [FiniteDimensional (Breve E) L']
    [IsGalois (Breve E) L'] [Algebra M L'] [IsScalarTower E M L'] [Algebra L L']
    [IsScalarTower (Breve E) L L'] [IsScalarTower M L L'] :
    h.kottwitzSetInvariant L' hab = h.kottwitzSetInvariant L hab :=
  h.kottwitzInvariant_eq_of_tower hab _ _ _

/-- **Surjectivity of the Kottwitz invariant** if every point of `Gt^ab(Breve E)` lifts to
`Gt(Breve E)`. -/
theorem kottwitzSetInvariant_surjective
    (hs : Surjective (BialgHom.mapDomain (A := Breve E) h.coverAbelianizationι.hom)) :
    Surjective (h.kottwitzSetInvariant L hab) :=
  h.kottwitzInvariant_surjective hab _ <|
    h.kottwitzHom_surjective hab _ (Valuation.normalizedValuation_surjective _) hs

section Torus

variable [FiniteDimensional E M]
  (hφ : ∃ φ : L ≃ₐ[E] L, ∀ x, φ (algebraMap (Breve E) L x) = algebraMap (Breve E) L (frobenius E x))

/-- **The Kottwitz invariant comes from the abelianization of `Gt`.** At the image in `B(G)` of a
class `c` of `B(Gt)`, the value of `κ_G` is the image of the value of Kottwitz's isomorphism for the
torus `Gt^ab` at the image of `c` in `B(Gt^ab)`. The map `B(Gt) → B(G)` is surjective by
`AlgHom.TwistedConjClasses.mapDomain_surjective`, so this determines `κ_G`. -/
theorem kottwitzSetInvariant_mapDomain_cover (c : KottwitzSet E Gt.obj) :
    h.kottwitzSetInvariant L hab
        (AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E) f.hom.hom c) =
      .ofAdd (Coinvariants.map _ _ (h.kernelCocharacterMap M).range.mkQ
        (torusNormKottwitzMulEquiv hab hφ (AlgHom.TwistedConjClasses.mapDomain
          (frobenius E : Breve E →ₐ[E] Breve E) h.coverAbelianizationι.hom c)).toAdd) := by
  obtain ⟨g, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, AlgHom.TwistedConjClasses.mapDomain_mk,
    torusNormKottwitzMulEquiv_mk, kottwitzSetInvariant_mk, kottwitzHom_mapDomain_cover,
    toAdd_ofAdd, toAdd_ofAdd, torusKottwitzHom_def]
  exact congrArg _ (LinearMap.congr_fun (Coinvariants.compMap_comp_map _ _ _ _ rfl
    (congrFun (IntertwiningMap.coe_res _ _))) _)

/-- **Compatibility with homomorphisms to tori.** For a homomorphism `s` from `G` to a torus `S`
that splits over `M`, Kottwitz's isomorphism for `B(S)` and the invariant `κ_G` carry the map
`B(G) → B(S)` to the map induced by `π₁(G) → X_*(S)`. -/
theorem torusNormKottwitzMulEquiv_mapDomain {S : CommHopfAlgCat.{u} E}
    [Coalgebra.IsCocomm E S] [Group.FG (CharacterGroup E M S)]
    [IsMulTorsionFree (CharacterGroup E M S)] (hS : SplitsOver E M S) (s : S ⟶ G.obj)
    (c : KottwitzSet E G.obj) :
    torusNormKottwitzMulEquiv hS hφ
        (AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E) s.hom c) =
      .ofAdd (Coinvariants.map _ _ (h.fundamentalGroupToCocharacter M s)
        (h.kottwitzSetInvariant L hab c).toAdd) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, torusNormKottwitzMulEquiv_mk, torusKottwitzHom_def,
    h.multiplicativeTypeKottwitzHom_mapDomain hab, kottwitzSetInvariant_mk, toAdd_ofAdd,
    toAdd_ofAdd]
  exact congrArg _ (LinearMap.congr_fun (Coinvariants.compMap_comp_map _ _ _ _ rfl
    (congrFun (IntertwiningMap.coe_res _ _))) _)

/-- **The Kottwitz invariant of a torus is bijective.** If `Gt` is commutative, so that `G` and `Gt`
are tori, then `κ_G` is a bijection from `B(G)` to `π₁(G)_{Gal(M/E)}`. Under the isomorphism
`π₁(G) ≃ X_*(G)` it is Kottwitz's isomorphism for the torus `G`. -/
theorem kottwitzSetInvariant_bijective_of_isCocomm [Coalgebra.IsCocomm E Gt.obj] :
    Bijective (h.kottwitzSetInvariant L hab) := by
  -- The Frobenius extends to a Galois extension of `Breve E` inside `L` that contains `M`.
  obtain ⟨F, _, _, _, _, hφ⟩ := (MaxUnramifiedCompletion.frobenius E)
    |>.exists_intermediateField_algEquiv_apply_algebraMap (H := M) (L := L)
  rw [h.kottwitzSetInvariant_eq_of_tower (L := F) hab]
  -- As `Gt` is commutative, it is a closed subgroup of `Gt^ab`, and `G` is a quotient of `Gt`.
  have hι : Surjective h.coverAbelianizationι.hom := fun x ↦
    ⟨(h.liftCoverAbelianization (𝟙 Gt.obj)).hom x, ConcreteCategory.congr_hom
      (h.liftCoverAbelianization_comp_coverAbelianizationι (𝟙 Gt.obj)) x⟩
  have hG : SplitsOver E M G.obj :=
    (hab.of_surjective _ hι).of_injective f.hom.hom h.faithfullyFlat.injective
  have : Coalgebra.IsCocomm E G.obj := hG.isCocomm
  have : IsMulTorsionFree (CharacterGroup E M G.obj) :=
    G.obj.isMulTorsionFree_characterGroup (geometricallyReducedCommHopfAlgProperty_of_smooth E G.obj
      ((smoothCommHopfAlgProperty_iff _).2 h.reductive_base.smooth))
      h.reductive_base.geometricallyConnected M
  have hmap := (h.fundamentalGroupToCocharacter M (𝟙 G.obj)).coinvariantsMap_bijective
    (h.fundamentalGroupToCocharacter_id_bijective M hab)
  have hc (c : KottwitzSet E G.obj) : torusNormKottwitzMulEquiv hG hφ c =
      .ofAdd (Coinvariants.map _ _ (h.fundamentalGroupToCocharacter M (𝟙 G.obj))
        (h.kottwitzSetInvariant F hab c).toAdd) := by
    simpa using h.torusNormKottwitzMulEquiv_mapDomain hab hφ hG (𝟙 G.obj) c
  refine ⟨fun c c' hcc' ↦ (torusNormKottwitzMulEquiv hG hφ).injective (by rw [hc, hc, hcc']),
    fun x ↦ ?_⟩
  obtain ⟨c, hx⟩ := (torusNormKottwitzMulEquiv hG hφ).surjective (.ofAdd (Coinvariants.map _ _
    (h.fundamentalGroupToCocharacter M (𝟙 G.obj)) x.toAdd))
  exact ⟨c, Multiplicative.toAdd.injective
    (hmap.injective (Multiplicative.ofAdd.injective ((hc c).symm.trans hx)))⟩

end Torus

end TauCeti.IsZExtension
