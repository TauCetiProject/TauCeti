/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.KottwitzHom
public import TauCeti.Algebra.AlgebraicGroup.Reductive.ZExtension.FundamentalGroup
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.FieldTheory.Galois.Compositum
import TauCeti.RepresentationTheory.Coinvariants.Galois
import TauCeti.RingTheory.Norm.Equiv

/-!
# The Kottwitz homomorphism of a reductive group

Let `1 → Z → Gt → G → 1` be a z-extension of a reductive group `G` over a field `k`, such that the
abelianization `Gt^ab` of `Gt` splits over the normal extension `M` of `k`, and let
`π₁(G) = X_*(Gt^ab) / X_*(Z)` be the algebraic fundamental group of `G`
(`TauCeti.IsZExtension.FundamentalGroup`). Let `K` be a field extension of `k` with a homomorphism
`o : Kˣ → ℤ`, for instance the normalized valuation of a discretely valued field, and let `L` be a
finite Galois extension of `K` that contains `M`, such that the norms from `L` to the intermediate
fields of `L / K` are surjective.

This file constructs Kottwitz's homomorphism `κ_G : G(K) → π₁(G)_{Gal(L/K)}` from the Kottwitz
homomorphisms of the groups `Gt^ab` and `Z`, which are tori. The map `Gt(K) → G(K)` is surjective
because `Z` is an induced torus, and `κ_G` sends the image of `g` to the class of `κ(g^ab)`, where
`g^ab` is the image of `g` in `Gt^ab(K)`. This is well defined: two lifts of a point of `G(K)`
differ by a point of `Z(K)`, whose Kottwitz invariant lies in the image of `X_*(Z)`.

Let `σ` be an automorphism of `K` over `k` which preserves `o`, for instance the Frobenius of the
completed maximal unramified extension `K` of a local field `k`. Followed by the projection to
`π₁(G)_{Gal(M/k)}`, the homomorphism `κ_G` is constant on `σ`-conjugacy classes, and it gives the
Kottwitz invariant on the set of `σ`-conjugacy classes in `G(K)`.

The target and the map depend on the z-extension through the cokernel `π₁(G)`; they are functorial
for morphisms of z-extensions. Surjectivity of `κ_G` is reduced here to that of
`Gt(K) → Gt^ab(K)`.

## Main definitions

* `TauCeti.IsZExtension.kottwitzHom`: the homomorphism `κ_G : G(K) → π₁(G)_{Gal(L/K)}`.
* `TauCeti.IsZExtension.kottwitzInvariant`: the induced map from the `σ`-conjugacy classes in `G(K)`
  to `π₁(G)_{Gal(M/k)}`.

## Main results

* `TauCeti.IsZExtension.kottwitzHom_mapDomain_cover`: the value of `κ_G` at the image of a point of
  `Gt(K)`. By `TauCeti.IsZExtension.eq_kottwitzHom` this determines `κ_G`.
* `TauCeti.IsZExtension.kottwitzHom_mapDomain`,
  `TauCeti.IsZExtension.kottwitzInvariant_mapDomain`: naturality for morphisms of z-extensions.
* `TauCeti.IsZExtension.multiplicativeTypeKottwitzHom_mapDomain`: for a homomorphism from `G` to a
  torus `S`, the homomorphisms `κ_G` and `κ_S` are compatible. In particular this computes `κ_G` if
  `G` is a torus.
* `TauCeti.IsZExtension.kottwitzHom_mapValue`: compatibility with `σ`.
* `TauCeti.IsZExtension.kottwitzHom_surjective`: `κ_G` is surjective if `o` and `Gt(K) → Gt^ab(K)`
  are.
* `TauCeti.IsZExtension.compMap_kottwitzHom_of_tower`,
  `TauCeti.IsZExtension.kottwitzInvariant_eq_of_tower`: independence of the auxiliary field `L`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  255–339, §7.
* G. Pappas, M. Rapoport, *Twisted loop groups and their affine flag varieties*, Adv. Math. 219
  (2008), 118–198, §2.a.2. The proof that `κ_G` is well defined follows the reduction to tori given
  there.
-/

public section

open CategoryTheory Function IntermediateField Representation WithConv
open TauCeti.MultiplicativeType

namespace TauCeti.IsZExtension

universe u

variable {k M L : Type u} {K : Type*} [Field k] [Field K] [Field M] [Field L] [Algebra k K]
  [Algebra k M] [Algebra k L] [Algebra K L] [Algebra M L] [IsScalarTower k K L]
  [IsScalarTower k M L] [Normal k M] [FiniteDimensional K L] [IsGalois K L]
  {G Gt G' Gt' : FiniteTypeCommHopfAlgCat.{u, u} k} {f : G ⟶ Gt} {f' : G' ⟶ Gt'}
  (h : IsZExtension f) (hab : SplitsOver k M h.coverAbelianization)
  (hN : ∀ F : IntermediateField K L, Surjective (Algebra.norm F : L → F))
  (o : Kˣ →* Multiplicative ℤ)

/-- The homomorphism `Gt(K) → π₁(G)_{Gal(L/K)}` which sends `g` to the class of the value of the
Kottwitz homomorphism of `Gt^ab` at the image of `g`. It descends to `kottwitzHom`. -/
private noncomputable def coverKottwitzHom :
    WithConv (Gt.obj →ₐ[k] K) →* Multiplicative (Representation.Coinvariants
      ((h.fundamentalGroupRepresentation M).comp (restrictRestrictAlgEquivMapHom k M K L))) :=
  (Coinvariants.map _ _ ((h.kernelCocharacterMap M).range.mkQ.res
    (restrictRestrictAlgEquivMapHom k M K L))).toAddMonoidHom.toMultiplicative.comp
      ((MultiplicativeType.kottwitzHom hab hN o).comp
        (BialgHom.mapDomain h.coverAbelianizationι.hom))

private theorem coverKottwitzHom_apply (g : WithConv (Gt.obj →ₐ[k] K)) :
    h.coverKottwitzHom hab hN o g = .ofAdd (Coinvariants.map _ _
      ((h.kernelCocharacterMap M).range.mkQ.res (restrictRestrictAlgEquivMapHom k M K L))
      (MultiplicativeType.kottwitzHom hab hN o
        (BialgHom.mapDomain h.coverAbelianizationι.hom g)).toAdd) :=
  rfl

/-- The homomorphism `coverKottwitzHom` is trivial on the image of `Z(K)`. -/
private theorem ker_mapDomain_le_ker_coverKottwitzHom :
    (BialgHom.mapDomain f.hom.hom : WithConv (Gt.obj →ₐ[k] K) →* _).ker ≤
      (h.coverKottwitzHom hab hN o).ker := by
  intro g hg
  -- `g` is the image of a point `z` of the kernel `Z`.
  obtain ⟨z, rfl⟩ : ∃ z, BialgHom.mapDomain h.kernelι.hom z = g :=
    (h.isShortExact.ker_mapPointsFunctor_app_eq_range (.of k K)).le hg
  have hker := h.splitsOver_kernelTorus hab
  rw [MonoidHom.mem_ker, coverKottwitzHom_apply, ← CommHopfAlgCat.mapDomain_comp_hom,
    kottwitzHom_mapDomain hab hN o hker,
    toAdd_ofAdd]
  obtain ⟨c, hc⟩ := Coinvariants.mk_surjective _ (MultiplicativeType.kottwitzHom hker hN o z).toAdd
  rw [← hc, ← kernelCocharacterMap_def]
  simp [-kernelCocharacterMap_apply, -Subrepresentation.coe_mkQ,
    (h.exact_kernelCocharacterMap_mkQ M).apply_apply_eq_zero]

/-- **The Kottwitz homomorphism of a reductive group.** Let `1 → Z → Gt → G → 1` be a z-extension
over `k` such that `Gt^ab` splits over the normal extension `M` of `k`, and let `L` be a
finite Galois extension of `K` that contains `M`, such that the norms from `L` to the intermediate
fields of `L / K` are surjective. For a homomorphism `o : Kˣ → ℤ` this is the homomorphism from
`G(K)` to the coinvariants of `Gal(L/K)` on `π₁(G) = X_*(Gt^ab) / X_*(Z)` which sends the image of a
point `g` of `Gt(K)` to the class of the value of the Kottwitz homomorphism of the torus `Gt^ab` at
the image of `g`; see `kottwitzHom_mapDomain_cover`. -/
noncomputable def kottwitzHom :
    WithConv (G.obj →ₐ[k] K) →* Multiplicative (Representation.Coinvariants
      ((h.fundamentalGroupRepresentation M).comp (restrictRestrictAlgEquivMapHom k M K L))) :=
  (BialgHom.mapDomain f.hom.hom).liftOfSurjective (h.mapDomain_surjective K)
    ⟨_, h.ker_mapDomain_le_ker_coverKottwitzHom hab hN o⟩

/-- The Kottwitz homomorphism of `G` at the image of a point `g` of `Gt(K)` is the image of the
value of the Kottwitz homomorphism of `Gt^ab` at `g^ab`. Every point of `G(K)` is the image of a
point of `Gt(K)`, by `TauCeti.IsZExtension.mapDomain_surjective`. -/
theorem kottwitzHom_mapDomain_cover (g : WithConv (Gt.obj →ₐ[k] K)) :
    h.kottwitzHom hab hN o (BialgHom.mapDomain f.hom.hom g) =
      .ofAdd (Coinvariants.map _ _
        ((h.kernelCocharacterMap M).range.mkQ.res (restrictRestrictAlgEquivMapHom k M K L))
        (MultiplicativeType.kottwitzHom hab hN o
          (BialgHom.mapDomain h.coverAbelianizationι.hom g)).toAdd) :=
  (MonoidHom.liftOfRightInverse_comp_apply ..).trans (h.coverKottwitzHom_apply hab hN o g)

/-- The Kottwitz homomorphism of `G` is the only homomorphism whose value at the image of a point
`g` of `Gt(K)` is the image of the value of the Kottwitz homomorphism of `Gt^ab` at `g^ab`. -/
theorem eq_kottwitzHom {κ : WithConv (G.obj →ₐ[k] K) →* Multiplicative (Representation.Coinvariants
      ((h.fundamentalGroupRepresentation M).comp (restrictRestrictAlgEquivMapHom k M K L)))}
    (hκ : ∀ g : WithConv (Gt.obj →ₐ[k] K), κ (BialgHom.mapDomain f.hom.hom g) =
      .ofAdd (Coinvariants.map _ _
        ((h.kernelCocharacterMap M).range.mkQ.res (restrictRestrictAlgEquivMapHom k M K L))
        (MultiplicativeType.kottwitzHom hab hN o
          (BialgHom.mapDomain h.coverAbelianizationι.hom g)).toAdd)) :
    κ = h.kottwitzHom hab hN o :=
  (MonoidHom.cancel_right (h.mapDomain_surjective K)).1 <| MonoidHom.ext fun g ↦
    (hκ g).trans (h.kottwitzHom_mapDomain_cover hab hN o g).symm

/-- If the cocharacter `λ` represents the Kottwitz invariant of `g^ab` in `X_*(Gt^ab)_{Gal(L/K)}`,
its class in `π₁(G)` represents the Kottwitz invariant of the image of `g` in `G(K)`. -/
theorem kottwitzHom_mapDomain_cover_eq_ofAdd_mk {g : WithConv (Gt.obj →ₐ[k] K)}
    {l : CocharacterGroup k M h.coverAbelianization}
    (hl : MultiplicativeType.kottwitzHom (L := L) hab hN o
      (BialgHom.mapDomain h.coverAbelianizationι.hom g) = .ofAdd (Coinvariants.mk _ l)) :
    h.kottwitzHom hab hN o (BialgHom.mapDomain f.hom.hom g) =
      .ofAdd (Coinvariants.mk _ (Submodule.Quotient.mk l)) := by
  rw [kottwitzHom_mapDomain_cover, hl, toAdd_ofAdd, Coinvariants.map_mk, IntertwiningMap.coe_res,
    Subrepresentation.coe_mkQ, Submodule.mkQ_apply]

/-- Every point of `G(K)` is the image of a point `g` of `Gt(K)`, and the Kottwitz invariant of
`g^ab` is represented by a cocharacter. -/
theorem exists_mapDomain_eq_and_multiplicativeTypeKottwitzHom_eq (b : WithConv (G.obj →ₐ[k] K)) :
    ∃ (g : WithConv (Gt.obj →ₐ[k] K)) (l : CocharacterGroup k M h.coverAbelianization),
      BialgHom.mapDomain f.hom.hom g = b ∧ MultiplicativeType.kottwitzHom (L := L) hab hN o
        (BialgHom.mapDomain h.coverAbelianizationι.hom g) = .ofAdd (Coinvariants.mk _ l) := by
  obtain ⟨g, rfl⟩ := h.mapDomain_surjective K b
  obtain ⟨l, hl⟩ := Coinvariants.mk_surjective _ (MultiplicativeType.kottwitzHom (L := L) hab hN o
    (BialgHom.mapDomain h.coverAbelianizationι.hom g)).toAdd
  exact ⟨g, l, rfl, by rw [hl, ofAdd_toAdd]⟩

variable {o} in
/-- **Surjectivity of the Kottwitz homomorphism.** If `o` is surjective and every point of
`Gt^ab(K)` lifts to `Gt(K)`, for instance because the derived subgroup of `Gt` has trivial first
Galois cohomology over `K`, then `κ_G` is surjective. -/
theorem kottwitzHom_surjective (ho : Surjective o)
    (hs : Surjective (BialgHom.mapDomain (A := K) h.coverAbelianizationι.hom)) :
    Surjective (h.kottwitzHom (L := L) hab hN o) := by
  intro c
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective _ c.toAdd
  obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨t, ht⟩ := MultiplicativeType.kottwitzHom_surjective hab hN ho
    (.ofAdd (Coinvariants.mk _ l))
  obtain ⟨g, rfl⟩ := hs t
  exact ⟨_, (h.kottwitzHom_mapDomain_cover_eq_ofAdd_mk hab hN o ht).trans
    (by rw [hx, ofAdd_toAdd])⟩

/-- **Naturality of the Kottwitz homomorphism.** For a morphism of z-extensions, that is,
homomorphisms `Gt → Gt'` and `G → G'` which commute with the projections, the Kottwitz homomorphisms
carry the map `G(K) → G'(K)` to the map induced by `π₁(G) → π₁(G')`. -/
theorem kottwitzHom_mapDomain (h' : IsZExtension f')
    (hab' : SplitsOver k M h'.coverAbelianization)
    {p : G' ⟶ G} {q : Gt' ⟶ Gt} (w : f' ≫ q = p ≫ f) (b : WithConv (G.obj →ₐ[k] K)) :
    h'.kottwitzHom hab' hN o (BialgHom.mapDomain p.hom.hom b) =
      .ofAdd (Coinvariants.map _ _
        ((h.fundamentalGroupMap M h' w).res (restrictRestrictAlgEquivMapHom k M K L))
        (h.kottwitzHom hab hN o b).toAdd) := by
  obtain ⟨g, l, rfl, hl⟩ := h.exists_mapDomain_eq_and_multiplicativeTypeKottwitzHom_eq hab hN o b
  have hw : f'.hom ≫ q.hom = p.hom ≫ f.hom := congrArg (·.hom) w
  have hg : BialgHom.mapDomain p.hom.hom (BialgHom.mapDomain f.hom.hom g) =
      BialgHom.mapDomain f'.hom.hom (BialgHom.mapDomain q.hom.hom g) := by
    rw [← CommHopfAlgCat.mapDomain_comp_hom, ← hw, CommHopfAlgCat.mapDomain_comp_hom]
  have hg' : BialgHom.mapDomain h'.coverAbelianizationι.hom (BialgHom.mapDomain q.hom.hom g) =
      BialgHom.mapDomain (h.liftCoverAbelianization (h'.coverAbelianizationι ≫ q.hom)).hom
        (BialgHom.mapDomain h.coverAbelianizationι.hom g) := by
    rw [← CommHopfAlgCat.mapDomain_comp_hom, ← CommHopfAlgCat.mapDomain_comp_hom,
      liftCoverAbelianization_comp_coverAbelianizationι]
  rw [hg, h.kottwitzHom_mapDomain_cover_eq_ofAdd_mk hab hN o hl,
    h'.kottwitzHom_mapDomain_cover_eq_ofAdd_mk hab' hN o
      (l := cocharacterMap M (h.liftCoverAbelianization (h'.coverAbelianizationι ≫ q.hom)).hom l)]
  · simp
  · rw [hg', MultiplicativeType.kottwitzHom_mapDomain hab' hN o hab, hl, toAdd_ofAdd,
      Coinvariants.map_mk, IntertwiningMap.coe_res, BialgHom.cocharacterIntertwiningMap_apply]

/-- **Compatibility with homomorphisms to tori.** For a homomorphism `s` from `G` to a torus `S`
that splits over `M`, the Kottwitz homomorphisms carry the map `G(K) → S(K)` to the map induced by
`π₁(G) → X_*(S)`. If `G` is itself a torus, `s` can be the identity, and this computes `κ_G`. -/
theorem multiplicativeTypeKottwitzHom_mapDomain {S : CommHopfAlgCat.{u} k} [Coalgebra.IsCocomm k S]
    [Group.FG (CharacterGroup k M S)] [IsMulTorsionFree (CharacterGroup k M S)]
    (hS : SplitsOver k M S) (s : S ⟶ G.obj) (b : WithConv (G.obj →ₐ[k] K)) :
    MultiplicativeType.kottwitzHom hS hN o (BialgHom.mapDomain s.hom b) =
      .ofAdd (Coinvariants.map _ _
        ((h.fundamentalGroupToCocharacter M s).res (restrictRestrictAlgEquivMapHom k M K L))
        (h.kottwitzHom hab hN o b).toAdd) := by
  obtain ⟨g, l, rfl, hl⟩ := h.exists_mapDomain_eq_and_multiplicativeTypeKottwitzHom_eq hab hN o b
  have hg : BialgHom.mapDomain s.hom (BialgHom.mapDomain f.hom.hom g) =
      BialgHom.mapDomain (h.liftCoverAbelianization (s ≫ f.hom)).hom
        (BialgHom.mapDomain h.coverAbelianizationι.hom g) := by
    rw [← CommHopfAlgCat.mapDomain_comp_hom, ← CommHopfAlgCat.mapDomain_comp_hom,
      liftCoverAbelianization_comp_coverAbelianizationι]
  rw [hg, MultiplicativeType.kottwitzHom_mapDomain hS hN o hab, hl,
    h.kottwitzHom_mapDomain_cover_eq_ofAdd_mk hab hN o hl]
  simp

/-- **Independence of the auxiliary extension.** If the finite Galois extension `L` of `K` is
replaced by a larger one `L'`, compatibly with the embeddings of `M`, the Kottwitz homomorphism for
`L'` followed by the isomorphism of the coinvariants of `Gal(L'/K)` with those of `Gal(L/K)` is the
Kottwitz homomorphism for `L`. -/
theorem compMap_kottwitzHom_of_tower {L' : Type u} [Field L'] [Algebra k L'] [Algebra K L']
    [IsScalarTower k K L'] [FiniteDimensional K L'] [IsGalois K L'] [Algebra M L']
    [IsScalarTower k M L'] [Algebra L L'] [IsScalarTower K L L'] [IsScalarTower M L L']
    (hN' : ∀ F : IntermediateField K L', Surjective (Algebra.norm F : L' → F))
    (b : WithConv (G.obj →ₐ[k] K)) :
    Coinvariants.compMap
        ((h.fundamentalGroupRepresentation M).comp (restrictRestrictAlgEquivMapHom k M K L))
        (AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L)
        (by rw [MonoidHom.comp_assoc, restrictRestrictAlgEquivMapHom_comp_restrictNormalHom])
        (h.kottwitzHom (L := L') hab hN' o b).toAdd =
      (h.kottwitzHom hab hN o b).toAdd := by
  obtain ⟨g, l, rfl, hl⟩ := h.exists_mapDomain_eq_and_multiplicativeTypeKottwitzHom_eq hab hN' o b
  have hl' := MultiplicativeType.compMap_kottwitzHom_of_tower hab hN o hN'
    (BialgHom.mapDomain h.coverAbelianizationι.hom g)
  rw [hl, toAdd_ofAdd, Coinvariants.compMap_mk] at hl'
  rw [h.kottwitzHom_mapDomain_cover_eq_ofAdd_mk hab hN' o hl,
    h.kottwitzHom_mapDomain_cover_eq_ofAdd_mk hab hN o (by rw [hl', ofAdd_toAdd])]
  simp

section Frobenius

variable {σ : K ≃ₐ[k] K} {φ : L ≃ₐ[k] L}
  (hφ : ∀ x, φ (algebraMap K L x) = algebraMap K L (σ x))
  {o} (ho : o.comp (Units.map (σ : K →* K)) = o)

include hφ ho

/-- **Compatibility with an automorphism of `K`.** Let `σ` be an automorphism of `K` over `k` that
preserves `o`, for instance the Frobenius, and let `φ` extend `σ` to `L`. If `x` represents
`κ_G(b)`, then its image under `φ` represents `κ_G(σ(b))`. -/
theorem kottwitzHom_mapValue {b : WithConv (G.obj →ₐ[k] K)} {x : h.FundamentalGroup M}
    (hx : h.kottwitzHom (L := L) hab hN o b = .ofAdd (Coinvariants.mk _ x)) :
    h.kottwitzHom (L := L) hab hN o (AlgHom.mapValue (σ : K →ₐ[k] K) b) =
      .ofAdd (Coinvariants.mk _
        (h.fundamentalGroupRepresentation M (AlgEquiv.restrictNormalHom M φ) x)) := by
  obtain ⟨g, l, rfl, hl⟩ := h.exists_mapDomain_eq_and_multiplicativeTypeKottwitzHom_eq hab hN o b
  rw [h.kottwitzHom_mapDomain_cover_eq_ofAdd_mk hab hN o hl, EmbeddingLike.apply_eq_iff_eq,
    Coinvariants.mk_eq_iff] at hx
  have hl' := MultiplicativeType.kottwitzHom_mapValue hab hN o hφ ho hl
  rw [← BialgHom.mapDomain_mapValue_apply] at hl'
  rw [← BialgHom.mapDomain_mapValue_apply, h.kottwitzHom_mapDomain_cover_eq_ofAdd_mk hab hN o hl',
    EmbeddingLike.apply_eq_iff_eq, Coinvariants.mk_eq_iff,
    ← Subrepresentation.quotient_apply_quotientMk, ← map_sub]
  exact Representation.apply_restrictNormalHom_mem_coinvariantsKer _ hφ hx

end Frobenius

/-- The homomorphism `κ_G` followed by the map from the coinvariants of `Gal(L/K)` on `π₁(G)` to
those of `Gal(M/k)`. It descends to `kottwitzInvariant`. -/
private noncomputable def compMapKottwitzHom :
    WithConv (G.obj →ₐ[k] K) →* Multiplicative (h.fundamentalGroupRepresentation M).Coinvariants :=
  (Coinvariants.compMap (h.fundamentalGroupRepresentation M)
    (restrictRestrictAlgEquivMapHom k M K L) rfl).toAddMonoidHom.toMultiplicative.comp
      (h.kottwitzHom hab hN o)

private theorem compMapKottwitzHom_apply (b : WithConv (G.obj →ₐ[k] K)) :
    h.compMapKottwitzHom hab hN o b = .ofAdd (Coinvariants.compMap
      (h.fundamentalGroupRepresentation M) (restrictRestrictAlgEquivMapHom k M K L) rfl
        (h.kottwitzHom hab hN o b).toAdd) :=
  rfl

section Classes

variable {σ : K ≃ₐ[k] K} {o} (ho : o.comp (Units.map (σ : K →* K)) = o)

/-- The image of `κ_G(b)` in the coinvariants of `Gal(M/k)` does not change if the auxiliary
extension `L` of `K` is replaced by a larger one. -/
private theorem compMap_kottwitzHom_eq_of_tower (o : Kˣ →* Multiplicative ℤ) {L' : Type u}
    [Field L'] [Algebra k L'] [Algebra K L'] [IsScalarTower k K L'] [FiniteDimensional K L']
    [IsGalois K L'] [Algebra M L'] [IsScalarTower k M L'] [Algebra L L'] [IsScalarTower K L L']
    [IsScalarTower M L L']
    (hN' : ∀ F : IntermediateField K L', Surjective (Algebra.norm F : L' → F))
    (b : WithConv (G.obj →ₐ[k] K)) :
    Coinvariants.compMap (h.fundamentalGroupRepresentation M)
        (restrictRestrictAlgEquivMapHom k M K L') rfl
        (h.kottwitzHom (L := L') hab hN' o b).toAdd =
      Coinvariants.compMap (h.fundamentalGroupRepresentation M)
        (restrictRestrictAlgEquivMapHom k M K L) rfl
        (h.kottwitzHom (L := L) hab hN o b).toAdd := by
  rw [← h.compMap_kottwitzHom_of_tower hab hN o hN' b, ← LinearMap.comp_apply,
    Coinvariants.compMap_comp]
  simp only [restrictRestrictAlgEquivMapHom_comp_restrictNormalHom]

include ho in
/-- **Invariance under `σ`.** Let `σ` be an automorphism of `K` over `k` that preserves `o`. The
points `b` and `σ(b)` have the same Kottwitz invariant in the coinvariants of `Gal(M/k)`. The
automorphism `σ` need not extend to `L`: it extends to a Galois extension of `K` inside `L` that
contains `M`, and the invariant can be computed there. -/
theorem compMap_kottwitzHom_mapValue (b : WithConv (G.obj →ₐ[k] K)) :
    Coinvariants.compMap (h.fundamentalGroupRepresentation M)
        (restrictRestrictAlgEquivMapHom k M K L) rfl
        (h.kottwitzHom (L := L) hab hN o (AlgHom.mapValue (σ : K →ₐ[k] K) b)).toAdd =
      Coinvariants.compMap (h.fundamentalGroupRepresentation M)
        (restrictRestrictAlgEquivMapHom k M K L) rfl
        (h.kottwitzHom (L := L) hab hN o b).toAdd := by
  obtain ⟨E, _, _, _, _, φ, hφ⟩ :=
    σ.exists_intermediateField_algEquiv_apply_algebraMap (H := M) (L := L)
  have hE (F : IntermediateField K E) : Surjective (Algebra.norm F : E → F) :=
    norm_surjective_of_lift (hN _)
  rw [h.compMap_kottwitzHom_eq_of_tower hab hE o hN,
    h.compMap_kottwitzHom_eq_of_tower hab hE o hN]
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective _ (h.kottwitzHom (L := E) hab hE o b).toAdd
  rw [h.kottwitzHom_mapValue hab hE hφ ho (x := x) (by rw [hx, ofAdd_toAdd]), ← hx]
  simp

/-- **The Kottwitz invariant of a `σ`-conjugacy class.** Let `σ` be an automorphism of `K` over `k`
that preserves `o`. This is the map from the `σ`-conjugacy classes in `G(K)` to the coinvariants of
`Gal(M/k)` on `π₁(G)` which sends the class of `b` to the image of `κ_G(b)`. -/
noncomputable def kottwitzInvariant :
    (σ : K →ₐ[k] K).TwistedConjClasses G.obj →
      Multiplicative (h.fundamentalGroupRepresentation M).Coinvariants :=
  MonoidHom.TwistedConjClasses.lift (h.compMapKottwitzHom hab hN o) fun x g ↦ by
    have hx : h.compMapKottwitzHom hab hN o (AlgHom.mapValue (σ : K →ₐ[k] K) x) =
        h.compMapKottwitzHom hab hN o x := by
      rw [compMapKottwitzHom_apply, compMapKottwitzHom_apply,
        h.compMap_kottwitzHom_mapValue hab hN ho x]
    rw [map_mul, map_mul, map_inv, hx, mul_comm (h.compMapKottwitzHom hab hN o x),
      mul_inv_cancel_right]

/-- The Kottwitz invariant of the class of `b` is the image of `κ_G(b)` under the map from the
coinvariants of `Gal(L/K)` to those of `Gal(M/k)`. -/
@[simp]
theorem kottwitzInvariant_mk (b : WithConv (G.obj →ₐ[k] K)) :
    h.kottwitzInvariant hab hN ho (.mk _ b) =
      .ofAdd (Coinvariants.compMap (h.fundamentalGroupRepresentation M)
        (restrictRestrictAlgEquivMapHom k M K L) rfl (h.kottwitzHom hab hN o b).toAdd) :=
  (MonoidHom.TwistedConjClasses.lift_mk _ _ b).trans (h.compMapKottwitzHom_apply hab hN o b)

/-- **Naturality of the Kottwitz invariant** for morphisms of z-extensions. -/
theorem kottwitzInvariant_mapDomain (h' : IsZExtension f')
    (hab' : SplitsOver k M h'.coverAbelianization)
    {p : G' ⟶ G} {q : Gt' ⟶ Gt} (w : f' ≫ q = p ≫ f)
    (c : (σ : K →ₐ[k] K).TwistedConjClasses G.obj) :
    h'.kottwitzInvariant hab' hN ho
        (AlgHom.TwistedConjClasses.mapDomain (σ : K →ₐ[k] K) p.hom.hom c) =
      .ofAdd (Coinvariants.map _ _ (h.fundamentalGroupMap M h' w)
        (h.kottwitzInvariant hab hN ho c).toAdd) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, kottwitzInvariant_mk, kottwitzInvariant_mk,
    h.kottwitzHom_mapDomain hab hN o h' hab' w, toAdd_ofAdd, toAdd_ofAdd]
  exact congrArg _ (LinearMap.congr_fun (Coinvariants.compMap_comp_map _ _ _ _ rfl
    (congrFun (IntertwiningMap.coe_res _ _))) _)

variable {hN} in
/-- The Kottwitz invariant on `σ`-conjugacy classes is surjective if `κ_G` is. -/
theorem kottwitzInvariant_surjective (hs : Surjective (h.kottwitzHom (L := L) hab hN o)) :
    Surjective (h.kottwitzInvariant hab hN ho) := fun c ↦ by
  obtain ⟨x, hx⟩ := Coinvariants.compMap_surjective (h.fundamentalGroupRepresentation M)
    (restrictRestrictAlgEquivMapHom k M K L) rfl c.toAdd
  obtain ⟨b, hb⟩ := hs (.ofAdd x)
  exact ⟨.mk _ b, by rw [kottwitzInvariant_mk, hb, toAdd_ofAdd, hx, ofAdd_toAdd]⟩

/-- The Kottwitz invariant does not change if the auxiliary extension `L` of `K` is replaced by a
larger one. -/
theorem kottwitzInvariant_eq_of_tower {L' : Type u} [Field L'] [Algebra k L'] [Algebra K L']
    [IsScalarTower k K L'] [FiniteDimensional K L'] [IsGalois K L'] [Algebra M L']
    [IsScalarTower k M L'] [Algebra L L'] [IsScalarTower K L L'] [IsScalarTower M L L']
    (hN' : ∀ F : IntermediateField K L', Surjective (Algebra.norm F : L' → F)) :
    h.kottwitzInvariant hab hN' ho = h.kottwitzInvariant hab hN ho := by
  ext c
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [kottwitzInvariant_mk, kottwitzInvariant_mk, h.compMap_kottwitzHom_eq_of_tower hab hN o hN']

end Classes

end TauCeti.IsZExtension
