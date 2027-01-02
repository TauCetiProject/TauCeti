/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.RationalCocharacter
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Algebra.AlgebraicGroup.Reductive.ZExtension.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Exact
import TauCeti.Algebra.AlgebraicGroup.Reductive.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower

/-!
# The algebraic fundamental group of a reductive group from a z-extension

Let `1 → Z → Gt → G → 1` be a z-extension of a reductive group `G` over a field `k`, and let
`Gt^ab` be the quotient of `Gt` by its derived subgroup. For an extension `M` of `k` over which `Z`
and `Gt^ab` split, the **algebraic fundamental group** of `G` is the representation
`π₁(G) = X_*(Gt^ab) / X_*(Z)` of `Gal(M/k)`, the cokernel of the map on cocharacters over `M`
induced by `Z → Gt → Gt^ab`. This is Borovoi's fundamental group, which is the quotient of the
cocharacters of a maximal torus of `G` by the coroot lattice: since the derived subgroup of `Gt` is
simply connected, its coroot lattice is the group of cocharacters of a maximal torus of it. This
file works with the cokernel and does not prove the comparison with the coroot lattice.

The construction depends on the z-extension. We show that it is functorial for commutative squares
of z-extensions, that a homomorphism from `G` to a commutative group induces a map from `π₁(G)` to
the cocharacters of that group, and that `π₁(G) → X_*(G)` is bijective if `G` and `Gt` are tori.

In Hopf coordinates arrows reverse: the quotient `Gt^ab` is the Hopf algebra of derived
coinvariants of `O(Gt)`, and the projection `Gt → Gt^ab` is its inclusion into `O(Gt)`.

## Main definitions

* `TauCeti.IsZExtension.coverAbelianization`: the coordinate ring of `Gt^ab`, with the coordinate
  map `TauCeti.IsZExtension.coverAbelianizationι` of the projection.
* `TauCeti.IsZExtension.kernelCocharacterMap`: the map `X_*(Z) → X_*(Gt^ab)`.
* `TauCeti.IsZExtension.FundamentalGroup`, `TauCeti.IsZExtension.fundamentalGroupRepresentation`:
  the quotient `X_*(Gt^ab) / X_*(Z)` and the action of `Gal(M/k)` on it.
* `TauCeti.IsZExtension.fundamentalGroupMap`: the map induced by a morphism of z-extensions.
* `TauCeti.IsZExtension.fundamentalGroupToCocharacter`: the map `π₁(G) → X_*(S)` induced by a
  homomorphism from `G` to a commutative group `S`.

## Main results

* `TauCeti.IsZExtension.exists_finiteGalois_splitsOver`: in characteristic zero, `Gt^ab` and `Z`
  split over a common finite Galois extension of `k`.
* `TauCeti.IsZExtension.fundamentalGroupMap_id`, `TauCeti.IsZExtension.fundamentalGroupMap_comp`:
  functoriality.
* `TauCeti.IsZExtension.fundamentalGroupToCocharacter_id_bijective`: the fundamental group of a
  torus is its group of cocharacters.

## References

* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 132 (1998),
  no. 626, §1.
* J.-L. Colliot-Thélène, *Résolutions flasques des groupes linéaires connexes*, J. reine angew.
  Math. 618 (2008), 77–133, §6.
-/

public section

open CategoryTheory Representation
open TauCeti.MultiplicativeType
open scoped TensorProduct

namespace TauCeti.IsZExtension

universe u

variable {k : Type u} [Field k] {G Gt G' Gt' G'' Gt'' : FiniteTypeCommHopfAlgCat.{u, u} k}
  {f : G ⟶ Gt} {f' : G' ⟶ Gt'} {f'' : G'' ⟶ Gt''}

section Abelianization

/-- The coordinate ring of the abelianization `Gt^ab` of the covering group of a z-extension
`Gt → G`, the quotient of `Gt` by its derived subgroup. -/
noncomputable def coverAbelianization (_h : IsZExtension f) : CommHopfAlgCat.{u} k :=
  CommHopfAlgCat.coinvariants (CommHopfAlgCat.isNormal_derivedDefiningIdeal Gt.obj)

variable (h : IsZExtension f)

/-- The coordinate map of the projection `Gt → Gt^ab`. -/
noncomputable def coverAbelianizationι : h.coverAbelianization ⟶ Gt.obj :=
  CommHopfAlgCat.coinvariantsι (CommHopfAlgCat.isNormal_derivedDefiningIdeal Gt.obj)

/-- The abelianization of the covering group is commutative. -/
instance : Coalgebra.IsCocomm k h.coverAbelianization :=
  _root_.CommHopfAlgCat.isCocomm_coinvariants_derivedDefiningIdeal Gt.obj

/-- The abelianization of the covering group is of finite type. -/
instance : Algebra.FiniteType k h.coverAbelianization :=
  (CommHopfAlgCat.isNormal_derivedDefiningIdeal Gt.obj).finiteType_coinvariants

/-- The projection `Gt → Gt^ab` is schematically dominant. -/
theorem coverAbelianizationι_injective : Function.Injective h.coverAbelianizationι.hom :=
  CommHopfAlgCat.hopfSubalgebraι_injective
    (CommHopfAlgCat.isNormal_derivedDefiningIdeal Gt.obj).isHopfSubalgebra_coinvariants

/-- The characters of the abelianization of the covering group form a torsion-free group, since
they are characters of the smooth connected group `Gt`. -/
instance (M : Type u) [Field M] [Algebra k M] :
    IsMulTorsionFree (CharacterGroup k M h.coverAbelianization) :=
  have hred := geometricallyReducedCommHopfAlgProperty_of_smooth k Gt.obj <|
    (smoothCommHopfAlgProperty_iff _).2 h.reductive_cover.smooth
  h.coverAbelianization.isMulTorsionFree_characterGroup
    (hred.of_injective h.coverAbelianizationι.hom.toAlgHom h.coverAbelianizationι_injective)
    (h.reductive_cover.geometricallyConnected.of_injective
      h.coverAbelianizationι.hom.toAlgHom h.coverAbelianizationι_injective) M

variable {S : CommHopfAlgCat.{u} k} [Coalgebra.IsCocomm k S]

/-- **Universal property of the abelianization.** A homomorphism from `Gt` to a commutative group
factors through `Gt^ab`. -/
noncomputable def liftCoverAbelianization (s : S ⟶ Gt.obj) : S ⟶ h.coverAbelianization :=
  CommHopfAlgCat.liftCoinvariants
    (CommHopfAlgCat.isNormal_derivedDefiningIdeal Gt.obj) s
    s.kernelHopfIdeal_le_derivedDefiningIdeal

/-- The factorization through `Gt^ab` recovers the original homomorphism. -/
@[reassoc (attr := simp)]
theorem liftCoverAbelianization_comp_coverAbelianizationι (s : S ⟶ Gt.obj) :
    h.liftCoverAbelianization s ≫ h.coverAbelianizationι = s :=
  CommHopfAlgCat.liftCoinvariants_comp_coinvariantsι
    (CommHopfAlgCat.isNormal_derivedDefiningIdeal Gt.obj) s _

omit [Coalgebra.IsCocomm k S] in
/-- Homomorphisms out of `Gt^ab` are determined by their composites with `Gt → Gt^ab`. -/
theorem coverAbelianization_hom_ext {r s : S ⟶ h.coverAbelianization}
    (hrs : r ≫ h.coverAbelianizationι = s ≫ h.coverAbelianizationι) : r = s := by
  ext x
  exact h.coverAbelianizationι_injective (ConcreteCategory.congr_hom hrs x)

/-- The projection `Gt → Gt^ab` factors through the identity of `Gt^ab`. -/
@[simp]
theorem liftCoverAbelianization_coverAbelianizationι :
    h.liftCoverAbelianization h.coverAbelianizationι = 𝟙 _ :=
  h.coverAbelianization_hom_ext (by simp)

/-- **A common splitting field.** In characteristic zero, the abelianization `Gt^ab` of the covering
group and the kernel `Z` of a z-extension are tori which split over a common finite Galois extension
of `k`. -/
theorem exists_finiteGalois_splitsOver [CharZero k] :
    ∃ M : FiniteGaloisIntermediateField k (AlgebraicClosure k),
      SplitsOver k M h.coverAbelianization ∧ SplitsOver k M h.kernelTorus.obj.obj := by
  let A : FiniteTypeCommHopfAlgCat.{u, u} k :=
    ⟨h.coverAbelianization, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩
  have : Coalgebra.IsCocomm k A.obj := inferInstanceAs (Coalgebra.IsCocomm k h.coverAbelianization)
  have hA : torusCommHopfAlgProperty k A := h.reductive_cover.torus_of_injective_of_isCocomm
    h.coverAbelianizationι h.coverAbelianizationι_injective
  obtain ⟨M₁, hM₁⟩ := hA.exists_finiteGalois_split
  obtain ⟨M₂, hM₂⟩ := h.kernelTorus.property.exists_finiteGalois_split
  have key {H : FiniteTypeCommHopfAlgCat.{u, u} k}
      {F F' : FiniteGaloisIntermediateField k (AlgebraicClosure k)} (hle : F ≤ F')
      (hF : splitTorusCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.baseChange (K := F) H)) :
      SplitsOver k F' H.obj := by
    let i : F →ₐ[k] F' := IntermediateField.inclusion hle
    let := i.toAlgebra
    have := IsScalarTower.of_algHom i
    exact span_groupLike_eq_top_of_scalarTower (L := F)
      (splitsOver_iff_groupLikeSpannedProperty_baseChange.2 (hF.groupLikeSpanned F _))
  exact ⟨M₁ ⊔ M₂, key le_sup_left hM₁, key le_sup_right hM₂⟩

end Abelianization

section FundamentalGroup

variable (h : IsZExtension f) (M : Type u) [Field M] [Algebra k M]

/-- The map `X_*(Z) → X_*(Gt^ab)` on cocharacters over `M` induced by `Z → Gt → Gt^ab`, as an
intertwining map for the action of `Gal(M/k)`. -/
noncomputable def kernelCocharacterMap :
    (cocharacterRepresentation k M h.kernelTorus.obj.obj).IntertwiningMap
      (cocharacterRepresentation k M h.coverAbelianization) :=
  cocharacterIntertwiningMap M (h.coverAbelianizationι ≫ h.kernelι).hom

/-- The map `X_*(Z) → X_*(Gt^ab)` is the map on cocharacters induced by `Z → Gt → Gt^ab`. -/
theorem kernelCocharacterMap_def : h.kernelCocharacterMap M =
    cocharacterIntertwiningMap M (h.coverAbelianizationι ≫ h.kernelι).hom :=
  (rfl)

/-- The value of `X_*(Z) → X_*(Gt^ab)` at a cocharacter of `Z`. -/
@[simp]
theorem kernelCocharacterMap_apply (l : CocharacterGroup k M h.kernelTorus.obj.obj) :
    h.kernelCocharacterMap M l = cocharacterMap M (h.coverAbelianizationι ≫ h.kernelι).hom l := by
  rw [kernelCocharacterMap_def, BialgHom.cocharacterIntertwiningMap_apply]

/-- **The algebraic fundamental group** of the base `G` of a z-extension `1 → Z → Gt → G → 1`: the
quotient `X_*(Gt^ab) / X_*(Z)` of groups of cocharacters over `M`. It is meant for extensions `M` of
`k` over which `Gt^ab` and `Z` split. -/
abbrev FundamentalGroup : Type u :=
  CocharacterGroup k M h.coverAbelianization ⧸ (h.kernelCocharacterMap M).range.toSubmodule

/-- The action of `Gal(M/k)` on the algebraic fundamental group `X_*(Gt^ab) / X_*(Z)`. -/
noncomputable abbrev fundamentalGroupRepresentation :
    Representation ℤ (M ≃ₐ[k] M) (h.FundamentalGroup M) :=
  (h.kernelCocharacterMap M).range.quotient

/-- The sequence `X_*(Z) → X_*(Gt^ab) → π₁(G)` is exact. The second map is surjective by
`Subrepresentation.mkQ_surjective`. -/
theorem exact_kernelCocharacterMap_mkQ :
    Function.Exact (h.kernelCocharacterMap M) (h.kernelCocharacterMap M).range.mkQ := fun l ↦ by
  rw [Subrepresentation.coe_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Iff.rfl

section Map

variable (h' : IsZExtension f') (h'' : IsZExtension f'') {p : G' ⟶ G} {q : Gt' ⟶ Gt}
  {p' : G'' ⟶ G'} {q' : Gt'' ⟶ Gt'}

/-- The homomorphism `Gt^ab → Gt'^ab` induced by a homomorphism `Gt → Gt'` of the covering groups of
two z-extensions. -/
noncomputable def coverAbelianizationMap (q : Gt' ⟶ Gt) :
    h'.coverAbelianization ⟶ h.coverAbelianization :=
  h.liftCoverAbelianization (h'.coverAbelianizationι ≫ q.hom)

/-- The induced homomorphism of abelianizations is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem coverAbelianizationMap_comp_coverAbelianizationι (q : Gt' ⟶ Gt) :
    h.coverAbelianizationMap h' q ≫ h.coverAbelianizationι = h'.coverAbelianizationι ≫ q.hom :=
  h.liftCoverAbelianization_comp_coverAbelianizationι _

/-- The identity of `Gt` induces the identity of `Gt^ab`. -/
@[simp]
theorem coverAbelianizationMap_id : h.coverAbelianizationMap h (𝟙 Gt) = 𝟙 _ :=
  h.coverAbelianization_hom_ext (by simp)

/-- The homomorphism of abelianizations induced by a composite is the composite of the induced
homomorphisms. -/
theorem coverAbelianizationMap_comp (q' : Gt'' ⟶ Gt') (q : Gt' ⟶ Gt) :
    h.coverAbelianizationMap h'' (q' ≫ q) =
      h'.coverAbelianizationMap h'' q' ≫ h.coverAbelianizationMap h' q :=
  h.coverAbelianization_hom_ext (by simp)

/-- **Functoriality of the fundamental group.** A morphism of z-extensions, that is, homomorphisms
`Gt → Gt'` and `G → G'` which commute with the projections, induces a map `π₁(G) → π₁(G')`. It sends
the class of a cocharacter of `Gt^ab` to the class of its image in `Gt'^ab`. -/
noncomputable def fundamentalGroupMap (w : f' ≫ q = p ≫ f) :
    (h.fundamentalGroupRepresentation M).IntertwiningMap (h'.fundamentalGroupRepresentation M) :=
  (h.kernelCocharacterMap M).range.liftQ
    ((h'.kernelCocharacterMap M).range.mkQ.comp
      (cocharacterIntertwiningMap M (h.coverAbelianizationMap h' q).hom)) <| by
    obtain ⟨r, hr, -⟩ := h'.isShortExact.existsUnique_comp_eq (φ := q.hom ≫ h.kernelι) <| by
      have hw : f'.hom ≫ q.hom = p.hom ≫ f.hom := congrArg (·.hom) w
      rw [reassoc_of% hw, h.isShortExact.comp_eq_unit_comp_counit]
      exact _root_.CommHopfAlgCat.hom_ext (BialgHom.unitBialgHom_comp_counitBialgHom_comp _)
    have hz : h.coverAbelianizationMap h' q ≫ h.coverAbelianizationι ≫ h.kernelι =
        (h'.coverAbelianizationι ≫ h'.kernelι) ≫ r := by simp [hr]
    have hr' : (cocharacterIntertwiningMap M (h.coverAbelianizationMap h' q).hom).comp
        (h.kernelCocharacterMap M) =
          (h'.kernelCocharacterMap M).comp (cocharacterIntertwiningMap M r.hom) := by
      simp only [kernelCocharacterMap_def, ← BialgHom.cocharacterIntertwiningMap_comp,
        ← _root_.CommHopfAlgCat.hom_comp, hz]
    rintro _ ⟨l, rfl⟩
    exact (h'.exact_kernelCocharacterMap_mkQ M _).2 ⟨_, (DFunLike.congr_fun hr' l).symm⟩

/-- The induced map sends the class of a cocharacter to the class of its image. -/
@[simp]
theorem fundamentalGroupMap_mk (w : f' ≫ q = p ≫ f)
    (l : CocharacterGroup k M h.coverAbelianization) :
    h.fundamentalGroupMap M h' w (Submodule.Quotient.mk l) =
      Submodule.Quotient.mk (cocharacterMap M (h.coverAbelianizationMap h' q).hom l) :=
  (Subrepresentation.liftQ_mk _ _ _ l).trans <| by
    rw [IntertwiningMap.comp_apply, Subrepresentation.coe_mkQ, Submodule.mkQ_apply,
      BialgHom.cocharacterIntertwiningMap_apply]

/-- The identity of a z-extension induces the identity on the fundamental group. -/
@[simp]
theorem fundamentalGroupMap_id :
    h.fundamentalGroupMap M h (p := 𝟙 G) (q := 𝟙 Gt) (by simp) = .id _ := by
  refine Subrepresentation.quotient_hom_ext _ (DFunLike.ext _ _ fun l ↦ ?_)
  simp

/-- The map on fundamental groups induced by a composite is the composite of the induced maps. -/
theorem fundamentalGroupMap_comp (w : f' ≫ q = p ≫ f) (w' : f'' ≫ q' = p' ≫ f') :
    (h'.fundamentalGroupMap M h'' w').comp (h.fundamentalGroupMap M h' w) =
      h.fundamentalGroupMap M h'' (p := p' ≫ p) (q := q' ≫ q)
        (by rw [reassoc_of% w', w, Category.assoc]) := by
  refine Subrepresentation.quotient_hom_ext _ (DFunLike.ext _ _ fun l ↦ ?_)
  simp [h.coverAbelianizationMap_comp h' h'']

end Map

section Torus

variable {S : CommHopfAlgCat.{u} k} [Coalgebra.IsCocomm k S]

/-- The map `π₁(G) → X_*(S)` induced by a homomorphism from `G` to a commutative group `S`, for
instance a torus. The composite `Gt → G → S` factors through `Gt^ab` and is trivial on `Z`. -/
noncomputable def fundamentalGroupToCocharacter (s : S ⟶ G.obj) :
    (h.fundamentalGroupRepresentation M).IntertwiningMap (cocharacterRepresentation k M S) :=
  (h.kernelCocharacterMap M).range.liftQ
    (cocharacterIntertwiningMap M (h.liftCoverAbelianization (s ≫ f.hom)).hom) <| by
    have hs : (cocharacterIntertwiningMap M (h.liftCoverAbelianization (s ≫ f.hom)).hom).comp
        (h.kernelCocharacterMap M) = 0 := by
      rw [kernelCocharacterMap_def, ← BialgHom.cocharacterIntertwiningMap_comp,
        ← _root_.CommHopfAlgCat.hom_comp, liftCoverAbelianization_comp_coverAbelianizationι_assoc,
        Category.assoc, h.isShortExact.comp_eq_unit_comp_counit, _root_.CommHopfAlgCat.hom_comp,
        _root_.CommHopfAlgCat.hom_ofHom, BialgHom.unitBialgHom_comp_counitBialgHom_comp,
        BialgHom.cocharacterIntertwiningMap_unit_comp_counit]
    rintro _ ⟨l, rfl⟩
    exact DFunLike.congr_fun hs l

/-- The map `π₁(G) → X_*(S)` sends the class of a cocharacter of `Gt^ab` to its image under the
factorization `Gt^ab → S`. -/
@[simp]
theorem fundamentalGroupToCocharacter_mk (s : S ⟶ G.obj)
    (l : CocharacterGroup k M h.coverAbelianization) :
    h.fundamentalGroupToCocharacter M s (Submodule.Quotient.mk l) =
      cocharacterMap M (h.liftCoverAbelianization (s ≫ f.hom)).hom l :=
  (Subrepresentation.liftQ_mk _ _ _ l).trans (BialgHom.cocharacterIntertwiningMap_apply _ l)

/-- The maps `π₁(G) → X_*(S)` are compatible with morphisms of z-extensions. -/
theorem fundamentalGroupToCocharacter_comp_fundamentalGroupMap {h' : IsZExtension f'}
    {p : G' ⟶ G} {q : Gt' ⟶ Gt} (w : f' ≫ q = p ≫ f) (s : S ⟶ G'.obj) :
    (h'.fundamentalGroupToCocharacter M s).comp (h.fundamentalGroupMap M h' w) =
      h.fundamentalGroupToCocharacter M (s ≫ p.hom) := by
  have hw : f'.hom ≫ q.hom = p.hom ≫ f.hom := congrArg (·.hom) w
  have hq : h'.liftCoverAbelianization (s ≫ f'.hom) ≫ h.coverAbelianizationMap h' q =
      h.liftCoverAbelianization ((s ≫ p.hom) ≫ f.hom) :=
    h.coverAbelianization_hom_ext (by simp [hw])
  refine Subrepresentation.quotient_hom_ext _ (DFunLike.ext _ _ fun l ↦ ?_)
  rw [IntertwiningMap.comp_apply, IntertwiningMap.comp_apply, IntertwiningMap.comp_apply,
    Subrepresentation.coe_mkQ, Submodule.mkQ_apply, fundamentalGroupMap_mk,
    fundamentalGroupToCocharacter_mk, fundamentalGroupToCocharacter_mk, ← hq,
    _root_.CommHopfAlgCat.hom_comp, cocharacterMap_comp, LinearMap.comp_apply]

/-- **The fundamental group of a torus is its group of cocharacters.** If `G` and `Gt` are
commutative, for instance tori, the map `π₁(G) → X_*(G)` is bijective. This is the exactness of
`0 → X_*(Z) → X_*(Gt) → X_*(G) → 0`. -/
theorem fundamentalGroupToCocharacter_id_bijective [Coalgebra.IsCocomm k G.obj]
    [Coalgebra.IsCocomm k Gt.obj] (hab : SplitsOver k M h.coverAbelianization) :
    Function.Bijective (h.fundamentalGroupToCocharacter M (𝟙 G.obj)) := by
  -- As `Gt` is commutative, it is its own abelianization.
  have : IsIso h.coverAbelianizationι :=
    ⟨h.liftCoverAbelianization (𝟙 Gt.obj), h.coverAbelianization_hom_ext (by simp), by simp⟩
  have hf : h.liftCoverAbelianization (𝟙 G.obj ≫ f.hom) = f.hom ≫ inv h.coverAbelianizationι :=
    h.coverAbelianization_hom_ext (by simp)
  have hex : CommHopfAlgCat.IsShortExact (h.liftCoverAbelianization (𝟙 G.obj ≫ f.hom))
      (h.coverAbelianizationι ≫ h.kernelι) := by
    rw [hf]
    simpa using
      h.isShortExact.of_iso (.refl _) (asIso h.coverAbelianizationι).symm (.refl _)
  obtain ⟨-, hexact, hsurj⟩ := hex.cocharacterMap hab
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [fundamentalGroupToCocharacter_mk] at hx
    obtain ⟨z, rfl⟩ := (hexact l).1 hx
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨z, h.kernelCocharacterMap_apply M z⟩
  · obtain ⟨l, rfl⟩ := hsurj y
    exact ⟨Submodule.Quotient.mk l, h.fundamentalGroupToCocharacter_mk M _ l⟩

end Torus

end FundamentalGroup

end TauCeti.IsZExtension
