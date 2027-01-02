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
import TauCeti.Algebra.AlgebraicGroup.Derived.Character
import TauCeti.Algebra.AlgebraicGroup.Derived.FreeBaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Rational
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Exact
import TauCeti.Algebra.AlgebraicGroup.Reductive.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.Algebra.Coalgebra.GroupLike.Map

/-!
# The algebraic fundamental group of a reductive group from a z-extension

Let `1 → Z → Gt → G → 1` be a z-extension of a reductive group `G` over a field `k`, and let
`Gt^ab` be the quotient of `Gt` by its derived subgroup. For an extension `M` of `k` over which
`Gt^ab` splits, and then also `Z`, the **algebraic fundamental group** of `G` is the representation
`π₁(G) = X_*(Gt^ab) / X_*(Z)` of `Gal(M/k)`, the cokernel of the map on cocharacters over `M`
induced by `Z → Gt → Gt^ab`. This is Borovoi's fundamental group, which is the quotient of the
cocharacters of a maximal torus of `G` by the coroot lattice: since the derived subgroup of `Gt` is
simply connected, its coroot lattice is the group of cocharacters of a maximal torus of it. This
file works with the cokernel and does not prove the comparison with the coroot lattice.

For a commutative group `S`, the notation `X_*(S)` in this file stands for the integral dual
`Hom(X, ℤ)` of the group `X` of characters of `S` over `M`, which is
`TauCeti.MultiplicativeType.CocharacterGroup`. If `S` splits over `M`, this is the group of
cocharacters of `S` over `M`; without that assumption it need not be. So the definitions make sense
for every `M`, but they have the meaning above only if `Gt^ab` splits over `M`.

The construction depends on the z-extension. We show that it is functorial for commutative squares
of z-extensions, that a homomorphism from `G` to a commutative group `S` induces a map from `π₁(G)`
to `X_*(S)`, and that `π₁(G) → X_*(G)` is bijective if `G` and `Gt` are tori and `Gt` splits over
`M`.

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
  homomorphism from `G` to a commutative group `S`, where `X_*(S) = Hom(X, ℤ)` for the characters
  `X` of `S` over `M`.

## Main results

* `TauCeti.IsZExtension.isShortExact_coverAbelianizationι`: the quotient `Gt → Gt^ab` has the
  derived subgroup of `Gt` as its kernel.
* `TauCeti.IsZExtension.splitsOver_kernelTorus`: if `Gt^ab` splits over `M`, then so does `Z`.
* `TauCeti.IsZExtension.exists_finiteGalois_splitsOver`: in characteristic zero, `Gt^ab` splits over
  a finite Galois extension of `k`.
* `TauCeti.IsZExtension.fundamentalGroupMap_id`, `TauCeti.IsZExtension.fundamentalGroupMap_comp`:
  functoriality.
* `TauCeti.IsZExtension.fundamentalGroupToCocharacter_id_bijective`: the fundamental group of a
  torus that is covered by a torus split over `M` is its group of cocharacters over `M`.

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
`Gt → G`, the quotient of `Gt` by its derived subgroup. As an object it depends only on `Gt`. The
z-extension is an argument because the group is used through instances that need it: its characters
are torsion-free because `Gt` is reductive. -/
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

/-- **The sequence `1 → Gt_der → Gt → Gt^ab → 1` is exact**, for the derived subgroup `Gt_der`. -/
theorem isShortExact_coverAbelianizationι :
    CommHopfAlgCat.IsShortExact h.coverAbelianizationι
      (CommHopfAlgCat.mkQuotient Gt.obj (CommHopfAlgCat.derivedDefiningIdeal Gt.obj)) :=
  CommHopfAlgCat.isShortExact_coinvariantsι_mkQuotient
    (CommHopfAlgCat.isNormal_derivedDefiningIdeal Gt.obj)

/-- The functions on `Gt` which come from `Gt^ab` are those invariant under the derived subgroup. -/
theorem mem_range_coverAbelianizationι_iff {x : Gt.obj} :
    x ∈ Set.range h.coverAbelianizationι.hom ↔
      x ∈ (CommHopfAlgCat.derivedDefiningIdeal (R := k) Gt.obj).coinvariants :=
  SetLike.ext_iff.1 (CommHopfAlgCat.range_hopfSubalgebraι
    (CommHopfAlgCat.isNormal_derivedDefiningIdeal Gt.obj).isHopfSubalgebra_coinvariants) x

/-- Homomorphisms out of `Gt^ab` are determined by their composites with `Gt → Gt^ab`. -/
instance : Mono h.coverAbelianizationι :=
  ConcreteCategory.mono_of_injective _ h.coverAbelianizationι_injective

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

/-- The projection `Gt → Gt^ab` factors through the identity of `Gt^ab`. -/
@[simp]
theorem liftCoverAbelianization_coverAbelianizationι :
    h.liftCoverAbelianization h.coverAbelianizationι = 𝟙 _ :=
  (cancel_mono h.coverAbelianizationι).1 (by simp)

/-- A commutative covering group is its own abelianization. -/
theorem isIso_coverAbelianizationι [Coalgebra.IsCocomm k Gt.obj] : IsIso h.coverAbelianizationι :=
  ⟨h.liftCoverAbelianization (𝟙 Gt.obj), (cancel_mono h.coverAbelianizationι).1 (by simp), by simp⟩

/-- If `Gt^ab` splits over `M`, the absolute Galois group of `M` acts trivially on the characters of
`Gt`, because they are characters of `Gt^ab`. -/
private theorem smul_geometricCharacterGroup_cover_eq {M : Type u} [Field M] [Algebra k M]
    (hab : SplitsOver k M h.coverAbelianization) (σ : Field.absoluteGaloisGroup M)
    (χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.baseChange (K := M) Gt.obj)) :
    σ • χ = χ := by
  let ι := CommHopfAlgCat.baseChangeMap (K := M) h.coverAbelianizationι
  have hι : Function.Injective (CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure M) ι).hom :=
    CommHopfAlgCat.baseChangeMap_injective _
      (CommHopfAlgCat.baseChangeMap_injective _ h.coverAbelianizationι_injective)
  -- As a function on `Gt`, the character `χ` is invariant under the derived subgroup.
  obtain ⟨y, hy⟩ :=
    CommHopfAlgCat.mem_range_baseChangeMap_of_mem_coinvariants_derivedDefiningIdeal ι
    (fun _ ↦ CommHopfAlgCat.mem_range_baseChangeMap_of_mem_coinvariants_derivedDefiningIdeal _
      fun _ ↦ h.mem_range_coverAbelianizationι_iff.2)
    (χ.isGroupLikeElem_val.mem_coinvariants_iff.2 χ.sub_one_mem_derivedDefiningIdeal)
  obtain ⟨g, hg⟩ := (groupLikeBaseChange_bijective (K := AlgebraicClosure M) hab).2
    ⟨y, (isGroupLikeElem_map_iff_of_injective _ hι).1 (hy ▸ χ.isGroupLikeElem_val)⟩
  have hχ : χ = groupLikeBaseChange (ι.hom.mapGroupLike g) := by
    rw [← CommHopfAlgCat.geometricCharacterMap_groupLikeBaseChange, hg]
    exact GroupLike.val_injective (by rw [CommHopfAlgCat.val_geometricCharacterMap, hy])
  rw [hχ, CommHopfAlgCat.smul_groupLikeBaseChange]

/-- **The kernel splits with the abelianization.** If `Gt^ab` splits over `M`, then so does the
kernel `Z` of a z-extension. Every character of the central torus `Z` has a positive power that
extends to `Gt`, so it is fixed by the absolute Galois group of `M`, as the characters of `Z` form a
torsion-free group. -/
theorem splitsOver_kernelTorus {M : Type u} [Field M] [Algebra k M]
    (hab : SplitsOver k M h.coverAbelianization) : SplitsOver k M h.kernelTorus.obj.obj := by
  let Ω := AlgebraicClosure M
  have hex := (h.isShortExact.baseChange M).baseChange Ω
  have hZ := h.kernelTorus.property.baseChange M
  have hcent : (HopfIdeal.kerOfSurjective _ hex.surjective).IsCentral := by
    rw [hex.kerOfSurjective_eq_kernelHopfIdeal,
      ← CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal,
      ← CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal]
    exact CommHopfAlgCat.isCentral_baseChangeHopfIdeal
      (CommHopfAlgCat.isCentral_baseChangeHopfIdeal h.isCentral_kernel)
  have : IsMulTorsionFree (CommHopfAlgCat.geometricCharacterGroup
      (h.kernelTorus.obj.baseChange (K := M)).obj) :=
    CommHopfAlgCat.isMulTorsionFree_geometricCharacterGroup _ (hZ.geometricallyReduced M _)
      (hZ.geometricallyConnected M _)
  rw [splitsOver_iff_groupLikeSpannedProperty_baseChange,
    (hZ.multiplicativeType M _).groupLikeSpannedProperty_iff_forall_smul_eq]
  intro σ ψ
  obtain ⟨n, hn, χ, hχ⟩ := BialgHom.exists_mapGroupLike_eq_pow hex.surjective hcent
    (hZ.multiplicativeType M _).span_groupLike_algebraicClosure_eq_top ψ
  rw [← CommHopfAlgCat.geometricCharacterMap_eq_mapGroupLike] at hχ
  refine IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn.ne' (.all _ _) ?_
  rw [← smul_pow', ← hχ, ← CommHopfAlgCat.geometricCharacterMap_smul,
    h.smul_geometricCharacterGroup_cover_eq hab]

/-- **A splitting field.** In characteristic zero, the abelianization `Gt^ab` of the covering group
of a z-extension splits over a finite Galois extension of `k`. By `splitsOver_kernelTorus` the
kernel `Z` splits over the same extension. -/
theorem exists_finiteGalois_splitsOver [CharZero k] :
    ∃ M : FiniteGaloisIntermediateField k (AlgebraicClosure k),
      SplitsOver k M h.coverAbelianization := by
  let A : FiniteTypeCommHopfAlgCat.{u, u} k :=
    ⟨h.coverAbelianization, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩
  have : Coalgebra.IsCocomm k A.obj := inferInstanceAs (Coalgebra.IsCocomm k h.coverAbelianization)
  have hA : torusCommHopfAlgProperty k A := h.reductive_cover.torus_of_injective_of_isCocomm
    h.coverAbelianizationι h.coverAbelianizationι_injective
  obtain ⟨M, hM⟩ := hA.exists_finiteGalois_split
  exact ⟨M, splitsOver_iff_groupLikeSpannedProperty_baseChange.2 (hM.groupLikeSpanned M _)⟩

end Abelianization

section FundamentalGroup

variable (h : IsZExtension f) (M : Type u) [Field M] [Algebra k M]

/-- The map `X_*(Z) → X_*(Gt^ab)` induced by `Z → Gt → Gt^ab`, as an intertwining map for the action
of `Gal(M/k)`. Here `X_*` is the integral dual of the group of characters over `M`, which is the
group of cocharacters over `M` if `Gt^ab`, and then also `Z`, splits over `M`. -/
noncomputable def kernelCocharacterMap :
    (cocharacterRepresentation k M h.kernelTorus.obj.obj).IntertwiningMap
      (cocharacterRepresentation k M h.coverAbelianization) :=
  cocharacterIntertwiningMap M (h.coverAbelianizationι ≫ h.kernelι).hom

/-- The map `X_*(Z) → X_*(Gt^ab)` is the map on cocharacters induced by `Z → Gt → Gt^ab`. -/
theorem kernelCocharacterMap_def : h.kernelCocharacterMap M =
    cocharacterIntertwiningMap M (h.coverAbelianizationι ≫ h.kernelι).hom :=
  (rfl)

/-- The value of `X_*(Z) → X_*(Gt^ab)` at an element of `X_*(Z)`. -/
@[simp]
theorem kernelCocharacterMap_apply (l : CocharacterGroup k M h.kernelTorus.obj.obj) :
    h.kernelCocharacterMap M l = cocharacterMap M (h.coverAbelianizationι ≫ h.kernelι).hom l := by
  rw [kernelCocharacterMap_def, BialgHom.cocharacterIntertwiningMap_apply]

/-- **The algebraic fundamental group** of the base `G` of a z-extension `1 → Z → Gt → G → 1`: the
quotient `X_*(Gt^ab) / X_*(Z)`, where `X_*` is the integral dual of the group of characters over
`M`. It is meant for extensions `M` of `k` over which `Gt^ab` splits. Then `Z` splits as well, by
`splitsOver_kernelTorus`, and `X_*` is the group of cocharacters over `M`. -/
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
  rw [Subrepresentation.coe_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Subrepresentation.mem_toSubmodule, IntertwiningMap.mem_range']

section Map

variable (h' : IsZExtension f') (h'' : IsZExtension f'') {p : G' ⟶ G} {q : Gt' ⟶ Gt}
  {p' : G'' ⟶ G'} {q' : Gt'' ⟶ Gt'}

variable {M} in
/-- The map `X_*(Gt^ab) → X_*(Gt'^ab)` induced by a morphism of z-extensions restricts to a map
`X_*(Z) → X_*(Z')`, which is induced by a homomorphism `Z → Z'`. -/
theorem exists_comp_kernelCocharacterMap_eq (w : f' ≫ q = p ≫ f) :
    ∃ r : h'.kernelTorus.obj.obj ⟶ h.kernelTorus.obj.obj,
      (cocharacterIntertwiningMap M
        (h.liftCoverAbelianization (h'.coverAbelianizationι ≫ q.hom)).hom).comp
          (h.kernelCocharacterMap M) =
        (h'.kernelCocharacterMap M).comp (cocharacterIntertwiningMap M r.hom) := by
  obtain ⟨r, hr, -⟩ := h'.isShortExact.existsUnique_comp_eq (φ := q.hom ≫ h.kernelι) <| by
    have hw : f'.hom ≫ q.hom = p.hom ≫ f.hom := congrArg (·.hom) w
    rw [reassoc_of% hw, h.isShortExact.comp_eq_unit_comp_counit]
    exact _root_.CommHopfAlgCat.hom_ext (BialgHom.unitBialgHom_comp_counitBialgHom_comp _)
  have hz : h.liftCoverAbelianization (h'.coverAbelianizationι ≫ q.hom) ≫
      h.coverAbelianizationι ≫ h.kernelι = (h'.coverAbelianizationι ≫ h'.kernelι) ≫ r := by
    simp [hr]
  refine ⟨r, ?_⟩
  simp only [kernelCocharacterMap_def, ← BialgHom.cocharacterIntertwiningMap_comp,
    ← _root_.CommHopfAlgCat.hom_comp, hz]

/-- The map `X_*(Gt^ab) → π₁(G')` induced by a morphism of z-extensions vanishes on `X_*(Z)`. -/
private theorem range_kernelCocharacterMap_le_ker_mkQ_comp (w : f' ≫ q = p ≫ f) :
    (h.kernelCocharacterMap M).range.toSubmodule ≤
      LinearMap.ker ((h'.kernelCocharacterMap M).range.mkQ.comp (cocharacterIntertwiningMap M
        (h.liftCoverAbelianization (h'.coverAbelianizationι ≫ q.hom)).hom)).toLinearMap := by
  obtain ⟨r, hr⟩ := h.exists_comp_kernelCocharacterMap_eq (M := M) h' w
  intro x hx
  obtain ⟨l, rfl⟩ := (IntertwiningMap.mem_range' _ _ _ _).1 hx
  exact (h'.exact_kernelCocharacterMap_mkQ M _).2 ⟨_, (DFunLike.congr_fun hr l).symm⟩

/-- **Functoriality of the fundamental group.** A morphism of z-extensions, that is, homomorphisms
`Gt → Gt'` and `G → G'` which commute with the projections, induces a map `π₁(G) → π₁(G')`. It sends
the class of an element of `X_*(Gt^ab)` to the class of its image in `X_*(Gt'^ab)`. -/
noncomputable def fundamentalGroupMap (w : f' ≫ q = p ≫ f) :
    (h.fundamentalGroupRepresentation M).IntertwiningMap (h'.fundamentalGroupRepresentation M) :=
  (h.kernelCocharacterMap M).range.liftQ
    ((h'.kernelCocharacterMap M).range.mkQ.comp
      (cocharacterIntertwiningMap M
        (h.liftCoverAbelianization (h'.coverAbelianizationι ≫ q.hom)).hom))
    (h.range_kernelCocharacterMap_le_ker_mkQ_comp M h' w)

/-- The induced map sends the class of `l` in `X_*(Gt^ab)` to the class of the image of `l` in
`X_*(Gt'^ab)`. -/
@[simp]
theorem fundamentalGroupMap_mk (w : f' ≫ q = p ≫ f)
    (l : CocharacterGroup k M h.coverAbelianization) :
    h.fundamentalGroupMap M h' w (Submodule.Quotient.mk l) =
      Submodule.Quotient.mk (cocharacterMap M
        (h.liftCoverAbelianization (h'.coverAbelianizationι ≫ q.hom)).hom l) :=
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
  have hq : h.liftCoverAbelianization (h''.coverAbelianizationι ≫ q'.hom ≫ q.hom) =
      h'.liftCoverAbelianization (h''.coverAbelianizationι ≫ q'.hom) ≫
        h.liftCoverAbelianization (h'.coverAbelianizationι ≫ q.hom) :=
    (cancel_mono h.coverAbelianizationι).1 (by simp)
  simp [hq, cocharacterMap_comp]

end Map

section Torus

variable {S : CommHopfAlgCat.{u} k} [Coalgebra.IsCocomm k S]

/-- The map `X_*(Gt^ab) → Hom(X, ℤ)` induced by the factorization through `Gt^ab` of a composite
`Gt → G → S` vanishes on `X_*(Z)`, because the composite is trivial on `Z`. -/
private theorem range_kernelCocharacterMap_le_ker_cocharacterIntertwiningMap (s : S ⟶ G.obj) :
    (h.kernelCocharacterMap M).range.toSubmodule ≤ LinearMap.ker
      (cocharacterIntertwiningMap M (h.liftCoverAbelianization (s ≫ f.hom)).hom).toLinearMap := by
  have hz : (h.liftCoverAbelianization (s ≫ f.hom) ≫ h.coverAbelianizationι ≫ h.kernelι).hom =
      (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k S) := by
    simp [h.isShortExact.comp_eq_unit_comp_counit]
  have hs : (cocharacterIntertwiningMap M (h.liftCoverAbelianization (s ≫ f.hom)).hom).comp
      (h.kernelCocharacterMap M) = 0 := by
    rw [kernelCocharacterMap_def, ← BialgHom.cocharacterIntertwiningMap_comp,
      ← _root_.CommHopfAlgCat.hom_comp, hz]
    simp
  intro x hx
  obtain ⟨l, rfl⟩ := (IntertwiningMap.mem_range' _ _ _ _).1 hx
  exact DFunLike.congr_fun hs l

/-- The map `π₁(G) → Hom(X, ℤ)` induced by a homomorphism from `G` to a commutative group `S`, where
`X` is the group of characters of `S` over `M`. If `S` splits over `M`, for instance if `S` is a
torus split by `M`, the target is the group `X_*(S)` of cocharacters of `S` over `M`. The composite
`Gt → G → S` factors through `Gt^ab` and is trivial on `Z`. -/
noncomputable def fundamentalGroupToCocharacter (s : S ⟶ G.obj) :
    (h.fundamentalGroupRepresentation M).IntertwiningMap (cocharacterRepresentation k M S) :=
  (h.kernelCocharacterMap M).range.liftQ
    (cocharacterIntertwiningMap M (h.liftCoverAbelianization (s ≫ f.hom)).hom)
    (h.range_kernelCocharacterMap_le_ker_cocharacterIntertwiningMap M s)

/-- The map `π₁(G) → Hom(X, ℤ)`, for the characters `X` of `S` over `M`, sends the class of an
element of the integral dual of the characters of `Gt^ab` to its image under `Gt^ab → S`. -/
@[simp]
theorem fundamentalGroupToCocharacter_mk (s : S ⟶ G.obj)
    (l : CocharacterGroup k M h.coverAbelianization) :
    h.fundamentalGroupToCocharacter M s (Submodule.Quotient.mk l) =
      cocharacterMap M (h.liftCoverAbelianization (s ≫ f.hom)).hom l :=
  (Subrepresentation.liftQ_mk _ _ _ l).trans (BialgHom.cocharacterIntertwiningMap_apply _ l)

/-- The maps `π₁(G) → Hom(X, ℤ)`, for the characters `X` of `S` over `M`, are compatible with
morphisms of z-extensions. -/
theorem fundamentalGroupToCocharacter_comp_fundamentalGroupMap {h' : IsZExtension f'}
    {p : G' ⟶ G} {q : Gt' ⟶ Gt} (w : f' ≫ q = p ≫ f) (s : S ⟶ G'.obj) :
    (h'.fundamentalGroupToCocharacter M s).comp (h.fundamentalGroupMap M h' w) =
      h.fundamentalGroupToCocharacter M (s ≫ p.hom) := by
  have hw : f'.hom ≫ q.hom = p.hom ≫ f.hom := congrArg (·.hom) w
  have hq : h'.liftCoverAbelianization (s ≫ f'.hom) ≫
      h.liftCoverAbelianization (h'.coverAbelianizationι ≫ q.hom) =
        h.liftCoverAbelianization (s ≫ p.hom ≫ f.hom) :=
    (cancel_mono h.coverAbelianizationι).1 (by simp [hw])
  refine Subrepresentation.quotient_hom_ext _ (DFunLike.ext _ _ fun l ↦ ?_)
  simp [← hq, cocharacterMap_comp]

/-- **The fundamental group of a torus is its group of cocharacters.** If `G` and `Gt` are
commutative, hence tori, and `Gt^ab = Gt` splits over `M`, the map `π₁(G) → X_*(G)` to the
cocharacters over `M` is bijective. This is the exactness of
`0 → X_*(Z) → X_*(Gt) → X_*(G) → 0`. -/
theorem fundamentalGroupToCocharacter_id_bijective [Coalgebra.IsCocomm k G.obj]
    [Coalgebra.IsCocomm k Gt.obj] (hab : SplitsOver k M h.coverAbelianization) :
    Function.Bijective (h.fundamentalGroupToCocharacter M (𝟙 G.obj)) := by
  have := h.isIso_coverAbelianizationι
  have hf : h.liftCoverAbelianization (𝟙 G.obj ≫ f.hom) = f.hom ≫ inv h.coverAbelianizationι :=
    (cancel_mono h.coverAbelianizationι).1 (by simp)
  have hex : CommHopfAlgCat.IsShortExact (h.liftCoverAbelianization (𝟙 G.obj ≫ f.hom))
      (h.coverAbelianizationι ≫ h.kernelι) := by
    rw [hf]
    simpa using
      h.isShortExact.of_iso (.refl _) (asIso h.coverAbelianizationι).symm (.refl _)
  obtain ⟨-, hexact, hsurj⟩ := hex.injective_exact_surjective_cocharacterMap hab
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [fundamentalGroupToCocharacter_mk] at hx
    obtain ⟨z, rfl⟩ := (hexact l).1 hx
    exact (Submodule.Quotient.mk_eq_zero _).2
      ((IntertwiningMap.mem_range' _ _ _ _).2 ⟨z, h.kernelCocharacterMap_apply M z⟩)
  · obtain ⟨l, rfl⟩ := hsurj y
    exact ⟨Submodule.Quotient.mk l, h.fundamentalGroupToCocharacter_mk M _ l⟩

end Torus

end FundamentalGroup

end TauCeti.IsZExtension
