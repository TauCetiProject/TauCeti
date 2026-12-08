/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.HopfBaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.BaseChange
import Mathlib.FieldTheory.IsSepClosed
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Descent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Descent
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Isomorphism

/-!
# Descent and separable base change of the solvable radical

The conditions defining a solvable-radical candidate — normality, geometric connectedness,
smoothness and solvability of the geometric points of the represented closed subgroup — are all
reflected by arbitrary field extensions. Consequently, a base-changed Hopf ideal cuts out a
solvable-radical candidate after scalar extension if and only if the original Hopf ideal does.

Combined with Galois descent of Hopf ideals, this yields invariance of the solvable radical `R(G)`
along separable algebraic extensions:

1. Along any field extension `K / k`, the solvable radical of `K ⊗[k] H` descends to a Hopf ideal
   over `k` if and only if it equals the base change of the solvable radical of `H`. Along a
   surjective field map every Hopf ideal descends, so the solvable radical commutes with such
   scalar extensions. In particular, passing from an algebraically closed field to its algebraic
   closure introduces no new radical candidates.
2. A `k`-algebra equivalence `φ : K ≃ₐ[k] E` of extension fields is a surjective field map, so by
   step 1 and isomorphism invariance of the radical, `mapBaseChangeHopfIdeal φ` carries
   `solvableRadicalDefiningIdeal (K ⊗[k] H)` to `solvableRadicalDefiningIdeal (E ⊗[k] H)`. When
   `L / k` is Galois (possibly infinite), taking `E = K = L` and applying
   `existsUnique_baseChangeHopfIdeal_eq_iff` descends `solvableRadicalDefiningIdeal (L ⊗[k] H)` to
   a Hopf ideal of `H`, which step 1 identifies with `solvableRadicalDefiningIdeal H`.
3. For an arbitrary separable algebraic extension `K / k`, embedding `K` into `SeparableClosure k`
   makes both `SeparableClosure k / k` and `SeparableClosure k / K` Galois, and faithful flatness
   reflects equality of the two defining ideals over `K ⊗[k] H`.

Over a perfect field `k`, every algebraic extension is separable, so this applies in particular to
`AlgebraicClosure k / k` and identifies the base change of the solvable radical over `k` with the
geometric solvable radical. Combining this defining-ideal identity with scalar
extension of normal coinvariants also identifies `(G ⧸ R(G))_K` with `G_K ⧸ R(G_K)` along every
separable algebraic extension `K / k`. Along an inseparable extension only the inclusion
`TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_baseChange_le` holds in general.

Candidate descent reuses Borel-candidate descent together with normality descent.

## Main declarations

* `TauCeti.HopfIdeal.IsSolvableRadicalCandidate.of_baseChange` and
  `TauCeti.HopfIdeal.IsSolvableRadicalCandidate.baseChange_iff`: descent and field-extension
  invariance of solvable-radical candidates.
* `TauCeti.FiniteTypeCommHopfAlgCat.mapBaseChangeHopfIdeal_solvableRadicalDefiningIdeal`:
  algebra equivalences of extension fields preserve the solvable radical.
* `TauCeti.FiniteTypeCommHopfAlgCat.
    exists_baseChangeHopfIdeal_eq_solvableRadicalDefiningIdeal_iff`:
  the solvable radical after field extension descends to `k` exactly when it equals the base change
  of the solvable radical over `k`.
* `TauCeti.FiniteTypeCommHopfAlgCat.
    baseChangeHopfIdeal_solvableRadicalDefiningIdeal_of_surjective`:
  the solvable radical commutes with surjective field extensions.
* `TauCeti.FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_solvableRadicalDefiningIdeal`: the
  defining ideal of the solvable radical commutes with separable algebraic field extensions.
* `TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalBaseChangeIso`: the induced coordinate
  Hopf-algebra isomorphism `K ⊗[k] R(G) ≅ R(G_K)`.
* `TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalCoinvariantsBaseChangeIso`: the induced
  coordinate Hopf-algebra isomorphism for the normal affine quotient `(G ⧸ R(G))_K ≅
  G_K ⧸ R(G_K)`.
* `TauCeti.FiniteTypeCommHopfAlgCat.
    mapIso_baseChange_quotientClosedSubgroup_solvableRadicalDefiningIdeal`: the corresponding
  equality of closed subgroup schemes.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2 and Proposition 19.1.
* `TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Descent`: proves the analogous statements for
  the unipotent radical (Milne, Proposition 19.9), whose formal organization this file follows.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti

universe u

noncomputable section

namespace HopfIdeal.IsSolvableRadicalCandidate

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}

/-- The solvable-radical candidate conditions descend under field extension. -/
theorem of_baseChange
    (hI : IsSolvableRadicalCandidate
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I)) :
    IsSolvableRadicalCandidate H I :=
  (HopfIdeal.IsBorelCandidate.of_baseChange
    (H := H.obj) hI.isBorelCandidate).isSolvableRadicalCandidate_of_isNormal
    (CommHopfAlgCat.isNormal_of_baseChangeHopfIdeal hI.isNormal)

/-- Being a solvable-radical candidate is invariant under field extension. -/
@[simp]
theorem baseChange_iff :
    IsSolvableRadicalCandidate
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) ↔
      IsSolvableRadicalCandidate H I :=
  ⟨of_baseChange, baseChange⟩

end HopfIdeal.IsSolvableRadicalCandidate

namespace FiniteTypeCommHopfAlgCat

section ArbitraryExtension

variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

/-- Along any field extension `K / k`, the solvable radical of `K ⊗[k] H` descends to a Hopf ideal
over `k` if and only if it equals the base change of the solvable radical of `H`. -/
theorem exists_baseChangeHopfIdeal_eq_solvableRadicalDefiningIdeal_iff
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (∃ J : HopfIdeal k H,
        CommHopfAlgCat.baseChangeHopfIdeal (K := K) J =
          solvableRadicalDefiningIdeal (baseChange (K := K) H)) ↔
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) (solvableRadicalDefiningIdeal H) =
        solvableRadicalDefiningIdeal (baseChange (K := K) H) := by
  constructor
  · rintro ⟨J, hJ⟩
    apply le_antisymm _ (solvableRadicalDefiningIdeal_baseChange_le H)
    rw [← hJ]
    apply CommHopfAlgCat.baseChangeHopfIdeal_mono
    exact solvableRadicalDefiningIdeal_le H J <|
      HopfIdeal.IsSolvableRadicalCandidate.of_baseChange <|
        hJ.symm ▸ isSolvableRadicalCandidate_solvableRadicalDefiningIdeal (baseChange (K := K) H)
  · intro h
    exact ⟨solvableRadicalDefiningIdeal H, h⟩

/-- The solvable radical commutes with scalar extension along a surjective map of fields.
This applies, in particular, to algebraic extensions of algebraically closed fields. -/
theorem baseChangeHopfIdeal_solvableRadicalDefiningIdeal_of_surjective
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (h : Function.Surjective (algebraMap k K)) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (solvableRadicalDefiningIdeal H) =
      solvableRadicalDefiningIdeal (baseChange (K := K) H) :=
  (exists_baseChangeHopfIdeal_eq_solvableRadicalDefiningIdeal_iff H).mp
    (CommHopfAlgCat.baseChangeHopfIdeal_surjective (H := H.obj) h _)

/-- A `k`-algebra equivalence between extension fields transports the defining ideal of the
solvable radical to the defining ideal of the solvable radical over the target field. -/
@[simp]
theorem mapBaseChangeHopfIdeal_solvableRadicalDefiningIdeal
    (e : K ≃ₐ[k] E) (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal e
        (solvableRadicalDefiningIdeal (baseChange (K := K) H)) =
      solvableRadicalDefiningIdeal (baseChange (K := E) H) := by
  let _ : Algebra K E := e.toRingHom.toAlgebra
  have _ : IsScalarTower k K E :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  rw [CommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso e (fun _ ↦ rfl),
    baseChangeHopfIdeal_solvableRadicalDefiningIdeal_of_surjective _ e.surjective,
    ← comapOfSurjective_solvableRadicalDefiningIdeal (baseChangeTowerIso (E := K) k E H).symm]
  simp only [Iso.symm_hom, toBialgHom, baseChangeTowerIso_inv_hom]

/-- Along a Galois extension `K / k`, the defining Hopf ideal of the solvable radical commutes
with base change. -/
private theorem baseChangeHopfIdeal_solvableRadicalDefiningIdeal_of_isGalois
    [IsGalois k K] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (solvableRadicalDefiningIdeal H) =
      solvableRadicalDefiningIdeal (baseChange (K := K) H) := by
  apply (exists_baseChangeHopfIdeal_eq_solvableRadicalDefiningIdeal_iff H).mp
  refine ((CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff (H := H.obj)
    (solvableRadicalDefiningIdeal (baseChange (K := K) H))).mpr ?_).exists
  exact fun σ ↦ mapBaseChangeHopfIdeal_solvableRadicalDefiningIdeal σ H

end ArbitraryExtension

section Separable

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsSeparable k K]

/-- **Formation of the solvable radical commutes with separable algebraic field extensions.**
In particular, when `k` is perfect this applies to `AlgebraicClosure k / k`, identifying the base
change of the solvable radical over `k` with the geometric solvable radical. -/
@[simp]
theorem baseChangeHopfIdeal_solvableRadicalDefiningIdeal
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (solvableRadicalDefiningIdeal H) =
      solvableRadicalDefiningIdeal (baseChange (K := K) H) := by
  let Ω := SeparableClosure k
  let ι : K →ₐ[k] Ω := IsSepClosed.lift
  let _ : Algebra K Ω := ι.toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have : IsGalois K Ω := IsGalois.tower_top_of_isGalois k K Ω
  apply CommHopfAlgCat.baseChangeHopfIdeal_injective (K := Ω)
  rw [CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal k Ω (E := K),
    baseChangeHopfIdeal_solvableRadicalDefiningIdeal_of_isGalois (K := Ω) H,
    baseChangeHopfIdeal_solvableRadicalDefiningIdeal_of_isGalois (K := Ω) (baseChange (K := K) H),
    ← comapOfSurjective_solvableRadicalDefiningIdeal (baseChangeTowerIso (E := K) k Ω H)]
  ext y
  simp only [HopfIdeal.mem_comapOfSurjective, toBialgHom, baseChangeTowerIso_hom_hom]

/-- Along a separable algebraic field extension, triviality of the solvable radical is preserved
and reflected by base change. -/
@[simp]
theorem solvableRadicalDefiningIdeal_baseChange_eq_augmentation_iff
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    solvableRadicalDefiningIdeal (baseChange (K := K) H) =
        HopfIdeal.augmentation K (baseChange (K := K) H) ↔
      solvableRadicalDefiningIdeal H = HopfIdeal.augmentation k H := by
  rw [← baseChangeHopfIdeal_solvableRadicalDefiningIdeal,
    ← CommHopfAlgCat.baseChangeHopfIdeal_augmentation]
  exact (CommHopfAlgCat.baseChangeHopfIdeal_injective (K := K)).eq_iff

/-- **Base-change comparison for the solvable radical** along a separable algebraic field
extension `K / k`: the scalar extension of the coordinate Hopf algebra of `R(G)` is canonically
isomorphic to the coordinate Hopf algebra of `R(G_K)`. -/
def solvableRadicalBaseChangeIso (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    baseChange (K := K) (solvableRadical H) ≅ solvableRadical (baseChange (K := K) H) :=
  ObjectProperty.isoMk _ <|
    CommHopfAlgCat.quotientBaseChangeIsoOfMapEq
      (solvableRadicalDefiningIdeal H)
      (solvableRadicalDefiningIdeal (baseChange (K := K) H))
      (Iso.refl (CommHopfAlgCat.baseChange (K := K) H.obj))
      (by
        rw [Iso.refl_hom, ← _root_.CommHopfAlgCat.ofHom_id, _root_.CommHopfAlgCat.hom_ofHom,
          HopfIdeal.map_id, baseChangeHopfIdeal_solvableRadicalDefiningIdeal])

/-- The solvable-radical base-change isomorphism commutes with the coordinate quotient maps. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_solvableRadicalCoordinateMap_comp_solvableRadicalBaseChangeIso_hom
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    baseChangeMap (K := K) (solvableRadicalCoordinateMap H) ≫
        (solvableRadicalBaseChangeIso (K := K) H).hom =
      solvableRadicalCoordinateMap (baseChange (K := K) H) := by
  apply ObjectProperty.hom_ext
  simp only [solvableRadicalBaseChangeIso, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.isoMk_hom, solvableRadicalCoordinateMap_def, ObjectProperty.homMk_hom,
    CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom,
    Iso.refl_hom, Category.id_comp]

/-- The inverse solvable-radical base-change isomorphism commutes with the coordinate quotient
maps. -/
@[reassoc (attr := simp)]
theorem solvableRadicalCoordinateMap_comp_solvableRadicalBaseChangeIso_inv
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    solvableRadicalCoordinateMap (baseChange (K := K) H) ≫
        (solvableRadicalBaseChangeIso (K := K) H).inv =
      baseChangeMap (K := K) (solvableRadicalCoordinateMap H) := by
  rw [← baseChangeMap_solvableRadicalCoordinateMap_comp_solvableRadicalBaseChangeIso_hom H,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Base-change comparison for the normal affine quotient by the solvable radical** along a
separable algebraic field extension `K / k`: the scalar extension of the coinvariant coordinate
Hopf algebra of `G ⧸ R(G)` is canonically isomorphic to that of `G_K ⧸ R(G_K)`.
No smoothness or geometric-reducedness hypothesis on `G` is required. -/
def solvableRadicalCoinvariantsBaseChangeIso (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChange (K := K)
        (CommHopfAlgCat.coinvariants (isNormal_solvableRadicalDefiningIdeal H)) ≅
      CommHopfAlgCat.coinvariants
        (isNormal_solvableRadicalDefiningIdeal (baseChange (K := K) H)) :=
  CommHopfAlgCat.coinvariantsBaseChangeIso (K := K)
      (isNormal_solvableRadicalDefiningIdeal H) ≪≫
    eqToIso (CommHopfAlgCat.coinvariants_eq_of_eq _ _
      (baseChangeHopfIdeal_solvableRadicalDefiningIdeal (K := K) H))

/-- The base-change comparison for `G ⧸ R(G)` commutes with the quotient coordinate
inclusions. -/
@[reassoc (attr := simp)]
theorem solvableRadicalCoinvariantsBaseChangeIso_hom_comp_coinvariantsι
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (solvableRadicalCoinvariantsBaseChangeIso (K := K) H).hom ≫
        CommHopfAlgCat.coinvariantsι
          (isNormal_solvableRadicalDefiningIdeal (baseChange (K := K) H)) =
      CommHopfAlgCat.baseChangeMap (K := K)
        (CommHopfAlgCat.coinvariantsι (isNormal_solvableRadicalDefiningIdeal H)) := by
  rw [solvableRadicalCoinvariantsBaseChangeIso, Iso.trans_hom, eqToIso.hom, Category.assoc,
    CommHopfAlgCat.eqToHom_comp_coinvariantsι _ _
      (baseChangeHopfIdeal_solvableRadicalDefiningIdeal (K := K) H),
    CommHopfAlgCat.coinvariantsBaseChangeIso_hom_comp_coinvariantsι]

/-- The inverse base-change comparison for `G ⧸ R(G)` commutes with the quotient coordinate
inclusions. -/
@[reassoc (attr := simp)]
theorem solvableRadicalCoinvariantsBaseChangeIso_inv_comp_baseChangeMap
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (solvableRadicalCoinvariantsBaseChangeIso (K := K) H).inv ≫
        CommHopfAlgCat.baseChangeMap (K := K)
          (CommHopfAlgCat.coinvariantsι (isNormal_solvableRadicalDefiningIdeal H)) =
      CommHopfAlgCat.coinvariantsι
        (isNormal_solvableRadicalDefiningIdeal (baseChange (K := K) H)) := by
  rw [← solvableRadicalCoinvariantsBaseChangeIso_hom_comp_coinvariantsι, Iso.inv_hom_id_assoc]

/-- **Scheme-level base change of the solvable radical.** Along a separable algebraic field
extension `K / k`, the base change of the closed subgroup scheme `R(G) ≤ G` along
`Spec K ⟶ Spec k` agrees, under `hopfSpecBaseChangeGrpIso`, with `R(G_K) ≤ G_K`. -/
theorem mapIso_baseChange_quotientClosedSubgroup_solvableRadicalDefiningIdeal
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    ClosedSubgroupScheme.mapIso (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (S := K) H.obj)
        ((CommHopfAlgCat.quotientClosedSubgroup H.obj (solvableRadicalDefiningIdeal H)).baseChange
          (Spec.map (CommRingCat.ofHom (algebraMap k K)))) =
      CommHopfAlgCat.quotientClosedSubgroup (CommHopfAlgCat.baseChange (K := K) H.obj)
        (solvableRadicalDefiningIdeal (baseChange (K := K) H)) := by
  rw [_root_.CommHopfAlgCat.mapIso_baseChange_quotientClosedSubgroup,
    baseChangeHopfIdeal_solvableRadicalDefiningIdeal]

end Separable

end FiniteTypeCommHopfAlgCat

end

end TauCeti
