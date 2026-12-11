/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.HopfBaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Radical.Descent
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Descent
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Isomorphism

/-!
# Descent and base change of the unipotent radical

The conditions defining a unipotent-radical candidate — normality, geometric connectedness, and
smooth geometric unipotence of the represented closed subgroup — are all reflected by arbitrary
field extensions. Consequently, a base-changed Hopf ideal cuts out a unipotent-radical candidate
after scalar extension if and only if the original Hopf ideal does.

Together with the isomorphism invariance of the unipotent radical and the inclusion of its base
change in the unipotent radical of the base change, this makes the defining ideals of the unipotent
radicals a radical family (`TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily`). The descent
theorems for radical families then give the invariance of the unipotent radical along separable
algebraic extensions, and along every extension of a perfect field:

1. Along any field extension `K / k`, the `K`-unipotent radical of `K ⊗[k] H` descends to a Hopf
   ideal over `k` if and only if it equals the base change of the `k`-unipotent radical. Along a
   surjective field map every Hopf ideal descends, so the unipotent radical commutes with such
   scalar extensions.
2. For every `k`-algebra equivalence `φ : K ≃ₐ[k] E` of extension fields, `mapBaseChangeHopfIdeal φ`
   transports unipotent-radical candidates over `K` to unipotent-radical candidates over `E`, and
   it carries `unipotentRadicalDefiningIdeal (K ⊗[k] H)` to
   `unipotentRadicalDefiningIdeal (E ⊗[k] H)`. Along a Galois extension the unipotent radical is
   therefore Galois stable, so it descends, and step 1 identifies the descended Hopf ideal with
   `unipotentRadicalDefiningIdeal H`.
3. For an arbitrary separable algebraic extension `K / k`, embed `K` into `SeparableClosure k`,
   which is Galois over `k`. After extension to `SeparableClosure k`, the base change to `K` of
   the unipotent radical over `k` becomes the unipotent radical over `SeparableClosure k`, so by
   step 1, applied over `K`, it is the unipotent radical over `K`.
4. Over a perfect field `k`, the same argument applies to every field extension `K / k`, which
   may be transcendental (not necessarily algebraic), with an algebraic closure `Ω` of `K` in
   place of the separable closure: the automorphisms of the algebraically closed field `Ω` over
   the perfect field `k` fix only `k`, so the unipotent radical over `Ω` descends to `k`.

Over a perfect field `k`, the unipotent radical therefore commutes with every field extension; in
particular the base change of the `k`-unipotent radical to `AlgebraicClosure k` is the geometric
unipotent radical. Combining this defining-ideal identity with scalar extension of normal
coinvariants also identifies `(G ⧸ R_{u,k}(G))_K` with `G_K ⧸ R_{u,K}(G_K)` along every separable
algebraic extension `K / k`. Along a field extension that is not separable algebraic but for which
the two defining ideals are known to agree, the comparisons below are the instances of
`TauCeti.FiniteTypeCommHopfAlgCat.quotientBaseChangeIsoOfEq`,
`TauCeti.CommHopfAlgCat.coinvariantsBaseChangeIsoOfEq`,
`CommHopfAlgCat.mapIso_baseChange_quotientClosedSubgroup` and
`TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_eq_augmentation_iff` for that equality.

## Main declarations

* `TauCeti.HopfIdeal.IsUnipotentRadicalCandidate.of_baseChange` and
  `TauCeti.HopfIdeal.IsUnipotentRadicalCandidate.baseChange_iff`: descent and field-extension
  invariance of unipotent-radical candidates.
* `TauCeti.HopfIdeal.IsUnipotentRadicalCandidate.mapBaseChangeHopfIdeal` and
  `TauCeti.HopfIdeal.IsUnipotentRadicalCandidate.mapBaseChangeHopfIdeal_iff`: transport of
  unipotent-radical candidates along an algebra equivalence of extension fields.
* `TauCeti.FiniteTypeCommHopfAlgCat.isRadicalFamily_unipotentRadicalDefiningIdeal`: the defining
  ideals of the unipotent radicals form a radical family.
* `TauCeti.FiniteTypeCommHopfAlgCat.mapBaseChangeHopfIdeal_unipotentRadicalDefiningIdeal`:
  algebra equivalences of extension fields preserve the unipotent radical.
* `TauCeti.FiniteTypeCommHopfAlgCat.
    exists_baseChangeHopfIdeal_eq_unipotentRadicalDefiningIdeal_iff`:
  the unipotent radical after field extension descends to `k` exactly when it equals the base change
  of the `k`-unipotent radical.
* `TauCeti.FiniteTypeCommHopfAlgCat.
    baseChangeHopfIdeal_unipotentRadicalDefiningIdeal_of_surjective`:
  the unipotent radical commutes with surjective field extensions.
* `TauCeti.FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_unipotentRadicalDefiningIdeal`: the
  defining ideal of the unipotent radical commutes with separable algebraic field extensions.
* `TauCeti.FiniteTypeCommHopfAlgCat.
    baseChangeHopfIdeal_unipotentRadicalDefiningIdeal_of_perfectField`:
  the defining ideal of the unipotent radical commutes with every extension of a perfect field.
* `TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalBaseChangeIso`: the induced isomorphism
  `K ⊗[k] O(R_{u,k}(G)) ≅ O(R_{u,K}(G_K))` of coordinate Hopf algebras.
* `TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalCoinvariantsBaseChangeIso`: the induced
  isomorphism `K ⊗[k] O(G ⧸ R_{u,k}(G)) ≅ O(G_K ⧸ R_{u,K}(G_K))` of the coordinate Hopf algebras
  of the normal affine quotients.
* `TauCeti.FiniteTypeCommHopfAlgCat.
    mapIso_baseChange_quotientClosedSubgroup_unipotentRadicalDefiningIdeal`: the corresponding
  equality of closed subgroup schemes.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 19.9.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), Proposition 1.1.9(1).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti

universe u

noncomputable section

namespace HopfIdeal.IsUnipotentRadicalCandidate

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}

/-- The unipotent-radical candidate conditions descend along arbitrary field extensions. -/
theorem of_baseChange
    (hI : IsUnipotentRadicalCandidate
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I)) :
    IsUnipotentRadicalCandidate H I := by
  let qIso := CommHopfAlgCat.quotientBaseChangeIso (K := K) I
  refine .mk (CommHopfAlgCat.isNormal_of_baseChangeHopfIdeal hI.isNormal) ?_ ?_
  · exact geometricallyConnectedCommHopfAlgProperty.of_baseChange k K _
      ((geometricallyConnectedCommHopfAlgProperty K).prop_of_iso qIso hI.geometricallyConnected)
  · exact smoothUnipotentCommHopfAlgProperty.of_baseChange (K := K) _
      ((smoothUnipotentCommHopfAlgProperty K).prop_of_iso
        (ObjectProperty.isoMk (finiteTypeCommHopfAlgProperty K) qIso) hI.smoothUnipotent)

/-- Being a unipotent-radical candidate is invariant under arbitrary field extension. -/
@[simp]
theorem baseChange_iff :
    IsUnipotentRadicalCandidate
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) ↔
      IsUnipotentRadicalCandidate H I :=
  ⟨of_baseChange, baseChange⟩

/-- Transport along a `k`-algebra equivalence of extension fields preserves unipotent-radical
candidates. -/
theorem mapBaseChangeHopfIdeal {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [Algebra k K₁] [Algebra k K₂] (e : K₁ ≃ₐ[k] K₂)
    {I : HopfIdeal K₁ (FiniteTypeCommHopfAlgCat.baseChange (K := K₁) H)}
    (hI : IsUnipotentRadicalCandidate (FiniteTypeCommHopfAlgCat.baseChange (K := K₁) H) I) :
    IsUnipotentRadicalCandidate (FiniteTypeCommHopfAlgCat.baseChange (K := K₂) H)
      (CommHopfAlgCat.mapBaseChangeHopfIdeal e I) := by
  let _ : Algebra K₁ K₂ := e.toRingHom.toAlgebra
  let _ : IsScalarTower k K₁ K₂ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  rw [FiniteTypeCommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso e
    (fun _ ↦ rfl)]
  exact (hI.baseChange (K := K₂)).comapOfIso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K₁) k K₂ H).symm

/-- Transport along a `k`-algebra equivalence of extension fields preserves and reflects
unipotent-radical candidates. -/
@[simp]
theorem mapBaseChangeHopfIdeal_iff {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [Algebra k K₁] [Algebra k K₂] (e : K₁ ≃ₐ[k] K₂)
    {I : HopfIdeal K₁ (FiniteTypeCommHopfAlgCat.baseChange (K := K₁) H)} :
    IsUnipotentRadicalCandidate (FiniteTypeCommHopfAlgCat.baseChange (K := K₂) H)
        (CommHopfAlgCat.mapBaseChangeHopfIdeal e I) ↔
      IsUnipotentRadicalCandidate (FiniteTypeCommHopfAlgCat.baseChange (K := K₁) H) I := by
  refine ⟨fun h ↦ ?_, mapBaseChangeHopfIdeal e⟩
  simpa only [CommHopfAlgCat.mapBaseChangeHopfIdeal_symm_mapBaseChangeHopfIdeal] using
    h.mapBaseChangeHopfIdeal e.symm

end HopfIdeal.IsUnipotentRadicalCandidate

namespace FiniteTypeCommHopfAlgCat

/-- The defining ideals of the unipotent radicals form a radical family: isomorphisms preserve
the unipotent radical, the base change of the unipotent radical is contained in the unipotent
radical of the base change, and a closed subgroup whose base change is the unipotent radical of
the base change is a unipotent-radical candidate, hence contained in the unipotent radical. -/
theorem isRadicalFamily_unipotentRadicalDefiningIdeal :
    IsRadicalFamily fun (F : Type u) [Field F] (H : FiniteTypeCommHopfAlgCat.{u, u} F) ↦
      unipotentRadicalDefiningIdeal H where
  comapOfSurjective_eq e := comapOfSurjective_unipotentRadicalDefiningIdeal e
  baseChange_le H := unipotentRadicalDefiningIdeal_baseChange_le H
  le_of_baseChangeHopfIdeal_eq H J hJ :=
    unipotentRadicalDefiningIdeal_le H J <| .of_baseChange <|
      hJ.symm ▸ isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal _

section ArbitraryExtension

variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

/-- Along any field extension `K / k`, the `K`-unipotent radical of `K ⊗[k] H` descends to a Hopf
ideal over `k` if and only if it equals the base change of the `k`-unipotent radical of `H`. -/
theorem exists_baseChangeHopfIdeal_eq_unipotentRadicalDefiningIdeal_iff
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (∃ J : HopfIdeal k H,
        CommHopfAlgCat.baseChangeHopfIdeal (K := K) J =
          unipotentRadicalDefiningIdeal (baseChange (K := K) H)) ↔
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) (unipotentRadicalDefiningIdeal H) =
        unipotentRadicalDefiningIdeal (baseChange (K := K) H) :=
  isRadicalFamily_unipotentRadicalDefiningIdeal.exists_baseChangeHopfIdeal_eq_iff H

/-- The unipotent radical commutes with scalar extension along a surjective map of fields. -/
theorem baseChangeHopfIdeal_unipotentRadicalDefiningIdeal_of_surjective
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (h : Function.Surjective (algebraMap k K)) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (unipotentRadicalDefiningIdeal H) =
      unipotentRadicalDefiningIdeal (baseChange (K := K) H) :=
  isRadicalFamily_unipotentRadicalDefiningIdeal.baseChangeHopfIdeal_eq_of_surjective H h

/-- A `k`-algebra equivalence between extension fields transports the defining ideal of the
unipotent radical to the defining ideal of the unipotent radical over the target field. -/
@[simp]
theorem mapBaseChangeHopfIdeal_unipotentRadicalDefiningIdeal
    (e : K ≃ₐ[k] E) (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal e
        (unipotentRadicalDefiningIdeal (baseChange (K := K) H)) =
      unipotentRadicalDefiningIdeal (baseChange (K := E) H) :=
  isRadicalFamily_unipotentRadicalDefiningIdeal.mapBaseChangeHopfIdeal_eq e H

end ArbitraryExtension

section Separable

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsSeparable k K]

/-- **Formation of the unipotent radical commutes with separable algebraic field extensions.**
In particular, when `k` is perfect this applies to `AlgebraicClosure k / k`, identifying the base
change of the `k`-unipotent radical with the geometric unipotent radical. -/
@[simp]
theorem baseChangeHopfIdeal_unipotentRadicalDefiningIdeal
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (unipotentRadicalDefiningIdeal H) =
      unipotentRadicalDefiningIdeal (baseChange (K := K) H) :=
  isRadicalFamily_unipotentRadicalDefiningIdeal.baseChangeHopfIdeal_eq H

/-- Along a separable algebraic field extension, triviality of the unipotent radical is preserved
and reflected by base change. -/
@[simp]
theorem unipotentRadicalDefiningIdeal_baseChange_eq_augmentation_iff
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    unipotentRadicalDefiningIdeal (baseChange (K := K) H) =
        HopfIdeal.augmentation K (baseChange (K := K) H) ↔
      unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H := by
  rw [← baseChangeHopfIdeal_unipotentRadicalDefiningIdeal,
    CommHopfAlgCat.baseChangeHopfIdeal_eq_augmentation_iff]

/-- **Base-change comparison for the unipotent radical** along a separable algebraic field
extension `K / k`: the scalar extension of the coordinate Hopf algebra of `R_{u,k}(G)` is
canonically isomorphic to the coordinate Hopf algebra of `R_{u,K}(G_K)`. -/
def unipotentRadicalBaseChangeIso (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    baseChange (K := K) (unipotentRadical H) ≅ unipotentRadical (baseChange (K := K) H) :=
  quotientBaseChangeIsoOfEq _ _ (baseChangeHopfIdeal_unipotentRadicalDefiningIdeal H)

/-- The unipotent-radical base-change isomorphism commutes with the coordinate quotient maps. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_unipotentRadicalCoordinateMap_comp_unipotentRadicalBaseChangeIso_hom
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    baseChangeMap (K := K) (unipotentRadicalCoordinateMap H) ≫
        (unipotentRadicalBaseChangeIso (K := K) H).hom =
      unipotentRadicalCoordinateMap (baseChange (K := K) H) := by
  simp only [unipotentRadicalBaseChangeIso, unipotentRadicalCoordinateMap_def,
    baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfEq_hom]

/-- The inverse unipotent-radical base-change isomorphism commutes with the coordinate quotient
maps. -/
@[reassoc (attr := simp)]
theorem unipotentRadicalCoordinateMap_comp_unipotentRadicalBaseChangeIso_inv
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    unipotentRadicalCoordinateMap (baseChange (K := K) H) ≫
        (unipotentRadicalBaseChangeIso (K := K) H).inv =
      baseChangeMap (K := K) (unipotentRadicalCoordinateMap H) := by
  simp only [unipotentRadicalBaseChangeIso, unipotentRadicalCoordinateMap_def,
    mkQuotient_comp_quotientBaseChangeIsoOfEq_inv]

/-- **Base-change comparison for the normal affine quotient by the unipotent radical** along a
separable algebraic field extension `K / k`: the scalar extension of the coinvariant coordinate
Hopf algebra of `G ⧸ R_{u,k}(G)` is canonically isomorphic to that of `G_K ⧸ R_{u,K}(G_K)`.
No smoothness or geometric-reducedness hypothesis on `G` is required. -/
def unipotentRadicalCoinvariantsBaseChangeIso (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChange (K := K)
        (CommHopfAlgCat.coinvariants (isNormal_unipotentRadicalDefiningIdeal H)) ≅
      CommHopfAlgCat.coinvariants
        (isNormal_unipotentRadicalDefiningIdeal (baseChange (K := K) H)) :=
  CommHopfAlgCat.coinvariantsBaseChangeIsoOfEq _ _
    (baseChangeHopfIdeal_unipotentRadicalDefiningIdeal H)

/-- The base-change comparison for `G ⧸ R_{u,k}(G)` commutes with the quotient coordinate
inclusions. -/
@[reassoc (attr := simp)]
theorem unipotentRadicalCoinvariantsBaseChangeIso_hom_comp_coinvariantsι
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (unipotentRadicalCoinvariantsBaseChangeIso (K := K) H).hom ≫
        CommHopfAlgCat.coinvariantsι
          (isNormal_unipotentRadicalDefiningIdeal (baseChange (K := K) H)) =
      CommHopfAlgCat.baseChangeMap (K := K)
        (CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal H)) :=
  CommHopfAlgCat.coinvariantsBaseChangeIsoOfEq_hom_comp_coinvariantsι _ _ _

/-- The inverse base-change comparison for `G ⧸ R_{u,k}(G)` commutes with the quotient coordinate
inclusions. -/
@[reassoc (attr := simp)]
theorem unipotentRadicalCoinvariantsBaseChangeIso_inv_comp_baseChangeMap
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (unipotentRadicalCoinvariantsBaseChangeIso (K := K) H).inv ≫
        CommHopfAlgCat.baseChangeMap (K := K)
          (CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal H)) =
      CommHopfAlgCat.coinvariantsι
        (isNormal_unipotentRadicalDefiningIdeal (baseChange (K := K) H)) :=
  CommHopfAlgCat.coinvariantsBaseChangeIsoOfEq_inv_comp_baseChangeMap _ _ _

/-- **Scheme-level base change of the unipotent radical.** Along a separable algebraic field
extension `K / k`, the base change of the closed subgroup scheme `R_{u,k}(G) ≤ G` along
`Spec K ⟶ Spec k` agrees, under `hopfSpecBaseChangeGrpIso`, with `R_{u,K}(G_K) ≤ G_K`. -/
theorem mapIso_baseChange_quotientClosedSubgroup_unipotentRadicalDefiningIdeal
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    ClosedSubgroupScheme.mapIso (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (S := K) H.obj)
        ((CommHopfAlgCat.quotientClosedSubgroup H.obj (unipotentRadicalDefiningIdeal H)).baseChange
          (Spec.map (CommRingCat.ofHom (algebraMap k K)))) =
      CommHopfAlgCat.quotientClosedSubgroup (CommHopfAlgCat.baseChange (K := K) H.obj)
        (unipotentRadicalDefiningIdeal (baseChange (K := K) H)) := by
  rw [_root_.CommHopfAlgCat.mapIso_baseChange_quotientClosedSubgroup,
    baseChangeHopfIdeal_unipotentRadicalDefiningIdeal]

end Separable

section PerfectField

variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]

/-- **Formation of the unipotent radical commutes with every extension of a perfect field.** The
extension `K / k` may be transcendental (not necessarily algebraic). Over an imperfect ground
field this holds along separable algebraic extensions
(`baseChangeHopfIdeal_unipotentRadicalDefiningIdeal`), and only the inclusion
`unipotentRadicalDefiningIdeal_baseChange_le` holds in general. -/
@[simp]
theorem baseChangeHopfIdeal_unipotentRadicalDefiningIdeal_of_perfectField
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (unipotentRadicalDefiningIdeal H) =
      unipotentRadicalDefiningIdeal (baseChange (K := K) H) :=
  isRadicalFamily_unipotentRadicalDefiningIdeal.baseChangeHopfIdeal_eq_of_perfectField H

/-- Over a perfect field, triviality of the unipotent radical is preserved and reflected by every
field extension. -/
@[simp]
theorem unipotentRadicalDefiningIdeal_baseChange_eq_augmentation_iff_of_perfectField
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    unipotentRadicalDefiningIdeal (baseChange (K := K) H) =
        HopfIdeal.augmentation K (baseChange (K := K) H) ↔
      unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H :=
  isRadicalFamily_unipotentRadicalDefiningIdeal.baseChange_eq_augmentation_iff_of_perfectField
    H

end PerfectField

end FiniteTypeCommHopfAlgCat

end

end TauCeti
