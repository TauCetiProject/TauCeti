/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Comparison
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Dense
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Comparison.Descent
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Points
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Comparison
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Generation
import TauCeti.FieldTheory.IsAlgClosed.Units

/-!
# Comparison of Chevalley data over `ℤ`

Let `D` and `E` be Chevalley data of the same Dynkin type, with group schemes `G_D` and `G_E` over
`ℤ`. They may use different representations, lattices and weight bases. Let `Λ(D)` and `Λ(E)` be
their character lattices, and suppose `Λ(E) ≤ Λ(D)`. Over a field `K` there is Chevalley's
comparison `extendedElementaryComparison`, a homomorphism of abstract groups that is the identity on
root elements and restricts characters on the torus. This file constructs it over `ℤ`: a
homomorphism of Hopf algebras from the coordinate algebra of `G_E` to that of `G_D`, and the induced
homomorphisms `D(A) → E(A)` for every commutative ring `A`, natural in `A`.

The construction applies `TauCeti.DynkinType.ChevalleyDatum.existsUnique_hom_of_forall_isAlgClosed`
to the comparisons over algebraically closed fields. So it needs neither the integral charts of the
big cell nor an intertwiner between the two representations.

When `Λ(E) = Λ(D)` the comparison is an isomorphism, whose inverse is the reverse comparison. So the
group scheme, with its root subgroups and its torus, depends only on the type and the character
lattice. The group schemes themselves are compared in
`TauCeti.Algebra.AlgebraicGroup.Chevalley.Comparison.Scheme`.

## Main definitions

All declarations are in the namespace `TauCeti.DynkinType.ChevalleyDatum`.

* `comparisonCoordinateMap`: the comparison on coordinate Hopf algebras over `ℤ`.
* `comparisonPoints`: the comparison on points over a commutative ring.
* `comparisonPointsEquiv`: the isomorphism on points when the character lattices are equal.

## Main results

* `comparisonCoordinateMap_comp_rootSubgroupCoordinateMap`,
  `comparisonCoordinateMap_comp_torusCoordinateMap` and `eq_comparisonCoordinateMap`: the comparison
  is compatible with all root subgroups, restricts characters, and is determined by compatibility
  with the root subgroups of the simple roots and their negatives.
* `comparisonCoordinateMap_self` and `comparisonCoordinateMap_comp`: identity and composition.
* `comparisonPoints_rootSubgroupPoints`, `comparisonPoints_torusPoints` and `comparisonPoints_map`:
  the values on points, and naturality in the value ring.
* `comparisonPoints_eq_extendedElementaryComparison`: over a field it is Chevalley's comparison.
* `comparisonPoints_surjective` and `comparisonCoordinateMap_injective`: the comparison is
  surjective on points over a local ring if restriction of characters is, and it is injective on
  coordinate algebras.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, Théorème 4.1 and
  Corollaire 5.1.
* B. Conrad, *Reductive Group Schemes*, Theorems 6.1.16 and 6.1.17.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Corollary 5 to Theorem 4′.
-/

public section

open AlgebraicGeometry CategoryTheory WithConv

universe u v

namespace TauCeti.DynkinType.ChevalleyDatum

noncomputable section

variable {t : DynkinType} {ht : t.Valid} (D E F : ChevalleyDatum t ht)

/-! ## The comparison on coordinate algebras -/

/-- The defining property of the comparison: it exists and is unique, by descent from
algebraically closed fields. -/
private theorem existsUnique_comparisonCoordinateMap (h : E.weightLattice ≤ D.weightLattice) :
    ∃! f : E.coordinateHopfAlgebra ⟶ D.coordinateHopfAlgebra,
      (∀ i, f ≫ D.rootSubgroupCoordinateMap (t.simpleIndex ht i) =
        E.rootSubgroupCoordinateMap (t.simpleIndex ht i)) ∧
      (∀ i, f ≫ D.rootSubgroupCoordinateMap ((t.simplyConnectedRootDatum ht).reflectionPerm
          (t.simpleIndex ht i) (t.simpleIndex ht i)) =
        E.rootSubgroupCoordinateMap ((t.simplyConnectedRootDatum ht).reflectionPerm
          (t.simpleIndex ht i) (t.simpleIndex ht i))) ∧
      f ≫ D.torusCoordinateMap = E.torusCoordinateMap ≫ (DiagonalizableGroup.coordinateMap ℤ
        (SplitTorus.characterGroupMapOfLinearMap (D.weightLatticeInclusion E h))).hom := by
  refine D.existsUnique_hom_of_forall_isAlgClosed _ _ _ fun k _ _ _ ↦ ?_
  let e : WithConv (E.coordinateHopfAlgebra →ₐ[ℤ] k) ≃* E.points k :=
    (E.pointsPresentation k).mulEquiv (A := CommAlgCat.of ℤ k)
  let c : D.points k →* D.extendedElementarySubgroup k :=
    (MonoidHom.id _).codRestrict _ fun x ↦ by
      rw [D.extendedElementarySubgroup_eq_top k]
      trivial
  have hroot (γ q) : ((e.symm.toMonoidHom.comp (extendedElementaryComparison k E h)).comp c)
      (D.rootSubgroupPoints γ k (AdditiveGroup.gaPointsMulEquiv q)) =
        (E.rootSubgroupCoordinateMap γ).hom.mapDomain q := by
    refine e.symm_apply_eq.mpr ?_
    exact (extendedElementaryComparison_rootSubgroupPoints E h γ _).trans
      (E.mulEquiv_mapDomain_rootSubgroupCoordinateMap γ k q).symm
  refine ⟨_, fun i q ↦ hroot _ q, fun i q ↦ hroot _ q, fun q ↦ e.symm_apply_eq.mpr ?_⟩
  refine (extendedElementaryComparison_torusPoints E h _).trans ?_
  rw [torusRestriction_def, ← SplitTorus.pointsMulEquiv_mapDomain_characterGroupMapOfLinearMap,
    ← mulEquiv_mapDomain_torusCoordinateMap, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- **The comparison of Chevalley data on coordinate algebras.** For Chevalley data `D` and `E` of
the same type with `Λ(E) ≤ Λ(D)`, the homomorphism of Hopf algebras over `ℤ` from the coordinate
algebra of `E` to that of `D`. It is the only one that is compatible with the root subgroups of the
simple roots and their negatives, and it restricts characters on the tori. -/
def comparisonCoordinateMap (h : E.weightLattice ≤ D.weightLattice) :
    E.coordinateHopfAlgebra ⟶ D.coordinateHopfAlgebra :=
  (D.existsUnique_comparisonCoordinateMap E h).choose

/-- The comparison restricts characters: on coordinate algebras of tori it is the map induced by
the inclusion `Λ(E) ≤ Λ(D)`. -/
@[reassoc (attr := simp)]
theorem comparisonCoordinateMap_comp_torusCoordinateMap (h : E.weightLattice ≤ D.weightLattice) :
    D.comparisonCoordinateMap E h ≫ D.torusCoordinateMap =
      E.torusCoordinateMap ≫ (DiagonalizableGroup.coordinateMap ℤ
        (SplitTorus.characterGroupMapOfLinearMap (D.weightLatticeInclusion E h))).hom :=
  (D.existsUnique_comparisonCoordinateMap E h).choose_spec.1.2.2

/-! ## The comparison on points -/

/-- **The comparison of Chevalley data on points** over a commutative ring `A`. It is the
homomorphism `D(A) → E(A)` given by `comparisonCoordinateMap`. -/
def comparisonPoints (h : E.weightLattice ≤ D.weightLattice) (A : Type v) [CommRing A] :
    D.points A →* E.points A :=
  (((E.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).toMonoidHom.comp
    ((D.comparisonCoordinateMap E h).hom.mapDomain)).comp
      ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).symm.toMonoidHom

variable {D} (h : E.weightLattice ≤ D.weightLattice)

/-- On points over a commutative ring `A`, `comparisonCoordinateMap` is `comparisonPoints`. -/
-- With plain `simp` this never applies, because `mapDomain_apply` rewrites the left side first.
@[simp↓]
theorem mulEquiv_mapDomain_comparisonCoordinateMap (A : Type v) [CommRing A] [i : Algebra ℤ A]
    (q : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
    (E.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
        ((D.comparisonCoordinateMap E h).hom.mapDomain q) =
      D.comparisonPoints E h A
        ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) q) := by
  -- `D.comparisonPoints E h A` uses the canonical `ℤ`-algebra structure on `A`.
  obtain rfl : i = Ring.toIntAlgebra A := Subsingleton.elim _ _
  exact congrArg (fun q ↦ (E.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
    ((D.comparisonCoordinateMap E h).hom.mapDomain q))
      (((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).symm_apply_apply q).symm

/-- The representing equivalence is natural in the value ring, for value rings in different
universes. -/
private theorem map_mulEquiv_toConv {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (f : A →+* B) (p : D.coordinateHopfAlgebra →ₐ[ℤ] A) :
    (D.pointsPresentation A).map (D.pointsPresentation B) f
        ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) (toConv p)) =
      (D.pointsPresentation B).mulEquiv (A := CommAlgCat.of ℤ B)
        (toConv (f.toIntAlgHom.comp p)) := by
  rw [← map_universalPoint, ← map_universalPoint, ← MonoidHom.comp_apply,
    ← GeneralLinear.IntegralPointsPresentation.map_comp]
  rfl

/-- **The comparison is natural in the value ring.** -/
@[simp]
theorem comparisonPoints_map {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (g : D.points A) :
    D.comparisonPoints E h B ((D.pointsPresentation A).map (D.pointsPresentation B) f g) =
      (E.pointsPresentation A).map (E.pointsPresentation B) f (D.comparisonPoints E h A g) := by
  obtain ⟨p, rfl⟩ := ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).surjective g
  rw [← mulEquiv_mapDomain_comparisonCoordinateMap, ← toConv_ofConv p, map_mulEquiv_toConv,
    ← mulEquiv_mapDomain_comparisonCoordinateMap, BialgHom.mapDomain_apply,
    BialgHom.mapDomain_apply, map_mulEquiv_toConv, ofConv_toConv, ofConv_toConv, AlgHom.comp_assoc]

/-- The comparison on points is compatible with a root subgroup if it is on coordinate algebras. -/
private theorem comparisonPoints_rootSubgroupPoints_of_comp {γ : Fin t.numRoots}
    (hγ : D.comparisonCoordinateMap E h ≫ D.rootSubgroupCoordinateMap γ =
      E.rootSubgroupCoordinateMap γ) (A : Type v) [CommRing A] (u : Multiplicative A) :
    D.comparisonPoints E h A (D.rootSubgroupPoints γ A u) = E.rootSubgroupPoints γ A u := by
  obtain ⟨q, rfl⟩ := (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).surjective u
  rw [← mulEquiv_mapDomain_rootSubgroupCoordinateMap,
    ← mulEquiv_mapDomain_rootSubgroupCoordinateMap,
    ← mulEquiv_mapDomain_comparisonCoordinateMap, ← hγ, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- **The comparison matches every root subgroup**, with the same parameter: it sends `x_γ(u)` in
`D(A)` to `x_γ(u)` in `E(A)`. -/
@[simp]
theorem comparisonPoints_rootSubgroupPoints (γ : Fin t.numRoots) (A : Type v) [CommRing A]
    (u : Multiplicative A) :
    D.comparisonPoints E h A (D.rootSubgroupPoints γ A u) = E.rootSubgroupPoints γ A u :=
  have hs := (D.existsUnique_comparisonCoordinateMap E h).choose_spec.1
  D.map_rootSubgroupPoints_of_simple E (RingHom.id A) (D.comparisonPoints E h A)
    (fun i _ ↦ comparisonPoints_rootSubgroupPoints_of_comp E h (hs.1 i) A _)
    (fun i _ ↦ comparisonPoints_rootSubgroupPoints_of_comp E h (hs.2.1 i) A _) γ u.toAdd

/-- **The comparison restricts characters on the torus**: it sends `T_D(s)` to `T_E(res s)`. -/
@[simp]
theorem comparisonPoints_torusPoints (A : Type v) [CommRing A] (s : Fin t.rank → Aˣ) :
    D.comparisonPoints E h A (D.torusPoints A s) = E.torusPoints A (D.torusRestriction E h s) := by
  obtain ⟨q, rfl⟩ := (SplitTorus.pointsMulEquiv (R := ℤ) (A := A)).surjective s
  rw [← mulEquiv_mapDomain_torusCoordinateMap, ← mulEquiv_mapDomain_comparisonCoordinateMap,
    torusRestriction_def, ← SplitTorus.pointsMulEquiv_mapDomain_characterGroupMapOfLinearMap,
    ← mulEquiv_mapDomain_torusCoordinateMap, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    ← _root_.CommHopfAlgCat.hom_comp, comparisonCoordinateMap_comp_torusCoordinateMap,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- **The comparison matches every root subgroup** on coordinate algebras. -/
@[reassoc (attr := simp)]
theorem comparisonCoordinateMap_comp_rootSubgroupCoordinateMap (γ : Fin t.numRoots) :
    D.comparisonCoordinateMap E h ≫ D.rootSubgroupCoordinateMap γ =
      E.rootSubgroupCoordinateMap γ := by
  -- Compare the two maps at the universal point of `𝔾ₐ`.
  have h1 := comparisonPoints_rootSubgroupPoints E h γ (SymmetricAlgebra ℤ ℤ)
    (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (toConv (AlgHom.id ℤ (SymmetricAlgebra ℤ ℤ))))
  rw [← mulEquiv_mapDomain_rootSubgroupCoordinateMap,
    ← mulEquiv_mapDomain_rootSubgroupCoordinateMap,
    ← mulEquiv_mapDomain_comparisonCoordinateMap, EmbeddingLike.apply_eq_iff_eq,
    ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp] at h1
  exact _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ by
    simpa using DFunLike.congr_fun (congrArg ofConv h1) x)

/-- **Uniqueness of the comparison**: a homomorphism of Hopf algebras that is compatible with the
root subgroups of the simple roots and their negatives is the comparison. No condition on the
tori is needed. -/
theorem eq_comparisonCoordinateMap {f : E.coordinateHopfAlgebra ⟶ D.coordinateHopfAlgebra}
    (hpos : ∀ i, f ≫ D.rootSubgroupCoordinateMap (t.simpleIndex ht i) =
      E.rootSubgroupCoordinateMap (t.simpleIndex ht i))
    (hneg : ∀ i, f ≫ D.rootSubgroupCoordinateMap ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht i) (t.simpleIndex ht i)) =
      E.rootSubgroupCoordinateMap ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht i) (t.simpleIndex ht i))) :
    f = D.comparisonCoordinateMap E h :=
  D.coordinateHopfAlgebra_hom_ext_of_simpleRoot (fun i ↦ by simp [hpos]) fun i ↦ by simp [hneg]

variable (D) in
/-- The comparison of a datum with itself is the identity. -/
@[simp]
theorem comparisonCoordinateMap_self : D.comparisonCoordinateMap D le_rfl = 𝟙 _ :=
  (eq_comparisonCoordinateMap D le_rfl (fun _ ↦ Category.id_comp _)
    fun _ ↦ Category.id_comp _).symm

/-- **Comparisons compose** along `Λ(F) ≤ Λ(E) ≤ Λ(D)`. -/
@[reassoc (attr := simp)]
theorem comparisonCoordinateMap_comp (k : F.weightLattice ≤ E.weightLattice) :
    E.comparisonCoordinateMap F k ≫ D.comparisonCoordinateMap E h =
      D.comparisonCoordinateMap F (k.trans h) :=
  eq_comparisonCoordinateMap F _ (fun i ↦ by simp) fun i ↦ by simp

/-! ## Identity, composition and special values of the comparison on points -/

variable (D) in
/-- The comparison of a datum with itself is the identity on points. -/
@[simp]
theorem comparisonPoints_self (A : Type v) [CommRing A] :
    D.comparisonPoints D le_rfl A = MonoidHom.id _ := by
  refine MonoidHom.ext fun g ↦ ?_
  obtain ⟨q, rfl⟩ := ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).surjective g
  rw [← mulEquiv_mapDomain_comparisonCoordinateMap, comparisonCoordinateMap_self,
    MonoidHom.id_apply]
  exact congrArg _ (DFunLike.congr_fun BialgHom.mapDomain_id q)

/-- **Comparisons compose** on points, along `Λ(F) ≤ Λ(E) ≤ Λ(D)`. -/
@[simp]
theorem comparisonPoints_comparisonPoints (k : F.weightLattice ≤ E.weightLattice) (A : Type v)
    [CommRing A] (g : D.points A) :
    E.comparisonPoints F k A (D.comparisonPoints E h A g) =
      D.comparisonPoints F (k.trans h) A g := by
  obtain ⟨q, rfl⟩ := ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).surjective g
  rw [← mulEquiv_mapDomain_comparisonCoordinateMap, ← mulEquiv_mapDomain_comparisonCoordinateMap,
    ← mulEquiv_mapDomain_comparisonCoordinateMap, ← comparisonCoordinateMap_comp E F h k,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- Over a field `K`, the comparison on points restricts to Chevalley's comparison
`extendedElementaryComparison` on the subgroup generated by the root subgroups and the torus, which
is all of `D(K)`. -/
theorem comparisonPoints_eq_extendedElementaryComparison (K : Type u) [Field K]
    (g : D.extendedElementarySubgroup K) :
    D.comparisonPoints E h K g = extendedElementaryComparison K E h g :=
  DFunLike.congr_fun (eq_extendedElementaryComparison E h
    ((D.comparisonPoints E h K).comp (D.extendedElementarySubgroup K).subtype)
    (fun _ _ ↦ comparisonPoints_rootSubgroupPoints E h _ K _)
    (fun _ _ ↦ comparisonPoints_rootSubgroupPoints E h _ K _)
    fun _ ↦ comparisonPoints_torusPoints E h K _) g

/-- **The comparison is surjective on points over a local ring `A` when restriction of characters
`T_D(A) → T_E(A)` is surjective**, for instance over an algebraically closed field
(`TauCeti.DynkinType.ChevalleyDatum.torusRestriction_surjective`). It is not surjective for
`SL₂ → PGL₂` over `ℚ`. -/
theorem comparisonPoints_surjective {A : Type v} [CommRing A] [IsLocalRing A]
    (hs : Function.Surjective (D.torusRestriction E (A := A) h)) :
    Function.Surjective (D.comparisonPoints E h A) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← E.extendedElementarySubgroup_eq_top A,
    E.extendedElementarySubgroup_eq_rootTorusSubgroup, E.rootTorusSubgroup_le_iff]
  refine ⟨fun γ u ↦ ⟨_, comparisonPoints_rootSubgroupPoints E h γ A u⟩, fun s ↦ ?_⟩
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨_, comparisonPoints_torusPoints E h A r⟩

/-- **The comparison is injective on coordinate algebras**: the homomorphism of group schemes
`G_D → G_E` over `ℤ` is schematically dominant. -/
theorem comparisonCoordinateMap_injective :
    Function.Injective (D.comparisonCoordinateMap E h).hom := by
  -- The geometric generic point of `G_E` lifts to `G_D`.
  let K := FractionRing E.coordinateHopfAlgebra
  let L := AlgebraicClosure K
  let p : E.coordinateHopfAlgebra →ₐ[ℤ] L :=
    (IsScalarTower.toAlgHom ℤ K L).comp (IsScalarTower.toAlgHom ℤ E.coordinateHopfAlgebra K)
  have hp : Function.Injective p :=
    (algebraMap K L).injective.comp (IsFractionRing.injective E.coordinateHopfAlgebra K)
  obtain ⟨g, hg⟩ := comparisonPoints_surjective E h (D.torusRestriction_surjective E (A := L) h)
    ((E.pointsPresentation L).mulEquiv (A := CommAlgCat.of ℤ L) (toConv p))
  obtain ⟨q, rfl⟩ := ((D.pointsPresentation L).mulEquiv (A := CommAlgCat.of ℤ L)).surjective g
  rw [← mulEquiv_mapDomain_comparisonCoordinateMap, EmbeddingLike.apply_eq_iff_eq] at hg
  refine Function.Injective.of_comp (f := q.ofConv) fun x y hxy ↦ hp ?_
  have hq (x) : q.ofConv ((D.comparisonCoordinateMap E h).hom x) = p x := by
    rw [← BialgHom.mapDomain_apply_apply, hg, ofConv_toConv]
  rw [← hq, ← hq]
  exact hxy

/-! ## Equal character lattices -/

variable (D) in
/-- **Chevalley data with the same character lattice have isomorphic points** over every commutative
ring, by the comparison. -/
def comparisonPointsEquiv (heq : E.weightLattice = D.weightLattice) (A : Type v) [CommRing A] :
    D.points A ≃* E.points A :=
  (D.comparisonPoints E heq.le A).toMulEquiv (E.comparisonPoints D heq.ge A)
    (MonoidHom.ext fun g ↦ by simp) (MonoidHom.ext fun g ↦ by simp)

/-- The isomorphism on points is the comparison. -/
@[simp]
theorem comparisonPointsEquiv_apply (heq : E.weightLattice = D.weightLattice) (A : Type v)
    [CommRing A] (g : D.points A) :
    D.comparisonPointsEquiv E heq A g = D.comparisonPoints E heq.le A g :=
  (rfl)

/-- The inverse of the isomorphism on points is the reverse comparison. -/
@[simp]
theorem comparisonPointsEquiv_symm (heq : E.weightLattice = D.weightLattice) (A : Type v)
    [CommRing A] :
    (D.comparisonPointsEquiv E heq A).symm = E.comparisonPointsEquiv D heq.symm A :=
  MulEquiv.ext fun _ ↦ rfl

end

end TauCeti.DynkinType.ChevalleyDatum
