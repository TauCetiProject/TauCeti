/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Comparison.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected
public import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.Realization

/-!
# The standard special linear carrier is the simply connected Chevalley group of type `A_r`

The explicit carrier `TauCeti.SlStd.points r A`, the points of `SL_{r+1}` cut out on the standard
module, is the group of points of the standard type-`A_r` Chevalley datum
(`TauCeti.SlStd.chevalleyDatumPointsEquiv`). That datum has the full weight lattice, as does the
datum `TauCeti.DynkinType.scChevalleyDatum` defining the simply connected Chevalley group
`G_sc(A_r)` (`TauCeti.DynkinType.chevalleyGroup`). Chevalley's comparison theorem for data of the
same type and the same character lattice
(`TauCeti.DynkinType.ChevalleyDatum.comparisonPointsEquiv`) therefore identifies the two groups
of points over every commutative ring `A`.

The resulting isomorphism `TauCeti.SlStd.chevalleyGroupEquiv` is pinned: it sends the raising and
lowering subgroups of the carrier at node `i` to the root subgroups of `G_sc(A_r)` at the simple
root `αᵢ` and at `-αᵢ`, with the same additive parameter, and the weight torus of the carrier to
the torus of `G_sc(A_r)` with the same fundamental-weight coordinates. It is the type-`A` instance
of the statement that a full-weight Chevalley datum presents the simply connected group, and it is
the input through which the explicit type-`A` models are compared with `G_sc(A_r)`.

## Main definitions

* `TauCeti.SlStd.chevalleyGroupEquiv`: the isomorphism `SlStd.points r A ≃* G_sc(A_r)(A)`.

## Main results

* `TauCeti.SlStd.chevalleyGroupEquiv_rootSubgroupPoints_inl` and
  `TauCeti.SlStd.chevalleyGroupEquiv_rootSubgroupPoints_inr`: the pinning, on the positive and
  negative simple root subgroups.
* `TauCeti.SlStd.chevalleyGroupEquiv_weightTorusPoints`: the torus, in fundamental-weight
  coordinates.
* `TauCeti.SlStd.chevalleyGroupEquiv_symm_rootSubgroupPoints_simpleIndex`,
  `TauCeti.SlStd.chevalleyGroupEquiv_symm_rootSubgroupPoints_reflectionPerm_simpleIndex` and
  `TauCeti.SlStd.chevalleyGroupEquiv_symm_torusPoints`: the same equations for the inverse.
* `TauCeti.SlStd.chevalleyGroupEquiv_map` and `TauCeti.SlStd.chevalleyGroupEquiv_frobenius`, with
  their inverse forms: naturality in the value ring and compatibility with Frobenius.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 3, Corollary 5 to Theorem 4′.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, Corollaire 5.1.
-/

public section

namespace TauCeti.SlStd

open _root_.TauCeti.DynkinType

universe v v'

noncomputable section

variable (r : ℕ) (ht : (DynkinType.A r).Valid) (A : Type v) [CommRing A]

/-- **The standard special linear carrier is the simply connected Chevalley group of type `A_r`**:
over every commutative ring `A`, the isomorphism from `SlStd.points r A` onto the points of
`G_sc(A_r)` given by Chevalley's comparison of the standard datum with the simply connected one.
It matches the pinnings and the tori, by `chevalleyGroupEquiv_rootSubgroupPoints_inl`,
`chevalleyGroupEquiv_rootSubgroupPoints_inr` and `chevalleyGroupEquiv_weightTorusPoints`. -/
def chevalleyGroupEquiv : points r A ≃* (DynkinType.A r).chevalleyGroup ht A :=
  (chevalleyDatumPointsEquiv r ht A).symm.trans
    ((chevalleyDatum r ht).comparisonPointsEquiv ((DynkinType.A r).scChevalleyDatum ht)
      ((scChevalleyDatum_weightLattice _ ht).trans (chevalleyDatum_weightLattice r ht).symm) A)

/-- `chevalleyGroupEquiv` is the comparison of the standard datum with the simply connected datum,
read on the carrier. -/
theorem chevalleyGroupEquiv_apply (g : points r A) :
    chevalleyGroupEquiv r ht A g =
      (chevalleyDatum r ht).comparisonPoints ((DynkinType.A r).scChevalleyDatum ht)
        ((scChevalleyDatum_weightLattice _ ht).trans (chevalleyDatum_weightLattice r ht).symm).le
        A ((chevalleyDatumPointsEquiv r ht A).symm g) := by
  -- The points of `G_sc(A_r)` are written as `chevalleyGroup`, an abbreviation of the points of
  -- the simply connected datum, so the comparison equation is applied rather than rewritten.
  exact ChevalleyDatum.comparisonPointsEquiv_apply _ _ _ _

/-- **The raising subgroup of the carrier at node `i` is the root subgroup of `G_sc(A_r)` at the
simple root `αᵢ`**, with the same parameter. -/
@[simp]
theorem chevalleyGroupEquiv_rootSubgroupPoints_inl (i : Fin r) (u : Multiplicative A) :
    chevalleyGroupEquiv r ht A (rootSubgroupPoints r (.inl i) A u) =
      ((DynkinType.A r).scChevalleyDatum ht).rootSubgroupPoints
        ((DynkinType.A r).simpleIndex ht i) A u := by
  rw [chevalleyGroupEquiv_apply, chevalleyDatumPointsEquiv_symm_rootSubgroupPoints_inl,
    ChevalleyDatum.comparisonPoints_rootSubgroupPoints]

/-- **The lowering subgroup of the carrier at node `i` is the root subgroup of `G_sc(A_r)` at the
negative simple root `-αᵢ`**, with the same parameter. -/
@[simp]
theorem chevalleyGroupEquiv_rootSubgroupPoints_inr (i : Fin r) (u : Multiplicative A) :
    chevalleyGroupEquiv r ht A (rootSubgroupPoints r (.inr i) A u) =
      ((DynkinType.A r).scChevalleyDatum ht).rootSubgroupPoints
        (((DynkinType.A r).simplyConnectedRootDatum ht).reflectionPerm
          ((DynkinType.A r).simpleIndex ht i) ((DynkinType.A r).simpleIndex ht i)) A u := by
  rw [chevalleyGroupEquiv_apply, chevalleyDatumPointsEquiv_symm_rootSubgroupPoints_inr,
    ChevalleyDatum.comparisonPoints_rootSubgroupPoints]

/-- **The weight torus of the carrier is the torus of `G_sc(A_r)`**, with the same
fundamental-weight coordinates: both data use the fundamental weights as the basis of their
character lattice. -/
@[simp]
theorem chevalleyGroupEquiv_weightTorusPoints (s : Fin r → Aˣ) :
    chevalleyGroupEquiv r ht A (weightTorusPoints r A s) =
      ((DynkinType.A r).scChevalleyDatum ht).torusPoints A s := by
  have hres := ChevalleyDatum.torusRestriction_eq_id_of_coe_weightLatticeBasis
    (A := A) (chevalleyDatum r ht) ((DynkinType.A r).scChevalleyDatum ht)
    ((scChevalleyDatum_weightLattice _ ht).trans (chevalleyDatum_weightLattice r ht).symm).le
    fun i => by rw [coe_scChevalleyDatum_weightLatticeBasis, coe_chevalleyDatum_weightLatticeBasis]
  -- The carrier parametrizes its torus by `Fin r`, the datum by `Fin (DynkinType.A r).rank`; the
  -- two agree by `DynkinType.rank_A`, so the datum equations are chained rather than rewritten.
  refine (chevalleyGroupEquiv_apply r ht A _).trans <|
    (congrArg _ (chevalleyDatumPointsEquiv_symm_weightTorusPoints r ht A s)).trans <|
      (ChevalleyDatum.comparisonPoints_torusPoints (D := chevalleyDatum r ht) _ _ A s).trans ?_
  rw [hres]
  exact congrArg _ (MonoidHom.id_apply _ s)

/-- The inverse isomorphism sends the root subgroup of `G_sc(A_r)` at `αᵢ` to the raising subgroup
of the carrier at node `i`. -/
@[simp↓]
theorem chevalleyGroupEquiv_symm_rootSubgroupPoints_simpleIndex (i : Fin r)
    (u : Multiplicative A) :
    (chevalleyGroupEquiv r ht A).symm (((DynkinType.A r).scChevalleyDatum ht).rootSubgroupPoints
        ((DynkinType.A r).simpleIndex ht i) A u) =
      rootSubgroupPoints r (.inl i) A u :=
  (MulEquiv.symm_apply_eq _).mpr (chevalleyGroupEquiv_rootSubgroupPoints_inl r ht A i u).symm

/-- The inverse isomorphism sends the root subgroup of `G_sc(A_r)` at `-αᵢ` to the lowering
subgroup of the carrier at node `i`. -/
@[simp↓]
theorem chevalleyGroupEquiv_symm_rootSubgroupPoints_reflectionPerm_simpleIndex (i : Fin r)
    (u : Multiplicative A) :
    (chevalleyGroupEquiv r ht A).symm (((DynkinType.A r).scChevalleyDatum ht).rootSubgroupPoints
        (((DynkinType.A r).simplyConnectedRootDatum ht).reflectionPerm
          ((DynkinType.A r).simpleIndex ht i) ((DynkinType.A r).simpleIndex ht i)) A u) =
      rootSubgroupPoints r (.inr i) A u :=
  (MulEquiv.symm_apply_eq _).mpr (chevalleyGroupEquiv_rootSubgroupPoints_inr r ht A i u).symm

/-- The inverse isomorphism sends the torus of `G_sc(A_r)` to the weight torus of the carrier,
with the same coordinates. -/
@[simp↓]
theorem chevalleyGroupEquiv_symm_torusPoints (s : Fin r → Aˣ) :
    (chevalleyGroupEquiv r ht A).symm (((DynkinType.A r).scChevalleyDatum ht).torusPoints A s) =
      weightTorusPoints r A s :=
  (MulEquiv.symm_apply_eq _).mpr (chevalleyGroupEquiv_weightTorusPoints r ht A s).symm

/-! ## Functoriality in the value ring and Frobenius -/

/-- **`chevalleyGroupEquiv` is natural in the value ring**: it commutes with the maps on points
induced by a ring homomorphism `A →+* B`. -/
theorem chevalleyGroupEquiv_map {A : Type v} {B : Type v'} [CommRing A] [CommRing B]
    (f : A →+* B) (g : points r A) :
    chevalleyGroupEquiv r ht B ((pointsPresentation r A).map (pointsPresentation r B) f g) =
      (((DynkinType.A r).scChevalleyDatum ht).pointsPresentation A).map
        (((DynkinType.A r).scChevalleyDatum ht).pointsPresentation B) f
        (chevalleyGroupEquiv r ht A g) := by
  obtain ⟨g, rfl⟩ := (chevalleyDatumPointsEquiv r ht A).surjective g
  rw [← chevalleyDatumPointsEquiv_map, chevalleyGroupEquiv_apply, chevalleyGroupEquiv_apply,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, ChevalleyDatum.comparisonPoints_map]

/-- The inverse isomorphism is natural in the value ring. -/
theorem chevalleyGroupEquiv_symm_map {A : Type v} {B : Type v'} [CommRing A] [CommRing B]
    (f : A →+* B) (g : ((DynkinType.A r).scChevalleyDatum ht).points A) :
    (chevalleyGroupEquiv r ht B).symm
        ((((DynkinType.A r).scChevalleyDatum ht).pointsPresentation A).map
          (((DynkinType.A r).scChevalleyDatum ht).pointsPresentation B) f g) =
      (pointsPresentation r A).map (pointsPresentation r B) f
        ((chevalleyGroupEquiv r ht A).symm g) :=
  (MulEquiv.symm_apply_eq _).mpr <| ((chevalleyGroupEquiv_map r ht f _).trans
    (congrArg _ (MulEquiv.apply_symm_apply _ g))).symm

/-- **`chevalleyGroupEquiv` intertwines the Frobenius maps**: it carries the `p ^ k`-power
Frobenius of the carrier to that of `G_sc(A_r)`. -/
@[simp]
theorem chevalleyGroupEquiv_frobenius (p k : ℕ) [ExpChar A p] (g : points r A) :
    chevalleyGroupEquiv r ht A (frobenius r p k A g) =
      ((DynkinType.A r).scChevalleyDatum ht).frobenius p k A (chevalleyGroupEquiv r ht A g) := by
  rw [frobenius_eq_map, chevalleyGroupEquiv_map, ChevalleyDatum.frobenius_def]

/-- The inverse isomorphism carries the `p ^ k`-power Frobenius of `G_sc(A_r)` to that of the
carrier. -/
@[simp]
theorem chevalleyGroupEquiv_symm_frobenius (p k : ℕ) [ExpChar A p]
    (g : ((DynkinType.A r).scChevalleyDatum ht).points A) :
    (chevalleyGroupEquiv r ht A).symm
        (((DynkinType.A r).scChevalleyDatum ht).frobenius p k A g) =
      frobenius r p k A ((chevalleyGroupEquiv r ht A).symm g) :=
  (MulEquiv.symm_apply_eq _).mpr <| ((chevalleyGroupEquiv_frobenius r ht A p k _).trans
    (congrArg _ (MulEquiv.apply_symm_apply _ g))).symm

end

end TauCeti.SlStd
