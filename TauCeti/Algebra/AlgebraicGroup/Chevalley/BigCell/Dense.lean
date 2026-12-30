/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Field
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coordinate
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.Chevalley.OrderedProduct
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Negative
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Positive
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Representability
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.ConstantMultiplication
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.MvPolynomial.AwayTensorProduct

/-!
# The big cell is schematically dense in a Chevalley group scheme

Let `D` be a Chevalley datum and `G_D ⊆ GLₙ` its group scheme over `ℤ`, cut out by the largest
Hopf ideal `I` of `O(GLₙ)` killed by the numbered root subgroups and the torus. Its big cell is
the image of `U⁻ × T × U`, whose coordinate ring `t.BigCellCoordinateRing` is polynomial in one
variable for each root and Laurent in one variable for each torus coordinate. The generic point
of the big cell, `ChevalleyDatum.genericBigCellPoint`, is the product
`∏_{γ < 0} x_γ(X_γ) · T(X) · ∏_{γ > 0} x_γ(X_γ)` with these coordinates as parameters.

Every big-cell point `v t u`, over every commutative ring, is a specialization of the generic point
(`ChevalleyDatum.exists_map_genericBigCellPoint_eq_bigCellMul`), and every specialization of it is
a big-cell point (`ChevalleyDatum.map_genericBigCellPoint_mem_range_bigCellMul`). The main theorem,
`ChevalleyDatum.ker_genericBigCellPoint`, says that `I` is exactly the ideal of regular functions
on `GLₙ` vanishing at the generic point. Contravariantly, the big cell is
schematically dense in `G_D` over `ℤ`, and the coordinate algebra `O(G_D)` embeds in the
coordinate ring of `U⁻ × T × U`. In particular `O(G_D)` is an integral domain
(`ChevalleyDatum.isDomain_coordinateHopfAlgebra`).

The proof shows that the kernel `J` of evaluation at the generic point is a Hopf ideal killed by
the generators, so `J ≤ I` by maximality of `I`; the reverse inclusion holds because the generic
point is a point of `G_D`. Specializing the coordinates shows that every root subgroup and the
torus kill `J`. For the Hopf conditions, a point `g` of `G_D` over a field whose leading
weight-block minors are units lies in the big cell over that field
(`mem_range_bigCellMul_iff_forall_isUnit_det_toSquareBlockProp_of_mem_extendedElementarySubgroup`),
so it is a specialization of the generic point and kills `J`. This applies to the inverse of the
generic point, and to the product of two independent generic points, over the fraction fields of
the coordinate rings where they live: their minors specialize to those of the identity matrix, so
they are nonzero. The product of two independent generic points tests the comultiplication
(`TauCeti.HopfIdeal.comul_mem_of_convMul_comp_eq_zero`), because `(O(GLₙ) ⧸ J) ⊗ (O(GLₙ) ⧸ J)`
embeds in the coordinate ring of two copies of `U⁻ × T × U`, which is the tensor square of that of
`U⁻ × T × U` (`MvPolynomial.awayTensorEquiv`,
`MvPolynomial.injective_lift_awayRenameInl_awayRenameInr`): both factors are torsion free, hence
flat, over `ℤ`.

That the big cell is moreover open in `G_D`, that is, that the localization of `O(G_D)` at the
leading weight-block minors is all of the coordinate ring of `U⁻ × T × U`, is proved in
`TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Isomorphism`.

The coordinate ring of `U⁻ × T × U` is defined for a split torus `T` of any rank, so that it also
serves the reductive groups with the same root subgroups as `G_D` and a larger torus.

## Main definitions

* `TauCeti.DynkinType.BigCellCoordinateRing`: the coordinate ring of `U⁻ × T × U`.
* `TauCeti.DynkinType.bigCellCoordinateRingLift`: evaluation of its coordinates.
* `TauCeti.DynkinType.ChevalleyDatum.rootProd`: the ordered product of root subgroup elements along
  a list of roots.
* `TauCeti.DynkinType.ChevalleyDatum.genericBigCellPoint`: the generic point of the big cell.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.exists_rootProd_eq`: points of `U⁻` and `U` are ordered
  products over the negative and over the positive roots.
* `TauCeti.DynkinType.ChevalleyDatum.exists_map_genericBigCellPoint_eq_bigCellMul` and
  `TauCeti.DynkinType.ChevalleyDatum.map_genericBigCellPoint_mem_range_bigCellMul`: the
  specializations of the generic point are exactly the points of the big cell.
* `TauCeti.DynkinType.ChevalleyDatum.exists_list_prod_eq_genericBigCellPoint`: the generic point
  and its specializations as ordered products of root subgroup elements and a torus point.
* `TauCeti.DynkinType.ChevalleyDatum.ker_genericBigCellPoint`: the defining ideal of `G_D` is the
  kernel of evaluation at the generic big-cell point.
* `TauCeti.DynkinType.ChevalleyDatum.isDomain_coordinateHopfAlgebra`: the coordinate algebra of
  `G_D` is an integral domain.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 5, Theorem 7.
* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part II, 1.9–1.10.
* B. Conrad, *Reductive group schemes*, Theorem 5.1.13.
-/

public section

open MvPolynomial Multiplicative TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType

universe v w

-- Match tensor products to the `ℤ`-algebra structure of the coordinate Hopf algebra.
attribute [local instance high] Algebra.toModule

variable {t : DynkinType}

section CoordinateRing

variable {κ : Type} [Fintype κ]

/-- The polynomial ring with one variable for each root and each coordinate of the torus. -/
local notation "𝐏" => MvPolynomial (Fin t.numRoots ⊕ κ) ℤ

/-- The product of the torus variables. -/
local notation "𝐜" => (∏ i : κ, X (Sum.inr i) : MvPolynomial (Fin t.numRoots ⊕ κ) ℤ)

/-- **The coordinate ring of the big cell** `U⁻ × T × U` of a group of type `t` with a split torus
`T` with coordinates `κ`: polynomial in one variable for each root and Laurent in one variable for
each coordinate of the torus. The variables of the negative roots are the coordinates of `U⁻`, those
of the positive roots the coordinates of `U`. By default `κ` is `Fin t.rank`, the coordinates of the
torus of a Chevalley datum of type `t`. -/
abbrev BigCellCoordinateRing (t : DynkinType) (κ : Type := Fin t.rank) [Fintype κ] : Type :=
  Localization.Away (∏ i : κ, X (Sum.inr i) : MvPolynomial (Fin t.numRoots ⊕ κ) ℤ)

/-- The coordinate of the big cell at a root. -/
noncomputable def bigCellRootCoordinate (t : DynkinType) (γ : Fin t.numRoots)
    (κ : Type := Fin t.rank) [Fintype κ] : t.BigCellCoordinateRing κ :=
  algebraMap (MvPolynomial (Fin t.numRoots ⊕ κ) ℤ) (t.BigCellCoordinateRing κ) (X (Sum.inl γ))

/-- The coordinate of the big cell at a root is the image of its variable. -/
theorem bigCellRootCoordinate_def (γ : Fin t.numRoots) :
    t.bigCellRootCoordinate γ κ = algebraMap 𝐏 (t.BigCellCoordinateRing κ) (X (Sum.inl γ)) :=
  (rfl)

variable (t) in
/-- The coordinate of the big cell at a coordinate of the torus. It is a unit. -/
noncomputable def bigCellTorusCoordinate (i : κ) : (t.BigCellCoordinateRing κ)ˣ :=
  (isUnit_of_dvd_unit (map_dvd (algebraMap 𝐏 (t.BigCellCoordinateRing κ))
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
    (IsLocalization.Away.algebraMap_isUnit 𝐜)).unit

/-- The coordinate of the big cell at a torus coordinate is the image of its variable. -/
theorem coe_bigCellTorusCoordinate (i : κ) :
    (t.bigCellTorusCoordinate i : t.BigCellCoordinateRing κ) =
      algebraMap 𝐏 (t.BigCellCoordinateRing κ) (X (Sum.inr i)) :=
  IsUnit.unit_spec _

/-- **Evaluation of the big-cell coordinates**: the coordinate at the root `γ` goes to `a γ`, and
the coordinate at the torus coordinate `i` goes to the unit `s i`. -/
noncomputable def bigCellCoordinateRingLift {A : Type*} [CommRing A] (a : Fin t.numRoots → A)
    (s : κ → Aˣ) : (t.BigCellCoordinateRing κ) →+* A :=
  IsLocalization.Away.lift 𝐜
    (g := eval₂Hom (Int.castRingHom A) (Sum.elim a fun i => (s i : A))) <| by
      rw [map_prod]
      simpa only [eval₂Hom_X', Sum.elim_inr, Units.coe_prod] using (∏ i, s i).isUnit

/-- The evaluation of the big-cell coordinates on the image of a polynomial. -/
@[simp]
theorem bigCellCoordinateRingLift_algebraMap {A : Type*} [CommRing A] (a : Fin t.numRoots → A)
    (s : κ → Aˣ) (p : 𝐏) :
    bigCellCoordinateRingLift a s (algebraMap 𝐏 (t.BigCellCoordinateRing κ) p) =
      eval₂Hom (Int.castRingHom A) (Sum.elim a fun i => (s i : A)) p :=
  IsLocalization.Away.lift_eq 𝐜 _ p

@[simp]
theorem bigCellCoordinateRingLift_bigCellRootCoordinate {A : Type*} [CommRing A]
    (a : Fin t.numRoots → A) (s : κ → Aˣ) (γ : Fin t.numRoots) :
    bigCellCoordinateRingLift a s (t.bigCellRootCoordinate γ κ) = a γ := by
  simp [bigCellRootCoordinate_def]

@[simp]
theorem bigCellCoordinateRingLift_bigCellTorusCoordinate {A : Type*} [CommRing A]
    (a : Fin t.numRoots → A) (s : κ → Aˣ) (i : κ) :
    bigCellCoordinateRingLift a s (t.bigCellTorusCoordinate i : t.BigCellCoordinateRing κ) =
      s i := by
  simp [coe_bigCellTorusCoordinate]

/-- A ring homomorphism out of the coordinate ring of the big cell is determined by its values on
the root coordinates and the torus coordinates. -/
theorem BigCellCoordinateRing.ringHom_ext {A : Type*} [CommRing A]
    {f g : t.BigCellCoordinateRing κ →+* A}
    (hroot : ∀ γ, f (t.bigCellRootCoordinate γ κ) = g (t.bigCellRootCoordinate γ κ))
    (htorus : ∀ i : κ, f (t.bigCellTorusCoordinate i) = g (t.bigCellTorusCoordinate i)) :
    f = g := by
  refine IsLocalization.ringHom_ext (Submonoid.powers 𝐜) (MvPolynomial.ringHom_ext (fun r => ?_) ?_)
  · rw [← RingHom.comp_apply, ← RingHom.comp_apply, eq_intCast, eq_intCast]
  · rintro (γ | i)
    · simpa only [bigCellRootCoordinate_def, RingHom.comp_apply] using hroot γ
    · simpa only [coe_bigCellTorusCoordinate, RingHom.comp_apply] using htorus i

/-- A ring homomorphism out of the coordinate ring of the big cell is the evaluation of the
coordinates at its values on them. -/
theorem eq_bigCellCoordinateRingLift {A : Type*} [CommRing A]
    (f : t.BigCellCoordinateRing κ →+* A) :
    f = bigCellCoordinateRingLift (f ∘ fun γ => t.bigCellRootCoordinate γ κ)
      fun i => Units.map f.toMonoidHom (t.bigCellTorusCoordinate i) :=
  BigCellCoordinateRing.ringHom_ext (fun γ => by simp) fun i => by simp

private theorem prod_torusVariable_ne_zero {ν : Type*} (ι : κ → ν) :
    (∏ i : κ, X (ι i) : MvPolynomial ν ℤ) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _

private theorem powers_le_nonZeroDivisors :
    Submonoid.powers 𝐜 ≤ nonZeroDivisors 𝐏 :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (prod_torusVariable_ne_zero Sum.inr)

instance : IsDomain (t.BigCellCoordinateRing κ) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers 𝐜) _
    powers_le_nonZeroDivisors

instance : CharZero (t.BigCellCoordinateRing κ) :=
  charZero_of_injective_algebraMap (R := ℤ) (A := t.BigCellCoordinateRing κ) <| by
    rw [IsScalarTower.algebraMap_eq ℤ 𝐏]
    exact (IsLocalization.injective (t.BigCellCoordinateRing κ)
      (powers_le_nonZeroDivisors (t := t) (κ := κ))).comp
      (MvPolynomial.C_injective _ _)

end CoordinateRing

/-- The product of the torus variables of the big cell of a Chevalley datum. -/
local notation "𝐜" =>
  (∏ i : Fin t.rank, X (Sum.inr i) : MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) ℤ)

/-- The polynomial ring of the coordinates of the big cell of a Chevalley datum. -/
local notation "𝐏" => MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) ℤ

/-! ### Ordered products over the negative and the positive roots -/

variable (t) in
/-- The negative roots, in some order without repetitions. -/
noncomputable def negRootList (ht : t.Valid) : List (Fin t.numRoots) :=
  (negRootsFinset (t.rationalRootSystem ht) (t.rationalBase ht)).toList

variable (t) in
/-- The positive roots, in some order without repetitions. -/
noncomputable def posRootList (ht : t.Valid) : List (Fin t.numRoots) :=
  (posRootsFinset (t.rationalRootSystem ht) (t.rationalBase ht)).toList

variable {ht : t.Valid}

/-- The list of the negative roots has no repetitions. -/
theorem nodup_negRootList : (t.negRootList ht).Nodup :=
  Finset.nodup_toList _

/-- The list of the positive roots has no repetitions. -/
theorem nodup_posRootList : (t.posRootList ht).Nodup :=
  Finset.nodup_toList _

/-- The members of `t.negRootList ht` are the negative roots. -/
@[simp]
theorem mem_negRootList {γ : Fin t.numRoots} :
    γ ∈ t.negRootList ht ↔ γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [negRootList, Finset.mem_toList, mem_negRootsFinset]

/-- The members of `t.posRootList ht` are the positive roots. -/
@[simp]
theorem mem_posRootList {γ : Fin t.numRoots} :
    γ ∈ t.posRootList ht ↔ γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [posRootList, Finset.mem_toList, mem_posRootsFinset]

namespace ChevalleyDatum

variable (D : ChevalleyDatum t ht)

/-- The ordered product of the root subgroups along a list of roots, with parameters `a`. -/
noncomputable def rootProd (l : List (Fin t.numRoots)) (A : Type v) [CommRing A]
    (a : Fin t.numRoots → A) : D.points A :=
  (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (a γ))).prod

/-- The ordered product along `l` multiplies the elements `x_γ(a γ)` for `γ` in `l`. -/
theorem rootProd_def (l : List (Fin t.numRoots)) (A : Type v) [CommRing A]
    (a : Fin t.numRoots → A) :
    D.rootProd l A a = (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (a γ))).prod :=
  (rfl)

/-- An ordered product with zero parameters is trivial. -/
@[simp]
theorem rootProd_zero (l : List (Fin t.numRoots)) (A : Type v) [CommRing A] :
    D.rootProd l A 0 = 1 := by
  simp [rootProd]

/-- The point of the big cell with root parameters `a` and torus parameter `s`. -/
private noncomputable def bigCellPoint (A : Type v) [CommRing A] (a : Fin t.numRoots → A)
    (s : Fin t.rank → Aˣ) : D.points A :=
  D.rootProd (t.negRootList ht) A a * D.torusPoints A s * D.rootProd (t.posRootList ht) A a

/-- **The generic point of the big cell** of a Chevalley datum: the product of the negative root
subgroups, the torus and the positive root subgroups, at the coordinates of
`t.BigCellCoordinateRing`. -/
noncomputable def genericBigCellPoint : D.points t.BigCellCoordinateRing :=
  D.bigCellPoint _ t.bigCellRootCoordinate t.bigCellTorusCoordinate

/-- The generic big-cell point is the ordered product over the negative roots, times the torus
point, times the ordered product over the positive roots, at the coordinates of the big cell. -/
theorem genericBigCellPoint_def :
    D.genericBigCellPoint =
      D.rootProd (t.negRootList ht) _ (fun γ => t.bigCellRootCoordinate γ) *
        D.torusPoints _ t.bigCellTorusCoordinate *
        D.rootProd (t.posRootList ht) _ fun γ => t.bigCellRootCoordinate γ := by
  rw [genericBigCellPoint, bigCellPoint]

/-- Ring homomorphisms map an ordered product to the ordered product at the images of the
parameters. -/
@[simp]
theorem map_rootProd (l : List (Fin t.numRoots)) {A : Type v} {B : Type w} [CommRing A]
    [CommRing B] (f : A →+* B) (a : Fin t.numRoots → A) :
    (D.pointsPresentation A).map (D.pointsPresentation B) f (D.rootProd l A a) =
      D.rootProd l B (f ∘ a) := by
  simp only [rootProd, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun γ _ => ?_
  simp [D.map_rootSubgroupPoints]

private theorem map_bigCellPoint {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    (f : A →+* B) (a : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) :
    (D.pointsPresentation A).map (D.pointsPresentation B) f (D.bigCellPoint A a s) =
      D.bigCellPoint B (f ∘ a) fun i => Units.map f.toMonoidHom (s i) := by
  rw [bigCellPoint, bigCellPoint, map_mul, map_mul, D.map_rootProd, D.map_rootProd,
    D.map_torusPoints]

private theorem map_genericBigCellPoint {A : Type v} [CommRing A] (a : Fin t.numRoots → A)
    (s : Fin t.rank → Aˣ) :
    (D.pointsPresentation _).map (D.pointsPresentation A) (bigCellCoordinateRingLift a s)
      D.genericBigCellPoint = D.bigCellPoint A a s := by
  rw [genericBigCellPoint, map_bigCellPoint]
  congr 1
  · funext γ
    simp
  · funext i
    ext
    simp

private theorem rootProd_single (l : List (Fin t.numRoots)) (hl : l.Nodup) (A : Type v)
    [CommRing A] (γ : Fin t.numRoots) (u : A) :
    D.rootProd l A (Pi.single γ u) =
      if γ ∈ l then D.rootSubgroupPoints γ A (ofAdd u) else 1 := by
  induction l with
  | nil => simp [rootProd]
  | cons δ l ih =>
    rw [List.nodup_cons] at hl
    have hrest : D.rootProd l A (Pi.single γ u) =
        if γ ∈ l then D.rootSubgroupPoints γ A (ofAdd u) else 1 := ih hl.2
    simp only [rootProd, List.map_cons, List.prod_cons] at hrest ⊢
    rw [hrest]
    by_cases hδ : δ = γ
    · subst hδ
      simp [hl.1]
    · simp [Ne.symm hδ, hδ]

/-- A big-cell point with a single nonzero root parameter is a root subgroup element. -/
private theorem bigCellPoint_single (A : Type v) [CommRing A] (γ : Fin t.numRoots) (u : A) :
    D.bigCellPoint A (Pi.single γ u) 1 = D.rootSubgroupPoints γ A (ofAdd u) := by
  rw [bigCellPoint, D.rootProd_single _ nodup_negRootList, D.rootProd_single _ nodup_posRootList,
    map_one, mul_one]
  by_cases hγ : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)
  · have h₁ : γ ∉ t.negRootList ht := fun h =>
      (mem_negRoots _ _ γ).mp (mem_negRootList.mp h) ((mem_posRoots _ _ γ).mp hγ)
    simp [h₁, mem_posRootList.mpr hγ]
  · have h₂ : γ ∉ t.posRootList ht := fun h => hγ (mem_posRootList.mp h)
    have h₁ : γ ∈ t.negRootList ht :=
      mem_negRootList.mpr ((mem_negRoots _ _ γ).mpr fun h => hγ ((mem_posRoots _ _ γ).mpr h))
    simp [h₁, h₂]

/-- A big-cell point with vanishing root parameters is a torus point. -/
private theorem bigCellPoint_zero (A : Type v) [CommRing A] (s : Fin t.rank → Aˣ) :
    D.bigCellPoint A 0 s = D.torusPoints A s := by
  rw [bigCellPoint, rootProd_zero, rootProd_zero, one_mul, mul_one]

/-- An ordered product over the negative roots is a point of `U⁻`. -/
theorem rootProd_mem_negativePoints (A : Type v) [CommRing A] (a : Fin t.numRoots → A) :
    D.rootProd (t.negRootList ht) A a ∈ D.negativePoints A :=
  (D.negativePoints A).list_prod_mem fun _ hx => by
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
    exact D.rootSubgroupPoints_mem_negativePoints A (mem_negRootList.mp hγ) _

/-- An ordered product over the positive roots is a point of `U`. -/
theorem rootProd_mem_positivePoints (A : Type v) [CommRing A] (a : Fin t.numRoots → A) :
    D.rootProd (t.posRootList ht) A a ∈ D.positivePoints A :=
  (D.positivePoints A).list_prod_mem fun _ hx => by
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
    exact D.rootSubgroupPoints_mem_positivePoints A (mem_posRootList.mp hγ) _

private theorem bigCellPoint_eq_bigCellMul (A : Type v) [CommRing A] (a : Fin t.numRoots → A)
    (s : Fin t.rank → Aˣ) :
    D.bigCellPoint A a s = D.bigCellMul A (⟨_, D.rootProd_mem_negativePoints A a⟩, s,
      ⟨_, D.rootProd_mem_positivePoints A a⟩) := by
  rw [bigCellMul_apply, bigCellPoint]

private theorem bigCellPoint_mem_extendedElementarySubgroup (A : Type v) [CommRing A]
    (a : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) :
    D.bigCellPoint A a s ∈ D.extendedElementarySubgroup A := by
  rw [bigCellPoint_eq_bigCellMul]
  exact D.bigCellMul_mem_extendedElementarySubgroup _

/-- Steinberg's homomorphism carries ordered products of presented root generators to ordered
products of root subgroup elements. -/
private theorem steinbergLift_list_prod (l : List (Fin t.numRoots)) (A : Type v) [CommRing A]
    (u : Fin t.numRoots → A) :
    D.steinbergLift A (l.map fun γ => t.steinbergRootSubgroup ht A γ (ofAdd (u γ))).prod =
      D.rootProd l A u := by
  rw [map_list_prod, List.map_map, rootProd]
  congr 1
  refine List.map_congr_left fun γ _ => ?_
  rw [Function.comp_apply, ← MonoidHom.comp_apply, steinbergLift_comp_steinbergRootSubgroup]

/-- Over every commutative ring, points of `U⁻` and `U` are the ordered products over the negative
and over the positive roots at one common family of parameters. -/
theorem exists_rootProd_eq {A : Type v} [CommRing A] {n p : D.points A}
    (hn : n ∈ D.negativePoints A) (hp : p ∈ D.positivePoints A) :
    ∃ a, D.rootProd (t.negRootList ht) A a = n ∧ D.rootProd (t.posRootList ht) A a = p := by
  rw [← D.map_steinbergLift_steinbergNegativeSubgroup A] at hn
  rw [← D.map_steinbergLift_steinbergPositiveSubgroup A] at hp
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hn
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hp
  obtain ⟨u, rfl⟩ := (mem_steinbergNegativeSubgroup_iff_exists_list_prod nodup_negRootList
    fun _ => mem_negRootList).mp hx
  obtain ⟨w, rfl⟩ := (mem_steinbergPositiveSubgroup_iff_exists_list_prod nodup_posRootList
    fun _ => mem_posRootList).mp hy
  classical
  refine ⟨fun γ => if γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) then w γ else u γ,
    ?_, ?_⟩
  · rw [steinbergLift_list_prod, rootProd, rootProd]
    refine congrArg List.prod (List.map_congr_left fun γ hγ => ?_)
    rw [ite_eq_right
      ((mem_posRoots _ _ γ).not.mpr ((mem_negRoots _ _ γ).mp (mem_negRootList.mp hγ)))]
  · rw [steinbergLift_list_prod, rootProd, rootProd]
    refine congrArg List.prod (List.map_congr_left fun γ hγ => ?_)
    rw [ite_eq_left (mem_posRootList.mp hγ)]

/-- Every product `v t u` of the big cell is a big-cell point in root coordinates, over every
commutative ring. -/
private theorem exists_bigCellPoint_eq_bigCellMul {K : Type v} [CommRing K]
    (x : D.negativePoints K × ((Fin t.rank → Kˣ) × D.positivePoints K)) :
    ∃ a, D.bigCellPoint K a x.2.1 = D.bigCellMul K x := by
  obtain ⟨a, hn, hp⟩ := D.exists_rootProd_eq x.1.property x.2.2.property
  exact ⟨a, by rw [bigCellPoint, hn, hp, bigCellMul_apply]⟩

/-- **The generic big-cell point specializes into the big cell**: its image under every ring
homomorphism out of `t.BigCellCoordinateRing` is a product `v t u` with `v ∈ U⁻`, `t` in the
torus and `u ∈ U`. -/
theorem map_genericBigCellPoint_mem_range_bigCellMul {A : Type v} [CommRing A]
    (f : t.BigCellCoordinateRing →+* A) :
    (D.pointsPresentation _).map (D.pointsPresentation A) f D.genericBigCellPoint ∈
      Set.range (D.bigCellMul A) := by
  rw [genericBigCellPoint, map_bigCellPoint, bigCellPoint_eq_bigCellMul]
  exact Set.mem_range_self _

/-- **Every point of the big cell is a specialization of the generic big-cell point**, over every
commutative ring: the specialization sends the torus coordinates to the torus factor of the
point. -/
theorem exists_map_genericBigCellPoint_eq_bigCellMul {A : Type v} [CommRing A]
    (x : D.negativePoints A × ((Fin t.rank → Aˣ) × D.positivePoints A)) :
    ∃ a : Fin t.numRoots → A,
      (D.pointsPresentation _).map (D.pointsPresentation A) (bigCellCoordinateRingLift a x.2.1)
        D.genericBigCellPoint = D.bigCellMul A x := by
  obtain ⟨a, h⟩ := D.exists_bigCellPoint_eq_bigCellMul x
  exact ⟨a, (D.map_genericBigCellPoint a x.2.1).trans h⟩

/-- **The generic big-cell point factors through the big cell**, with the torus coordinates as its
torus factor. -/
theorem exists_genericBigCellPoint_eq_bigCellMul :
    ∃ (v : D.negativePoints t.BigCellCoordinateRing) (u : D.positivePoints t.BigCellCoordinateRing),
      D.genericBigCellPoint = D.bigCellMul _ (v, t.bigCellTorusCoordinate, u) := by
  rw [genericBigCellPoint]
  exact ⟨_, _, D.bigCellPoint_eq_bigCellMul _ _ _⟩

/-- **The generic big-cell point as ordered products of root subgroup elements.** For some
orderings `lₙ` of the negative roots and `lₚ` of the positive roots, each without repetitions, the
generic big-cell point is `∏_{γ ∈ lₙ} x_γ(X_γ) · T(X) · ∏_{γ ∈ lₚ} x_γ(X_γ)`, and its image under
every ring homomorphism `f` out of `t.BigCellCoordinateRing` is the same product with the
coordinates replaced by their images under `f`. -/
theorem exists_list_prod_eq_genericBigCellPoint :
    ∃ lₙ lₚ : List (Fin t.numRoots), lₙ.Nodup ∧
      (∀ γ, γ ∈ lₙ ↔ γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht)) ∧ lₚ.Nodup ∧
      (∀ γ, γ ∈ lₚ ↔ γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)) ∧
      D.genericBigCellPoint =
        (lₙ.map fun γ => D.rootSubgroupPoints γ _ (ofAdd (t.bigCellRootCoordinate γ))).prod *
          D.torusPoints _ t.bigCellTorusCoordinate *
          (lₚ.map fun γ => D.rootSubgroupPoints γ _ (ofAdd (t.bigCellRootCoordinate γ))).prod ∧
      ∀ {A : Type v} [CommRing A] (f : t.BigCellCoordinateRing →+* A),
        (D.pointsPresentation _).map (D.pointsPresentation A) f D.genericBigCellPoint =
          (lₙ.map fun γ => D.rootSubgroupPoints γ A (ofAdd (f (t.bigCellRootCoordinate γ)))).prod *
            D.torusPoints A (fun i => Units.map f.toMonoidHom (t.bigCellTorusCoordinate i)) *
            (lₚ.map fun γ =>
              D.rootSubgroupPoints γ A (ofAdd (f (t.bigCellRootCoordinate γ)))).prod := by
  refine ⟨_, _, nodup_negRootList, fun _ => mem_negRootList, nodup_posRootList,
    fun _ => mem_posRootList, by rw [genericBigCellPoint, bigCellPoint, rootProd, rootProd],
    fun f => ?_⟩
  rw [genericBigCellPoint, map_bigCellPoint, bigCellPoint, rootProd, rootProd]
  simp only [Function.comp_apply]

/-- Specializing the root coordinates of the generic big-cell point to `0` and its torus
coordinates to `s` gives the torus point `T(s)`. -/
theorem map_genericBigCellPoint_bigCellCoordinateRingLift_zero {A : Type v} [CommRing A]
    (s : Fin t.rank → Aˣ) :
    (D.pointsPresentation _).map (D.pointsPresentation A) (bigCellCoordinateRingLift 0 s)
      D.genericBigCellPoint = D.torusPoints A s := by
  rw [map_genericBigCellPoint, bigCellPoint_zero]

/-- Specializing the root coordinates of the generic big-cell point to `Pi.single γ u` and its
torus coordinates to `1` gives the root subgroup element `x_γ(u)`. -/
theorem map_genericBigCellPoint_bigCellCoordinateRingLift_single {A : Type v} [CommRing A]
    (γ : Fin t.numRoots) (u : A) :
    (D.pointsPresentation _).map (D.pointsPresentation A)
      (bigCellCoordinateRingLift (Pi.single γ u) 1) D.genericBigCellPoint =
        D.rootSubgroupPoints γ A (ofAdd u) := by
  rw [map_genericBigCellPoint, bigCellPoint_single]

/-! ### Evaluation at points -/

/-- Evaluation of the regular functions on `GLₙ` at a point of `D`. -/
private noncomputable abbrev eval {A : Type v} [CommRing A] [Algebra ℤ A] (g : D.points A) :
    GeneralLinear.coordinateHopfAlgebra ℤ D.dim →ₐ[ℤ] A :=
  (GeneralLinear.generalLinearToPoint (R := ℤ) D.dim
    (g : Matrix.GeneralLinearGroup (Fin D.dim) A)).ofConv

private theorem eval_map {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra ℤ A]
    [Algebra ℤ B] (f : A →+* B)
    (g : D.points A) (x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :
    D.eval ((D.pointsPresentation A).map (D.pointsPresentation B) f g) x = f (D.eval g x) := by
  have h := congrArg
    (fun p : WithConv (GeneralLinear.coordinateHopfAlgebra ℤ D.dim →ₐ[ℤ] B) => p.ofConv x)
    (GeneralLinear.toConv_comp_generalLinearToPoint_ofConv (R := ℤ) D.dim f.toIntAlgHom'
      (g : Matrix.GeneralLinearGroup (Fin D.dim) A))
  simpa [eval, GeneralLinear.IntegralPointsPresentation.coe_map] using h.symm

private theorem eval_mul {A : Type v} [CommRing A] [Algebra ℤ A] (g h : D.points A)
    (x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :
    D.eval (g * h) x = (WithConv.toConv (D.eval g) * WithConv.toConv (D.eval h)) x := by
  rw [eval, Subgroup.coe_mul, GeneralLinear.generalLinearToPoint_mul]

private theorem eval_inv {A : Type v} [CommRing A] [Algebra ℤ A] (g : D.points A)
    (x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :
    D.eval g⁻¹ x = D.eval g (HopfAlgebra.antipode ℤ x) := by
  rw [eval, Subgroup.coe_inv, GeneralLinear.generalLinearToPoint_inv]
  exact WithConv.algHom_inv_apply _ x

private theorem eval_one {A : Type v} [CommRing A] [Algebra ℤ A]
    (x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :
    D.eval (1 : D.points A) x = algebraMap ℤ A (Coalgebra.counit (R := ℤ) x) := by
  rw [eval, OneMemClass.coe_one, GeneralLinear.generalLinearToPoint_one, AlgHom.convOne_apply]

/-- The kernel of evaluation at the generic big-cell point. -/
private noncomputable abbrev genericKer : Ideal (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :=
  RingHom.ker (D.eval D.genericBigCellPoint :
    GeneralLinear.coordinateHopfAlgebra ℤ D.dim →+* t.BigCellCoordinateRing)

private theorem mem_genericKer {x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim} :
    x ∈ D.genericKer ↔ D.eval D.genericBigCellPoint x = 0 :=
  RingHom.mem_ker

private theorem eval_map_genericBigCellPoint_eq_zero {A : Type} [CommRing A] [Algebra ℤ A]
    (f : t.BigCellCoordinateRing →+* A) {x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim}
    (hx : x ∈ D.genericKer) :
    D.eval ((D.pointsPresentation _).map (D.pointsPresentation A) f D.genericBigCellPoint) x =
      0 := by
  rw [eval_map, D.mem_genericKer.mp hx, map_zero]

private theorem eval_bigCellPoint_eq_zero {A : Type} [CommRing A] [Algebra ℤ A]
    (a : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) {x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim}
    (hx : x ∈ D.genericKer) : D.eval (D.bigCellPoint A a s) x = 0 := by
  rw [← D.map_genericBigCellPoint]
  exact D.eval_map_genericBigCellPoint_eq_zero _ hx

/-- Over a field, a point of `E(K)` with unit leading weight-block minors kills the kernel of
evaluation at the generic big-cell point. -/
private theorem eval_eq_zero_of_field {K : Type} [Field K] [Algebra ℤ K] {g : D.points K}
    (hg : g ∈ D.extendedElementarySubgroup K)
    (hminor : ∀ a : Fin (Nat.card (Set.range D.weight)),
      (((g : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K).toBlock
          (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)
          (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)).det ≠ 0)
    {x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim} (hx : x ∈ D.genericKer) :
    D.eval g x = 0 := by
  obtain ⟨y, rfl⟩ :=
    (mem_range_bigCellMul_iff_forall_isUnit_det_toSquareBlockProp_of_mem_extendedElementarySubgroup
      D K hg).mpr fun b => isUnit_iff_ne_zero.mpr (hminor b)
  obtain ⟨a, hf⟩ := D.exists_map_genericBigCellPoint_eq_bigCellMul y
  rw [← hf]
  exact D.eval_map_genericBigCellPoint_eq_zero _ hx

/-- Over an integral domain, a point that specializes to the identity and lies in `E` over the
fraction field kills the kernel of evaluation at the generic big-cell point. -/
private theorem eval_eq_zero_of_isDomain {A : Type} [CommRing A] [IsDomain A] [Algebra ℤ A]
    {B : Type}
    [CommRing B] [Nontrivial B] (ε : A →+* B) {g : D.points A}
    (hg : (D.pointsPresentation A).map (D.pointsPresentation (FractionRing A))
      (algebraMap A (FractionRing A)) g ∈ D.extendedElementarySubgroup (FractionRing A))
    (hε : (D.pointsPresentation A).map (D.pointsPresentation B) ε g = 1)
    {x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim} (hx : x ∈ D.genericKer) :
    D.eval g x = 0 := by
  refine IsFractionRing.injective A (FractionRing A) ?_
  rw [map_zero, ← eval_map]
  refine D.eval_eq_zero_of_field hg (fun b h => ?_) hx
  rw [GeneralLinear.IntegralPointsPresentation.coe_map, Matrix.GeneralLinearGroup.val_map_apply,
    Matrix.det_map_toSquareBlockProp,
    map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A))] at h
  refine Matrix.det_toSquareBlockProp_ne_zero_of_map_eq_one ε ?_ _ h
  simpa [GeneralLinear.IntegralPointsPresentation.coe_map] using
    congrArg (fun x : D.points B => ((x : Matrix.GeneralLinearGroup (Fin D.dim) B) :
      Matrix (Fin D.dim) (Fin D.dim) B)) hε

/-! ### The kernel of evaluation at the generic point is a Hopf ideal -/

private theorem map_genericBigCellPoint_eq {A : Type v} [CommRing A]
    (f : t.BigCellCoordinateRing →+* A) :
    (D.pointsPresentation _).map (D.pointsPresentation A) f D.genericBigCellPoint =
      D.bigCellPoint A (f ∘ t.bigCellRootCoordinate)
        fun i => Units.map f.toMonoidHom (t.bigCellTorusCoordinate i) := by
  rw [genericBigCellPoint]
  exact D.map_bigCellPoint f _ _

/-- Specialization of the generic big-cell point recovers all the root and torus
coordinates, even over rings with nilpotents. -/
theorem map_genericBigCellPoint_injective (A : Type v) [CommRing A] :
    Function.Injective fun f : t.BigCellCoordinateRing →+* A =>
      (D.pointsPresentation _).map (D.pointsPresentation A) f D.genericBigCellPoint := by
  intro f g h
  dsimp only at h
  rw [map_genericBigCellPoint_eq, map_genericBigCellPoint_eq, bigCellPoint, bigCellPoint] at h
  obtain ⟨h₁, h₂, h₃⟩ := D.eq_of_negativePoints_mul_torusPoints_mul_positivePoints_eq
    (D.rootProd_mem_negativePoints A (f ∘ t.bigCellRootCoordinate))
    (D.rootProd_mem_negativePoints A (g ∘ t.bigCellRootCoordinate))
    (D.rootProd_mem_positivePoints A (f ∘ t.bigCellRootCoordinate))
    (D.rootProd_mem_positivePoints A (g ∘ t.bigCellRootCoordinate)) h
  apply BigCellCoordinateRing.ringHom_ext
  · intro γ
    by_cases hγ : γ ∈ t.posRootList ht
    · exact (D.list_prod_map_rootSubgroupPoints_inj A nodup_posRootList
        (fun _ => mem_posRootList.mp)).mp h₃ γ hγ
    · apply (D.list_prod_map_rootSubgroupPoints_inj_of_degree A nodup_negRootList
        (-t.weightDegree ht)
        (fun _ hi => neg_pos.mpr (t.weightDegree_root_neg ht (mem_negRootList.mp hi)))).mp h₁ γ
      simpa only [mem_negRootList, mem_posRootList, mem_negRoots, mem_posRoots] using hγ
  · exact fun i => congrArg Units.val (congrFun h₂ i)

private theorem map_map_genericBigCellPoint_mem {B : Type v} {K : Type w} [CommRing B]
    [CommRing K] (f : t.BigCellCoordinateRing →+* B) (k : B →+* K) :
    (D.pointsPresentation B).map (D.pointsPresentation K) k
      ((D.pointsPresentation _).map (D.pointsPresentation B) f D.genericBigCellPoint) ∈
        D.extendedElementarySubgroup K := by
  rw [map_genericBigCellPoint_eq, map_bigCellPoint]
  exact D.bigCellPoint_mem_extendedElementarySubgroup _ _ _

private theorem bigCellPoint_zero_one (A : Type v) [CommRing A] :
    D.bigCellPoint A 0 (fun _ => 1) = 1 := by
  rw [bigCellPoint_zero]
  exact map_one (D.torusPoints A)

/-- The coordinate ring of two copies of the big cell. -/
local notation "𝐏₂" => Localization.Away (rename Sum.inl 𝐜 * rename Sum.inr 𝐜 :
  MvPolynomial ((Fin t.numRoots ⊕ Fin t.rank) ⊕ (Fin t.numRoots ⊕ Fin t.rank)) ℤ)

variable (t) in
/-- The coordinates of the identity element of the big cell. -/
private def identityCoordinates : Fin t.numRoots ⊕ Fin t.rank → ℤ :=
  Sum.elim 0 1

/-- The evaluation of two copies of the big-cell coordinates at the identity of both factors. -/
private noncomputable def bigCellPairCounit : 𝐏₂ →+* ℤ :=
  IsLocalization.Away.lift (rename Sum.inl 𝐜 * rename Sum.inr 𝐜)
    (g := MvPolynomial.eval (Sum.elim (identityCoordinates t) (identityCoordinates t)))
    (by simp [identityCoordinates])

private theorem bigCellPairCounit_algebraMap_rename (j : Fin t.numRoots ⊕ Fin t.rank →
      (Fin t.numRoots ⊕ Fin t.rank) ⊕ (Fin t.numRoots ⊕ Fin t.rank))
    (hj : ∀ k, Sum.elim (identityCoordinates t) (identityCoordinates t) (j k) =
      identityCoordinates t k) (x : 𝐏) :
    bigCellPairCounit (algebraMap _ 𝐏₂ (rename j x)) =
      MvPolynomial.eval (identityCoordinates t) x := by
  rw [bigCellPairCounit, IsLocalization.Away.lift_eq, MvPolynomial.eval_rename]
  exact congrArg (fun e => MvPolynomial.eval e x) (funext hj)

/-- The image of the generic big-cell point in either factor of two big cells specializes to the
identity at the identity of both factors. -/
private theorem map_bigCellPairCounit_map_genericBigCellPoint
    (ι : t.BigCellCoordinateRing →ₐ[ℤ] 𝐏₂)
    (j : Fin t.numRoots ⊕ Fin t.rank →
      (Fin t.numRoots ⊕ Fin t.rank) ⊕ (Fin t.numRoots ⊕ Fin t.rank))
    (hι : ∀ x : 𝐏, ι (algebraMap 𝐏 t.BigCellCoordinateRing x) = algebraMap _ 𝐏₂ (rename j x))
    (hj : ∀ k, Sum.elim (identityCoordinates t) (identityCoordinates t) (j k) =
      identityCoordinates t k) :
    (D.pointsPresentation _).map (D.pointsPresentation ℤ) bigCellPairCounit
      ((D.pointsPresentation _).map (D.pointsPresentation _) ι.toRingHom
        D.genericBigCellPoint) = 1 := by
  rw [map_genericBigCellPoint_eq, map_bigCellPoint, ← D.bigCellPoint_zero_one ℤ]
  congr 1
  · funext γ
    simpa [bigCellRootCoordinate_def, hι, identityCoordinates] using
      bigCellPairCounit_algebraMap_rename j hj (X (Sum.inl γ))
  · funext i
    ext
    simpa [coe_bigCellTorusCoordinate, hι, identityCoordinates] using
      bigCellPairCounit_algebraMap_rename j hj (X (Sum.inr i))

private theorem comul_mem_genericKer {x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim}
    (hx : x ∈ D.genericKer) :
    Coalgebra.comul (R := ℤ) x ∈ Ideal.leftTensorIdeal ℤ _ D.genericKer ⊔
      Ideal.rightTensorIdeal ℤ _ D.genericKer := by
  have : Module.IsTorsionFree ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim ⧸ D.genericKer) :=
    Function.Injective.moduleIsTorsionFree _
      (Ideal.kerLiftAlg_injective (D.eval D.genericBigCellPoint))
      fun r m => (Ideal.kerLiftAlg (D.eval D.genericBigCellPoint)).toLinearMap.map_smul r m
  have : IsDomain 𝐏₂ := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero
      ((map_ne_zero_iff _ (rename_injective _ Sum.inl_injective)).mpr
        (prod_torusVariable_ne_zero Sum.inr))
      ((map_ne_zero_iff _ (rename_injective _ Sum.inr_injective)).mpr
        (prod_torusVariable_ne_zero Sum.inr))))
  refine HopfIdeal.comul_mem_of_convMul_comp_eq_zero (D.eval D.genericBigCellPoint)
    (awayRenameInl 𝐜 𝐜) (awayRenameInr 𝐜 𝐜)
    (injective_lift_awayRenameInl_awayRenameInr 𝐜 𝐜) ?_
  let g₁ := (D.pointsPresentation t.BigCellCoordinateRing).map (D.pointsPresentation _)
    (awayRenameInl 𝐜 𝐜).toRingHom D.genericBigCellPoint
  let g₂ := (D.pointsPresentation t.BigCellCoordinateRing).map (D.pointsPresentation _)
    (awayRenameInr 𝐜 𝐜).toRingHom D.genericBigCellPoint
  have hg : D.eval (g₁ * g₂) x = 0 := by
    refine D.eval_eq_zero_of_isDomain bigCellPairCounit ?_ ?_ hx
    · rw [map_mul]
      exact mul_mem (D.map_map_genericBigCellPoint_mem _ _) (D.map_map_genericBigCellPoint_mem _ _)
    · rw [map_mul, D.map_bigCellPairCounit_map_genericBigCellPoint _ Sum.inl
          (awayRenameInl_algebraMap 𝐜 𝐜) fun _ => rfl,
        D.map_bigCellPairCounit_map_genericBigCellPoint _ Sum.inr
          (awayRenameInr_algebraMap 𝐜 𝐜) fun _ => rfl, mul_one]
  have h₁ : (awayRenameInl 𝐜 𝐜).comp (D.eval D.genericBigCellPoint) = D.eval g₁ :=
    AlgHom.ext fun y => (D.eval_map (awayRenameInl 𝐜 𝐜).toRingHom D.genericBigCellPoint y).symm
  have h₂ : (awayRenameInr 𝐜 𝐜).comp (D.eval D.genericBigCellPoint) = D.eval g₂ :=
    AlgHom.ext fun y => (D.eval_map (awayRenameInr 𝐜 𝐜).toRingHom D.genericBigCellPoint y).symm
  rw [h₁, h₂, ← eval_mul]
  exact hg

private theorem counit_eq_zero_of_mem_genericKer {x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim}
    (hx : x ∈ D.genericKer) : Coalgebra.counit (R := ℤ) x = 0 := by
  have h := D.eval_bigCellPoint_eq_zero (A := ℤ) 0 (fun _ => 1) hx
  rw [bigCellPoint_zero_one, eval_one] at h
  simpa using h

private theorem antipode_mem_genericKer {x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim}
    (hx : x ∈ D.genericKer) : HopfAlgebra.antipode ℤ x ∈ D.genericKer := by
  rw [mem_genericKer, ← eval_inv]
  refine D.eval_eq_zero_of_isDomain
    (bigCellCoordinateRingLift (0 : Fin t.numRoots → ℤ) fun _ => 1) ?_ ?_ hx
  · rw [map_inv, map_genericBigCellPoint_eq]
    exact inv_mem (D.bigCellPoint_mem_extendedElementarySubgroup _ _ _)
  · rw [map_inv, map_genericBigCellPoint, bigCellPoint_zero_one, inv_one]

/-- The kernel of evaluation at the generic big-cell point, as a Hopf ideal. -/
private noncomputable def genericKerHopfIdeal :
    HopfIdeal ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :=
  HopfIdeal.ofIdeal D.genericKer (fun _ hx => D.comul_mem_genericKer hx)
    (fun _ hx => D.counit_eq_zero_of_mem_genericKer hx)
    (fun _ hx => D.antipode_mem_genericKer hx)

/-! ### The generators kill the kernel -/

/-- A coordinate map whose generic matrix is a big-cell point kills the kernel of evaluation at the
generic big-cell point. -/
private theorem genericKer_le_ker {A : Type} [CommRing A] [Algebra ℤ A]
    (φ : GeneralLinear.coordinateHopfAlgebra ℤ D.dim →+* A) (a : Fin t.numRoots → A)
    (s : Fin t.rank → Aˣ)
    (hφ : (GeneralLinear.genericMatrix ℤ D.dim).map φ =
      ((D.bigCellPoint A a s : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A)) :
    D.genericKer ≤ RingHom.ker φ := by
  intro x hx
  let φ' : GeneralLinear.coordinateHopfAlgebra ℤ D.dim →ₐ[ℤ] A := φ.toIntAlgHom'
  have hpt : WithConv.toConv φ' = GeneralLinear.generalLinearToPoint (R := ℤ) D.dim
      (D.bigCellPoint A a s : Matrix.GeneralLinearGroup (Fin D.dim) A) := by
    rw [← GeneralLinear.generalLinearToPoint_pointToGeneralLinear D.dim
      (WithConv.toConv φ')]
    exact congrArg _ (Units.ext
      ((GeneralLinear.map_genericMatrix_eq_coe_pointToGeneralLinear D.dim φ').symm.trans
        (by rw [RingHom.coe_toIntAlgHom', hφ])))
  have h := D.eval_bigCellPoint_eq_zero a s hx
  rw [eval, ← hpt] at h
  simpa [φ'] using h

private theorem genericKer_le_ker_root (i : Fin t.rank ⊕ Fin t.rank) :
    D.genericKer ≤ RingHom.ker (kostantRootSubgroupCoordinateMap (t.lieBasis ht).rootGenerator
      (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice i
      (D.isNilpotent_representation_rootGenerator i) D.basis).hom.toAlgHom.toRingHom := by
  let A : Type := AdditiveGroup.coordinateHopfAlgebra ℤ
  let _ : Algebra ℤ A := Ring.toIntAlgebra A
  let q₀ : HopfAlgebra.points (R := ℤ) (H := AdditiveGroup.coordinateHopfAlgebra ℤ)
      (CommAlgCat.of ℤ A) :=
    WithConv.toConv
      (SymmetricAlgebra.lift (LinearMap.toSpanSingleton ℤ A (SymmetricAlgebra.ι ℤ ℤ 1)))
  let u : A := toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) q₀)
  have hu : (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm (ofAdd u) = q₀ := by
    rw [ofAdd_toAdd, MulEquiv.symm_apply_apply]
  rcases i with i | i
  · refine D.genericKer_le_ker _ (Pi.single (t.simpleIndex ht i) u) 1
      ((map_genericMatrix_eq_kostantRootSubgroupMatrix _ _ _ _ _ _ _ _).trans ?_)
    rw [bigCellPoint_single, coe_rootSubgroupPoints_simpleIndex, hu]
  · refine D.genericKer_le_ker _ (Pi.single ((t.simplyConnectedRootDatum ht).reflectionPerm
      (t.simpleIndex ht i) (t.simpleIndex ht i)) u) 1
      ((map_genericMatrix_eq_kostantRootSubgroupMatrix _ _ _ _ _ _ _ _).trans ?_)
    rw [bigCellPoint_single, coe_rootSubgroupPoints_reflectionPerm_simpleIndex, hu]

private theorem genericKer_le_ker_torus :
    D.genericKer ≤ RingHom.ker
      (GeneralLinear.weightTorusCoordinateMap D.coordinateWeight).hom.toAlgHom.toRingHom := by
  obtain ⟨s, hs⟩ := exists_map_genericMatrix_weightTorusCoordinateMap D.lattice D.basis
    D.coordinateWeight
  refine D.genericKer_le_ker _ 0 s (hs.trans ?_)
  rw [bigCellPoint_zero]
  exact congrArg Units.val (D.coe_torusPoints _ s).symm

/-! ### The main theorem -/

local notation "I" => UniversalEnvelopingAlgebra.kostantToralDefiningIdeal
  (LieAlgebra.Basis.rootGenerator (t.lieBasis ht)) (LieAlgebra.Basis.h (t.lieBasis ht))
  D.representation D.lattice D.representation_mem_lattice
  D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight

/-- **The big cell is schematically dense in the group scheme of a Chevalley datum.** A regular
function on `GLₙ` over `ℤ` lies in the defining Hopf ideal of the group scheme of `D` exactly when
it vanishes at the generic point `∏_{γ < 0} x_γ(X_γ) · T(X) · ∏_{γ > 0} x_γ(X_γ)` of its big cell.
Equivalently, the coordinate algebra of the group scheme embeds in the coordinate ring
`t.BigCellCoordinateRing` of `U⁻ × T × U`. -/
theorem ker_genericBigCellPoint :
    RingHom.ker ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm (D.genericBigCellPoint :
      Matrix.GeneralLinearGroup (Fin D.dim) t.BigCellCoordinateRing)).ofConv.toRingHom =
        (I).toIdeal := by
  refine le_antisymm (fun x hx => ?_) fun x hx => RingHom.mem_ker.mpr ?_
  swap
  · -- The points of `D` are cut out with the `ℤ`-algebra structure of a general ring, which agrees
    -- with that of the localization since `ℤ`-algebra structures are unique.
    have hcongr : ∀ i₁ i₂ : Algebra ℤ t.BigCellCoordinateRing,
        ((@GeneralLinear.pointsMulEquiv ℤ _ D.dim _ _ i₁).symm
          (D.genericBigCellPoint : Matrix.GeneralLinearGroup (Fin D.dim) _)).ofConv x =
        ((@GeneralLinear.pointsMulEquiv ℤ _ D.dim _ _ i₂).symm
          (D.genericBigCellPoint : Matrix.GeneralLinearGroup (Fin D.dim) _)).ofConv x := by
      intro i₁ i₂
      obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
      rfl
    exact (hcongr _ _).trans ((D.mem_points_iff _ _).mp D.genericBigCellPoint.property x hx)
  have hle : D.genericKerHopfIdeal ≤ I :=
    (le_kostantToralDefiningIdeal_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨fun i => D.genericKer_le_ker_root i, D.genericKer_le_ker_torus⟩
  rw [GeneralLinear.pointsMulEquiv_symm_apply] at hx
  exact hle hx

/-- Evaluation at the generic big-cell point embeds the integral coordinate algebra of `G_D` in the
coordinate ring of `U⁻ × T × U`. This is `ChevalleyDatum.ker_genericBigCellPoint` read on the
quotient. -/
theorem ofConv_symm_genericBigCellPoint_injective :
    Function.Injective (((D.pointsPresentation _).mulEquiv
      (A := CommAlgCat.of ℤ t.BigCellCoordinateRing)).symm D.genericBigCellPoint).ofConv := by
  set e := (((D.pointsPresentation _).mulEquiv
    (A := CommAlgCat.of ℤ t.BigCellCoordinateRing)).symm D.genericBigCellPoint).ofConv
  have he : e.comp (Ideal.Quotient.mkₐ ℤ _) = ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
      (D.genericBigCellPoint : Matrix.GeneralLinearGroup (Fin D.dim) _)).ofConv := by
    apply GeneralLinear.coordinateHopfAlgebra_algHom_ext
    intro i j
    have h := congrFun (congrFun (D.map_coordinateMatrix e) i) j
    rw [WithConv.toConv_ofConv, MulEquiv.apply_symm_apply] at h
    rw [GeneralLinear.pointsMulEquiv_symm_apply, GeneralLinear.generalLinearToPoint_apply, ← h]
    simp only [coordinateMatrix_def, Matrix.map_apply, GeneralLinear.genericMatrix_apply,
      AlgHom.comp_apply]
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hker : x ∈ RingHom.ker (e.comp (Ideal.Quotient.mkₐ ℤ _)).toRingHom := RingHom.mem_ker.mpr hx
  rw [he, D.ker_genericBigCellPoint] at hker
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hker

/-- **The coordinate algebra of the group scheme of a Chevalley datum is an integral domain**: it
embeds in the coordinate ring of the big cell `U⁻ × T × U`. -/
instance isDomain_coordinateHopfAlgebra : IsDomain D.coordinateHopfAlgebra := by
  have : (I).toIdeal.IsPrime := D.ker_genericBigCellPoint ▸ RingHom.ker_isPrime _
  exact Ideal.Quotient.isDomain _

end ChevalleyDatum

end TauCeti.DynkinType
