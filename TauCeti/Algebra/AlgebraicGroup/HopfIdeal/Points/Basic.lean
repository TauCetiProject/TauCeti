/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Lemmas
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation

/-!
# Points of Hopf-ideal quotients

For a Hopf ideal `I` in a commutative Hopf algebra `H`, the quotient coordinate Hopf algebra
`H ⧸ I` represents a closed subgroup of the affine group represented by `H`. On functors of
points this is the injective group homomorphism
`(H ⧸ I →ₐ[R] A) → (H →ₐ[R] A)` obtained by pre-composing with the quotient map
`H → H ⧸ I`.

This file records the point-level part of that dictionary. The image is characterized by the
ordinary algebraic condition that an `A`-point of `H` vanish on the ideal `I`; equivalently,
the point factors uniquely through the quotient algebra.

## Main declarations

* `CommHopfAlgCat.quotientPointsHom`: the group homomorphism from quotient points to
  ambient points.
* `CommHopfAlgCat.liftQuotientPoint`: factor an ambient point through `H ⧸ I` when it
  kills `I`.
* `CommHopfAlgCat.mem_range_quotientPointsHom_iff`: quotient points are exactly ambient
  points killing `I`.
* `CommHopfAlgCat.quotientPointsSubgroup`: the subgroup of ambient points cut out by `I`;
  membership is containment of `I` in the kernel of the point
  (`CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker`).
* `CommHopfAlgCat.universalPoint`: the quotient map `H → H ⧸ I`, as an ambient point with values in
  `H ⧸ I`. The functions vanishing at it are those in `I`
  (`CommHopfAlgCat.universalPoint_apply_eq_zero_iff`), and the points of the closed subgroup are its
  specializations (`CommHopfAlgCat.mem_quotientPointsSubgroup_iff_exists_mapValue_universalPoint`).
* `CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation`: the subgroup cut out by
  the augmentation ideal consists only of the identity point.
* `CommHopfAlgCat.instIsMulCommutativeQuotientPointsSubgroup`: when the quotient Hopf algebra is
  cocommutative, the cut-out point subgroup is commutative.
* `CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff`: membership in the point subgroup cut out
  by an ideal mapped along a morphism is detected after pullback, with
  `BialgHom.mem_quotientPointsSubgroup_map_iff` its form for unbundled Hopf algebras and
  `CommHopfAlgCat.quotientPointsSubgroup_map_eq_comap` its form for subgroups.
* `CommHopfAlgCat.Hom.mem_quotientPointsSubgroup_map_iff_of_eq_mkQuotient`: the same along a
  quotient morphism, with the pullback written through `quotientPointsHom`.
* `BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff`: transport of
  quotient-subgroup membership along a surjective bialgebra morphism.
* `CommHopfAlgCat.range_mapDomain_mkQuotient`: the image of `(mkQuotient H I).hom` under
  `BialgHom.mapDomain` on `A`-valued points is `quotientPointsSubgroup H I (CommAlgCat.of R A)`.
* `TauCeti.HopfIdeal.mem_range_mapDomain_mkBialgHom_iff`: the points in the image of the quotient
  bialgebra map are those killing `I`, for unbundled algebras.

## Implementation notes

The file builds on the quotient Hopf algebra API in
`TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic` and on Mathlib's algebra quotient
universal property `Ideal.Quotient.liftₐ`.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open CategoryTheory WithConv
open scoped commutatorElement

namespace TauCeti

universe u v v' w

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R]

/-- The map on `A`-points induced by the quotient coordinate morphism `H ⟶ H ⧸ I`.

Contravariantly, this is the closed-subgroup inclusion on points: it sends a point of the
quotient Hopf algebra to its composite with the quotient map from `H`. -/
@[expose] noncomputable def quotientPointsHom (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R) :
    HopfAlgebra.points (R := R) (H := quotient H I) A ⟶
      HopfAlgebra.points (R := R) (H := H) A :=
  (CommHopfAlgCat.Hom.mapPointsFunctor (mkQuotient H I)).app A

/-- The quotient-points map acts by pre-composition with the quotient morphism. -/
@[simp]
lemma quotientPointsHom_apply (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H)
    (A : CommAlgCat.{w} R) (f : HopfAlgebra.points (R := R) (H := quotient H I) A) :
    quotientPointsHom H I A f =
      toConv (f.ofConv.comp ((mkQuotient H I).hom : H →ₐ[R] quotient H I)) :=
  CommHopfAlgCat.Hom.mapPointsFunctor_app_apply (mkQuotient H I) A f

/-- As a function on points, `quotientPointsHom` is precomposition by the quotient bialgebra map. -/
theorem coe_quotientPointsHom (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H)
    (A : CommAlgCat.{w} R) :
    ⇑(quotientPointsHom H I A) = BialgHom.mapDomain (A := A) (mkQuotient H I).hom := by
  funext f
  rw [quotientPointsHom_apply, BialgHom.mapDomain_apply]

/-- Pointwise form of `CommHopfAlgCat.quotientPointsHom_apply`. -/
@[simp]
lemma quotientPointsHom_apply_apply (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := quotient H I) A) (h : H) :
    ((quotientPointsHom H I A f).ofConv) h =
      f.ofConv (Ideal.Quotient.mkₐ R I.toIdeal h) := by
  rw [quotientPointsHom_apply, ofConv_toConv, AlgHom.comp_apply]
  exact congrArg f.ofConv (mkQuotient_apply H I h)

/-- Mapping a point along a coordinate morphism that factors through a Hopf-ideal quotient is
the same as first mapping it to the quotient and then including the quotient point into the
ambient point group. -/
lemma mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    {H K : _root_.CommHopfAlgCat.{v} R} (I : HopfIdeal R H)
    (f : quotient H I ⟶ K) (g : H ⟶ K) (hfg : mkQuotient H I ≫ f = g)
    (A : CommAlgCat.{w} R) (q : HopfAlgebra.points (R := R) (H := K) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor g).app A q =
      quotientPointsHom H I A ((CommHopfAlgCat.Hom.mapPointsFunctor f).app A q) := by
  rw [quotientPointsHom, ← hfg]
  exact CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply (mkQuotient H I) f A q

/-- The map from quotient points to ambient points is injective. -/
lemma quotientPointsHom_injective (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R) :
    Function.Injective (quotientPointsHom H I A) :=
  CommHopfAlgCat.Hom.mapPointsFunctor_app_injective_of_surjective (mkQuotient H I)
    (mkQuotient_surjective H I) A

/-- An ambient `A`-point factors through `H ⧸ I` when it kills the Hopf ideal `I`. -/
noncomputable def liftQuotientPoint (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := H) A)
    (hg : ∀ h : H, h ∈ I → g.ofConv h = 0) :
    HopfAlgebra.points (R := R) (H := quotient H I) A :=
  toConv (Ideal.Quotient.liftₐ I.toIdeal g.ofConv (by
    intro h hh
    exact hg h ((HopfIdeal.mem_toIdeal (I := I)).mp hh)))

/-- The quotient point built from a point killing `I` evaluates on a quotient class by
choosing any representative. -/
@[simp]
lemma liftQuotientPoint_mk (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := H) A)
    (hg : ∀ h : H, h ∈ I → g.ofConv h = 0) (h : H) :
    ((liftQuotientPoint H I A g hg).ofConv) (Ideal.Quotient.mk I.toIdeal h) =
      g.ofConv h :=
  AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I.toIdeal g.ofConv
    fun h hh ↦ hg h ((HopfIdeal.mem_toIdeal (I := I)).mp hh)) h

/-- Factoring a point that kills `I` through the quotient and then including it back in the
ambient point group recovers the original point. -/
@[simp]
lemma quotientPointsHom_liftQuotientPoint (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := H) A)
    (hg : ∀ h : H, h ∈ I → g.ofConv h = 0) :
    quotientPointsHom H I A (liftQuotientPoint H I A g hg) = g := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro h
  rw [quotientPointsHom_apply_apply, Ideal.Quotient.mkₐ_eq_mk, liftQuotientPoint_mk]

/-- Evaluating the commutator of two lifted quotient points on a quotient class gives
the commutator of the original ambient points on its representative. -/
@[simp↓]
theorem commutator_liftQuotientPoint_apply_mkQuotient
    {H : _root_.CommHopfAlgCat.{v} R}
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R) (g h : WithConv (H →ₐ[R] A))
    (hg : ∀ x ∈ I, g.ofConv x = 0) (hh : ∀ x ∈ I, h.ofConv x = 0) (x : H) :
    (⁅liftQuotientPoint H I A g hg, liftQuotientPoint H I A h hh⁆).ofConv
      ((mkQuotient H I).hom x) = ⁅g, h⁆.ofConv x := by
  have heval := quotientPointsHom_apply_apply H I A
    ⁅liftQuotientPoint H I A g hg, liftQuotientPoint H I A h hh⁆ x
  rw [map_commutatorElement, quotientPointsHom_liftQuotientPoint,
    quotientPointsHom_liftQuotientPoint] at heval
  rw [mkQuotient_apply]
  exact heval.symm

/-- The quotient point factoring an ambient point `g` is `f` exactly when `g` is the inclusion of
`f`. -/
lemma liftQuotientPoint_eq_iff (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := H) A)
    (hg : ∀ h : H, h ∈ I → g.ofConv h = 0)
    (f : HopfAlgebra.points (R := R) (H := quotient H I) A) :
    liftQuotientPoint H I A g hg = f ↔ g = quotientPointsHom H I A f := by
  constructor
  · rintro rfl
    rw [quotientPointsHom_liftQuotientPoint]
  · intro h
    apply quotientPointsHom_injective H I A
    rw [quotientPointsHom_liftQuotientPoint, h]

/-- A point of the ambient Hopf algebra lies in the image of quotient points if and only if it
kills the Hopf ideal. -/
lemma mem_range_quotientPointsHom_iff (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := H) A) :
    g ∈ Set.range (quotientPointsHom H I A) ↔ ∀ h : H, h ∈ I → g.ofConv h = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ h hh
    rw [quotientPointsHom_apply_apply]
    exact map_zero f.ofConv ▸ congrArg f.ofConv
      (Ideal.Quotient.eq_zero_iff_mem.mpr ((HopfIdeal.mem_toIdeal (I := I)).mpr hh))
  · intro hg
    exact ⟨liftQuotientPoint H I A g hg, quotientPointsHom_liftQuotientPoint H I A g hg⟩

/-- A Hopf ideal consisting of nilpotents imposes no conditions on reduced-algebra points. -/
theorem _root_.CommHopfAlgCat.quotientPointsHom_bijective_of_le_nilradical
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H)
    (hI : I.toIdeal ≤ nilradical H) (A : CommAlgCat.{w} R) [IsReduced A] :
    Function.Bijective (quotientPointsHom H I A) := by
  refine ⟨quotientPointsHom_injective H I A, fun g ↦ ?_⟩
  exact (mem_range_quotientPointsHom_iff H I A g).mpr fun x hx ↦
    ((mem_nilradical.mp (hI (HopfIdeal.mem_toIdeal.mpr hx))).map g.ofConv).eq_zero

/-- The subgroup of ambient `A`-points cut out by a Hopf ideal `I`.

Its elements are exactly those algebra maps `H →ₐ[R] A` that vanish on `I`; this is the
point-level closed subgroup represented by the quotient coordinate Hopf algebra `H ⧸ I`. -/
@[expose] noncomputable def quotientPointsSubgroup (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R) :
    Subgroup (HopfAlgebra.points (R := R) (H := H) A) :=
  (quotientPointsHom H I A).hom.range

/-- The points cut out by `I` form a commutative group whenever the quotient coordinate Hopf
algebra is cocommutative. -/
instance instIsMulCommutativeQuotientPointsSubgroup
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H)
    [Coalgebra.IsCocomm R (quotient H I)] (A : CommAlgCat.{w} R) :
    IsMulCommutative (quotientPointsSubgroup H I A) :=
  Subgroup.range_isMulCommutative (quotientPointsHom H I A).hom

/-- Membership in the subgroup of points cut out by a Hopf ideal is vanishing on that ideal. -/
-- Not `@[simp]`: `simp` dsimp-reduces the carrier of the membership first, so the lemma never
-- fires; use it by name.
lemma mem_quotientPointsSubgroup_iff (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := H) A) :
    g ∈ quotientPointsSubgroup H I A ↔ ∀ h : H, h ∈ I → g.ofConv h = 0 :=
  mem_range_quotientPointsHom_iff H I A g

/-- The composite of a point of `H ⧸ I` with the quotient map lies in the subgroup of points cut out
by `I`. -/
lemma toConv_comp_mkₐ_mem_quotientPointsSubgroup (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R) (q : H ⧸ I.toIdeal →ₐ[R] A) :
    toConv (q.comp (Ideal.Quotient.mkₐ R I.toIdeal)) ∈ quotientPointsSubgroup H I A :=
  (mem_quotientPointsSubgroup_iff H I A _).mpr fun h hh ↦ by
    rw [ofConv_toConv, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hh), map_zero]

/-- Membership in the subgroup of points cut out by a Hopf ideal is containment of the ideal in
the kernel of the point. -/
lemma mem_quotientPointsSubgroup_iff_toIdeal_le_ker (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := H) A) :
    g ∈ quotientPointsSubgroup H I A ↔ I.toIdeal ≤ RingHom.ker g.ofConv.toRingHom :=
  (mem_quotientPointsSubgroup_iff H I A g).trans
    ⟨fun h _ hx ↦ RingHom.mem_ker.mpr (h _ (HopfIdeal.mem_toIdeal.mp hx)),
      fun h _ hx ↦ RingHom.mem_ker.mp (h (HopfIdeal.mem_toIdeal.mpr hx))⟩

/-- The universal point of the closed subgroup cut out by a Hopf ideal `I`: the quotient map
`H → H ⧸ I`, as a point of the ambient group with values in the coordinate ring of the subgroup. -/
noncomputable def _root_.CommHopfAlgCat.universalPoint (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) :
    HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R (quotient H I)) :=
  toConv (mkQuotient H I).hom.toAlgHom

/-- The algebra map underlying the universal point is the quotient map. -/
@[simp]
lemma _root_.CommHopfAlgCat.ofConv_universalPoint (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) : (universalPoint H I).ofConv = (mkQuotient H I).hom.toAlgHom :=
  (rfl)

/-- The functions vanishing at the universal point of a closed subgroup are those in its Hopf
ideal. -/
lemma _root_.CommHopfAlgCat.universalPoint_apply_eq_zero_iff (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) {x : H} : (universalPoint H I).ofConv x = 0 ↔ x ∈ I := by
  rw [ofConv_universalPoint, BialgHom.coe_toAlgHom, mkQuotient_eq_zero_iff]

/-- The universal point of a closed subgroup belongs to that subgroup. -/
lemma _root_.CommHopfAlgCat.universalPoint_mem_quotientPointsSubgroup
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) :
    universalPoint H I ∈ quotientPointsSubgroup H I (CommAlgCat.of R _) :=
  (mem_quotientPointsSubgroup_iff H I _ _).mpr fun _ ↦ (universalPoint_apply_eq_zero_iff H I).mpr

/-- Specializing the universal point of a closed subgroup along a point of the subgroup gives that
point, included in the ambient group. -/
lemma _root_.CommHopfAlgCat.mapValue_universalPoint (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := quotient H I) A) :
    AlgHom.mapValue f.ofConv (universalPoint H I) = quotientPointsHom H I A f := by
  rw [AlgHom.mapValue_apply, ofConv_universalPoint, quotientPointsHom_apply]

/-- The points of a closed subgroup are exactly the specializations of its universal point. -/
lemma _root_.CommHopfAlgCat.mem_quotientPointsSubgroup_iff_exists_mapValue_universalPoint
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := H) A) :
    g ∈ quotientPointsSubgroup H I A ↔
      ∃ r : quotient H I →ₐ[R] A, AlgHom.mapValue r (universalPoint H I) = g := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.ofConv, mapValue_universalPoint H I A f⟩
  · rintro ⟨r, rfl⟩
    exact ⟨toConv r, (mapValue_universalPoint H I A (toConv r)).symm⟩

/-- A point killing the augmentation ideal is the identity point: the trivial subgroup has only
the identity over every value algebra. -/
theorem eq_one_of_mem_quotientPointsSubgroup_augmentation (H : _root_.CommHopfAlgCat.{v} R)
    (A : CommAlgCat.{w} R) {g : HopfAlgebra.points (R := R) (H := H) A}
    (hg : g ∈ quotientPointsSubgroup H (HopfIdeal.augmentation R H) A) : g = 1 := by
  refine WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)
  rw [AlgHom.apply_eq_counit_of_augmentation_le_ker g.ofConv
    (fun y hy ↦ RingHom.mem_ker.mpr
      ((mem_quotientPointsSubgroup_iff H _ A g).mp hg y (HopfIdeal.mem_toIdeal.mp hy))) x]
  exact (AlgHom.convOne_apply x).symm

/-- The subgroup of points cut out by the augmentation ideal consists exactly of the identity
point. -/
-- Not `@[simp]`: `simp` dsimp-reduces the carrier of the membership first, so the lemma never
-- fires; use it by name.
theorem mem_quotientPointsSubgroup_augmentation_iff (H : _root_.CommHopfAlgCat.{v} R)
    (A : CommAlgCat.{w} R) (g : HopfAlgebra.points (R := R) (H := H) A) :
    g ∈ quotientPointsSubgroup H (HopfIdeal.augmentation R H) A ↔ g = 1 := by
  constructor
  · exact eq_one_of_mem_quotientPointsSubgroup_augmentation H A
  · rintro rfl
    exact Subgroup.one_mem _

/-- A point vanishes on a Hopf ideal mapped along a homomorphism of Hopf algebras exactly when its
pullback along that homomorphism vanishes on the original ideal. The Hopf algebras and the base ring
may lie in different universes. -/
theorem _root_.BialgHom.mem_quotientPointsSubgroup_map_iff {R H K : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [CommRing K] [HopfAlgebra R K] (φ : H →ₐc[R] K)
    (J : HopfIdeal R H) (A : CommAlgCat.{w} R) (f : HopfAlgebra.points (R := R) (H := K) A) :
    f ∈ quotientPointsSubgroup (_root_.CommHopfAlgCat.of R K) (J.map φ) A ↔
      BialgHom.mapDomain (A := A) φ f ∈
        quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) J A := by
  rw [mem_quotientPointsSubgroup_iff, mem_quotientPointsSubgroup_iff]
  constructor
  · intro hf x hx
    rw [BialgHom.mapDomain_apply_apply]
    exact hf _ (HopfIdeal.mem_map_of_mem φ hx)
  · intro hf
    have hle : (J.map φ).toIdeal ≤ RingHom.ker f.ofConv.toRingHom := by
      rw [HopfIdeal.map_toIdeal, Ideal.map_le_iff_le_comap]
      intro x hx
      have hx' := hf x (HopfIdeal.mem_toIdeal.mp hx)
      rw [BialgHom.mapDomain_apply_apply] at hx'
      exact Ideal.mem_comap.mpr (RingHom.mem_ker.mpr hx')
    exact fun y hy ↦ RingHom.mem_ker.mp (hle (HopfIdeal.mem_toIdeal.mpr hy))

/-- A point vanishes on a Hopf ideal mapped along a morphism exactly when its pullback along
that morphism vanishes on the original ideal. -/
@[simp↓]
theorem mem_quotientPointsSubgroup_map_iff
    {H K : _root_.CommHopfAlgCat.{v} R} (phi : H ⟶ K)
    (J : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := K) A) :
    f ∈ quotientPointsSubgroup K (J.map phi.hom) A ↔
      (show HopfAlgebra.points (R := R) (H := H) A from
        (CommHopfAlgCat.Hom.mapPointsFunctor phi).app A f) ∈ quotientPointsSubgroup H J A :=
  -- `mapPointsFunctor phi` is by definition `BialgHom.mapDomain phi.hom` on points.
  phi.hom.mem_quotientPointsSubgroup_map_iff J A f

/-- The points of the inverse image of a closed subgroup under a homomorphism are the inverse image
of its points. -/
theorem quotientPointsSubgroup_map_eq_comap {H K : _root_.CommHopfAlgCat.{v} R} (φ : H ⟶ K)
    (J : HopfIdeal R H) (A : CommAlgCat.{w} R) :
    quotientPointsSubgroup K (J.map φ.hom) A =
      (quotientPointsSubgroup H J A).comap (BialgHom.mapDomain (A := A) φ.hom) :=
  Subgroup.ext fun g ↦ mem_quotientPointsSubgroup_map_iff φ J A g

/-- If a morphism `phi` maps the Hopf ideal `I` into `J`, then pulling back along `phi` carries
the points of `J` into the points of `I`. -/
theorem mapDomain_mem_quotientPointsSubgroup_of_map_le
    {H K : _root_.CommHopfAlgCat.{v} R} (phi : H ⟶ K)
    {I : HopfIdeal R H} {J : HopfIdeal R K} (hIJ : I.map phi.hom ≤ J) (A : CommAlgCat.{w} R)
    {f : HopfAlgebra.points (R := R) (H := K) A} (hf : f ∈ quotientPointsSubgroup K J A) :
    BialgHom.mapDomain (A := A) phi.hom f ∈ quotientPointsSubgroup H I A := by
  rw [mem_quotientPointsSubgroup_iff] at hf ⊢
  intro x hx
  rw [BialgHom.mapDomain_apply_apply]
  exact hf _ (hIJ (HopfIdeal.mem_map_of_mem phi.hom hx))

/-- For the quotient morphism `q : H ⟶ H ⧸ I`, given with `hq : q = mkQuotient H I`, a point of
`H ⧸ I` vanishes on the image of a Hopf ideal `J` of `H` exactly when the corresponding point of
`H` vanishes on `J`. -/
theorem _root_.CommHopfAlgCat.Hom.mem_quotientPointsSubgroup_map_iff_of_eq_mkQuotient
    {H : _root_.CommHopfAlgCat.{v} R} {I : HopfIdeal R H} (q : H ⟶ quotient H I)
    (hq : q = mkQuotient H I) (J : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := quotient H I) A) :
    f ∈ quotientPointsSubgroup (quotient H I) (J.map q.hom) A ↔
      quotientPointsHom H I A f ∈ quotientPointsSubgroup H J A := by
  subst hq
  -- `quotientPointsHom H I A` is by definition the map on points induced by `mkQuotient H I`;
  -- the remaining `show` in `mem_quotientPointsSubgroup_map_iff` is a type ascription.
  rw [mem_quotientPointsSubgroup_map_iff, quotientPointsHom]
  exact Iff.rfl

/-- Precomposition by a surjective bialgebra morphism identifies the points cut out by a Hopf
ideal with the points cut out by its pullback. -/
-- Not `@[simp]`: `BialgHom.mapDomain_apply` rewrites the left-hand side first,
-- so simpNF rejects it.
theorem _root_.BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff
    {H : Type v} {K : Type v'} [CommRing H] [CommRing K] [HopfAlgebra R H] [HopfAlgebra R K]
    (f : H →ₐc[R] K) (hsurj : Function.Surjective f)
    (I : HopfIdeal R K) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := K) A) :
    BialgHom.mapDomain (A := A) f g ∈
        quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) (I.comapOfSurjective f hsurj) A ↔
      g ∈ quotientPointsSubgroup (_root_.CommHopfAlgCat.of R K) I A := by
  rw [mem_quotientPointsSubgroup_iff, mem_quotientPointsSubgroup_iff]
  simp only [BialgHom.mapDomain_apply_apply]
  constructor
  · intro hg y hy
    obtain ⟨x, rfl⟩ := hsurj y
    exact hg x (HopfIdeal.mem_comapOfSurjective.mpr hy)
  · intro hg x hx
    exact hg (f x) (HopfIdeal.mem_comapOfSurjective.mp hx)

/-- The included quotient point belongs to the subgroup cut out by the Hopf ideal. -/
lemma quotientPointsHom_mem_quotientPointsSubgroup (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := quotient H I) A) :
    quotientPointsHom H I A f ∈ quotientPointsSubgroup H I A :=
  ⟨f, rfl⟩

/-- On `A`-valued points, the image of `(mkQuotient H I).hom` under `BialgHom.mapDomain` is the
underlying set of `quotientPointsSubgroup H I (CommAlgCat.of R A)`. -/
theorem _root_.CommHopfAlgCat.range_mapDomain_mkQuotient (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) {A : Type w} [CommRing A] [Algebra R A] :
    Set.range (BialgHom.mapDomain (A := A) (mkQuotient H I).hom) =
      (quotientPointsSubgroup H I (CommAlgCat.of R A) :
        Set (HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A))) := by
  ext g
  rw [← coe_quotientPointsHom H I (CommAlgCat.of R A), SetLike.mem_coe]
  exact (mem_range_quotientPointsHom_iff H I (CommAlgCat.of R A) g).trans
    (mem_quotientPointsSubgroup_iff H I (CommAlgCat.of R A) g).symm

/-- A point of the ambient group is the image of a point of the closed subgroup with coordinate ring
`H ⧸ I` exactly when it kills the Hopf ideal `I`. This is
`CommHopfAlgCat.mem_range_quotientPointsHom_iff` for unbundled algebras. -/
theorem _root_.TauCeti.HopfIdeal.mem_range_mapDomain_mkBialgHom_iff {H : Type v} [CommRing H]
    [HopfAlgebra R H] (I : HopfIdeal R H) {A : Type w} [CommRing A] [Algebra R A]
    {g : WithConv (H →ₐ[R] A)} :
    g ∈ Set.range (BialgHom.mapDomain (A := A)
        (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) ↔
      ∀ x ∈ I, g.ofConv x = 0 := by
  rw [← hom_mkQuotient (.of R H) I, CommHopfAlgCat.range_mapDomain_mkQuotient]
  exact mem_quotientPointsSubgroup_iff _ _ _ _

end CommHopfAlgCat

end TauCeti
