/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality

/-!
# Order of Hopf-ideal quotient point subgroups

A Hopf ideal `I` cuts out, on every value algebra `A`, the subgroup of ambient points
`H(A)` which vanish on `I`. This file records the elementary order behavior of this
construction: if `I ≤ J`, then every point which kills `J` also kills `I`, so the subgroup
cut out by `J` is contained in the subgroup cut out by `I`.

This is the point-level order bookkeeping for the correspondence between Hopf ideals and closed
subgroup schemes. Larger Hopf ideals correspond contravariantly to smaller closed subgroup functors,
and the inclusion is compatible with functoriality in the value algebra. Conversely, testing
on all value algebras recovers the ideal inclusion, including infinitesimal structure.

## Main declarations

* `CommHopfAlgCat.quotientPointsSubgroup_antitone`: the cut-out point subgroup is antitone in
  the Hopf ideal.
* `HopfIdeal.le_iff_forall_quotientPointsSubgroup_le`: recover ideal inclusion from point
  subgroup inclusion on all value algebras.
* `HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq`: recover ideal equality from point
  subgroup equality on all value algebras.
* `HopfIdeal.inv_mem_comapOfSurjective_iff` and
  `HopfIdeal.comapOfSurjective_eq_iff_forall_mem_quotientPointsSubgroup`: the inverse image of a
  Hopf ideal along an isomorphism, on elements and tested on points.
* `HopfIdeal.comp_hom_mem_quotientPointsSubgroup_comapOfSurjective_iff` and
  `HopfIdeal.mem_quotientPointsSubgroup_comapOfSurjective_symm_iff`: the points cut out by the
  inverse image of a Hopf ideal along an isomorphism and along its inverse, over any value algebra.
* `CommHopfAlgCat.quotientPointsSubgroup_sup` and `CommHopfAlgCat.quotientPointsSubgroup_iSup`:
  the point subgroup cut out by a join or indexed supremum of Hopf ideals is the intersection of
  the point subgroups cut out by the joinands.
* `CommHopfAlgCat.quotientPointsSubgroupInclusion`: the bundled natural inclusion between
  subgroup functors induced by `I ≤ J`.
* `CommHopfAlgCat.mapQuotientPointsSubgroup_inclusion_apply`: these inclusions commute with
  post-composition in the value algebra.

## References

This uses the vanishing characterization of quotient points from
`TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic` and the naturality API from
`TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality`.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u v w

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R]

/-- The point subgroup cut out by a Hopf ideal is antitone in the Hopf ideal:
larger ideals impose more vanishing equations. -/
theorem quotientPointsSubgroup_antitone (H : _root_.CommHopfAlgCat.{v} R)
    (A : CommAlgCat.{w} R) :
    Antitone fun I : HopfIdeal R H => quotientPointsSubgroup H I A := by
  intro I J hIJ g hg
  rw [mem_quotientPointsSubgroup_iff] at hg ⊢
  intro h hh
  exact hg h (hIJ hh)

/-- If `I ≤ J`, then the point subgroup cut out by `J` is contained in the point subgroup
cut out by `I`. -/
theorem quotientPointsSubgroup_le_of_le (H : _root_.CommHopfAlgCat.{v} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) (A : CommAlgCat.{w} R) :
    quotientPointsSubgroup H J A ≤ quotientPointsSubgroup H I A :=
  quotientPointsSubgroup_antitone H A hIJ

/-- Hopf ideals are determined contravariantly by their subgroups of points over all
commutative value algebras. Testing on the universal quotient point suffices, so no
reducedness or finite-type assumption is required. -/
theorem _root_.TauCeti.HopfIdeal.le_iff_forall_quotientPointsSubgroup_le
    {H : _root_.CommHopfAlgCat.{v} R} (I J : HopfIdeal R H) :
    I ≤ J ↔ ∀ A : CommAlgCat.{v} R,
      quotientPointsSubgroup H J A ≤ quotientPointsSubgroup H I A := by
  refine ⟨fun h A ↦ quotientPointsSubgroup_le_of_le H h A, fun h x hx ↦ ?_⟩
  let A := CommAlgCat.of R (CommHopfAlgCat.quotient H J)
  let q := toConv (AlgHom.id R (CommHopfAlgCat.quotient H J))
  have hq := h A (quotientPointsHom_mem_quotientPointsSubgroup H J A q)
  have hz := (mem_quotientPointsSubgroup_iff H I A _).mp hq x hx
  rw [quotientPointsHom_apply_apply] at hz
  exact HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)

/-- Equality of the subgroups of points on every value algebra determines a Hopf ideal,
including its infinitesimal structure. -/
theorem _root_.TauCeti.HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq
    {H : _root_.CommHopfAlgCat.{v} R} {I J : HopfIdeal R H}
    (h : ∀ A : CommAlgCat.{v} R,
      quotientPointsSubgroup H I A = quotientPointsSubgroup H J A) : I = J := by
  exact le_antisymm
    ((I.le_iff_forall_quotientPointsSubgroup_le J).mpr fun A ↦ (h A).ge)
    ((J.le_iff_forall_quotientPointsSubgroup_le I).mpr fun A ↦ (h A).le)

/-- **Inverse images along an isomorphism.** For an isomorphism `e : H' ≅ H` of commutative Hopf
algebras, `e⁻¹ x` lies in the inverse image of `I` under `e` exactly when `x` lies in `I`. -/
theorem _root_.TauCeti.HopfIdeal.inv_mem_comapOfSurjective_iff
    {H H' : _root_.CommHopfAlgCat.{v} R} (e : H' ≅ H) {I : HopfIdeal R H} {x : H} :
    e.inv.hom x ∈ I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 ↔
      x ∈ I := by
  rw [HopfIdeal.mem_comapOfSurjective]
  exact iff_of_eq (congrArg (· ∈ I) (e.inv_hom_id_apply x))

/-- **Points cut out by an inverse image.** For an isomorphism `e : H' ≅ H` of commutative Hopf
algebras and a Hopf ideal `I` of `H`, the image `g ∘ e` of a point `g` of `Spec H` lies in the
closed subgroup cut out by the inverse image of `I` exactly when `g` lies in that cut out by `I`. -/
theorem _root_.TauCeti.HopfIdeal.comp_hom_mem_quotientPointsSubgroup_comapOfSurjective_iff
    {H H' : _root_.CommHopfAlgCat.{v} R} (e : H' ≅ H) (I : HopfIdeal R H) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := H) A) :
    toConv (g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)) ∈ quotientPointsSubgroup H'
        (I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2) A ↔
      g ∈ quotientPointsSubgroup H I A := by
  rw [← BialgHom.mapDomain_apply]
  exact BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff e.hom.hom _ I A g

/-- **Points cut out by an inverse image along `e⁻¹`.** For an isomorphism `e : H' ≅ H` of
commutative Hopf algebras and a Hopf ideal `I` of `H'`, a point `p` of `Spec H` lies in the closed
subgroup cut out by the inverse image of `I` under `e⁻¹` exactly when its image `p ∘ e` lies in that
cut out by `I`. -/
theorem _root_.TauCeti.HopfIdeal.mem_quotientPointsSubgroup_comapOfSurjective_symm_iff
    {H H' : _root_.CommHopfAlgCat.{v} R} (e : H' ≅ H) (I : HopfIdeal R H') (A : CommAlgCat.{w} R)
    (p : HopfAlgebra.points (R := R) (H := H) A) :
    p ∈ quotientPointsSubgroup H (I.comapOfSurjective e.symm.hom.hom
        (ConcreteCategory.bijective_of_isIso e.symm.hom).2) A ↔
      toConv (p.ofConv.comp (e.hom.hom : H' →ₐ[R] H)) ∈ quotientPointsSubgroup H' I A := by
  have hp : toConv ((toConv (p.ofConv.comp (e.hom.hom : H' →ₐ[R] H))).ofConv.comp
      (e.symm.hom.hom : H →ₐ[R] H')) = p := by
    ext y
    simp
  rw [← HopfIdeal.comp_hom_mem_quotientPointsSubgroup_comapOfSurjective_iff e.symm I A, hp]

/-- **Inverse images along an isomorphism, on points.** For an isomorphism `e : H' ≅ H` of
commutative Hopf algebras, `I'` is the inverse image of `I` under `e` exactly when, over every
value algebra, a point `g` of `G = Spec H` lies in the closed subgroup cut out by `I` if and only
if its image `g ∘ e` lies in the closed subgroup cut out by `I'`. -/
theorem _root_.TauCeti.HopfIdeal.comapOfSurjective_eq_iff_forall_mem_quotientPointsSubgroup
    {H H' : _root_.CommHopfAlgCat.{v} R} (e : H' ≅ H) (I : HopfIdeal R H) (I' : HopfIdeal R H') :
    I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = I' ↔
      ∀ (A : CommAlgCat.{v} R) (g : HopfAlgebra.points (R := R) (H := H) A),
        toConv (g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)) ∈ quotientPointsSubgroup H' I' A ↔
          g ∈ quotientPointsSubgroup H I A := by
  have key := HopfIdeal.comp_hom_mem_quotientPointsSubgroup_comapOfSurjective_iff e I
  refine ⟨fun h ↦ h ▸ key, fun h ↦ HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_⟩
  ext x
  -- Write `x` as the image `(x ∘ e⁻¹) ∘ e` of a point of `G`.
  have hx : x =
      toConv ((x.ofConv.comp (e.inv.hom : H →ₐ[R] H')).comp (e.hom.hom : H' →ₐ[R] H)) := by
    ext y
    simp
  rw [hx, key, ← h]

/-- Rewriting form of `quotientPointsSubgroup_le_of_le` as a membership implication. -/
theorem mem_quotientPointsSubgroup_of_le (H : _root_.CommHopfAlgCat.{v} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) (A : CommAlgCat.{w} R)
    {g : HopfAlgebra.points (R := R) (H := H) A}
    (hg : g ∈ quotientPointsSubgroup H J A) :
    g ∈ quotientPointsSubgroup H I A :=
  quotientPointsSubgroup_le_of_le H hIJ A hg

/-- If `I = J`, then the point subgroups cut out by `I` and `J` are equal. -/
theorem quotientPointsSubgroup_eq_of_eq (H : _root_.CommHopfAlgCat.{v} R)
    {I J : HopfIdeal R H} (hIJ : I = J) (A : CommAlgCat.{w} R) :
    quotientPointsSubgroup H I A = quotientPointsSubgroup H J A := by
  subst hIJ
  rfl

/-- The point subgroup cut out by the zero Hopf ideal is the full ambient point group. -/
@[simp]
theorem quotientPointsSubgroup_bot (H : _root_.CommHopfAlgCat.{v} R)
    (A : CommAlgCat.{w} R) :
    quotientPointsSubgroup H (⊥ : HopfIdeal R H) A = ⊤ := by
  ext g
  constructor
  · intro _
    exact Subgroup.mem_top g
  · intro _
    rw [mem_quotientPointsSubgroup_iff]
    intro h hh
    rw [HopfIdeal.mem_bot.mp hh, map_zero]

/-- The point subgroup cut out by a join of Hopf ideals is the intersection of the point
subgroups cut out by the joinands: a point vanishes on `I ⊔ J` exactly when it vanishes on
`I` and on `J`. -/
theorem quotientPointsSubgroup_sup (H : _root_.CommHopfAlgCat.{v} R)
    (I J : HopfIdeal R H) (A : CommAlgCat.{w} R) :
    quotientPointsSubgroup H (I ⊔ J) A =
      quotientPointsSubgroup H I A ⊓ quotientPointsSubgroup H J A := by
  refine le_antisymm
    (le_inf (quotientPointsSubgroup_le_of_le H le_sup_left A)
      (quotientPointsSubgroup_le_of_le H le_sup_right A))
    fun g hg => ?_
  obtain ⟨hI, hJ⟩ := Subgroup.mem_inf.mp hg
  rw [mem_quotientPointsSubgroup_iff] at hI hJ ⊢
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := HopfIdeal.mem_sup.mp hx
  rw [map_add, hI y hy, hJ z hz, add_zero]

/-- On any commutative `R`-algebra `A`, the group homomorphism underlying `quotientPointsHom` is
`BialgHom.mapDomain (mkQuotient H I).hom`. -/
theorem quotientPointsHom_hom {H : _root_.CommHopfAlgCat.{v} R} (I : HopfIdeal R H)
    (A : CommAlgCat.{w} R) :
    (quotientPointsHom H I A).hom =
      BialgHom.mapDomain (A := A) (_root_.CommHopfAlgCat.mkQuotient H I).hom := by
  rw [quotientPointsHom, _root_.CommHopfAlgCat.Hom.mapPointsFunctor, GrpCat.hom_ofHom]

/-- The point subgroup cut out by an indexed supremum of Hopf ideals is the intersection of the
point subgroups cut out by the individual ideals. -/
theorem _root_.CommHopfAlgCat.quotientPointsSubgroup_iSup (H : _root_.CommHopfAlgCat.{v} R)
    {ι : Sort*} (I : ι → HopfIdeal R H) (A : CommAlgCat.{w} R) :
    quotientPointsSubgroup H (⨆ i, I i) A = ⨅ i, quotientPointsSubgroup H (I i) A := by
  refine le_antisymm
    (le_iInf fun i ↦ quotientPointsSubgroup_le_of_le H
      (HopfIdeal.toIdeal_le_toIdeal.mp
        (by rw [HopfIdeal.iSup_toIdeal]; exact le_iSup (fun j ↦ (I j).toIdeal) i)) A)
    fun g hg ↦ ?_
  rw [Subgroup.mem_iInf] at hg
  rw [mem_quotientPointsSubgroup_iff]
  have hle : (⨆ i, I i).toIdeal ≤ RingHom.ker g.ofConv.toRingHom := by
    rw [HopfIdeal.iSup_toIdeal, iSup_le_iff]
    intro i x hx
    exact RingHom.mem_ker.mpr
      ((mem_quotientPointsSubgroup_iff H (I i) A g).mp (hg i) x (HopfIdeal.mem_toIdeal.mp hx))
  exact fun x hx ↦ RingHom.mem_ker.mp (hle (HopfIdeal.mem_toIdeal.mpr hx))

/-- The subgroup inclusions associated to `I ≤ J` commute with maps of value algebras. -/
@[simp]
theorem mapQuotientPointsSubgroup_inclusion_apply
    (H : _root_.CommHopfAlgCat.{v} R) {I J : HopfIdeal R H} (hIJ : I ≤ J)
    {A B : CommAlgCat.{w} R} (χ : A ⟶ B) (g : quotientPointsSubgroup H J A) :
    mapQuotientPointsSubgroup H I χ
        (Subgroup.inclusion (quotientPointsSubgroup_le_of_le H hIJ A) g) =
      Subgroup.inclusion (quotientPointsSubgroup_le_of_le H hIJ B)
        (mapQuotientPointsSubgroup H J χ g) := by
  apply Subtype.ext
  rw [coe_mapQuotientPointsSubgroup_apply, Subgroup.coe_inclusion, Subgroup.coe_inclusion,
    coe_mapQuotientPointsSubgroup_apply]

/-- The natural inclusion of subgroup functors associated to `I ≤ J`. -/
@[expose] noncomputable def quotientPointsSubgroupInclusion
    (H : _root_.CommHopfAlgCat.{v} R) {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    quotientPointsSubgroupFunctor (R := R) H J ⟶
      quotientPointsSubgroupFunctor (R := R) H I where
  app A := GrpCat.ofHom (Subgroup.inclusion (quotientPointsSubgroup_le_of_le H hIJ A))
  naturality {A B} χ := by
    simp only [quotientPointsSubgroupFunctor_obj, quotientPointsSubgroupFunctor_map]
    rw [← GrpCat.ofHom_comp, ← GrpCat.ofHom_comp]
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact mapQuotientPointsSubgroup_inclusion_apply H hIJ χ g

/-- The component of `quotientPointsSubgroupInclusion` is the subgroup inclusion. -/
@[simp]
lemma quotientPointsSubgroupInclusion_app
    (H : _root_.CommHopfAlgCat.{v} R) {I J : HopfIdeal R H} (hIJ : I ≤ J)
    (A : CommAlgCat.{w} R) :
    (quotientPointsSubgroupInclusion (R := R) H hIJ).app A =
      GrpCat.ofHom (Subgroup.inclusion (quotientPointsSubgroup_le_of_le H hIJ A)) :=
  rfl

/-- The inclusion associated to reflexivity is the identity natural transformation. -/
@[simp]
lemma quotientPointsSubgroupInclusion_refl
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) :
    quotientPointsSubgroupInclusion (R := R) H (le_refl I) =
      𝟙 (quotientPointsSubgroupFunctor (R := R) H I) := by
  ext A g
  exact SubgroupClass.inclusion_self g

/-- Inclusions of quotient point subgroup functors compose along transitive ideal inclusions. -/
@[simp]
lemma quotientPointsSubgroupInclusion_comp
    (H : _root_.CommHopfAlgCat.{v} R) {I J K : HopfIdeal R H}
    (hIJ : I ≤ J) (hJK : J ≤ K) :
    quotientPointsSubgroupInclusion (R := R) H hJK ≫
        quotientPointsSubgroupInclusion (R := R) H hIJ =
      quotientPointsSubgroupInclusion (R := R) H (hIJ.trans hJK) := by
  ext A g
  exact SubgroupClass.inclusion_inclusion
    (quotientPointsSubgroup_le_of_le H hJK A)
    (quotientPointsSubgroup_le_of_le H hIJ A) g

end CommHopfAlgCat

end TauCeti
