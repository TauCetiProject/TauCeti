/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.Bialgebra.Quotient
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Comap

import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.GroupAction.Orbit.Basic

/-!
# Conjugation of closed subgroup schemes

A rational point of an affine group conjugates its closed subgroup schemes. In Hopf coordinates,
closed subgroups are represented contravariantly by Hopf ideals, so conjugating an ideal means
taking its inverse image under the coordinate automorphism of point conjugation.

This file makes that operation a group action on Hopf ideals. It proves the order and membership
characterizations and checks its geometric meaning on points: pulling a point back by the inner
automorphism identifies the points cut out by an ideal with those cut out by its conjugate.

The action is the basic language needed for conjugacy theorems for Borel subgroups and maximal
tori.

A rational point `g` normalizes the closed subgroup `N` cut out by `I` when conjugation by `g`
maps `I` into itself; every rational point normalizes a normal closed subgroup. Conjugation by a
normalizing point then restricts to an endomorphism of `N`, whose coordinate map is the bialgebra
endomorphism of `H ⧸ I` induced by point conjugation. This is how normalizing points act on the
characters of `N`. If `I` cuts out `N` and `J = I.conjugate g` cuts out `gNg⁻¹`,
the coordinate isomorphism goes contravariantly from `H ⧸ J` to `H ⧸ I`. It pulls back functions
by `x ↦ gxg⁻¹`, so conjugation between these subgroups commutes with their embeddings into the
ambient group.

## Main declarations

* `TauCeti.HopfIdeal.conjugate`: the Hopf ideal of the conjugated closed subgroup.
* `TauCeti.HopfIdeal.instMulAction`: rational points act on Hopf ideals by conjugation;
  `TauCeti.HopfIdeal.mem_stabilizer_iff_conjugate_eq_self` describes the stabilizers, and
  `TauCeti.HopfIdeal.mem_orbit_iff_exists_conjugate_eq` the orbits.
* `TauCeti.HopfIdeal.minimal_conjugate_iff`: conjugation transports the closed subgroups that are
  maximal among those satisfying a condition.
* `TauCeti.HopfIdeal.IsNormal.le_conjugate`: rational points normalize a normal closed subgroup.
* `TauCeti.HopfIdeal.quotientConjugationEquiv`: the coordinate isomorphism between
  conjugate closed subgroups, with formulas in both directions.
* `TauCeti.HopfIdeal.prop_quotient_conjugate_iff`: a property of affine groups that is invariant
  under isomorphism holds for a closed subgroup exactly when it holds for its conjugates.
* `TauCeti.HopfIdeal.quotientConjugationIso`: the same isomorphism in the category of finite-type
  commutative Hopf algebras.
* `TauCeti.HopfIdeal.comap_conjugate`: the image of a conjugate is a conjugate of the image.
* `TauCeti.CommHopfAlgCat.isIso_comp_mkQuotient_conjugate`: if a homomorphism maps a closed subgroup
  isomorphically onto its target, so does it map the conjugates of this subgroup.
* `TauCeti.HopfIdeal.quotientPointConjugation`: conjugation by a normalizing point, restricted to
  the subgroup, as a bialgebra endomorphism of its coordinate algebra.
* `TauCeti.CommHopfAlgCat.mapDomain_pointConjugation_mem_conjugate_iff`: the pointwise
  interpretation of the conjugated ideal, and `TauCeti.CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff`
  its form on rational points.
* `TauCeti.CommHopfAlgCat.extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate`:
  the same interpretation, read in the opposite direction for a bundled algebra.
* `TauCeti.CommHopfAlgCat.quotientPointsSubgroup_conjugate`: the points of a conjugate subgroup are
  the conjugate of its points.
* `TauCeti.HopfIdeal.exists_conjugate_comapOfSurjective_inv_eq_iff`: closed subgroups are
  conjugate exactly when their inverse images under an isomorphism are.
* `TauCeti.HopfIdeal.exists_conjugate_comapOfSurjective_inv_eq_iff_of_conjugate_eq`: two closed
  subgroups have inverse images conjugate to the same subgroup exactly when they are conjugate.
* `TauCeti.HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup`: a subgroup's own
  rational points fix its defining ideal, without reducedness assumptions.
* `TauCeti.HopfIdeal.mem_normalizer_quotientPointsSubgroup_of_conjugate_eq_self`: fixing
  the ideal implies normalizing its rational-point subgroup.
* `TauCeti.HopfIdeal.conjugate_eq_self_iff_of_normalizer_eq` and
  `TauCeti.HopfIdeal.stabilizer_eq_quotientPointsSubgroup_of_normalizer_eq`: for a subgroup whose
  rational points are self-normalizing, those points are exactly the stabilizer of its ideal.
* `TauCeti.HopfIdeal.eq_conjugate_of_forall_mem_iff`: recognizing a conjugated ideal by its
  points.

## References

* J. S. Milne, *Algebraic Groups* (2017), Sections 3.5 and 17.a.
* T. A. Springer, *Linear Algebraic Groups*, Sections 6.2--6.3.
-/

public section

namespace TauCeti

universe u v w

namespace HopfIdeal

variable {R : Type u} [CommRing R]
variable {H : Type v} [CommRing H] [HopfAlgebra R H]

/-- The Hopf ideal cutting out the conjugate of a closed subgroup by a rational point.

If `I` cuts out `K` and `g` is an `R`-valued point, this ideal cuts out `gKg⁻¹`. Since coordinate
maps are contravariant, it is the inverse image of `I` under the coordinate automorphism of
`x ↦ gxg⁻¹`. -/
noncomputable def conjugate (I : HopfIdeal R H) (g : WithConv (H →ₐ[R] R)) : HopfIdeal R H :=
  I.comapOfSurjective (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom
    (HopfAlgebra.pointConjugationBialgEquiv_surjective g)

/-- Conjugation is the inverse image under the bialgebra automorphism of point conjugation.

This is the public interface lemma for `conjugate`: the definition's body is not exposed
outside this module, so downstream files cannot unfold it and rewrite with this instead. -/
theorem conjugate_eq_comapOfSurjective (I : HopfIdeal R H)
    (g : WithConv (H →ₐ[R] R)) :
    I.conjugate g =
      I.comapOfSurjective (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom
        (HopfAlgebra.pointConjugationBialgEquiv_surjective g) := by
  rfl

/-- Membership in a conjugated Hopf ideal is tested after applying the coordinate
automorphism of point conjugation. -/
@[simp]
theorem mem_conjugate {I : HopfIdeal R H} {g : WithConv (H →ₐ[R] R)} {x : H} :
    x ∈ I.conjugate g ↔ HopfAlgebra.pointConjugationAlgHom g x ∈ I := by
  rw [conjugate, mem_comapOfSurjective]
  rw [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
  rfl

/-- Conjugation by the identity point fixes every Hopf ideal. -/
@[simp]
theorem conjugate_one (I : HopfIdeal R H) :
    I.conjugate (1 : WithConv (H →ₐ[R] R)) = I := by
  ext x
  rw [mem_conjugate, HopfAlgebra.pointConjugationAlgHom_one, AlgHom.id_apply]

/-- Successive conjugations are conjugation by the product of the points. -/
theorem conjugate_mul (I : HopfIdeal R H) (g h : WithConv (H →ₐ[R] R)) :
    I.conjugate (g * h) = (I.conjugate h).conjugate g := by
  ext x
  rw [mem_conjugate, mem_conjugate, mem_conjugate,
    HopfAlgebra.pointConjugationAlgHom_mul, AlgHom.comp_apply]

/-- Conjugating by a point and then by its inverse recovers the original Hopf ideal. -/
@[simp]
theorem conjugate_inv_conjugate (I : HopfIdeal R H) (g : WithConv (H →ₐ[R] R)) :
    (I.conjugate g).conjugate g⁻¹ = I := by
  rw [← conjugate_mul, inv_mul_cancel, conjugate_one]

/-- Conjugating by the inverse point and then by the point recovers the original Hopf ideal. -/
@[simp]
theorem conjugate_conjugate_inv (I : HopfIdeal R H) (g : WithConv (H →ₐ[R] R)) :
    (I.conjugate g⁻¹).conjugate g = I := by
  rw [← conjugate_mul, mul_inv_cancel, conjugate_one]

/-- Conjugation is monotone on Hopf ideals. -/
theorem conjugate_mono (g : WithConv (H →ₐ[R] R)) {I J : HopfIdeal R H} (h : I ≤ J) :
    I.conjugate g ≤ J.conjugate g := by
  intro x hx
  exact mem_conjugate.mpr (h (mem_conjugate.mp hx))

/-- Conjugating a closed subgroup inside another closed subgroup agrees with conjugating
its image in the ambient group. -/
@[simp]
theorem conjugate_comapOfSurjective {K : Type w} [CommRing K] [HopfAlgebra R K]
    (I : HopfIdeal R K) (π : H →ₐc[R] K) (hπ : Function.Surjective π)
    (g : WithConv (K →ₐ[R] R)) :
    (I.comapOfSurjective π hπ).conjugate (WithConv.toConv (g.ofConv.comp π.toAlgHom)) =
      (I.conjugate g).comapOfSurjective π hπ := by
  ext x
  simp only [mem_conjugate, mem_comapOfSurjective]
  have h := AlgHom.congr_fun (π.comp_pointConjugationAlgHom_mapDomain g) x
  simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, BialgHom.mapDomain_apply] using
    (congrArg (· ∈ I) h).to_iff

/-- Conjugate closed subgroups of a closed subgroup are conjugate in the ambient group,
using the image of the same conjugating point. No rational-point surjectivity is needed. -/
theorem exists_conjugate_eq_comapOfSurjective {K : Type w} [CommRing K] [HopfAlgebra R K]
    (I J : HopfIdeal R K) (π : H →ₐc[R] K) (hπ : Function.Surjective π)
    (h : ∃ g : WithConv (K →ₐ[R] R), I.conjugate g = J) :
    ∃ g : WithConv (H →ₐ[R] R),
      (I.comapOfSurjective π hπ).conjugate g = J.comapOfSurjective π hπ := by
  obtain ⟨g, hg⟩ := h
  exact ⟨BialgHom.mapDomain π g, by
    rw [BialgHom.mapDomain_apply, conjugate_comapOfSurjective, hg]⟩

/-- If two closed subgroups contained in a closed subgroup are conjugate there by an
`R`-point, the ambient ideals are conjugate by an `R`-point of that closed subgroup. -/
theorem exists_mem_quotientPointsSubgroup_conjugate_eq_of_map
    {K : _root_.CommHopfAlgCat.{v} R} {Q I J : HopfIdeal R K}
    (hQI : Q ≤ I) (hQJ : Q ≤ J)
    (h : ∃ g : WithConv (CommHopfAlgCat.quotient K Q →ₐ[R] R),
      (I.map (Bialgebra.Quotient.mkBialgHom Q.toIdeal)).conjugate g =
        J.map (Bialgebra.Quotient.mkBialgHom Q.toIdeal)) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup K Q (CommAlgCat.of R R),
      I.conjugate g = J := by
  obtain ⟨g, hg⟩ := h
  refine ⟨CommHopfAlgCat.quotientPointsHom K Q (CommAlgCat.of R R) g,
    CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup K Q (CommAlgCat.of R R) g, ?_⟩
  have heq := congrArg
    (fun L : HopfIdeal R (CommHopfAlgCat.quotient K Q) ↦
      L.comapOfSurjective (Bialgebra.Quotient.mkBialgHom Q.toIdeal)
        (CommHopfAlgCat.mkQuotient_surjective K Q)) hg
  rw [← conjugate_comapOfSurjective, comapOfSurjective_map_mkBialgHom hQI,
    comapOfSurjective_map_mkBialgHom hQJ] at heq
  rw [CommHopfAlgCat.quotientPointsHom_apply]
  exact heq

/-- If a conjugated point annihilates `J` and the kernel of the original point is contained in
`I`, then conjugating `J` by the inverse point gives an ideal contained in `I`. -/
theorem conjugate_inv_le_of_mem_quotientPointsSubgroup
    {A : Type w} [CommRing A] [Algebra R A]
    (I J : HopfIdeal R H) (g : WithConv (H →ₐ[R] R))
    (π : H →ₐ[R] A) (hker : ∀ x, π x = 0 → x ∈ I)
    (hmem : WithConv.toConv (π.comp (HopfAlgebra.pointConjugationAlgHom g)) ∈
      CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of R H) J
        (CommAlgCat.of R A)) :
    J.conjugate g⁻¹ ≤ I := by
  have hle : J ≤ I.conjugate g := by
    intro x hx
    rw [mem_conjugate]
    exact hker _ ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hmem x hx)
  simpa using conjugate_mono g⁻¹ hle

/-- If the conjugated generic point of the quotient by `I` belongs to the subgroup defined by
`J`, then `J.conjugate g⁻¹ ≤ I`. -/
theorem conjugate_inv_le_of_mem_quotientPointsSubgroup_mkQuotient
    (I J : HopfIdeal R H) (g : WithConv (H →ₐ[R] R))
    (hmem : WithConv.toConv (((CommHopfAlgCat.mkQuotient
      (CommHopfAlgCat.of R H) I).hom : H →ₐ[R]
        (CommHopfAlgCat.quotient (CommHopfAlgCat.of R H) I)).comp
        (HopfAlgebra.pointConjugationAlgHom g)) ∈
      CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of R H) J
        (CommAlgCat.of R (CommHopfAlgCat.quotient (CommHopfAlgCat.of R H) I))) :
    J.conjugate g⁻¹ ≤ I := by
  exact conjugate_inv_le_of_mem_quotientPointsSubgroup I J g
    ((CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of R H) I).hom : H →ₐ[R]
      (CommHopfAlgCat.quotient (CommHopfAlgCat.of R H) I))
    (by
      intro x hx
      rw [BialgHom.coe_toAlgHom] at hx
      exact (CommHopfAlgCat.mkQuotient_eq_zero_iff (CommHopfAlgCat.of R H) I x).mp hx) hmem

/-- Conjugation preserves and reflects containment of Hopf ideals. -/
@[simp]
theorem conjugate_le_conjugate_iff (I J : HopfIdeal R H)
    (g : WithConv (H →ₐ[R] R)) : I.conjugate g ≤ J.conjugate g ↔ I ≤ J := by
  constructor
  · intro h
    have h' := conjugate_mono g⁻¹ h
    simpa using h'
  · exact conjugate_mono g

/-- **Conjugation transports minimal Hopf ideals.** If `P` holds for the conjugate by `g`
exactly when `Q` holds for the original, then conjugation by `g` maps the closed subgroups that are
maximal among those satisfying `Q` to the ones that are maximal among those satisfying `P`. -/
theorem minimal_conjugate_iff {P Q : HopfIdeal R H → Prop} {I : HopfIdeal R H}
    (g : WithConv (H →ₐ[R] R)) (hPQ : ∀ J : HopfIdeal R H, P (J.conjugate g) ↔ Q J) :
    Minimal P (I.conjugate g) ↔ Minimal Q I := by
  have h := (OrderEmbedding.ofMapLEIff (fun J : HopfIdeal R H ↦ J.conjugate g) fun I J ↦
    conjugate_le_conjugate_iff I J g).minimal_apply_mem_iff (x := I) (t := {J | P J})
      fun J _ ↦ ⟨_, conjugate_conjugate_inv J g⟩
  simpa only [OrderEmbedding.coe_ofMapLEIff, Set.mem_ofPred_eq, hPQ] using h

/-- Containment of a conjugated Hopf ideal in another ideal is equivalent to containment
in the inverse conjugate of the latter. -/
theorem conjugate_le_iff_le_conjugate_inv (I J : HopfIdeal R H)
    (g : WithConv (H →ₐ[R] R)) : I.conjugate g ≤ J ↔ I ≤ J.conjugate g⁻¹ := by
  simpa only [conjugate_conjugate_inv] using
    conjugate_le_conjugate_iff I (J.conjugate g⁻¹) g

/-- If `I` lies below a rational conjugate of `N`, so does each rational conjugate of `I`. -/
theorem exists_le_conjugate_conjugate {I N : HopfIdeal R H}
    (h : ∃ a : WithConv (H →ₐ[R] R), I ≤ N.conjugate a) (g : WithConv (H →ₐ[R] R)) :
    ∃ a : WithConv (H →ₐ[R] R), I.conjugate g ≤ N.conjugate a := by
  obtain ⟨a, ha⟩ := h
  exact ⟨g * a, by simpa only [conjugate_mul] using conjugate_mono g ha⟩

/-- Lying below some rational conjugate of `N` is invariant under conjugation. -/
@[simp]
theorem exists_le_conjugate_conjugate_iff (I N : HopfIdeal R H) (g : WithConv (H →ₐ[R] R)) :
    (∃ a : WithConv (H →ₐ[R] R), I.conjugate g ≤ N.conjugate a) ↔
      ∃ a : WithConv (H →ₐ[R] R), I ≤ N.conjugate a := by
  refine ⟨fun h ↦ ?_, fun h ↦ exists_le_conjugate_conjugate h g⟩
  simpa only [conjugate_inv_conjugate] using exists_le_conjugate_conjugate h g⁻¹

/-- Conjugation preserves and reflects equality of Hopf ideals. -/
@[simp]
theorem conjugate_eq_conjugate_iff (I J : HopfIdeal R H)
    (g : WithConv (H →ₐ[R] R)) : I.conjugate g = J.conjugate g ↔ I = J := by
  constructor
  · intro h
    have h' := congrArg (fun K : HopfIdeal R H => K.conjugate g⁻¹) h
    simpa using h'
  · rintro rfl
    rfl

/-- Rational points act on Hopf ideals by conjugating the represented closed subgroup. -/
noncomputable instance instMulAction :
    MulAction (WithConv (H →ₐ[R] R)) (HopfIdeal R H) where
  smul g I := I.conjugate g
  one_smul := conjugate_one
  mul_smul g h I := conjugate_mul I g h

/-- The rational-point action on Hopf ideals is conjugation. -/
@[simp]
theorem smul_eq_conjugate (g : WithConv (H →ₐ[R] R)) (I : HopfIdeal R H) :
    g • I = I.conjugate g :=
  rfl

/-- The orbit of a Hopf ideal under the rational points is its conjugacy class. -/
theorem mem_orbit_iff_exists_conjugate_eq {I J : HopfIdeal R H} :
    J ∈ MulAction.orbit (WithConv (H →ₐ[R] R)) I ↔
      ∃ g : WithConv (H →ₐ[R] R), I.conjugate g = J := by
  simp only [MulAction.mem_orbit_iff, smul_eq_conjugate]

/-- A rational point lies in the stabilizer of a Hopf ideal exactly when conjugation by it fixes the
ideal, that is, when it normalizes the closed subgroup. -/
theorem mem_stabilizer_iff_conjugate_eq_self {g : WithConv (H →ₐ[R] R)} {I : HopfIdeal R H} :
    g ∈ MulAction.stabilizer (WithConv (H →ₐ[R] R)) I ↔ I.conjugate g = I := by
  rw [MulAction.mem_stabilizer_iff, smul_eq_conjugate]

/-- Every rational point normalizes a normal closed subgroup: conjugation by it maps the defining
ideal into itself. -/
theorem IsNormal.le_conjugate {I : HopfIdeal R H} (hI : I.IsNormal)
    (g : WithConv (H →ₐ[R] R)) : I ≤ I.conjugate g := by
  -- Conjugation by `g` pulls back as the universal conjugation followed by evaluation at `g` in
  -- the conjugating variable, and that evaluation keeps `H ⊗ I` inside `I`.
  let f := Algebra.TensorProduct.productMap
    (AlgHom.mapValue (H := H) (Algebra.ofId R H) g).ofConv (AlgHom.id R H)
  have hconj : HopfAlgebra.pointConjugationAlgHom g =
      f.comp (HopfAlgebra.conjugationAlgHom (R := R) (H := H)) := by
    apply WithConv.toConv_injective
    rw [HopfAlgebra.toConv_pointConjugationAlgHom, HopfAlgebra.productMap_comp_conjugationAlgHom,
      WithConv.toConv_ofConv]
  have hker : Ideal.rightTensorIdeal (R := R) (A := H) I.toIdeal ≤ I.toIdeal.comap f.toRingHom := by
    rw [Ideal.rightTensorIdeal_le_iff]
    intro y hy
    simpa [f] using hy
  intro x hx
  rw [mem_conjugate, hconj, AlgHom.comp_apply, ← mem_toIdeal]
  exact hker (hI.conjugation_mem hx)

/-- Conjugation by a rational point `g` normalizing the closed subgroup `N` cut out by `I`,
restricted to `N`. This is the bialgebra endomorphism of `H ⧸ I` induced by the coordinate map of
`x ↦ g x g⁻¹`. -/
noncomputable def quotientPointConjugation (I : HopfIdeal R H) (g : WithConv (H →ₐ[R] R))
    (hg : I ≤ I.conjugate g) : H ⧸ I.toIdeal →ₐc[R] H ⧸ I.toIdeal :=
  Bialgebra.Quotient.liftBialgHom I.toIdeal
    ((Bialgebra.Quotient.mkBialgHom I.toIdeal).comp
      (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom)
    (fun x hx ↦ by
      rw [RingHom.mem_ker]
      simpa [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom, Ideal.Quotient.eq_zero_iff_mem]
        using mem_conjugate.mp (hg hx))

/-- Restricted conjugation sends the class of `x` to the class of its conjugate. -/
@[simp]
theorem quotientPointConjugation_mk (I : HopfIdeal R H) (g : WithConv (H →ₐ[R] R))
    (hg : I ≤ I.conjugate g) (x : H) :
    I.quotientPointConjugation g hg (Ideal.Quotient.mk I.toIdeal x) =
      Ideal.Quotient.mk I.toIdeal (HopfAlgebra.pointConjugationAlgHom g x) := by
  rw [quotientPointConjugation, Bialgebra.Quotient.liftBialgHom_mk]
  simp [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]

/-- Restricted conjugation by the identity point is the identity. -/
@[simp]
theorem quotientPointConjugation_one (I : HopfIdeal R H) (h : I ≤ I.conjugate 1) :
    I.quotientPointConjugation 1 h = BialgHom.id R (H ⧸ I.toIdeal) := by
  ext q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp

/-- Restricted conjugations compose in the order forced by contravariance. -/
theorem quotientPointConjugation_mul (I : HopfIdeal R H) (g h : WithConv (H →ₐ[R] R))
    (hg : I ≤ I.conjugate g) (hh : I ≤ I.conjugate h) (hgh : I ≤ I.conjugate (g * h)) :
    I.quotientPointConjugation (g * h) hgh =
      (I.quotientPointConjugation h hh).comp (I.quotientPointConjugation g hg) := by
  ext q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp [HopfAlgebra.pointConjugationAlgHom_mul]

/-- Conjugation identifies a closed subgroup with its conjugate. On coordinate rings the
isomorphism goes from the conjugated subgroup to the original subgroup. -/
noncomputable def quotientConjugationEquiv (I J : HopfIdeal R H)
    (g : WithConv (H →ₐ[R] R)) (hJ : J = I.conjugate g) :
    (H ⧸ J.toIdeal) ≃ₐc[R] (H ⧸ I.toIdeal) :=
  _root_.CommHopfAlgCat.ofIso (CommHopfAlgCat.quotientIsoOfComapEq
    (_root_.CommHopfAlgCat.isoMk (HopfAlgebra.pointConjugationBialgEquiv g)) I
    ((conjugate_eq_comapOfSurjective I g).symm.trans hJ.symm))

/-- An isomorphism-invariant property of commutative Hopf algebras holds for the coordinate algebra
of a conjugate of a closed subgroup exactly when it holds for that of the subgroup. -/
theorem prop_quotient_conjugate_iff
    (P : CategoryTheory.ObjectProperty (_root_.CommHopfAlgCat.{v} R)) [P.IsClosedUnderIsomorphisms]
    {H : _root_.CommHopfAlgCat.{v} R} (I : HopfIdeal R H) (g : WithConv (H →ₐ[R] R)) :
    P (CommHopfAlgCat.quotient H (I.conjugate g)) ↔ P (CommHopfAlgCat.quotient H I) :=
  P.prop_iff_of_iso (_root_.CommHopfAlgCat.isoMk (I.quotientConjugationEquiv _ g rfl))

/-- The coordinate isomorphism of conjugation pulls back a function by point conjugation. -/
@[simp]
theorem quotientConjugationEquiv_mk (I J : HopfIdeal R H)
    (g : WithConv (H →ₐ[R] R)) (hJ : J = I.conjugate g) (x : H) :
    I.quotientConjugationEquiv J g hJ (Ideal.Quotient.mk J.toIdeal x) =
      Ideal.Quotient.mk I.toIdeal (HopfAlgebra.pointConjugationAlgHom g x) := by
  rw [quotientConjugationEquiv, _root_.CommHopfAlgCat.ofIso_apply]
  have h := congrArg (fun f => f.hom x)
    (CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom
      (_root_.CommHopfAlgCat.isoMk (HopfAlgebra.pointConjugationBialgEquiv g)) I
      ((conjugate_eq_comapOfSurjective I g).symm.trans hJ.symm))
  simpa [_root_.CommHopfAlgCat.comp_apply, CommHopfAlgCat.mkQuotient_apply,
    ← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom] using h

/-- The coordinate isomorphism of conjugation and point conjugation on the ambient coordinate ring
form a commutative square with the quotient maps: conjugation commutes with the embeddings of a
closed subgroup and its conjugate into the ambient group. -/
theorem quotientConjugationEquiv_toBialgHom_comp_mkBialgHom (I J : HopfIdeal R H)
    (g : WithConv (H →ₐ[R] R)) (hJ : J = I.conjugate g) :
    (I.quotientConjugationEquiv J g hJ).toBialgHom.comp (Bialgebra.Quotient.mkBialgHom J.toIdeal) =
      (Bialgebra.Quotient.mkBialgHom I.toIdeal).comp
        (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom := by
  ext x
  simp [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]

/-- The inverse coordinate isomorphism pulls back by the inverse conjugation automorphism. -/
@[simp]
theorem quotientConjugationEquiv_symm_mk (I J : HopfIdeal R H)
    (g : WithConv (H →ₐ[R] R)) (hJ : J = I.conjugate g) (x : H) :
    (I.quotientConjugationEquiv J g hJ).symm (Ideal.Quotient.mk I.toIdeal x) =
      Ideal.Quotient.mk J.toIdeal (HopfAlgebra.pointConjugationAlgHom g⁻¹ x) := by
  apply EquivLike.injective (I.quotientConjugationEquiv J g hJ)
  rw [BialgEquiv.apply_symm_apply, quotientConjugationEquiv_mk,
    HopfAlgebra.pointConjugationAlgHom_apply_pointConjugationAlgHom_inv]

/-- Conjugation by the identity induces the identity on the subgroup coordinate algebra. -/
@[simp]
theorem quotientConjugationEquiv_one (I : HopfIdeal R H) :
    I.quotientConjugationEquiv I 1 (conjugate_one I).symm =
      BialgEquiv.refl R (H ⧸ I.toIdeal) := by
  ext q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp

/-- Coordinate isomorphisms of successive conjugations compose contravariantly. -/
theorem quotientConjugationEquiv_mul (I J K : HopfIdeal R H)
    (g h : WithConv (H →ₐ[R] R)) (hJ : J = I.conjugate h) (hK : K = J.conjugate g) :
    I.quotientConjugationEquiv K (g * h) (by rw [hK, hJ, conjugate_mul]) =
      (J.quotientConjugationEquiv K g hK).trans (I.quotientConjugationEquiv J h hJ) := by
  apply BialgEquiv.toBialgHom_injective
  simp only [BialgEquiv.trans_toBialgHom]
  ext q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp [HopfAlgebra.pointConjugationAlgHom_mul]

end HopfIdeal

namespace HopfIdeal

open FiniteTypeCommHopfAlgCat

variable {R : Type u} [CommRing R] {H : FiniteTypeCommHopfAlgCat.{u, v} R}

/-- The coordinate isomorphism `H ⧸ J ≅ H ⧸ I` between a closed subgroup and its conjugate
`J = I.conjugate g`, in the category of finite-type commutative Hopf algebras. -/
noncomputable def quotientConjugationIso (I J : HopfIdeal R H) (g : WithConv (H →ₐ[R] R))
    (hJ : J = I.conjugate g) : quotient H J ≅ quotient H I :=
  CategoryTheory.ObjectProperty.isoMk _
    (_root_.CommHopfAlgCat.isoMk (I.quotientConjugationEquiv J g hJ))

/-- The finite-type coordinate isomorphism of conjugation acts by the bialgebra equivalence
`HopfIdeal.quotientConjugationEquiv`. -/
@[simp]
theorem quotientConjugationIso_hom_apply (I J : HopfIdeal R H) (g : WithConv (H →ₐ[R] R))
    (hJ : J = I.conjugate g) (y : quotient H J) :
    toBialgHom (I.quotientConjugationIso J g hJ).hom y = I.quotientConjugationEquiv J g hJ y :=
  (rfl)

/-- The inverse of the finite-type coordinate isomorphism of conjugation acts by the inverse of
the bialgebra equivalence `HopfIdeal.quotientConjugationEquiv`. -/
@[simp]
theorem quotientConjugationIso_inv_apply (I J : HopfIdeal R H) (g : WithConv (H →ₐ[R] R))
    (hJ : J = I.conjugate g) (y : quotient H I) :
    toBialgHom (I.quotientConjugationIso J g hJ).inv y =
      (I.quotientConjugationEquiv J g hJ).symm y :=
  (rfl)

end HopfIdeal

section Image

open CategoryTheory _root_.CommHopfAlgCat

/-- The image of a conjugate of a closed subgroup under a homomorphism `Spec K → Spec H` is the
conjugate of its image by the image of the conjugating point. -/
theorem HopfIdeal.comap_conjugate {k : Type u} [Field k] {H : Type v} {K : Type w} [CommRing H]
    [HopfAlgebra k H] [CommRing K] [HopfAlgebra k K] (f : H →ₐc[k] K) (J : HopfIdeal k K)
    (g : WithConv (K →ₐ[k] k)) :
    (J.conjugate g).comap f = (J.comap f).conjugate (BialgHom.mapDomain f g) := by
  ext x
  rw [mem_comap, mem_conjugate, mem_conjugate, mem_comap]
  have hx := DFunLike.congr_fun (BialgHom.comp_pointConjugationAlgHom_mapDomain f g) x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom] at hx
  rw [hx]

/-- If a homomorphism `Spec K → Spec H` maps the closed subgroup cut out by `J` isomorphically onto
`Spec H`, it maps every conjugate of this subgroup isomorphically onto `Spec H`. In particular, a
conjugate of a complement of a normal subgroup is a complement. -/
theorem CommHopfAlgCat.isIso_comp_mkQuotient_conjugate {R : Type u} [CommRing R]
    {H K : _root_.CommHopfAlgCat.{v} R} (f : H ⟶ K) (J : HopfIdeal R K) [IsIso (f ≫ mkQuotient K J)]
    (g : WithConv (K →ₐ[R] R)) : IsIso (f ≫ mkQuotient K (J.conjugate g)) := by
  let e := _root_.CommHopfAlgCat.isoMk (J.quotientConjugationEquiv _ g rfl)
  let c := _root_.CommHopfAlgCat.isoMk
    (HopfAlgebra.pointConjugationBialgEquiv (BialgHom.mapDomain f.hom g))
  have h : (f ≫ mkQuotient K (J.conjugate g)) ≫ e.hom = c.hom ≫ f ≫ mkQuotient K J := by
    ext x
    have hx := DFunLike.congr_fun (BialgHom.comp_pointConjugationAlgHom_mapDomain f.hom g) x
    simpa [e, c, ← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom] using
      congrArg (Ideal.Quotient.mk J.toIdeal) hx.symm
  have : IsIso ((f ≫ mkQuotient K (J.conjugate g)) ≫ e.hom) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ e.hom

end Image

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R]
variable {H : Type v} [CommRing H] [HopfAlgebra R H]

/-- Point conjugation identifies the subgroup cut out by a Hopf ideal with the subgroup cut out
by its conjugate. -/
theorem mapDomain_pointConjugation_mem_conjugate_iff
    (I : HopfIdeal R H) (g : WithConv (H →ₐ[R] R))
    (A : CommAlgCat.{w} R) (x : HopfAlgebra.points (R := R) (H := H) A) :
    BialgHom.mapDomain (A := A) (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom x ∈
        quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) (I.conjugate g) A ↔
      x ∈ quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I A := by
  rw [HopfIdeal.conjugate_eq_comapOfSurjective]
  exact BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff _
    (HopfAlgebra.pointConjugationBialgEquiv_surjective g) I A x

/-- In explicit pointwise terms, conjugating a point by `g` carries the points of `I` exactly
onto the points of the conjugated ideal. -/
theorem pointConjugation_mem_conjugate_iff
    (I : HopfIdeal R H) (g : WithConv (H →ₐ[R] R))
    (A : CommAlgCat.{w} R) (x : HopfAlgebra.points (R := R) (H := H) A) :
    AlgHom.mapValue (H := H) (Algebra.ofId R A) g * x *
          (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ ∈
        quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) (I.conjugate g) A ↔
      x ∈ quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I A := by
  rw [← HopfAlgebra.mapDomain_pointConjugationBialgEquiv]
  exact mapDomain_pointConjugation_mem_conjugate_iff I g A x

/-- On rational points, conjugation by `g` carries the points of `I` exactly onto the points of
the conjugated ideal: `gxg⁻¹` lies in `gNg⁻¹` if and only if `x` lies in `N`. -/
theorem mul_mul_inv_mem_conjugate_iff (I : HopfIdeal R H) (g x : WithConv (H →ₐ[R] R)) :
    g * x * g⁻¹ ∈
        quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) (I.conjugate g) (CommAlgCat.of R R) ↔
      x ∈ quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I (CommAlgCat.of R R) := by
  have h := mapDomain_pointConjugation_mem_conjugate_iff I g (CommAlgCat.of R R) x
  rwa [BialgHom.mapDomain_apply,
    HopfAlgebra.pointConjugationBialgEquiv_toAlgHom,
    HopfAlgebra.comp_pointConjugationAlgHom_self] at h

/-- If conjugation by `g` takes `S` onto `T`, the rational points of `I.conjugate g`
lie in `T` if and only if those of `I` lie in `S`. -/
theorem quotientPointsSubgroup_conjugate_subset_iff
    {I : HopfIdeal R H} {S T : Set (WithConv (H →ₐ[R] R))} (g : WithConv (H →ₐ[R] R))
    (hST : ∀ x : WithConv (H →ₐ[R] R), g * x * g⁻¹ ∈ T ↔ x ∈ S) :
    ↑(quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) (I.conjugate g)
        (CommAlgCat.of R R)) ⊆ T ↔
      ↑(quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I (CommAlgCat.of R R)) ⊆ S := by
  constructor
  · intro h x hx
    exact (hST x).mp (h ((mul_mul_inv_mem_conjugate_iff I g x).mpr hx))
  · intro h y hy
    obtain ⟨x, rfl⟩ := (MulAut.conj g).surjective y
    exact (hST x).mpr (h ((mul_mul_inv_mem_conjugate_iff I g x).mp hy))

/-- Conjugation by the inverse of a rational point `g`, extended to `A`-points, carries the points
of the conjugated ideal `I.conjugate g` exactly onto the points of `I`. This is
`pointConjugation_mem_conjugate_iff` read in the opposite direction, for a bundled algebra. -/
theorem extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate
    {K : _root_.CommHopfAlgCat.{v} R} (I : HopfIdeal R K) (g : WithConv (K →ₐ[R] R))
    (A : CommAlgCat.{w} R) (x : HopfAlgebra.points (R := R) (H := K) A) :
    (HopfAlgebra.extendPoint K A g)⁻¹ * x * HopfAlgebra.extendPoint K A g ∈
        quotientPointsSubgroup K I A ↔
      x ∈ quotientPointsSubgroup K (I.conjugate g) A := by
  have hg : HopfAlgebra.extendPoint K A g = AlgHom.mapValue (Algebra.ofId R A) g := by
    rw [HopfAlgebra.extendPoint_apply, AlgHom.mapValue_apply]
  rw [hg]
  -- Destruct the bundle so the type-level conjugation API uses the same bundled algebra.
  cases K
  rw [← pointConjugation_mem_conjugate_iff I g A]
  simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]

open scoped Pointwise in
/-- The `A`-points of the conjugate `gNg⁻¹` of a closed subgroup `N` by a rational point `g` are the
conjugate, by the image of `g` in the `A`-points, of the `A`-points of `N`. -/
@[simp]
theorem quotientPointsSubgroup_conjugate {K : _root_.CommHopfAlgCat.{v} R} (I : HopfIdeal R K)
    (g : WithConv (K →ₐ[R] R)) (A : CommAlgCat.{w} R) :
    quotientPointsSubgroup K (I.conjugate g) A =
      MulAut.conj (AlgHom.mapValue (Algebra.ofId R A) g) • quotientPointsSubgroup K I A := by
  ext x
  rw [← extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate, mem_conj_smul,
    HopfAlgebra.extendPoint_apply, AlgHom.mapValue_apply]

/-- A Hopf ideal whose points are the `g`-conjugates of the points of `I` is the conjugate of
`I` by `g`. -/
theorem _root_.TauCeti.HopfIdeal.eq_conjugate_of_forall_mem_iff {I J : HopfIdeal R H}
    (g : WithConv (H →ₐ[R] R))
    (h : ∀ (A : CommAlgCat.{v} R) (x : WithConv (H →ₐ[R] A)),
      AlgHom.mapValue (H := H) (Algebra.ofId R A) g * x *
          (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ ∈
        quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) J A ↔
      x ∈ quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I A) :
    J = I.conjugate g := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := _root_.CommHopfAlgCat.of R H)
  intro A
  ext x
  -- Every point is the `g`-conjugate of some point.
  obtain ⟨y, rfl⟩ := (MulAut.conj (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)).surjective x
  rw [MulAut.conj_apply, h, pointConjugation_mem_conjugate_iff]

end CommHopfAlgCat

namespace HopfIdeal

section Iso

open CategoryTheory

variable {R : Type*} [CommRing R] {H K : _root_.CommHopfAlgCat R}

/-- Under an isomorphism of affine groups, two closed subgroups are conjugate by a rational point
exactly when their inverse images are. -/
theorem exists_conjugate_comapOfSurjective_inv_eq_iff (I J : HopfIdeal R H) (e : H ≅ K) :
    (∃ g : WithConv (K →ₐ[R] R),
      (I.comapOfSurjective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).2).conjugate g =
        J.comapOfSurjective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).2) ↔
      ∃ g : WithConv (H →ₐ[R] R), I.conjugate g = J := by
  refine ⟨fun h ↦ ?_, exists_conjugate_eq_comapOfSurjective I J _ _⟩
  simpa only [CommHopfAlgCat.comapOfSurjective_inv_hom] using
    exists_conjugate_eq_comapOfSurjective _ _
      e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 h

/-- Let `φ : G ≃ G'` be an isomorphism of affine groups, let `P` and `P'` be closed subgroups of
`G'`, and let `Q` be a closed subgroup of `G` conjugate to `φ⁻¹(P')`. Then `Q` is conjugate to
`φ⁻¹(P)` exactly when `P'` is conjugate to `P`. -/
theorem exists_conjugate_comapOfSurjective_inv_eq_iff_of_conjugate_eq (P : HopfIdeal R H)
    (e : H ≅ K) {P' : HopfIdeal R H} {Q : HopfIdeal R K} {x : WithConv (K →ₐ[R] R)}
    (hx : (P'.comapOfSurjective e.inv.hom
      (ConcreteCategory.bijective_of_isIso e.inv).2).conjugate x = Q) :
    (∃ g : WithConv (K →ₐ[R] R),
      (P.comapOfSurjective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).2).conjugate g =
        Q) ↔
      ∃ g : WithConv (H →ₐ[R] R), P.conjugate g = P' := by
  rw [← exists_conjugate_comapOfSurjective_inv_eq_iff P P' e, ← hx,
    ← mem_orbit_iff_exists_conjugate_eq, ← mem_orbit_iff_exists_conjugate_eq,
    ← smul_eq_conjugate, MulAction.smul_mem_orbit_iff]

end Iso

variable {R : Type u} [CommRing R]
variable {H : Type v} [CommRing H] [HopfAlgebra R H]

/-- A rational point of a closed subgroup conjugates that subgroup to itself. This holds
scheme-theoretically, without reducedness or finite-type assumptions. -/
theorem conjugate_eq_self_of_mem_quotientPointsSubgroup (I : HopfIdeal R H)
    {g : WithConv (H →ₐ[R] R)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup
      (_root_.CommHopfAlgCat.of R H) I (CommAlgCat.of R R)) :
    I.conjugate g = I := by
  refine (eq_conjugate_of_forall_mem_iff (I := I) (J := I) g ?_).symm
  intro A x
  let P := CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I A
  have hgA : AlgHom.mapValue (Algebra.ofId R A) g ∈ P :=
    CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup
      (_root_.CommHopfAlgCat.of R H) I (Algebra.ofId R A) hg
  exact (P.mul_mem_cancel_right (P.inv_mem hgA)).trans (P.mul_mem_cancel_left hgA)

/-- A rational point fixing a closed subgroup scheme under conjugation normalizes its
subgroup of rational points. No point-separation hypothesis is needed in this direction. -/
theorem mem_normalizer_quotientPointsSubgroup_of_conjugate_eq_self
    {K : _root_.CommHopfAlgCat.{v} R} (I : HopfIdeal R K)
    (g : WithConv (K →ₐ[R] R)) (hg : I.conjugate g = I) :
    g ∈ Subgroup.normalizer
      (CommHopfAlgCat.quotientPointsSubgroup K I (CommAlgCat.of R R) : Set _) := by
  -- Destruct the bundle so the type-level conjugation API uses the same bundled algebra.
  cases K
  rw [Subgroup.mem_normalizer_iff]
  intro x
  simpa only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply, hg] using
    (CommHopfAlgCat.pointConjugation_mem_conjugate_iff I g (CommAlgCat.of R R) x).symm

/-- Conjugation fixes the zero Hopf ideal: every rational point lies in the whole group. -/
@[simp]
theorem conjugate_bot (g : WithConv (H →ₐ[R] R)) : (⊥ : HopfIdeal R H).conjugate g = ⊥ :=
  conjugate_eq_self_of_mem_quotientPointsSubgroup ⊥
    (by rw [CommHopfAlgCat.quotientPointsSubgroup_bot]; exact Subgroup.mem_top _)

/-- A rational conjugate of a closed subgroup is the whole group exactly when the subgroup is. -/
@[simp]
theorem conjugate_eq_bot_iff {I : HopfIdeal R H} {g : WithConv (H →ₐ[R] R)} :
    I.conjugate g = ⊥ ↔ I = ⊥ :=
  ⟨fun h ↦ by rw [← conjugate_inv_conjugate I g, h, conjugate_bot],
    fun h ↦ by rw [h, conjugate_bot]⟩

section Normalizer

variable {K : _root_.CommHopfAlgCat.{v} R} {I : HopfIdeal R K}

/-- If the rational points of a closed subgroup form a self-normalizing subgroup, a rational point
fixes its defining ideal exactly when it is one of those points. -/
theorem conjugate_eq_self_iff_of_normalizer_eq
    (hN : Subgroup.normalizer
        (CommHopfAlgCat.quotientPointsSubgroup K I (CommAlgCat.of R R) : Set _) =
      CommHopfAlgCat.quotientPointsSubgroup K I (CommAlgCat.of R R))
    (g : WithConv (K →ₐ[R] R)) :
    I.conjugate g = I ↔ g ∈ CommHopfAlgCat.quotientPointsSubgroup K I (CommAlgCat.of R R) := by
  refine ⟨fun hg ↦ ?_, I.conjugate_eq_self_of_mem_quotientPointsSubgroup⟩
  rw [← hN]
  exact I.mem_normalizer_quotientPointsSubgroup_of_conjugate_eq_self g hg

/-- If the rational points of a closed subgroup form a self-normalizing subgroup, they are the
stabilizer of its defining ideal under rational-point conjugation. -/
theorem stabilizer_eq_quotientPointsSubgroup_of_normalizer_eq
    (hN : Subgroup.normalizer
        (CommHopfAlgCat.quotientPointsSubgroup K I (CommAlgCat.of R R) : Set _) =
      CommHopfAlgCat.quotientPointsSubgroup K I (CommAlgCat.of R R)) :
    MulAction.stabilizer (WithConv (K →ₐ[R] R)) I =
      CommHopfAlgCat.quotientPointsSubgroup K I (CommAlgCat.of R R) := by
  ext g
  rw [mem_stabilizer_iff_conjugate_eq_self, conjugate_eq_self_iff_of_normalizer_eq hN]

end Normalizer

end HopfIdeal

end TauCeti
