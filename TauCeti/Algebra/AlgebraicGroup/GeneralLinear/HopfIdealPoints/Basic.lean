/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# General-linear points cut out by Hopf ideals

This file transports the algebra-valued points of a quotient of the coordinate Hopf algebra of
`GLₙ` through `GeneralLinear.pointsMulEquiv`. The resulting matrix subgroup is characterized by
vanishing on the Hopf ideal and is functorial in the value algebra.

## Main declarations

* `TauCeti.GeneralLinear.hopfIdealPointsSubgroup`: the matrix subgroup cut out by a Hopf ideal
  in the general-linear coordinate ring.
* `TauCeti.GeneralLinear.map_pointsMulEquiv_quotientPointsSubgroup`: that subgroup is the image
  under `GeneralLinear.pointsMulEquiv` of the subgroup of points cut out by the ideal.
* `TauCeti.GeneralLinear.mem_hopfIdealPointsSubgroup_iff`: membership is characterized by
  vanishing on the Hopf ideal, with
  `TauCeti.GeneralLinear.mem_hopfIdealPointsSubgroup_iff_generalLinearToPoint` stating it through
  matrix evaluation and
  `TauCeti.GeneralLinear.pointToGeneralLinear_mem_hopfIdealPointsSubgroup_iff_toIdeal_le_ker`
  reading it as a kernel containment for an algebra-valued point.
* `TauCeti.GeneralLinear.pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff`: a general-linear point
  has its matrix in that subgroup exactly when it lies in the closed subgroup cut out by the ideal.
* `TauCeti.GeneralLinear.hopfIdealPointsSubgroup_le_of_le`: larger Hopf ideals cut out smaller
  point subgroups.
* `TauCeti.GeneralLinear.hopfIdealPointsSubgroup_sup`: a join of Hopf ideals cuts out the
  intersection of the point subgroups.
* `TauCeti.GeneralLinear.mapHopfIdealPointsSubgroup`: functoriality of that subgroup in the
  value algebra.
* `TauCeti.GeneralLinear.mapHopfIdealPointsSubgroup_injective`: an injective homomorphism of
  value algebras induces an injective map of point subgroups.
* `TauCeti.GeneralLinear.map_hopfIdealPointsSubgroup_eq_inf_range_of_injective`: along an
  injective homomorphism of value algebras, the image of the points over the source is the
  points over the target whose matrices come from the source.
* `TauCeti.GeneralLinear.map_hopfIdealPointsSubgroup_subalgebra`: the points valued in a
  subalgebra are the ambient points that descend to it.
* `TauCeti.GeneralLinear.mapHopfIdealPointsSubgroupCongr`: that functoriality read through
  presentations of two subgroups as point subgroups, so that a carrier defined by a Hopf ideal
  states its induced map in its own named API.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.GeneralLinear

universe u w w'

variable {R : Type u} [CommRing R] (n : ℕ)

section HopfIdealPoints

variable {A : Type w} {B : Type w'} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The subgroup of `GLₙ(A)` cut out by a Hopf ideal in the general-linear coordinate Hopf
algebra. -/
noncomputable def hopfIdealPointsSubgroup
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) (A : Type w)
    [CommRing A] [Algebra R A] : Subgroup (Matrix.GeneralLinearGroup (Fin n) A) :=
  (CommHopfAlgCat.quotientPointsSubgroup
      (coordinateHopfAlgebra R n) I (CommAlgCat.of R A)).map
    (pointsMulEquiv n).toMonoidHom

/-- The general-linear point subgroup cut out by a Hopf ideal is the image under
`pointsMulEquiv` of the subgroup of points of the coordinate Hopf algebra cut out by that
ideal. -/
theorem map_pointsMulEquiv_quotientPointsSubgroup
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) (A : Type w) [CommRing A] [Algebra R A] :
    (CommHopfAlgCat.quotientPointsSubgroup
        (coordinateHopfAlgebra R n) I (CommAlgCat.of R A)).map
      (pointsMulEquiv (R := R) (A := A) n :
        WithConv (coordinateHopfAlgebra R n →ₐ[R] A) →*
          Matrix.GeneralLinearGroup (Fin n) A) =
      hopfIdealPointsSubgroup n I A := by
  rw [hopfIdealPointsSubgroup, MulEquiv.toMonoidHom_eq_coe]

/-- Membership in the general-linear point subgroup cut out by a Hopf ideal is vanishing on
that ideal. -/
@[simp]
theorem mem_hopfIdealPointsSubgroup_iff
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) (A : Type w)
    [CommRing A] [Algebra R A] (g : Matrix.GeneralLinearGroup (Fin n) A) :
    g ∈ hopfIdealPointsSubgroup n I A ↔
      ∀ x ∈ I, ((pointsMulEquiv (R := R) n).symm g).ofConv x = 0 := by
  unfold hopfIdealPointsSubgroup
  rw [Subgroup.mem_map_equiv, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]

/-- Membership in the general-linear point subgroup cut out by a Hopf ideal is vanishing on that
ideal of the point `generalLinearToPoint n g` given by matrix evaluation. -/
theorem mem_hopfIdealPointsSubgroup_iff_generalLinearToPoint
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) (A : Type w)
    [CommRing A] [Algebra R A] (g : Matrix.GeneralLinearGroup (Fin n) A) :
    g ∈ hopfIdealPointsSubgroup n I A ↔
      ∀ x ∈ I, (generalLinearToPoint (R := R) n g).ofConv x = 0 := by
  rw [mem_hopfIdealPointsSubgroup_iff, pointsMulEquiv_symm_apply]

/-- A general-linear point has its matrix in the subgroup cut out by a Hopf ideal exactly when it
lies in the closed subgroup cut out by that ideal. -/
-- Not `@[simp]`: `simp` rewrites the left-hand side by `pointsMulEquiv_apply` and
-- `mem_hopfIdealPointsSubgroup_iff` first, so the lemma would never fire.
theorem pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) (A : Type w)
    [CommRing A] [Algebra R A] (q : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointsMulEquiv n q ∈ hopfIdealPointsSubgroup n I A ↔
      q ∈ CommHopfAlgCat.quotientPointsSubgroup
        (coordinateHopfAlgebra R n) I (CommAlgCat.of R A) := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff, mem_hopfIdealPointsSubgroup_iff,
    MulEquiv.symm_apply_apply]

/-- A point pulled back along a coordinate morphism that kills a Hopf ideal lies in the
general-linear subgroup cut out by that ideal. -/
theorem pointsMulEquiv_mapPointsFunctor_mem_hopfIdealPointsSubgroup
    {H : CommHopfAlgCat.{u} R}
    (I : HopfIdeal R (coordinateHopfAlgebra R n))
    (φ : coordinateHopfAlgebra R n ⟶ H)
    (hφ : I.toIdeal ≤ RingHom.ker φ.hom.toAlgHom.toRingHom)
    (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A)) :
    pointsMulEquiv n ((CommHopfAlgCat.Hom.mapPointsFunctor φ).app (CommAlgCat.of R A) p) ∈
      hopfIdealPointsSubgroup n I A := by
  let q : HopfAlgebra.points
      (R := R) (H := coordinateHopfAlgebra R n) (CommAlgCat.of R A) :=
    (CommHopfAlgCat.Hom.mapPointsFunctor φ).app (CommAlgCat.of R A) p
  apply (pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff n I A q).mpr
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  dsimp only [q]
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply]
  have hx' := hφ hx
  rw [RingHom.mem_ker] at hx'
  have hxmap : φ.hom x = 0 := by
    simpa only [BialgHom.coe_toAlgHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hx'
  rw [hxmap, map_zero]

/-- An `A`-valued point lies in the subgroup cut out by a Hopf ideal exactly when its algebra
homomorphism kills that ideal. -/
theorem pointToGeneralLinear_mem_hopfIdealPointsSubgroup_iff_toIdeal_le_ker
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) (A : Type w) [CommRing A] [Algebra R A]
    (chi : coordinateHopfAlgebra R n →ₐ[R] A) :
    pointToGeneralLinear n (toConv chi) ∈ hopfIdealPointsSubgroup n I A ↔
      I.toIdeal ≤ RingHom.ker chi.toRingHom := by
  rw [mem_hopfIdealPointsSubgroup_iff]
  simp only [← pointsMulEquiv_apply, MulEquiv.symm_apply_apply, WithConv.ofConv_toConv]
  constructor
  · intro h x hx
    rw [RingHom.mem_ker]
    exact h x hx
  · intro h x hx
    exact (RingHom.mem_ker.mp (h hx))

/-- Applying a value-algebra homomorphism entrywise preserves the general-linear point subgroup
cut out by a Hopf ideal. -/
theorem map_mem_hopfIdealPointsSubgroup
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) (φ : A →ₐ[R] B)
    {g : Matrix.GeneralLinearGroup (Fin n) A}
    (hg : g ∈ hopfIdealPointsSubgroup n I A) :
    Matrix.GeneralLinearGroup.map (φ : A →+* B) g ∈ hopfIdealPointsSubgroup n I B := by
  obtain ⟨q, hq, rfl⟩ := hg
  refine ⟨AlgHom.mapValue φ q,
    CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup
      (coordinateHopfAlgebra R n) I φ hq, ?_⟩
  simpa only [MulEquiv.coe_toMonoidHom] using pointsMulEquiv_mapValue n φ q

/-- The map between general-linear point subgroups cut out by the same Hopf ideal, induced by a
homomorphism of value algebras. -/
noncomputable def mapHopfIdealPointsSubgroup
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) (φ : A →ₐ[R] B) :
    hopfIdealPointsSubgroup n I A →* hopfIdealPointsSubgroup n I B :=
  (((Matrix.GeneralLinearGroup.map (φ : A →+* B)).domRestrict
    (hopfIdealPointsSubgroup n I A)).codRestrict
      (hopfIdealPointsSubgroup n I B)
      fun g => map_mem_hopfIdealPointsSubgroup n I φ g.property)

/-- The induced map on a general-linear Hopf-ideal point subgroup applies the value-algebra
homomorphism entrywise. -/
@[simp]
theorem coe_mapHopfIdealPointsSubgroup
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) (φ : A →ₐ[R] B)
    (g : hopfIdealPointsSubgroup n I A) :
    (mapHopfIdealPointsSubgroup n I φ g : Matrix.GeneralLinearGroup (Fin n) B) =
      Matrix.GeneralLinearGroup.map (φ : A →+* B) g := by
  rfl

/-- The identity value-algebra homomorphism induces the identity on a general-linear Hopf-ideal
point subgroup. -/
@[simp]
theorem mapHopfIdealPointsSubgroup_id
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) (A : Type w)
    [CommRing A] [Algebra R A] :
    mapHopfIdealPointsSubgroup n I (AlgHom.id R A) =
      MonoidHom.id (hopfIdealPointsSubgroup n I A) := by
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  rw [coe_mapHopfIdealPointsSubgroup, MonoidHom.id_apply, AlgHom.id_toRingHom,
    Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply]

/-- Maps between general-linear Hopf-ideal point subgroups preserve composition of value-algebra
homomorphisms. -/
@[simp]
theorem mapHopfIdealPointsSubgroup_comp
    {C : Type*} [CommRing C] [Algebra R C]
    (I : HopfIdeal R (coordinateHopfAlgebra R n))
    (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) :
    mapHopfIdealPointsSubgroup n I (ψ.comp φ) =
      (mapHopfIdealPointsSubgroup n I ψ).comp
        (mapHopfIdealPointsSubgroup n I φ) := by
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  rw [coe_mapHopfIdealPointsSubgroup, MonoidHom.comp_apply,
    coe_mapHopfIdealPointsSubgroup, coe_mapHopfIdealPointsSubgroup,
    AlgHom.comp_toRingHom, Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply]

/-- An injective homomorphism of value algebras induces an injective map of general-linear
Hopf-ideal point subgroups: reading a matrix point over a subalgebra as a point over the ambient
algebra loses no information. -/
theorem mapHopfIdealPointsSubgroup_injective
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) {φ : A →ₐ[R] B} (hφ : Function.Injective φ) :
    Function.Injective (mapHopfIdealPointsSubgroup n I φ) := by
  intro g g' h
  refine Subtype.ext
    (Matrix.GeneralLinearGroup.map_injective (n := Fin n) (f := (φ : A →+* B)) hφ ?_)
  rw [← coe_mapHopfIdealPointsSubgroup, ← coe_mapHopfIdealPointsSubgroup, h]

/-- **The matrix points over a smaller value algebra, read in a larger one.** Along an injective
homomorphism `φ : A →ₐ[R] B` of value algebras, the image of the `A`-valued points is exactly the
`B`-valued points that are entrywise images of invertible matrices over `A`: such a matrix kills
the Hopf ideal over `A` as soon as its image does over `B`, because `φ` is injective. -/
theorem map_hopfIdealPointsSubgroup_eq_inf_range_of_injective
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) {φ : A →ₐ[R] B} (hφ : Function.Injective φ) :
    (hopfIdealPointsSubgroup n I A).map (Matrix.GeneralLinearGroup.map (φ : A →+* B)) =
      hopfIdealPointsSubgroup n I B ⊓
        (Matrix.GeneralLinearGroup.map (n := Fin n) (φ : A →+* B)).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact Subgroup.mem_inf.mpr ⟨map_mem_hopfIdealPointsSubgroup n I φ hg, ⟨g, rfl⟩⟩
  · rintro g hg
    obtain ⟨hgI, g₀, rfl⟩ := Subgroup.mem_inf.mp hg
    refine ⟨g₀, (mem_hopfIdealPointsSubgroup_iff n I A g₀).mpr fun x hx => hφ ?_, rfl⟩
    have h0 := (mem_hopfIdealPointsSubgroup_iff n I B _).mp hgI x hx
    rw [← mapValue_pointsMulEquiv_symm_apply, AlgHom.mapValue_apply, ofConv_toConv,
      AlgHom.comp_apply] at h0
    rw [h0, map_zero]

/-- **The matrix points valued in a subalgebra, read in the ambient general linear group.** They
are exactly the `A`-valued points that are entrywise images of invertible matrices over the
subalgebra. This is `TauCeti.GeneralLinear.map_hopfIdealPointsSubgroup_eq_inf_range_of_injective`
for the inclusion of the subalgebra. -/
theorem map_hopfIdealPointsSubgroup_subalgebra
    (I : HopfIdeal R (coordinateHopfAlgebra R n)) (S : Subalgebra R A) :
    (hopfIdealPointsSubgroup n I ↥S).map
        (Matrix.GeneralLinearGroup.map (S.val : ↥S →+* A)) =
      hopfIdealPointsSubgroup n I A ⊓
        (Matrix.GeneralLinearGroup.map (n := Fin n) (S.val : ↥S →+* A)).range :=
  map_hopfIdealPointsSubgroup_eq_inf_range_of_injective n I Subtype.val_injective

/-! ### Transport along a presentation of the point subgroup

A carrier cut out by a Hopf ideal typically carries its own `points A` together with a lemma
`points_def : points A = hopfIdealPointsSubgroup n I A`. The declarations below read the
functoriality above through two such presentations, so that a carrier states its induced map in
its own named API rather than in the presentation that API is defined by. -/

/-- `TauCeti.GeneralLinear.mapHopfIdealPointsSubgroup` read through presentations of two subgroups
as Hopf-ideal point subgroups of the general linear group. -/
noncomputable def mapHopfIdealPointsSubgroupCongr
    (I : HopfIdeal R (coordinateHopfAlgebra R n))
    {PA : Subgroup (Matrix.GeneralLinearGroup (Fin n) A)}
    {PB : Subgroup (Matrix.GeneralLinearGroup (Fin n) B)}
    (hA : PA = hopfIdealPointsSubgroup n I A) (hB : PB = hopfIdealPointsSubgroup n I B)
    (φ : A →ₐ[R] B) : PA →* PB :=
  (mapHopfIdealPointsSubgroup n I φ).subgroupCongr hA hB

/-- The transported map applies the value-algebra homomorphism entrywise. -/
@[simp]
theorem coe_mapHopfIdealPointsSubgroupCongr
    (I : HopfIdeal R (coordinateHopfAlgebra R n))
    {PA : Subgroup (Matrix.GeneralLinearGroup (Fin n) A)}
    {PB : Subgroup (Matrix.GeneralLinearGroup (Fin n) B)}
    (hA : PA = hopfIdealPointsSubgroup n I A) (hB : PB = hopfIdealPointsSubgroup n I B)
    (φ : A →ₐ[R] B) (g : PA) :
    (mapHopfIdealPointsSubgroupCongr n I hA hB φ g :
        Matrix.GeneralLinearGroup (Fin n) B) =
      Matrix.GeneralLinearGroup.map (φ : A →+* B) g := by
  simp only [mapHopfIdealPointsSubgroupCongr, MonoidHom.coe_subgroupCongr_apply,
    coe_mapHopfIdealPointsSubgroup]

/-- The identity value-algebra homomorphism induces the identity on a presented point subgroup. -/
@[simp]
theorem mapHopfIdealPointsSubgroupCongr_id
    (I : HopfIdeal R (coordinateHopfAlgebra R n))
    {PA : Subgroup (Matrix.GeneralLinearGroup (Fin n) A)}
    (hA : PA = hopfIdealPointsSubgroup n I A) :
    mapHopfIdealPointsSubgroupCongr n I hA hA (AlgHom.id R A) = MonoidHom.id PA := by
  rw [mapHopfIdealPointsSubgroupCongr, mapHopfIdealPointsSubgroup_id,
    MonoidHom.subgroupCongr_id]

/-- The maps induced on presented point subgroups compose.

Not a `simp` lemma: the middle subgroup and its presentation appear only on the right-hand side,
so `simp` would have to invent them and would rewrite into an unrelated instantiation. Rewrite
pointwise through `TauCeti.GeneralLinear.coe_mapHopfIdealPointsSubgroupCongr` instead. -/
theorem mapHopfIdealPointsSubgroupCongr_comp
    {C : Type*} [CommRing C] [Algebra R C]
    (I : HopfIdeal R (coordinateHopfAlgebra R n))
    {PA : Subgroup (Matrix.GeneralLinearGroup (Fin n) A)}
    {PB : Subgroup (Matrix.GeneralLinearGroup (Fin n) B)}
    {PC : Subgroup (Matrix.GeneralLinearGroup (Fin n) C)}
    (hA : PA = hopfIdealPointsSubgroup n I A) (hB : PB = hopfIdealPointsSubgroup n I B)
    (hC : PC = hopfIdealPointsSubgroup n I C) (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) :
    mapHopfIdealPointsSubgroupCongr n I hA hC (ψ.comp φ) =
      (mapHopfIdealPointsSubgroupCongr n I hB hC ψ).comp
        (mapHopfIdealPointsSubgroupCongr n I hA hB φ) := by
  simp only [mapHopfIdealPointsSubgroupCongr, mapHopfIdealPointsSubgroup_comp,
    MonoidHom.subgroupCongr_comp hA hB hC]

/-- An injective value-algebra homomorphism induces an injective map of presented point
subgroups. -/
theorem mapHopfIdealPointsSubgroupCongr_injective
    (I : HopfIdeal R (coordinateHopfAlgebra R n))
    {PA : Subgroup (Matrix.GeneralLinearGroup (Fin n) A)}
    {PB : Subgroup (Matrix.GeneralLinearGroup (Fin n) B)}
    (hA : PA = hopfIdealPointsSubgroup n I A) (hB : PB = hopfIdealPointsSubgroup n I B)
    {φ : A →ₐ[R] B} (hφ : Function.Injective φ) :
    Function.Injective (mapHopfIdealPointsSubgroupCongr n I hA hB φ) :=
  MonoidHom.subgroupCongr_injective hA hB (mapHopfIdealPointsSubgroup_injective n I hφ)

/-- Larger Hopf ideals cut out smaller general-linear point subgroups. -/
theorem hopfIdealPointsSubgroup_le_of_le
    {I J : HopfIdeal R (coordinateHopfAlgebra R n)} (hIJ : I ≤ J)
    (A : Type w) [CommRing A] [Algebra R A] :
    hopfIdealPointsSubgroup n J A ≤ hopfIdealPointsSubgroup n I A :=
  Subgroup.map_mono (CommHopfAlgCat.quotientPointsSubgroup_le_of_le
    (coordinateHopfAlgebra R n) hIJ (CommAlgCat.of R A))

/-- **A join of Hopf ideals cuts out the intersection of the point subgroups.** Scheme-theoretic
intersection of two closed subgroup schemes of `GLₙ` is intersection of their matrix points. -/
theorem hopfIdealPointsSubgroup_sup
    (I J : HopfIdeal R (coordinateHopfAlgebra R n))
    (A : Type w) [CommRing A] [Algebra R A] :
    hopfIdealPointsSubgroup n (I ⊔ J) A =
      hopfIdealPointsSubgroup n I A ⊓ hopfIdealPointsSubgroup n J A := by
  unfold hopfIdealPointsSubgroup
  rw [CommHopfAlgCat.quotientPointsSubgroup_sup]
  exact Subgroup.map_inf _ _ _ (pointsMulEquiv n).injective

end HopfIdealPoints

end TauCeti.GeneralLinear
