/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Basic
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.ReductiveQuotient
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
import TauCeti.Algebra.AlgebraicGroup.Center.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.Center.Functoriality
import TauCeti.Algebra.AlgebraicGroup.Derived.Image
import TauCeti.Algebra.AlgebraicGroup.Derived.Semisimple
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central
import TauCeti.Algebra.AlgebraicGroup.GeometricallyReduced.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.CentralSubgroup
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Semisimple.CommutativeImage
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Derived
import TauCeti.Algebra.Coalgebra.GroupLike.Map

/-!
# The adjoint group of a reductive group

Let `G` be a reductive group over a field of characteristic zero. The quotient `G/Z(G)` by the
scheme-theoretic center is semisimple with trivial center: it is the adjoint group of `G`. The
center `Z(G)` may have positive dimension, so the projection `G → G/Z(G)` need not be an isogeny.

The proof compares `G` with its derived subgroup. The composite `G_der → G/Z(G)` is faithfully
flat because semisimple groups are perfect, and its kernel is the center of `G_der` because
`G = G_der · Z(G)`. So `G/Z(G)` is the adjoint group of the semisimple group `G_der`.

A quotient `f : G → Q` with central kernel induces an isomorphism of adjoint groups. In coordinates
this says that the inverse image of the center of `Q` is the center of `G`. For isogenies of
geometrically connected groups this is
`TauCeti.CommHopfAlgCat.IsIsogeny.map_centerDefiningIdeal_eq`; here the kernel may have positive
dimension.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.mapGroupLike_mkQuotient_centerDefiningIdeal_injective`:
  a character of `G` is determined by its restriction to the center.
* `TauCeti.reductiveCommHopfAlgProperty.span_groupLike_quotient_centerDefiningIdeal_eq_top`:
  the center of `G` is diagonalizable, over an algebraically closed field.
* `TauCeti.reductiveCommHopfAlgProperty.exists_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_pow`:
  a positive power of every character of the center extends to `G`, over an algebraically closed
  field.
* `TauCeti.reductiveCommHopfAlgProperty.faithfullyFlat_comp_mkQuotient_derivedDefiningIdeal`:
  the comparison `G_der → G/Z(G)` is a quotient homomorphism.
* `TauCeti.reductiveCommHopfAlgProperty.map_centerDefiningIdeal_mkQuotient_derivedDefiningIdeal`:
  the center of `G_der` is the intersection of `G_der` with the center of `G`.
* `TauCeti.reductiveCommHopfAlgProperty.adjointSemisimple_centerQuotient`: the quotient of a
  reductive group by its center is an adjoint semisimple group.
* `TauCeti.reductiveCommHopfAlgProperty.isIso_centerQuotientι_centerQuotient`: the adjoint group
  is its own center quotient.
* `TauCeti.reductiveCommHopfAlgProperty.map_centerDefiningIdeal_eq`: the inverse image of the
  center under a quotient homomorphism with central kernel is the center.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§19 and 21.
-/

public section

open CategoryTheory

namespace TauCeti.reductiveCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] [CharZero k] {G Q : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **A character of a reductive group is determined by its restriction to the center**, in
characteristic zero. Indeed a character trivial on the center is a character of the semisimple
group `G/Z(G)`, hence trivial. -/
theorem mapGroupLike_mkQuotient_centerDefiningIdeal_injective
    (hG : reductiveCommHopfAlgProperty k G) :
    Function.Injective (CommHopfAlgCat.mkQuotient G.obj
      (CommHopfAlgCat.centerDefiningIdeal G.obj)).hom.mapGroupLike := by
  refine (injective_iff_map_eq_one _).2 fun χ hχ ↦ ?_
  have hmem : (χ : G.obj) ∈ (CommHopfAlgCat.centerDefiningIdeal G.obj).coinvariants := by
    have hχ' := congr(($hχ).val)
    rw [BialgHom.val_mapGroupLike, CommHopfAlgCat.mkQuotient_apply, GroupLike.val_one,
      ← map_one (Ideal.Quotient.mkₐ k _), Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at hχ'
    exact χ.isGroupLikeElem_val.mem_coinvariants_iff.2 hχ'
  obtain ⟨y, hy⟩ := G.mem_range_centerQuotientι_iff.2 hmem
  have hinj := G.faithfullyFlat_centerQuotientι.injective
  have hy' : IsGroupLikeElem k y :=
    (isGroupLikeElem_map_iff_of_injective G.centerQuotientι.hom hinj).1
      (hy ▸ χ.isGroupLikeElem_val)
  have h1 : y = 1 := by
    simpa only [GroupLike.val_one] using
      congr(($(hG.semisimple_centerQuotient.groupLike_eq_one ⟨y, hy'⟩)).val)
  refine GroupLike.val_injective ?_
  rw [← hy, h1, map_one, GroupLike.val_one]

/-- Only the trivial character of a reductive group is trivial on the center, so characters trivial
on the center have finite order. This is the form of
`mapGroupLike_mkQuotient_centerDefiningIdeal_injective` used for
`TauCeti.RealCharacterSpace.positiveProjection`. -/
theorem isOfFinOrder_of_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_one
    (hG : reductiveCommHopfAlgProperty k G) (χ : GroupLike k G.obj)
    (hχ : (CommHopfAlgCat.mkQuotient G.obj
      (CommHopfAlgCat.centerDefiningIdeal G.obj)).hom.mapGroupLike χ = 1) : IsOfFinOrder χ :=
  (map_eq_one_iff _ hG.mapGroupLike_mkQuotient_centerDefiningIdeal_injective).1 hχ ▸ .one

/-- **The center of a reductive group is diagonalizable**, over an algebraically closed field of
characteristic zero: its coordinate algebra is spanned by its characters. -/
theorem span_groupLike_quotient_centerDefiningIdeal_eq_top [IsAlgClosed k]
    (hG : reductiveCommHopfAlgProperty k G) :
    Submodule.span k (Set.range (GroupLike.val (R := k)
      (A := CommHopfAlgCat.quotient G.obj (CommHopfAlgCat.centerDefiningIdeal G.obj)))) = ⊤ :=
  Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1
    ((CommHopfAlgCat.isCentral_centerDefiningIdeal G.obj).groupLikeSetSpan_quotient_eq_top
      hG.linearlyReductive)

/-- **A positive power of every character of the center of a reductive group extends to the
group**, over an algebraically closed field of characteristic zero. -/
theorem exists_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_pow [IsAlgClosed k]
    (hG : reductiveCommHopfAlgProperty k G) (ψ : GroupLike k
      (CommHopfAlgCat.quotient G.obj (CommHopfAlgCat.centerDefiningIdeal G.obj))) :
    ∃ n, 0 < n ∧ ∃ χ : GroupLike k G.obj, (CommHopfAlgCat.mkQuotient G.obj
      (CommHopfAlgCat.centerDefiningIdeal G.obj)).hom.mapGroupLike χ = ψ ^ n :=
  BialgHom.exists_mapGroupLike_eq_pow (CommHopfAlgCat.mkQuotient_surjective G.obj _)
    (by simpa only [CommHopfAlgCat.hom_mkQuotient, HopfIdeal.kerOfSurjective_mkBialgHom] using
      CommHopfAlgCat.isCentral_centerDefiningIdeal G.obj)
    hG.span_groupLike_quotient_centerDefiningIdeal_eq_top ψ

/-- The comparison `G_der → G^ad` is a quotient homomorphism: if `G → Q` is a quotient of a
reductive group by its center, then its restriction `G_der → Q` to the derived subgroup is
faithfully flat. Indeed `Q` is semisimple, hence equal to its derived subgroup. -/
theorem faithfullyFlat_comp_mkQuotient_derivedDefiningIdeal
    (hG : reductiveCommHopfAlgProperty k G) (f : Q.obj ⟶ G.obj)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hker : CommHopfAlgCat.kernelHopfIdeal f = CommHopfAlgCat.centerDefiningIdeal G.obj) :
    (f ≫ CommHopfAlgCat.mkQuotient G.obj
      (CommHopfAlgCat.derivedDefiningIdeal G.obj)).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  have hQ := hG.semisimple_of_kernel_eq_center f hf hker
  have : Algebra.Smooth k Q := hQ.smooth
  exact (CommHopfAlgCat.faithfullyFlat_iff_injective_of_isGeometricallyReduced _).mpr
    (CommHopfAlgCat.comp_mkQuotient_derivedDefiningIdeal_injective hQ.derivedDefiningIdeal_eq_bot
      f hf.injective)

/-- The center of the derived subgroup of a reductive group `G` is the scheme-theoretic
intersection of the derived subgroup with the center of `G`. -/
theorem map_centerDefiningIdeal_mkQuotient_derivedDefiningIdeal
    (hG : reductiveCommHopfAlgProperty k G) :
    (CommHopfAlgCat.centerDefiningIdeal G.obj).map
        (CommHopfAlgCat.mkQuotient G.obj (CommHopfAlgCat.derivedDefiningIdeal G.obj)).hom =
      CommHopfAlgCat.centerDefiningIdeal
        (_root_.CommHopfAlgCat.quotient G.obj (CommHopfAlgCat.derivedDefiningIdeal G.obj)) := by
  have hcentral := CommHopfAlgCat.isCentral_centerDefiningIdeal G.obj
  apply le_antisymm
  · rw [HopfIdeal.le_iff_forall_quotientPointsSubgroup_le]
    intro A z hz
    rw [CommHopfAlgCat.mem_centerPointsSubgroup_iff] at hz
    have hz' := CommHopfAlgCat.isCentralPoint_mapDomain_of_faithfullyFlat_comp
      (G.kernelHopfIdeal_centerQuotientι_eq ▸ hcentral)
      (hG.faithfullyFlat_comp_mkQuotient_derivedDefiningIdeal _
        G.faithfullyFlat_centerQuotientι G.kernelHopfIdeal_centerQuotientι_eq) hz
    apply (CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff _ _ A z).mpr
    exact (CommHopfAlgCat.mem_centerPointsSubgroup_iff _ _ _).mpr hz'
  · rw [CommHopfAlgCat.centerDefiningIdeal_le_iff]
    exact hcentral.map_of_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)

/-- A faithfully flat quotient of a reductive group by its full scheme-theoretic center has
trivial center in characteristic zero. -/
theorem centerDefiningIdeal_eq_augmentation_of_kernel_eq_center
    (hG : reductiveCommHopfAlgProperty k G) (f : Q.obj ⟶ G.obj)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hker : CommHopfAlgCat.kernelHopfIdeal f = CommHopfAlgCat.centerDefiningIdeal G.obj) :
    CommHopfAlgCat.centerDefiningIdeal Q.obj = HopfIdeal.augmentation k Q.obj := by
  have hQ := hG.semisimple_of_kernel_eq_center f hf hker
  let D := FiniteTypeCommHopfAlgCat.quotient G (CommHopfAlgCat.derivedDefiningIdeal G.obj)
  let g : Q.obj ⟶ D.obj := f ≫ CommHopfAlgCat.mkQuotient G.obj _
  have hD : semisimpleCommHopfAlgProperty k D := hG.semisimple_derived
  have hg : CommHopfAlgCat.kernelHopfIdeal g = CommHopfAlgCat.centerDefiningIdeal D.obj := by
    rw [CommHopfAlgCat.kernelHopfIdeal_comp, hker]
    exact hG.map_centerDefiningIdeal_mkQuotient_derivedDefiningIdeal
  -- `Q` is the quotient of the semisimple derived subgroup by its center.
  have := FiniteTypeCommHopfAlgCat.isIso_liftCenterQuotient_of_faithfullyFlat (H := D) g
    (hG.faithfullyFlat_comp_mkQuotient_derivedDefiningIdeal f hf hker) hg
  let e : (⟨D.centerQuotient, hD.semisimple_centerQuotient⟩ : SemisimpleCommHopfAlgCat k) ≅
      ⟨Q, hQ⟩ :=
    ObjectProperty.isoMk _ (ObjectProperty.isoMk _
      (asIso (FiniteTypeCommHopfAlgCat.liftCenterQuotient (H := D) g hg.le)).symm)
  exact (adjointSemisimpleCommHopfAlgProperty_iff _).mp
    ((adjointSemisimpleCommHopfAlgProperty k).prop_of_iso e hD.adjointSemisimple_centerQuotient)

/-- The represented quotient of a reductive group by its center is an adjoint semisimple group
in characteristic zero. The center may have positive dimension. -/
theorem adjointSemisimple_centerQuotient (hG : reductiveCommHopfAlgProperty k G) :
    adjointSemisimpleCommHopfAlgProperty k ⟨G.centerQuotient, hG.semisimple_centerQuotient⟩ :=
  (adjointSemisimpleCommHopfAlgProperty_iff _).mpr
    (hG.centerDefiningIdeal_eq_augmentation_of_kernel_eq_center G.centerQuotientι
      G.faithfullyFlat_centerQuotientι G.kernelHopfIdeal_centerQuotientι_eq)

/-- The adjoint group `G/Z(G)` of a reductive group is its own center quotient. -/
theorem isIso_centerQuotientι_centerQuotient (hG : reductiveCommHopfAlgProperty k G) :
    IsIso G.centerQuotient.centerQuotientι :=
  FiniteTypeCommHopfAlgCat.isIso_centerQuotientι_iff.mpr
    ((adjointSemisimpleCommHopfAlgProperty_iff _).mp hG.adjointSemisimple_centerQuotient)

/-- The inverse image of the center under a quotient homomorphism with central kernel from a
reductive group is the center. The homomorphism need not be an isogeny. -/
theorem map_centerDefiningIdeal_eq (hG : reductiveCommHopfAlgProperty k G)
    {H : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ G.obj) (hf : Function.Injective f.hom)
    (hker : (CommHopfAlgCat.kernelHopfIdeal f).IsCentral) :
    (CommHopfAlgCat.centerDefiningIdeal H).map f.hom =
      CommHopfAlgCat.centerDefiningIdeal G.obj := by
  apply le_antisymm
  · exact CommHopfAlgCat.map_centerDefiningIdeal_le f hf
  rw [HopfIdeal.le_iff_forall_quotientPointsSubgroup_le]
  intro A x hx
  have hx' := (CommHopfAlgCat.mem_centerPointsSubgroup_iff _ _ _).mp
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff f _ A x).mp hx)
  -- The image of `x` in the adjoint group is central, hence trivial.
  have h1 := hG.adjointSemisimple_centerQuotient.isCentralPoint_eq_one A _
    (CommHopfAlgCat.isCentralPoint_mapDomain_of_isCentralPoint_mapDomain
      G.faithfullyFlat_centerQuotientι
      (G.kernelHopfIdeal_centerQuotientι_eq.trans_le
        ((CommHopfAlgCat.centerDefiningIdeal_le_iff _ _).mpr hker)) hx')
  rw [← G.kernelHopfIdeal_centerQuotientι_eq]
  apply (CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff _ A x).mp
  rwa [← BialgHom.mapDomain_apply]

end TauCeti.reductiveCommHopfAlgProperty
