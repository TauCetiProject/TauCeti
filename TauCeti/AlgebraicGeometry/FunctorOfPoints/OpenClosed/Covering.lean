/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
import TauCeti.Algebra.Category.CommAlgCat.Quotient
import TauCeti.CategoryTheory.Sites.Subsheaf

/-!
# Zariski covers by open subfunctors, and covers detected at fields

Let `F` be a presheaf on the algebraic affine site `(CommAlgCat R)ᵒᵖ`. A family of subfunctors
`U i ⊆ F` is Zariski-jointly surjective (`TauCeti.FunctorOfPoints.JointlySurjectiveZariski`) when
every point lies in some `U i` after passing to a principal localization cover of its algebra.
For the functor `A ↦ F(A)` on commutative `R`-algebras, the same condition says that the union
`⨆ i, U i` is Zariski-locally everything in the sense of
`CategoryTheory.Subfunctor.IsZariskiLocallyTop`, for the forgetful functor to commutative rings.

For open subfunctors the condition is detected at fields: if every point with values in a field
lies in some `U i`, then the family is Zariski-jointly surjective. At a point `x ∈ F(A)` and a
maximal ideal `m` of `A`, the image of `x` in the residue field `A ⧸ m` lies in some `U i`, so the
ideal cutting out `U i` at `x` is not contained in `m`; any of its elements outside `m` works.

## Main declarations

* `TauCeti.FunctorOfPoints.jointlySurjectiveZariski_iff_isZariskiLocallyTop_iSup`:
  Zariski-joint surjectivity is the union being Zariski-locally everything on commutative
  `R`-algebras.
* `TauCeti.FunctorOfPoints.isZariskiLocallyTop_iSup_of_isField`,
  `TauCeti.FunctorOfPoints.jointlySurjectiveZariski_of_isField`: open subfunctors containing all
  points with values in fields form a Zariski cover.
* `TauCeti.FunctorOfPoints.JointlySurjectiveZariski.exists_mem_of_isField`: conversely, a Zariski
  cover contains every point with values in a field.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.6 and I.2.4.1.
* J. C. Jantzen, *Representations of algebraic groups*, I.1.7 and I.1.12.
* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/General/Geometry/EtaleCharts.lean` (declarations
  `New.Variety.isZariskiLocallyTop_of_open_cover`, `New.Variety.IsOpenSubfunctor.exists_basicOpen`);
  Apache 2.0, Copyright 2026 Anthropic, PBC.
* The covering criterion at fields is adapted from
  [Tau Ceti PR #46737](https://github.com/TauCetiProject/TauCeti/pull/46737) by Dharmavati213
  (`CategoryTheory.Subfunctor.isZariskiLocallyTop_iSup_of_isOpen_of_isField`), retained at
  [commit 639a29a](https://github.com/TauCetiProject/TauCeti/commit/639a29aea7d5).
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- A family of subfunctors is Zariski-jointly surjective iff, on commutative `R`-algebras, its
union is Zariski-locally everything: for every point `x ∈ F(A)` and maximal ideal `m` of `A` there
is `a ∉ m` such that, along every map inverting `a`, `x` lands in some `U i`. -/
theorem jointlySurjectiveZariski_iff_isZariskiLocallyTop_iSup {ι : Type*}
    (U : ι → Subfunctor F) :
    JointlySurjectiveZariski U ↔ ((⨆ i, U i).whiskerLeft (opOp _)).IsZariskiLocallyTop
      (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) := by
  rw [jointlySurjectiveZariski_iff_sieveOfSection, Subfunctor.isZariskiLocallyTop_iff]
  refine forall₂_congr fun A x ↦ ?_
  rw [TauCeti.CommAlgCat.mem_zariskiTopology_iff_forall_isMaximal]
  refine forall₂_congr fun m _ ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  rw [Subfunctor.mem_sieveOfSection_iSup_iff]
  constructor
  · rintro ⟨i, hi⟩ B φ hφ
    refine (Subfunctor.mem_whiskerLeft_iSup_obj_iff _ U _).2 ⟨i, ?_⟩
    -- A map inverting `a` factors through `A[1/a]`, where `x` already lies in `U i`.
    have := (U i).map (awayLift a φ hφ).op.op hi
    rwa [Set.mem_preimage, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      principalLocalizationMap_awayLift] at this
  · intro h
    refine (Subfunctor.mem_whiskerLeft_iSup_obj_iff _ U _).1 (h _ (principalLocalizationMap A a) ?_)
    rw [forget₂_commRingCat_map, CommRingCat.ofHom_apply, AlgHom.coe_toRingHom,
      principalLocalizationMap_hom_apply]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a

/-- A point with values in a field lies in a member of every Zariski-jointly surjective family. -/
theorem JointlySurjectiveZariski.exists_mem_of_isField {ι : Type*} {U : ι → Subfunctor F}
    (hU : JointlySurjectiveZariski U) {K : CommAlgCat.{u} R} (hK : IsField K)
    (x : F.obj (op (op K))) : ∃ i, x ∈ (U i).obj (op (op K)) := by
  have := hK.nontrivial
  obtain ⟨a, ha, h⟩ := (Subfunctor.isZariskiLocallyTop_iff _ _).1
    ((jointlySurjectiveZariski_iff_isZariskiLocallyTop_iSup U).1 hU) K x
    (⊥ : Ideal K) (Ring.isField_iff_maximal_bot.1 hK)
  obtain ⟨b, hb⟩ := hK.mul_inv_cancel ha
  have := (Subfunctor.mem_whiskerLeft_iSup_obj_iff _ U _).1
    (h K (𝟙 K) (by rw [CategoryTheory.Functor.map_id]; exact .of_mul_eq_one b hb))
  rwa [CategoryTheory.Functor.map_id_apply] at this

/-- Open subfunctors `U i` that together contain every point with values in a field have a union
that is Zariski-locally everything on commutative `R`-algebras. -/
theorem isZariskiLocallyTop_iSup_of_isField {ι : Type*} {U : ι → Subfunctor F}
    (hU : ∀ i, IsOpenSubfunctor (U i))
    (h : ∀ K : CommAlgCat.{u} R, IsField K →
      ∀ x : F.obj (op (op K)), ∃ i, x ∈ (U i).obj (op (op K))) :
    ((⨆ i, U i).whiskerLeft (opOp _)).IsZariskiLocallyTop
      (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) := by
  rw [Subfunctor.isZariskiLocallyTop_iff]
  intro A x m hm
  -- `m` is an ideal of `A` itself, read through the forgetful functor.
  let m' : Ideal A := m
  have hK : IsField (A ⧸ m') := (Ideal.Quotient.maximal_ideal_iff_isField_quotient m').1 hm
  obtain ⟨i, hi⟩ := h (of R (A ⧸ m')) hK (F.map (quotientMk m').op.op x)
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff _).1 (hU i) A x
  obtain ⟨a, haI, ham⟩ : ∃ a ∈ I, a ∉ m' := by
    by_contra! H
    have : Nontrivial (A ⧸ m') := hK.nontrivial
    have hbot : I.map ((quotientMk m').hom : A →+* of R (A ⧸ m')) = ⊥ := by
      rw [hom_quotientMk]
      exact Ideal.map_mk_eq_bot_of_le H
    exact bot_ne_top (hbot.symm.trans ((hI _ _).1 hi))
  refine ⟨a, ham, fun B φ hφ ↦ (Subfunctor.mem_whiskerLeft_iSup_obj_iff _ U _).2
    ⟨i, (hI B φ).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ haI) hφ)⟩⟩

/-- Open subfunctors that together contain every point with values in a field are
Zariski-jointly surjective. -/
theorem jointlySurjectiveZariski_of_isField {ι : Type*} {U : ι → Subfunctor F}
    (hU : ∀ i, IsOpenSubfunctor (U i))
    (h : ∀ K : CommAlgCat.{u} R, IsField K →
      ∀ x : F.obj (op (op K)), ∃ i, x ∈ (U i).obj (op (op K))) :
    JointlySurjectiveZariski U :=
  (jointlySurjectiveZariski_iff_isZariskiLocallyTop_iSup U).2
    (isZariskiLocallyTop_iSup_of_isField hU h)

end TauCeti.FunctorOfPoints
