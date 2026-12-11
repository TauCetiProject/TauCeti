/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
import TauCeti.Algebra.Category.CommAlgCat.Quotient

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

* `TauCeti.FunctorOfPoints.jointlySurjectiveZariski_iff_isZariskiLocallyTop`: Zariski-joint
  surjectivity is the union being Zariski-locally everything on commutative `R`-algebras.
* `TauCeti.FunctorOfPoints.isZariskiLocallyTop_iSup_of_isField`,
  `TauCeti.FunctorOfPoints.jointlySurjectiveZariski_of_isField`: open subfunctors containing all
  points with values in fields form a Zariski cover.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.6 and I.2.4.1.
* J. C. Jantzen, *Representations of algebraic groups*, I.1.7 and I.1.12.
* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/General/Geometry/EtaleCharts.lean` (declaration `New.Variety.IsOpenSubfunctor`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The covering criterion at fields is adapted from the
  use of this declaration for atlases.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- A point of `A ↦ F(A)` lies in the restriction of `⨆ i, U i` iff it lies in some `U i`. -/
private theorem mem_whiskerLeft_iSup_iff {ι : Type*} (U : ι → Subfunctor F)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    x ∈ ((⨆ i, U i).whiskerLeft (opOp _)).obj A ↔ ∃ i, x ∈ (U i).obj (op (op A)) := by
  rw [Subfunctor.mem_whiskerLeft_obj_iff, Subfunctor.iSup_obj, Set.mem_iUnion]
  rfl

/-- A family of subfunctors is Zariski-jointly surjective iff, on commutative `R`-algebras, its
union is Zariski-locally everything: every point `x ∈ F(A)` lies in some `U i` along every map
inverting some element outside a given maximal ideal of `A`. -/
theorem jointlySurjectiveZariski_iff_isZariskiLocallyTop {ι : Type*} (U : ι → Subfunctor F) :
    JointlySurjectiveZariski U ↔ ((⨆ i, U i).whiskerLeft (opOp _)).IsZariskiLocallyTop
      (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) := by
  rw [jointlySurjectiveZariski_iff, Subfunctor.isZariskiLocallyTop_iff]
  constructor
  · intro hU A x m hm
    obtain ⟨n, f, hf, hk⟩ := hU A x
    -- Some generator `f k` of the unit ideal lies outside `m`.
    obtain ⟨k, hk'⟩ : ∃ k, f k ∉ m := by
      by_contra! H
      exact hm.ne_top (top_le_iff.1 (hf ▸ Ideal.span_le.2 (Set.range_subset_iff.2 H)))
    obtain ⟨i, hi⟩ := hk k
    refine ⟨f k, hk', fun B φ hφ ↦ (mem_whiskerLeft_iSup_iff U _).2 ⟨i, ?_⟩⟩
    -- A map inverting `f k` factors through `A[1/f k]`, where `x` already lies in `U i`.
    have := (U i).map (awayLift (f k) φ hφ).op.op hi
    rwa [Set.mem_preimage, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      principalLocalizationMap_awayLift] at this
  · intro h A x
    -- The elements along whose inversion `x` lands in some `U i` generate the unit ideal.
    let S : Set A := {a | ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B), IsUnit (φ.hom a) →
      ∃ i, F.map φ.op.op x ∈ (U i).obj (op (op B))}
    have hS : Ideal.span S = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨a, ham, ha⟩ := h A x m hm
      exact ham (hle (Ideal.subset_span fun B φ hφ ↦ (mem_whiskerLeft_iSup_iff U _).1
        (ha B φ hφ)))
    obtain ⟨s, hsS, hs⟩ := (Ideal.span_eq_top_iff_finite S).1 hS
    obtain ⟨n, f, hf⟩ := s.finite_toSet.fin_embedding
    refine ⟨n, f, by rw [hf, hs], fun k ↦ hsS (hf ▸ Set.mem_range_self k) _ _ ?_⟩
    rw [principalLocalizationMap_hom_apply]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f k)) (f k)

/-- Open subfunctors `U i` that together contain every point with values in a field have a union
that is Zariski-locally everything on commutative `R`-algebras. At `x ∈ F(A)` and a maximal ideal
`m`, the image of `x` in the field `A ⧸ m` lies in some `U i`, so the ideal cutting out `U i` at
`x` has an element outside `m`, and `x` lies in `U i` wherever that element becomes a unit. -/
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
    have hbot : I.map (quotientMk m').hom = ⊥ := by
      rw [hom_quotientMk]
      exact Ideal.map_mk_eq_bot_of_le H
    exact bot_ne_top (hbot.symm.trans ((hI _ _).1 hi))
  refine ⟨a, ham, fun B φ hφ ↦ (mem_whiskerLeft_iSup_iff U _).2
    ⟨i, (hI B φ).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ haI) hφ)⟩⟩

/-- Open subfunctors that together contain every point with values in a field are
Zariski-jointly surjective. -/
theorem jointlySurjectiveZariski_of_isField {ι : Type*} {U : ι → Subfunctor F}
    (hU : ∀ i, IsOpenSubfunctor (U i))
    (h : ∀ K : CommAlgCat.{u} R, IsField K →
      ∀ x : F.obj (op (op K)), ∃ i, x ∈ (U i).obj (op (op K))) :
    JointlySurjectiveZariski U :=
  (jointlySurjectiveZariski_iff_isZariskiLocallyTop U).2 (isZariskiLocallyTop_iSup_of_isField hU h)

end TauCeti.FunctorOfPoints
