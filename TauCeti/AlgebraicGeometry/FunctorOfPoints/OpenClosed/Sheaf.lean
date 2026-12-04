/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subsheaf
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
import TauCeti.RingTheory.Localization.Away.Gluing

/-!
# Open and closed subfunctors of Zariski sheaves

Let `F` be a presheaf on the algebraic affine site `(CommAlgCat R)ᵒᵖ`. Membership of a point in an
open or a closed subfunctor of `F` is local for the algebraic Zariski topology: if a point lands
in the subfunctor after restriction to every member of a principal-localization cover, it already
lies in the subfunctor. Hence open and closed subfunctors of a Zariski sheaf are Zariski sheaves.
The Zariski-sheaf union of a family of open subfunctors, the sheafification of its presheaf
union, is again open: at a point it is `D(∑ Iᵢ)`.

## Main declarations

* `TauCeti.FunctorOfPoints.IsOpenSubfunctor.isSheaf`,
  `TauCeti.FunctorOfPoints.IsClosedSubfunctor.isSheaf`: open and closed subfunctors of a Zariski
  sheaf are Zariski sheaves.
* `TauCeti.FunctorOfPoints.isOpenSubfunctor_sheafify_iSup`: the Zariski-sheaf union of open
  subfunctors is open.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.6 and I.2.4.1.
* J. C. Jantzen, *Representations of algebraic groups*, I.1.7 and I.1.12.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat Subfunctor TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- Membership in an open subfunctor is Zariski-local. -/
theorem IsOpenSubfunctor.mem_of_sieveOfSection_mem {G : Subfunctor F} (hG : IsOpenSubfunctor G)
    {A : CommAlgCat.{u} R} {x : F.obj (op (op A))}
    (hx : G.sieveOfSection x ∈ zariskiTopology R (op A)) : x ∈ G.obj (op (op A)) := by
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG A x
  obtain ⟨n, f, hf, hx⟩ := mem_zariskiTopology_iff.1 hx
  have hItop : I = ⊤ :=
    Ideal.eq_top_of_map_algebraMap_away_eq_top (S := fun k ↦ Localization.Away (f k)) hf fun k ↦ by
    rw [← principalLocalizationMap_hom_toRingHom]
    exact (hI _ _).1 (hx k)
  have := (hI A (𝟙 A)).2 (by rw [hItop, Ideal.map_top])
  simpa using this

/-- Membership in a closed subfunctor is Zariski-local. -/
theorem IsClosedSubfunctor.mem_of_sieveOfSection_mem {G : Subfunctor F}
    (hG : IsClosedSubfunctor G) {A : CommAlgCat.{u} R} {x : F.obj (op (op A))}
    (hx : G.sieveOfSection x ∈ zariskiTopology R (op A)) : x ∈ G.obj (op (op A)) := by
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff G).1 hG A x
  obtain ⟨n, f, hf, hx⟩ := mem_zariskiTopology_iff.1 hx
  have := (hI A (𝟙 A)).2 fun a ha ↦
    IsLocalization.Away.eq_zero_of_span_eq_top (S := fun k ↦ Localization.Away (f k)) hf fun k ↦ by
    rw [← principalLocalizationMap_hom_apply]
    exact (hI _ _).1 (hx k) a ha
  simpa using this

/-- An open subfunctor of a Zariski sheaf is a Zariski sheaf. -/
theorem IsOpenSubfunctor.isSheaf {G : Subfunctor F} (hG : IsOpenSubfunctor G)
    (hF : Presieve.IsSheaf (zariskiTopology R) F) :
    Presieve.IsSheaf (zariskiTopology R) G.toFunctor :=
  (G.isSheaf_iff hF).2 fun _ _ hs ↦ hG.mem_of_sieveOfSection_mem hs

/-- A closed subfunctor of a Zariski sheaf is a Zariski sheaf. -/
theorem IsClosedSubfunctor.isSheaf {G : Subfunctor F} (hG : IsClosedSubfunctor G)
    (hF : Presieve.IsSheaf (zariskiTopology R) F) :
    Presieve.IsSheaf (zariskiTopology R) G.toFunctor :=
  (G.isSheaf_iff hF).2 fun _ _ hs ↦ hG.mem_of_sieveOfSection_mem hs

/-! ### Zariski-sheaf unions of open subfunctors -/

/-- The Zariski-sheaf union of a family of open subfunctors is open: at a point where the members
are `D(Iᵢ)`, it is `D(⨆ Iᵢ)`. -/
theorem isOpenSubfunctor_sheafify_iSup {ι : Type*} {U : ι → Subfunctor F}
    (hU : ∀ i, IsOpenSubfunctor (U i)) :
    IsOpenSubfunctor ((⨆ i, U i).sheafify (zariskiTopology R)) := by
  rw [isOpenSubfunctor_iff]
  intro A x
  choose I hI using fun i ↦ (isOpenSubfunctor_iff (U i)).1 (hU i) A x
  refine ⟨⨆ i, I i, fun B φ ↦ ?_⟩
  -- Membership in `Subfunctor.sheafify` is by definition that the sieve of the section covers;
  -- Mathlib states no lemma for it.
  change (⨆ i, U i).sieveOfSection (F.map φ.op.op x) ∈ zariskiTopology R (op B) ↔ _
  rw [mem_zariskiTopology_iff]
  -- Restricting `x` along `φ` and then along a localization is restricting along the composite.
  have hcomp (C : CommAlgCat.{u} R) (ψ : B ⟶ C) (i : ι) :
      F.map ψ.op.op (F.map φ.op.op x) ∈ (U i).obj (op (op C)) ↔
        Ideal.map (φ ≫ ψ).hom (I i) = ⊤ := by
    rw [← hI, ← types_comp_apply (F.map φ.op.op) (F.map ψ.op.op), ← F.map_comp, ← op_comp,
      ← op_comp]
  have hloc {C : CommAlgCat.{u} R} (ψ : B ⟶ C) (J : Ideal A) :
      Ideal.map (φ ≫ ψ).hom J = Ideal.map ψ.hom (Ideal.map φ.hom J) := by
    rw [CommAlgCat.hom_comp, ← Ideal.map_mapₐ]
  constructor
  · rintro ⟨n, g, hg, hk⟩
    refine Ideal.eq_top_of_map_algebraMap_away_eq_top (S := fun k ↦ Localization.Away (g k)) hg
      fun k ↦ ?_
    have hk' := hk k
    -- An arrow of `sieveOfSection` is by definition one along which the section lands in the
    -- subfunctor; Mathlib states no lemma for it.
    change F.map _ (F.map φ.op.op x) ∈ (⨆ i, U i).obj _ at hk'
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hk'
    obtain ⟨i, hi⟩ := hk'
    rw [← principalLocalizationMap_hom_toRingHom, Ideal.map_coe, ← hloc]
    exact top_le_iff.1 (((hcomp _ _ i).1 hi).ge.trans (Ideal.map_mono (le_iSup I i)))
  · -- Finitely many elements of the `Iᵢ.map φ` generate the unit ideal of `B`.
    intro h
    have h1 : (1 : B) ∈ ⨆ i, (I i).map φ.hom := by
      rw [← Ideal.map_iSup, h]
      exact Submodule.mem_top
    rw [Submodule.iSup_eq_span] at h1
    obtain ⟨t, ht, h1⟩ := Submodule.mem_span_finite_of_mem_span h1
    obtain ⟨n, g, hrange⟩ := t.finite_toSet.fin_embedding
    refine ⟨n, g, ?_, fun k ↦ ?_⟩
    · rw [hrange, Ideal.eq_top_iff_one]
      exact h1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (ht (hrange ▸ Set.mem_range_self k))
    -- An arrow of `sieveOfSection` is by definition one along which the section lands in the
    -- subfunctor; Mathlib states no lemma for it.
    change F.map _ (F.map φ.op.op x) ∈ (⨆ i, U i).obj _
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    refine ⟨i, (hcomp _ _ i).2 ?_⟩
    rw [hloc]
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hi) ?_
    rw [principalLocalizationMap_hom_apply]
    exact IsLocalization.Away.algebraMap_isUnit (g k)

end TauCeti.FunctorOfPoints
