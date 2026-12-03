/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subsheaf
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosedSubfunctor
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
* `TauCeti.FunctorOfPoints.jointlySurjectiveZariski_idempotentComponent`: on `h_(R × R)`, the two
  components where the idempotent `(1, 0)` takes the values `0` and `1` are open and closed, and
  their Zariski-sheaf union is everything.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat Subfunctor TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- A point lies in a subfunctor along a covering sieve when it lands in it after restriction to
each member of some principal-localization cover. -/
theorem sieveOfSection_mem_zariskiTopology_iff (G : Subfunctor F) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) :
    G.sieveOfSection x ∈ zariskiTopology R (op A) ↔
      ∃ (n : ℕ) (f : Fin n → A), Ideal.span (Set.range f) = ⊤ ∧
        ∀ k, F.map (principalLocalizationMap A (f k)).op.op x ∈
          G.obj (op (op (of R (Localization.Away (f k))))) :=
  mem_zariskiTopology_iff

/-- Membership in an open subfunctor is Zariski-local. -/
theorem IsOpenSubfunctor.mem_of_sieveOfSection_mem {G : Subfunctor F} (hG : IsOpenSubfunctor G)
    {A : CommAlgCat.{u} R} {x : F.obj (op (op A))}
    (hx : G.sieveOfSection x ∈ zariskiTopology R (op A)) : x ∈ G.obj (op (op A)) := by
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG A x
  obtain ⟨n, f, hf, hx⟩ := (sieveOfSection_mem_zariskiTopology_iff G x).1 hx
  have hItop : I = ⊤ :=
    Ideal.eq_top_of_map_algebraMap_away_eq_top (S := fun k ↦ Localization.Away (f k)) hf fun k ↦ by
    have e : ((principalLocalizationMap A (f k)).hom : A →+* Localization.Away (f k)) =
        algebraMap A _ := RingHom.ext fun a ↦ principalLocalizationMap_apply A (f k) a
    rw [← e]
    exact (hI _ _).1 (hx k)
  have := (hI A (𝟙 A)).2 (by rw [hItop, Ideal.map_top])
  simpa using this

/-- Membership in a closed subfunctor is Zariski-local. -/
theorem IsClosedSubfunctor.mem_of_sieveOfSection_mem {G : Subfunctor F}
    (hG : IsClosedSubfunctor G) {A : CommAlgCat.{u} R} {x : F.obj (op (op A))}
    (hx : G.sieveOfSection x ∈ zariskiTopology R (op A)) : x ∈ G.obj (op (op A)) := by
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff G).1 hG A x
  obtain ⟨n, f, hf, hx⟩ := (sieveOfSection_mem_zariskiTopology_iff G x).1 hx
  have := (hI A (𝟙 A)).2 fun a ha ↦
    IsLocalization.Away.eq_zero_of_span_eq_top (S := fun k ↦ Localization.Away (f k)) hf fun k ↦ by
    rw [← principalLocalizationMap_apply]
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
  change (⨆ i, U i).sieveOfSection (F.map φ.op.op x) ∈ zariskiTopology R (op B) ↔ _
  rw [sieveOfSection_mem_zariskiTopology_iff]
  -- Restricting `x` along `φ` and then along a localization is restricting along the composite.
  have hcomp (C : CommAlgCat.{u} R) (ψ : B ⟶ C) (i : ι) :
      F.map ψ.op.op (F.map φ.op.op x) ∈ (U i).obj (op (op C)) ↔
        Ideal.map (φ ≫ ψ).hom (I i) = ⊤ := by
    rw [← hI, ← types_comp_apply (F.map φ.op.op) (F.map ψ.op.op), ← F.map_comp]
    rfl
  have hloc {C : CommAlgCat.{u} R} (ψ : B ⟶ C) (J : Ideal A) :
      Ideal.map (φ ≫ ψ).hom J = Ideal.map ψ.hom (Ideal.map φ.hom J) := by
    rw [CommAlgCat.hom_comp, ← Ideal.map_mapₐ]
  constructor
  · rintro ⟨n, g, hg, hk⟩
    refine Ideal.eq_top_of_map_algebraMap_away_eq_top (S := fun k ↦ Localization.Away (g k)) hg
      fun k ↦ ?_
    obtain ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hi⟩ := hk k
    have e : ((principalLocalizationMap B (g k)).hom : B →+* Localization.Away (g k)) =
        algebraMap B _ := RingHom.ext fun a ↦ principalLocalizationMap_apply B (g k) a
    rw [← e]
    change Ideal.map (principalLocalizationMap B (g k)).hom (Ideal.map φ.hom (⨆ i, I i)) = ⊤
    rw [← hloc]
    exact top_le_iff.1 (((hcomp _ _ i).1 hi).ge.trans (Ideal.map_mono (le_iSup I i)))
  · -- Finitely many elements of the `Iᵢ.map φ` generate the unit ideal of `B`.
    intro h
    have h1 : (1 : B) ∈ ⨆ i, (I i).map φ.hom := by
      rw [← Ideal.map_iSup, h]
      exact Submodule.mem_top
    rw [Submodule.iSup_eq_span] at h1
    obtain ⟨t, ht, h1⟩ := Submodule.mem_span_finite_of_mem_span h1
    let g : Fin t.card → B := fun k ↦ (t.equivFin.symm k : B)
    have hrange : Set.range g = t := by
      ext b
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (t.equivFin.symm k).property,
        fun hb ↦ ⟨t.equivFin ⟨b, hb⟩, by simp [g]⟩⟩
    refine ⟨t.card, g, ?_, fun k ↦ ?_⟩
    · rw [hrange, Ideal.eq_top_iff_one]
      exact h1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (ht (t.equivFin.symm k).property)
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    refine ⟨i, (hcomp _ _ i).2 ?_⟩
    rw [hloc]
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hi) ?_
    change IsUnit (principalLocalizationMap B (g k) (g k))
    rw [principalLocalizationMap_apply]
    exact IsLocalization.Away.algebraMap_isUnit (g k)

/-! ### Idempotent components of `h_(R × R)` -/

section Idempotent

variable (R) in
/-- The components of `h_(R × R)` where the idempotent `(1, 0)` takes the value `0` (for
`b = false`, the closed subfunctor `V((1, 0))`) or `1` (for `b = true`, `V((0, 1))`). -/
abbrev idempotentComponent (b : Bool) : Subfunctor (yoneda.obj (op (of R (R × R)))) :=
  closedSubfunctor (of R (R × R))
    (Ideal.span {if b then ((0 : R), (1 : R)) else ((1 : R), (0 : R))})

/-- For a map `φ : R × R ⟶ B`, the images of the idempotents `(1, 0)` and `(0, 1)` sum to `1`
and multiply to `0`. -/
private theorem prod_idempotents {B : CommAlgCat.{u} R} (φ : of R (R × R) ⟶ B) :
    φ.hom ((1 : R), (0 : R)) + φ.hom ((0 : R), (1 : R)) = 1 ∧
      φ.hom ((1 : R), (0 : R)) * φ.hom ((0 : R), (1 : R)) = 0 := by
  rw [← map_add, ← map_mul, Prod.mk_add_mk, Prod.mk_mul_mk, add_zero, zero_add, mul_zero,
    zero_mul]
  exact ⟨map_one φ.hom, map_zero φ.hom⟩

/-- Each idempotent component of `h_(R × R)` is open: `V((1, 0)) = D((0, 1))` and
`V((0, 1)) = D((1, 0))`. -/
theorem isOpenSubfunctor_idempotentComponent (b : Bool) :
    IsOpenSubfunctor (idempotentComponent R b) := by
  suffices h : idempotentComponent R b = openSubfunctor (of R (R × R))
      (Ideal.span {if b then ((1 : R), (0 : R)) else (0, 1)}) by
    rw [h]
    exact isOpenSubfunctor_openSubfunctor _ _
  refine eq_iff_forall_op_mem.2 fun B φ ↦ ?_
  rw [mem_closedSubfunctor_span_singleton_iff, mem_openSubfunctor_span_singleton_iff]
  obtain ⟨hsum, hmul⟩ := prod_idempotents φ
  -- In both cases `e` and `1 - e` are the two images; `e = 0` iff `1 - e` is a unit.
  have key (e e' : B) (hs : e + e' = 1) (hm : e * e' = 0) : e = 0 ↔ IsUnit e' := by
    refine ⟨fun he ↦ ?_, fun he' ↦ ?_⟩
    · rw [he, zero_add] at hs
      rw [hs]
      exact isUnit_one
    · simpa using (he'.mul_left_eq_zero).1 hm
  cases b
  · exact key _ _ hsum hmul
  · simp only [↓reduceIte]
    exact key _ _ (by rw [add_comm, hsum]) (by rw [mul_comm, hmul])

/-- Each idempotent component of `h_(R × R)` is closed. -/
theorem isClosedSubfunctor_idempotentComponent (b : Bool) :
    IsClosedSubfunctor (idempotentComponent R b) :=
  isClosedSubfunctor_closedSubfunctor _ _

/-- The two idempotent components of `h_(R × R)` are Zariski-jointly surjective: a point
`φ : R × R ⟶ B` lies in the component `V((0, 1))` over `B[1/φ (1, 0)]` and in `V((1, 0))` over
`B[1/φ (0, 1)]`. -/
theorem jointlySurjectiveZariski_idempotentComponent :
    JointlySurjectiveZariski (idempotentComponent R) := by
  rw [jointlySurjectiveZariski_iff]
  intro B x
  let φ : of R (R × R) ⟶ B := x.unop
  obtain ⟨hsum, hmul⟩ := prod_idempotents φ
  refine ⟨2, ![φ.hom ((0 : R), (1 : R)), φ.hom ((1 : R), (0 : R))], ?_, fun k ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one, ← hsum, add_comm]
    exact add_mem (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)
  -- Over `B[1/e]` the complementary idempotent `e'` with `e e' = 0` becomes `0`.
  have kill (e e' : B) (hm : e * e' = 0) :
      principalLocalizationMap B e e' = 0 := by
    rw [principalLocalizationMap_apply]
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away e) e
    rw [← hu.mul_right_eq_zero, ← map_mul, hm, map_zero]
  fin_cases k
  · refine ⟨false, ?_⟩
    change (φ ≫ principalLocalizationMap B _).op ∈ _
    rw [mem_closedSubfunctor_span_singleton_iff]
    exact kill _ _ (by rw [mul_comm]; exact hmul)
  · refine ⟨true, ?_⟩
    change (φ ≫ principalLocalizationMap B _).op ∈ _
    rw [mem_closedSubfunctor_span_singleton_iff]
    exact kill _ _ hmul

end Idempotent

end TauCeti.FunctorOfPoints
