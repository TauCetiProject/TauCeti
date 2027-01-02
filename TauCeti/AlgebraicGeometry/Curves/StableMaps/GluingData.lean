/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category

/-!
# Input data for clutching prestable maps

External clutching selects one marking on each source, and self-clutching selects two distinct
markings on one source. In either case the selected evaluations must agree. These structures
package that condition and preserve it under morphisms, reindexing, postcomposition and base
change; the pushout universal property then descends the target map.

Adapted from the pinned GromovWitten module
[StableMaps/GluingData.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Curves/StableMaps/GluingData.lean).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

namespace PrestableMap

variable {V W S T : Scheme.{u}} {q : V ⟶ S} {r : W ⟶ S} {m n : ℕ}

/-- Input for externally clutching two prestable maps at selected markings. -/
structure ExternalClutchingData (F : PrestableMap q n) (G : PrestableMap q m) where
  /-- The marking of F used by the clutching. -/
  left : Fin n
  /-- The marking of G used by the clutching. -/
  right : Fin m
  /-- The two selected markings have the same evaluation in the target. -/
  evaluation_eq : F.ev left = G.ev right

namespace ExternalClutchingData

variable {F F' F'' : PrestableMap q n} {G G' G'' : PrestableMap q m}

@[ext]
theorem ext {D E : ExternalClutchingData F G} (hleft : D.left = E.left)
    (hright : D.right = E.right) : D = E := by
  cases D
  cases E
  cases hleft
  cases hright
  rfl

/-- Morphisms of prestable maps preserve external clutching input. -/
@[expose, simps]
def map (D : ExternalClutchingData F G) (f : F ⟶ F') (g : G ⟶ G') :
    ExternalClutchingData F' G' where
  left := D.left
  right := D.right
  evaluation_eq := by
    calc
      F'.ev D.left = F.ev D.left := (ev_eq_of_hom f D.left).symm
      _ = G.ev D.right := D.evaluation_eq
      _ = G'.ev D.right := ev_eq_of_hom g D.right

@[simp]
lemma map_id (D : ExternalClutchingData F G) : D.map (𝟙 F) (𝟙 G) = D := by
  ext <;> rfl

@[simp]
lemma map_comp (D : ExternalClutchingData F G) (f : F ⟶ F') (f' : F' ⟶ F'')
    (g : G ⟶ G') (g' : G' ⟶ G'') :
    (D.map f g).map f' g' = D.map (f ≫ f') (g ≫ g') := by
  ext <;> rfl

/-- Relabel both sets of markings by equivalences. -/
@[expose, simps]
def reindex {n' m'} (D : ExternalClutchingData F G) (eF : Fin n' ≃ Fin n)
    (eG : Fin m' ≃ Fin m) :
    ExternalClutchingData (F.reindex eF.toEmbedding) (G.reindex eG.toEmbedding) where
  left := eF.symm D.left
  right := eG.symm D.right
  evaluation_eq := by
    simpa only [reindex_ev, Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
      D.evaluation_eq

/-- Postcomposition of the common target preserves external clutching input. -/
@[expose, simps]
def postcomp (D : ExternalClutchingData F G) (h : V ⟶ W) (hh : h ≫ r = q) :
    ExternalClutchingData (F.postcomp h hh) (G.postcomp h hh) where
  left := D.left
  right := D.right
  evaluation_eq := by
    simpa only [postcomp_ev] using congrArg (fun k : S ⟶ V ↦ k ≫ h) D.evaluation_eq

/-- Base change of both maps preserves external clutching input. -/
@[expose, simps]
def pullback (D : ExternalClutchingData F G) (g : T ⟶ S) :
    ExternalClutchingData (F.pullback g) (G.pullback g) where
  left := D.left
  right := D.right
  evaluation_eq := by
    apply Limits.pullback.hom_ext
    · rw [F.pullback_ev_fst g D.left, G.pullback_ev_fst g D.right, D.evaluation_eq]
    · simp

/-- For fixed markings, external clutching input exists exactly when their evaluations agree. -/
theorem exists_with_indices_iff (i : Fin n) (j : Fin m) :
    (∃ D : ExternalClutchingData F G, D.left = i ∧ D.right = j) ↔ F.ev i = G.ev j := by
  constructor
  · rintro ⟨D, hi, hj⟩
    simpa only [hi, hj] using D.evaluation_eq
  · intro h
    exact ⟨⟨i, j, h⟩, rfl, rfl⟩

end ExternalClutchingData

/-- Input for self-clutching a prestable map at two distinct markings. -/
structure SelfClutchingData (F : PrestableMap q n) where
  /-- The first marking used by the self-clutching. -/
  first : Fin n
  /-- The second marking used by the self-clutching. -/
  second : Fin n
  /-- The two markings are distinct. -/
  distinct : first ≠ second
  /-- The selected markings have the same evaluation in the target. -/
  evaluation_eq : F.ev first = F.ev second

namespace SelfClutchingData

variable {F F' F'' : PrestableMap q n}

@[ext]
theorem ext {D E : SelfClutchingData F} (hfirst : D.first = E.first)
    (hsecond : D.second = E.second) : D = E := by
  cases D
  cases E
  cases hfirst
  cases hsecond
  rfl

/-- A morphism of prestable maps preserves self-clutching input. -/
@[expose, simps]
def map (D : SelfClutchingData F) (f : F ⟶ F') : SelfClutchingData F' where
  first := D.first
  second := D.second
  distinct := D.distinct
  evaluation_eq := by
    calc
      F'.ev D.first = F.ev D.first := (ev_eq_of_hom f D.first).symm
      _ = F.ev D.second := D.evaluation_eq
      _ = F'.ev D.second := ev_eq_of_hom f D.second

@[simp]
lemma map_id (D : SelfClutchingData F) : D.map (𝟙 F) = D := by
  ext <;> rfl

@[simp]
lemma map_comp (D : SelfClutchingData F) (f : F ⟶ F') (f' : F' ⟶ F'') :
    (D.map f).map f' = D.map (f ≫ f') := by
  ext <;> rfl

/-- Relabel the markings in self-clutching input by an equivalence. -/
@[expose, simps]
def reindex {n'} (D : SelfClutchingData F) (e : Fin n' ≃ Fin n) :
    SelfClutchingData (F.reindex e.toEmbedding) where
  first := e.symm D.first
  second := e.symm D.second
  distinct := fun h ↦ D.distinct (by
    simpa only [Equiv.apply_symm_apply] using congrArg e h)
  evaluation_eq := by
    simpa only [reindex_ev, Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
      D.evaluation_eq

/-- Postcomposition of the target preserves self-clutching input. -/
@[expose, simps]
def postcomp (D : SelfClutchingData F) (h : V ⟶ W) (hh : h ≫ r = q) :
    SelfClutchingData (F.postcomp h hh) where
  first := D.first
  second := D.second
  distinct := D.distinct
  evaluation_eq := by
    simpa only [postcomp_ev] using congrArg (fun k : S ⟶ V ↦ k ≫ h) D.evaluation_eq

/-- Base change of a prestable map preserves self-clutching input. -/
@[expose, simps]
def pullback (D : SelfClutchingData F) (g : T ⟶ S) :
    SelfClutchingData (F.pullback g) where
  first := D.first
  second := D.second
  distinct := D.distinct
  evaluation_eq := by
    apply Limits.pullback.hom_ext
    · rw [F.pullback_ev_fst g D.first, F.pullback_ev_fst g D.second, D.evaluation_eq]
    · simp

/-- For fixed distinct markings, self-clutching input exists exactly when
their evaluations agree. -/
theorem exists_with_indices_iff (i j : Fin n) (hij : i ≠ j) :
    (∃ D : SelfClutchingData F, D.first = i ∧ D.second = j) ↔ F.ev i = F.ev j := by
  constructor
  · rintro ⟨D, hi, hj⟩
    simpa only [hi, hj] using D.evaluation_eq
  · intro h
    exact ⟨⟨i, j, hij, h⟩, rfl, rfl⟩

end SelfClutchingData

end PrestableMap

end TauCeti.AlgebraicGeometry
