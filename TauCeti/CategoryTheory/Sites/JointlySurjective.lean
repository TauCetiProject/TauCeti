/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.JointlySurjective
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck

/-!
# Joint surjectivity under functors to types

Mathlib's `Types.jointlySurjectivePrecoverage.comap F` declares a family of maps covering when
it is jointly surjective after applying a functor `F : C ⥤ Type u`
(`Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff`). This file shows that joint
surjectivity of a family under `F` depends on `F` only up to natural isomorphism
(`CategoryTheory.Iso.forall_exists_mem_range_map_iff`). When `C` has pullbacks and this precoverage
is stable under base change, it also describes the covering sieves of the topology that it
generates: they are the jointly surjective ones
(`CategoryTheory.Types.mem_toGrothendieck_comap_jointlySurjectivePrecoverage_iff`), and a family
generates a covering sieve exactly when it is jointly surjective
(`CategoryTheory.Types.ofArrows_mem_toGrothendieck_comap_jointlySurjectivePrecoverage_iff`).
Compatible functions glue uniquely on a jointly surjective presieve if pairs of points with
equal images lift to pullbacks (`CategoryTheory.Types.existsUnique_gluing_of_jointlySurjective`).
This gives the descent step for sheaves of equivariant maps.
-/

public section

universe u

namespace CategoryTheory.Iso

/-- Joint surjectivity of a family of maps under a functor to types is invariant under natural
isomorphism of the functor. -/
theorem forall_exists_mem_range_map_iff {C : Type*} [Category* C] {F F' : C ⥤ Type u}
    (e : F ≅ F') {X : C} {ι : Type*} {Y : ι → C} (f : ∀ i, Y i ⟶ X) :
    (∀ s : F.obj X, ∃ i, s ∈ Set.range (F.map (f i))) ↔
      ∀ s : F'.obj X, ∃ i, s ∈ Set.range (F'.map (f i)) := by
  suffices H : ∀ {F F' : C ⥤ Type u}, (F ≅ F') →
      (∀ s : F.obj X, ∃ i, s ∈ Set.range (F.map (f i))) →
        ∀ s : F'.obj X, ∃ i, s ∈ Set.range (F'.map (f i)) from ⟨H e, H e.symm⟩
  intro F F' e h s
  obtain ⟨i, t, ht⟩ := h (e.inv.app X s)
  refine ⟨i, e.hom.app _ t, ?_⟩
  rw [← NatTrans.naturality_apply, ht, Iso.inv_hom_id_app_apply]

end CategoryTheory.Iso

namespace CategoryTheory.Types

open Limits

variable {C : Type*} [Category* C] [HasPullbacks C] {F : C ⥤ Type u}
  [(jointlySurjectivePrecoverage.comap F).IsStableUnderBaseChange] {X : C}

/-- When `C` has pullbacks and the precoverage of jointly surjective families under `F` is stable
under base change, a sieve covers for the topology it generates exactly when the images of its maps
under `F` exhaust the target. -/
theorem mem_toGrothendieck_comap_jointlySurjectivePrecoverage_iff {S : Sieve X} :
    S ∈ (jointlySurjectivePrecoverage.comap F).toGrothendieck X ↔
      ∀ x : F.obj X, ∃ (Y : C) (f : Y ⟶ X), S f ∧ x ∈ Set.range (F.map f) := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
  refine ⟨fun ⟨R, hR, hle⟩ x ↦ ?_, fun h ↦
    ⟨S.arrows, (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).2 h, le_rfl⟩⟩
  obtain ⟨Y, f, hf, hx⟩ := (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).1 hR x
  exact ⟨Y, f, hle _ _ hf, hx⟩

/-- When `C` has pullbacks and the precoverage of jointly surjective families under `F` is stable
under base change, a family of maps generates a covering sieve for the topology it generates exactly
when it is jointly surjective under `F`. -/
theorem ofArrows_mem_toGrothendieck_comap_jointlySurjectivePrecoverage_iff {ι : Type*}
    {Y : ι → C} {f : ∀ i, Y i ⟶ X} :
    Sieve.ofArrows Y f ∈ (jointlySurjectivePrecoverage.comap F).toGrothendieck X ↔
      ∀ x : F.obj X, ∃ i, x ∈ Set.range (F.map (f i)) := by
  rw [mem_toGrothendieck_comap_jointlySurjectivePrecoverage_iff]
  refine forall_congr' fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨_, _, ⟨_, g, _, ⟨i⟩, rfl⟩, t, rfl⟩
    exact ⟨i, F.map g t, by simp⟩
  · rintro ⟨i, hx⟩
    exact ⟨Y i, f i, Sieve.ofArrows_mk _ _ i, hx⟩

end CategoryTheory.Types

namespace CategoryTheory.Types

open Limits

/-- Functions on the members of a jointly surjective presieve glue uniquely when they agree
on pullbacks. It suffices that pairs of points over the same base point lift to a pullback. -/
theorem existsUnique_gluing_of_jointlySurjective {C : Type*} [Category* C]
    {F : C ⥤ Type u} {S : C} {R : Presieve S} [R.HasPairwisePullbacks] {M : Type*}
    (cover : ∀ s : F.obj S, ∃ (T : C) (f : T ⟶ S), R f ∧ s ∈ Set.range (F.map f))
    (lift : ∀ {T U : C} (f : T ⟶ S) (k : U ⟶ S) (hf : R f) (hk : R k)
      (t : F.obj T) (v : F.obj U),
      F.map f t = F.map k v →
      letI := Presieve.HasPairwisePullbacks.has_pullbacks hf hk
      ∃ p : F.obj (pullback f k),
        F.map (pullback.fst f k) p = t ∧ F.map (pullback.snd f k) p = v)
    (x : ∀ {T : C} (f : T ⟶ S), R f → F.obj T → M)
    (compat : ∀ {T U : C} (f : T ⟶ S) (k : U ⟶ S) (hf : R f) (hk : R k),
      letI := Presieve.HasPairwisePullbacks.has_pullbacks hf hk
      ∀ p : F.obj (pullback f k),
      x f hf (F.map (pullback.fst f k) p) = x k hk (F.map (pullback.snd f k) p)) :
    ∃! y : F.obj S → M, ∀ (T : C) (f : T ⟶ S) (hf : R f) (t : F.obj T),
      y (F.map f t) = x f hf t := by
  choose T f hf ht using cover
  choose t ht using ht
  refine ⟨fun s ↦ x (f s) (hf s) (t s), ?_, ?_⟩
  · intro U k hk v
    let s := F.map k v
    obtain ⟨p, hp, hp'⟩ := lift (f s) k (hf s) hk (t s) v (ht s)
    simpa only [hp, hp'] using compat (f s) k (hf s) hk p
  · intro z hz
    funext s
    exact (congrArg z (ht s).symm).trans (hz (T s) (f s) (hf s) (t s))

end CategoryTheory.Types
