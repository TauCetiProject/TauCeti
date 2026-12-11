/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Basic
public import TauCeti.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.IsoCat

/-!
# Transport of fibrations through isomorphisms of categories

Strongly cartesian lifts and fibrations can be transported through a commuting square whose
horizontal functors are isomorphisms of categories. This allows a lifting problem to be
identified with one in a different presentation of the total and base categories.

The intermediate results separate the two changes of presentation: a fully faithful functor
surjective on objects changes the total category, and an isomorphism changes the base.
The result uses strict isomorphisms because equality of base objects, rather than merely an
isomorphism, is part of the lifting problem.
-/

public section

namespace CategoryTheory.Functor

variable {C D S T : Type*} [Category* C] [Category* D] [Category* S] [Category* T]

/-- A fully faithful functor reflects strongly cartesian lifts through precomposition. -/
lemma IsStronglyCartesian.of_precomp (p : D ⥤ S) (F : C ⥤ D) [F.Full] [F.Faithful]
    {R U : S} {a b : C} (f : R ⟶ U) (φ : a ⟶ b)
    [p.IsStronglyCartesian f (F.map φ)] : (F ⋙ p).IsStronglyCartesian f φ where
  toIsHomLift := (isHomLift_precomp_iff p F f φ).mpr inferInstance
  universal_property' {c} g ψ hψ := by
    have : p.IsHomLift (g ≫ f) (F.map ψ) := (isHomLift_precomp_iff p F _ ψ).mp hψ
    obtain ⟨χ, ⟨hχ, fac⟩, uniq⟩ :=
      IsStronglyCartesian.universal_property' (p := p) (φ := F.map φ) f g (F.map ψ)
    refine ⟨F.preimage χ, ⟨?_, ?_⟩, ?_⟩
    · exact (isHomLift_precomp_iff p F _ _).mpr ((F.map_preimage χ).symm ▸ hχ)
    · apply F.map_injective
      simpa using fac
    · intro τ ⟨hτ, hfac⟩
      apply F.map_injective
      simpa using uniq (F.map τ) ⟨(isHomLift_precomp_iff p F _ τ).mp hτ,
        by simpa using congrArg F.map hfac⟩

/-- A fully faithful functor surjective on objects preserves and reflects strongly cartesian
lifts through precomposition. -/
@[simp]
lemma isStronglyCartesian_precomp_iff (p : D ⥤ S) (F : C ⥤ D) [F.Full] [F.Faithful]
    (hF : Function.Surjective F.obj) {R U : S} {a b : C} (f : R ⟶ U) (φ : a ⟶ b) :
    (F ⋙ p).IsStronglyCartesian f φ ↔ p.IsStronglyCartesian f (F.map φ) := by
  refine ⟨fun h => ?_, fun _ => IsStronglyCartesian.of_precomp p F f φ⟩
  refine { toIsHomLift := (isHomLift_precomp_iff p F f φ).mp inferInstance
           universal_property' := ?_ }
  intro c g ψ hψ
  obtain ⟨c, rfl⟩ := hF c
  have : (F ⋙ p).IsHomLift (g ≫ f) (F.preimage ψ) :=
    (isHomLift_precomp_iff p F _ _).mpr ((F.map_preimage ψ).symm ▸ hψ)
  obtain ⟨χ, ⟨hχ, fac⟩, uniq⟩ :=
    IsStronglyCartesian.universal_property' (p := F ⋙ p) (φ := φ) f g (F.preimage ψ)
  refine ⟨F.map χ, ⟨(isHomLift_precomp_iff p F _ χ).mp hχ,
    by simpa using congrArg F.map fac⟩, ?_⟩
  intro τ ⟨hτ, hfac⟩
  have : (F ⋙ p).IsHomLift g (F.preimage τ) :=
    (isHomLift_precomp_iff p F _ _).mpr ((F.map_preimage τ).symm ▸ hτ)
  have heq := uniq (F.preimage τ) ⟨inferInstance, F.map_injective (by simpa using hfac)⟩
  simpa using congrArg F.map heq

/-- Postcomposition by a fully faithful functor injective on objects preserves and reflects
strongly cartesian lifts. -/
@[simp]
lemma isStronglyCartesian_comp_iff (p : C ⥤ S) (F : S ⥤ T) [F.Full] [F.Faithful]
    (hF : Function.Injective F.obj) {R U : S} {a b : C} (f : R ⟶ U) (φ : a ⟶ b) :
    (p ⋙ F).IsStronglyCartesian (F.map f) φ ↔ p.IsStronglyCartesian f φ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine { toIsHomLift := (isHomLift_comp_iff p F hF f φ).mp inferInstance
             universal_property' := ?_ }
    intro c g ψ hψ
    have : (p ⋙ F).IsHomLift (F.map g ≫ F.map f) ψ := by
      simpa using (inferInstance : (p ⋙ F).IsHomLift (F.map (g ≫ f)) ψ)
    obtain ⟨χ, ⟨hχ, fac⟩, uniq⟩ :=
      IsStronglyCartesian.universal_property' (p := p ⋙ F) (φ := φ) (F.map f) (F.map g) ψ
    refine ⟨χ, ⟨(isHomLift_comp_iff p F hF g χ).mp hχ, fac⟩, ?_⟩
    intro τ ⟨hτ, hfac⟩
    exact uniq τ ⟨inferInstance, hfac⟩
  · refine { toIsHomLift := inferInstance
             universal_property' := ?_ }
    intro c g ψ hψ
    have : p.IsHomLift (F.preimage g ≫ f) ψ :=
      (isHomLift_comp_iff p F hF _ ψ).mp (by simpa using hψ)
    obtain ⟨χ, ⟨hχ, fac⟩, uniq⟩ :=
      IsStronglyCartesian.universal_property' (p := p) (φ := φ) f (F.preimage g) ψ
    refine ⟨χ, ⟨?_, fac⟩, ?_⟩
    · simpa using (inferInstance : (p ⋙ F).IsHomLift (F.map (F.preimage g)) χ)
    · intro τ ⟨hτ, hfac⟩
      have : p.IsHomLift (F.preimage g) τ :=
        (isHomLift_comp_iff p F hF _ τ).mp (by simpa using hτ)
      exact uniq τ ⟨inferInstance, hfac⟩

/-- Changing the total category by a fully faithful functor surjective on objects preserves
and reflects the fibration property. -/
@[simp]
lemma isFibered_precomp_iff (p : D ⥤ S) (F : C ⥤ D) [F.Full] [F.Faithful]
    (hF : Function.Surjective F.obj) : (F ⋙ p).IsFibered ↔ p.IsFibered := by
  rw [IsFibered.iff_exists_isStronglyCartesian, IsFibered.iff_exists_isStronglyCartesian]
  constructor
  · intro h a R f
    obtain ⟨a, rfl⟩ := hF a
    obtain ⟨b, φ, hφ⟩ := h a R f
    exact ⟨F.obj b, F.map φ, (isStronglyCartesian_precomp_iff p F hF f φ).mp hφ⟩
  · intro h a R f
    obtain ⟨b, φ, hφ⟩ := h (F.obj a) R f
    obtain ⟨b, rfl⟩ := hF b
    have : p.IsStronglyCartesian f (F.map (F.preimage φ)) := by simpa using hφ
    exact ⟨b, F.preimage φ, IsStronglyCartesian.of_precomp p F f (F.preimage φ)⟩

/-- Changing the base category by an isomorphism preserves and reflects the fibration
property. -/
@[simp]
lemma isFibered_comp_iff (p : C ⥤ S) (F : S ⥤ T) [F.IsIso] :
    (p ⋙ F).IsFibered ↔ p.IsFibered := by
  rw [IsFibered.iff_exists_isStronglyCartesian, IsFibered.iff_exists_isStronglyCartesian]
  constructor
  · intro h a R f
    obtain ⟨b, φ, hφ⟩ := h a (F.obj R) (F.map f)
    exact ⟨b, φ, (isStronglyCartesian_comp_iff p F F.bijective_obj.injective f φ).mp hφ⟩
  · intro h a R f
    obtain ⟨R, rfl⟩ := F.bijective_obj.surjective R
    obtain ⟨b, φ, hφ⟩ := h a R (F.preimage f)
    have := (isStronglyCartesian_comp_iff p F F.bijective_obj.injective
      (F.preimage f) φ).mpr hφ
    exact ⟨b, φ, by simpa using this⟩

/-- A strictly commuting square with isomorphisms on the total and base categories identifies
the two fibration properties. The same result applied to opposite functors transports
opfibrations. -/
lemma isFibered_iff_of_isoCat (p : C ⥤ S) (q : D ⥤ T) (e : IsoCat C D) (b : IsoCat S T)
    (h : e.functor ⋙ q = p ⋙ b.functor) : p.IsFibered ↔ q.IsFibered := by
  rw [← isFibered_comp_iff p b.functor, ← h]
  exact isFibered_precomp_iff q e.functor e.functor.bijective_obj.surjective

end CategoryTheory.Functor
