/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.Monoidal.Twist
public import TauCeti.CategoryTheory.Monoidal.GradedCentralRing.Basic

/-!
# Twists of homogeneous elements of the graded central ring

Let `φ : Discrete M ⥤ C` be a family of invertible objects of a monoidal category, and `S` a set of
elements of its graded central ring `⨁ m, (𝟙_ C ⟶ φ m)`. The homogeneous elements of `S` are
morphisms from the unit. If `S` is a submonoid, they form a twist multiplicative class, so `C` can
be localized at their twists by a calculus of fractions
(`TauCeti.CategoryTheory.Localization.Monoidal.Twist`).

## Main definitions

* `TauCeti.GradedCentralRing.morphisms S`: the morphisms `𝟙_ C ⟶ φ m` that lie in `S`.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Section 3.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.GradedCentralRing

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  {M : Type*} [DecidableEq M] {φ : Discrete M ⥤ C}

/-- The class of the morphisms `𝟙_ C ⟶ φ m`, for all `m`, whose homogeneous element lies in `S`.
Elements of `S` that are not homogeneous play no role. -/
def morphisms (S : Set (GradedCentralRing φ)) : MorphismProperty C :=
  .ofHoms fun p : {p : Σ m, (𝟙_ C ⟶ φ.obj ⟨m⟩) // of φ p.fst p.snd ∈ S} ↦ p.val.snd

/-- A homogeneous element of `S` lies in `TauCeti.GradedCentralRing.morphisms S`. -/
lemma morphisms_of_mem {S : Set (GradedCentralRing φ)} {m : M} {f : 𝟙_ C ⟶ φ.obj ⟨m⟩}
    (hf : of φ m f ∈ S) : morphisms S f :=
  .mk (f := fun p : {p : Σ m, (𝟙_ C ⟶ φ.obj ⟨m⟩) // of φ p.fst p.snd ∈ S} ↦ p.val.snd) ⟨⟨m, f⟩, hf⟩

/-- A class of morphisms contains `TauCeti.GradedCentralRing.morphisms S` exactly when it contains
the homogeneous elements of `S`. -/
lemma morphisms_le_iff {S : Set (GradedCentralRing φ)} {W : MorphismProperty C} :
    morphisms S ≤ W ↔ ∀ (m : M) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩), of φ m f ∈ S → W f := by
  rw [morphisms, MorphismProperty.ofHoms_le_iff, Subtype.forall, Sigma.forall]

/-- A larger set of homogeneous elements gives more morphisms. -/
lemma morphisms_mono {S T : Set (GradedCentralRing φ)} (h : S ⊆ T) : morphisms S ≤ morphisms T :=
  morphisms_le_iff.2 fun _ _ hf ↦ morphisms_of_mem (h hf)

/-- A morphism from the unit in `TauCeti.GradedCentralRing.morphisms S` is a homogeneous element of
`S`. -/
lemma exists_of_morphisms {S : Set (GradedCentralRing φ)} {U : C} {s : 𝟙_ C ⟶ U}
    (hs : morphisms S s) :
    ∃ (m : M) (e : φ.obj ⟨m⟩ = U) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩), of φ m f ∈ S ∧ f ≫ eqToHom e = s := by
  obtain ⟨⟨⟨m, f⟩, hf⟩, h⟩ := (MorphismProperty.ofHoms_iff _ _).1 hs
  obtain rfl : U = φ.obj ⟨m⟩ := congr($(h).right)
  exact ⟨m, rfl, f, hf, by simpa using ((Arrow.mk_inj _ _).1 h).symm⟩

variable [AddMonoid M] [φ.Monoidal] [∀ m : M, IsInvertible (φ.obj ⟨m⟩)]

instance (S : Submonoid (GradedCentralRing φ)) :
    (morphisms (S : Set (GradedCentralRing φ))).IsTwistMultiplicative where
  isInvertible s hs := by
    obtain ⟨m, rfl, -⟩ := exists_of_morphisms hs
    infer_instance
  exists_iso := ⟨_, asIso φ.discreteε, by
    simpa using morphisms_of_mem (one_def φ ▸ S.one_mem)⟩
  exists_tensorHom s t hs ht := by
    obtain ⟨m, rfl, f, hf, rfl⟩ := exists_of_morphisms hs
    obtain ⟨n, rfl, g, hg, rfl⟩ := exists_of_morphisms ht
    refine ⟨_, asIso (φ.discreteμ rfl), ?_⟩
    have h : of φ (m + n) (homMul φ rfl f g) ∈ S := by
      rw [← of_mul_of' φ rfl f g]
      exact S.mul_mem hf hg
    simpa [homMul_def] using morphisms_of_mem h
  le_twists := morphisms_le_iff.2 fun _ _ hf ↦
    MorphismProperty.twists_of_unit (morphisms_of_mem hf)

end TauCeti.GradedCentralRing
