/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.Map
public import TauCeti.CategoryTheory.Triangulated.Prod
public import TauCeti.CategoryTheory.Monoidal.Prod

/-!
# The Balmer spectrum of a product

The two summands of the tensor unit have complementary clopen supports. A prime contains
exactly one summand, hence the whole corresponding factor. Membership in the prime therefore
depends only on the other coordinate. The projections induce a homeomorphism from the
disjoint union of the two spectra onto the spectrum of the product.
-/

public section

namespace TauCeti.Spc

open CategoryTheory Limits MonoidalCategory ObjectProperty Pretriangulated
open CategoryTheory.Prod (fst snd sectL sectR)
open scoped CategoryTheory.Prod ZeroObject

variable (C D : Type*) [Category* C] [Category* D]

local instance [Nonempty D] : (fst C D).EssSurj := by
  obtain ⟨Y⟩ := ‹Nonempty D›
  exact ⟨fun X ↦ ⟨(X, Y), ⟨Iso.refl X⟩⟩⟩

local instance [Nonempty C] : (snd C D).EssSurj := by
  obtain ⟨X⟩ := ‹Nonempty C›
  exact ⟨fun Y ↦ ⟨(X, Y), ⟨Iso.refl Y⟩⟩⟩

variable {C D} [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [MonoidalCategory C] [MonoidalCategory D]

/-- Membership in a prime can be checked separately on the two coordinate summands. -/
lemma asIdeal_prod_iff (P : Spc (C × D)) (X : C) (Y : D) :
    P.asIdeal (X, Y) ↔ P.asIdeal (X, 0) ∧ P.asIdeal (0, Y) := by
  constructor
  · intro h
    exact ⟨P.asIdeal.prop_of_retract ⟨𝟙 X ×ₘ 0, 𝟙 X ×ₘ 0, by ext; simp⟩ h,
      P.asIdeal.prop_of_retract ⟨0 ×ₘ 𝟙 Y, 0 ×ₘ 𝟙 Y, by ext; simp⟩ h⟩
  · rintro ⟨hX, hY⟩
    let T := Triangle.mk (𝟙 X ×ₘ 0 : (X, (0 : D)) ⟶ (X, Y))
      (0 ×ₘ 𝟙 Y : (X, Y) ⟶ ((0 : C), Y)) 0
    refine P.asIdeal.ext_of_isTriangulatedClosed₂ T ?_ hX hY
    rw [mem_distTriang_prod_iff]
    constructor
    · refine (Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).2 ?_
      exact inferInstanceAs (IsIso (𝟙 X))
    · refine (Triangle.distinguished_iff_of_isZero₁ _ (isZero_zero D)).2 ?_
      exact inferInstanceAs (IsIso (𝟙 Y))

/-- A prime of the product contains exactly one of the two summands of the unit. -/
lemma asIdeal_unit_zero_iff (P : Spc (C × D)) :
    P.asIdeal (𝟙_ C, 0) ↔ ¬ P.asIdeal (0, 𝟙_ D) := by
  refine ⟨fun h k ↦ P.asIdeal.not_prop_unit
    ((P.asIdeal_prod_iff (𝟙_ C) (𝟙_ D)).2 ⟨h, k⟩), fun h ↦ ?_⟩
  apply Or.resolve_right _ h
  apply IsPrimeThickTensorIdeal.prop_or_prop
  exact P.asIdeal.prop_of_iso ((λ_ (0 : C)).prod (ρ_ (0 : D))).symm
    (P.asIdeal.prop_of_isZero ((IsZero.iff_id_eq_zero _).mpr (by ext)))

open Set Topology

variable (C D)

/-- The first projection identifies the first spectrum with the open where the second
unit summand belongs to the prime. -/
theorem range_comap_fst :
    range (comap (fst C D)) = (supp ((0 : C), 𝟙_ D))ᶜ := by
  ext P
  rw [mem_compl_iff, mem_supp_iff, not_not]
  constructor
  · rintro ⟨Q, rfl⟩
    rw [comap_asIdeal]
    exact Q.asIdeal.prop_of_isZero (isZero_zero C)
  · intro h
    let Q := P.asIdeal.inverseImage (sectL C (0 : D))
    have e : Q.inverseImage (fst C D) = P.asIdeal := by
      ext ⟨X, Y⟩
      rw [P.asIdeal_prod_iff]
      exact (and_iff_left (P.asIdeal.prop_of_iso ((λ_ (0 : C)).prod (ρ_ Y))
        (prop_tensor_of_tensorLE_top (𝟙_ C, Y) h))).symm
    have hQ := (Q.isPrimeThickTensorIdeal_inverseImage_iff (fst C D)).mp
      (by rw [e]; infer_instance)
    exact ⟨⟨Q, hQ⟩, Spc.ext ((comap_asIdeal _ _).trans e)⟩

/-- The second projection identifies the second spectrum with the open where the first
unit summand belongs to the prime. -/
theorem range_comap_snd :
    range (comap (snd C D)) = (supp (𝟙_ C, (0 : D)))ᶜ := by
  ext P
  rw [mem_compl_iff, mem_supp_iff, not_not]
  constructor
  · rintro ⟨Q, rfl⟩
    rw [comap_asIdeal]
    exact Q.asIdeal.prop_of_isZero (isZero_zero D)
  · intro h
    let Q := P.asIdeal.inverseImage (sectR (0 : C) D)
    have e : Q.inverseImage (snd C D) = P.asIdeal := by
      ext ⟨X, Y⟩
      rw [P.asIdeal_prod_iff]
      exact (and_iff_right (P.asIdeal.prop_of_iso ((ρ_ X).prod (λ_ (0 : D)))
        (prop_tensor_of_tensorLE_top (X, 𝟙_ D) h))).symm
    have hQ := (Q.isPrimeThickTensorIdeal_inverseImage_iff (snd C D)).mp
      (by rw [e]; infer_instance)
    exact ⟨⟨Q, hQ⟩, Spc.ext ((comap_asIdeal _ _).trans e)⟩

/-- The two projections induce a homeomorphism from the disjoint union of spectra
to the spectrum of the product, including when either spectrum is empty. -/
theorem isHomeomorph_sumElim_comap :
    IsHomeomorph (Sum.elim (comap (fst C D)) (comap (snd C D))) := by
  have hf : IsOpenEmbedding (comap (fst C D)) :=
    ⟨isEmbedding_comap _, by rw [range_comap_fst]; exact isOpen_compl_supp _⟩
  have hg : IsOpenEmbedding (comap (snd C D)) :=
    ⟨isEmbedding_comap _, by rw [range_comap_snd]; exact isOpen_compl_supp _⟩
  have h (P : Spc (C × D)) :
      P ∈ range (comap (snd C D)) ↔ P ∉ range (comap (fst C D)) := by
    rw [range_comap_fst, range_comap_snd, mem_compl_iff, mem_compl_iff,
      mem_supp_iff, mem_supp_iff, not_not, not_not, P.asIdeal_unit_zero_iff]
  rw [isHomeomorph_iff_isEmbedding_surjective]
  constructor
  · refine (hf.sumElim hg (hf.injective.sumElim hg.injective ?_)).isEmbedding
    intro X Y e
    exact (h _).mp ⟨Y, rfl⟩ ⟨X, e⟩
  · intro P
    by_cases hp : P ∈ range (comap (fst C D))
    · obtain ⟨X, rfl⟩ := hp
      exact ⟨.inl X, rfl⟩
    · obtain ⟨Y, rfl⟩ := (h P).mpr hp
      exact ⟨.inr Y, rfl⟩

end TauCeti.Spc
