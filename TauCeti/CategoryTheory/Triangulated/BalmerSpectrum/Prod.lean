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

open CategoryTheory Limits MonoidalCategory ObjectProperty Pretriangulated
open CategoryTheory.Prod (fst snd sectL sectR)
open scoped ZeroObject

namespace TauCeti.Spc

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [MonoidalCategory C] [MonoidalCategory D]

/-- A prime of the product contains exactly one of the two summands of the unit. -/
lemma asIdeal_unit_zero_iff (P : Spc (C × D)) :
    P.asIdeal (𝟙_ C, 0) ↔ ¬ P.asIdeal (0, 𝟙_ D) := by
  refine ⟨fun h k ↦ P.asIdeal.not_prop_unit
    ((P.asIdeal.prop_prod_components_iff (𝟙_ C) (𝟙_ D)).2 ⟨h, k⟩), fun h ↦ ?_⟩
  apply Or.resolve_right _ h
  apply IsPrimeThickTensorIdeal.prop_or_prop
  exact P.asIdeal.prop_of_iso ((λ_ (0 : C)).prod (ρ_ (0 : D))).symm
    (P.asIdeal.prop_of_isZero ((IsZero.iff_id_eq_zero _).mpr (by ext)))

open Set Topology

private lemma range_comap_of_section (F : C ⥤ D) [F.Monoidal] [F.CommShift ℤ]
    [F.IsTriangulated] [F.EssSurj] (S : D ⥤ C) [S.CommShift ℤ] [S.IsTriangulated]
    (Z : C) (hZ : IsZero (F.obj Z))
    (h : ∀ P : Spc C, P.asIdeal Z → ∀ X, P.asIdeal (S.obj (F.obj X)) ↔ P.asIdeal X) :
    range (comap F) = (supp Z)ᶜ := by
  ext P
  rw [mem_compl_supp_iff]
  constructor
  · rintro ⟨Q, rfl⟩
    rw [comap_asIdeal]
    exact Q.asIdeal.prop_of_isZero hZ
  · intro hz
    let Q := P.asIdeal.inverseImage S
    have e : Q.inverseImage F = P.asIdeal := funext fun X ↦ propext (h P hz X)
    have hQ := (Q.isPrimeThickTensorIdeal_inverseImage_iff F).mp (by rw [e]; infer_instance)
    exact ⟨⟨Q, hQ⟩, Spc.ext ((comap_asIdeal _ _).trans e)⟩

variable (C D)

/-- The first projection identifies the first spectrum with the open where the second
unit summand belongs to the prime. -/
theorem range_comap_fst :
    range (comap (fst C D)) = (supp ((0 : C), 𝟙_ D))ᶜ := by
  refine range_comap_of_section (fst C D) (sectL C (0 : D)) _ (isZero_zero C) ?_
  rintro P h ⟨X, Y⟩
  rw [P.asIdeal.prop_prod_components_iff X Y]
  exact (and_iff_left (P.asIdeal.prop_of_iso ((λ_ (0 : C)).prod (ρ_ Y))
    (prop_tensor_of_tensorLE_top (𝟙_ C, Y) h))).symm

/-- The second projection identifies the second spectrum with the open where the first
unit summand belongs to the prime. -/
theorem range_comap_snd :
    range (comap (snd C D)) = (supp (𝟙_ C, (0 : D)))ᶜ := by
  refine range_comap_of_section (snd C D) (sectR (0 : C) D) _ (isZero_zero D) ?_
  rintro P h ⟨X, Y⟩
  rw [P.asIdeal.prop_prod_components_iff X Y]
  exact (and_iff_right (P.asIdeal.prop_of_iso ((ρ_ X).prod (λ_ (0 : D)))
    (prop_tensor_of_tensorLE_top (X, 𝟙_ D) h))).symm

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
    simpa only [range_comap_fst, range_comap_snd, mem_compl_supp_iff] using
      P.asIdeal_unit_zero_iff
  rw [isHomeomorph_iff_isEmbedding_surjective]
  constructor
  · refine (hf.sumElim hg (hf.injective.sumElim hg.injective ?_)).isEmbedding
    intro X Y e
    exact (h _).mp ⟨Y, rfl⟩ ⟨X, e⟩
  · have hr : range (comap (snd C D)) = (range (comap (fst C D)))ᶜ := Set.ext h
    rw [← Set.range_eq_univ, Set.Sum.elim_range, hr, Set.union_compl_self]

end TauCeti.Spc
