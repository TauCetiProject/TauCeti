/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule
public import TauCeti.CategoryTheory.Projective.Cover
import TauCeti.CategoryTheory.Preadditive.Projective.Cover
import TauCeti.Order.CompactlyGenerated

/-!
# Projective covers of modules from covers of their simple quotients

Let `M` be a module over a preadditive category whose submodule lattice has a compact top
element, for instance a finitely generated module. If every simple quotient `M ⧸ N` of `M` has a
projective cover, then so does `M`, and its source is a finite biproduct of covers of simple
quotients of `M`, which have local endomorphism rings
(`TauCeti.ModCat.exists_isEssentialEpi_biproduct_of_isCompactElement_top`).

This is the categorical form of the construction behind the characterization of semiperfect rings
by projective covers, and it is the input to the same characterization of semiperfect preadditive
categories in `TauCeti/CategoryTheory/Preadditive/ModCat/Semiperfect.lean`.

## The construction

* **Generation.** The images of maps `P → M` lifting covers `P → M ⧸ N` of simple quotients
  generate `M`: otherwise they lie in a maximal submodule `L`, and the lift of the cover of
  `M ⧸ L` would vanish. As `⊤` is compact, an irredundant finite family of these images, the
  images of lifts `fᵢ : Pᵢ → M`, generates `M`
  (`IsCompactElement.exists_fin_iSup_eq_of_sSup_eq`).
* **Essentiality.** Let `Vᵢ` be the sum of the images of the `fⱼ` with `j ≠ i`. By irredundancy
  `M ⧸ Vᵢ ≠ 0`, so `Pᵢ → M ⧸ Vᵢ` is a nonzero epimorphism from a projective module with local
  endomorphism ring, hence a projective cover. The sum `f : ⨁ Pᵢ → M` of the lifts, followed by
  the map `M → ⨁ (M ⧸ Vᵢ)`, is the biproduct of these covers, which is a projective cover
  (`TauCeti.isEssentialEpi_biproduct_map`); hence `f` is essential
  (`TauCeti.IsEssentialEpi.of_comp`).

## Main results

* `TauCeti.ModCat.exists_isEssentialEpi_biproduct_of_isCompactElement_top`: a module with compact
  top submodule whose simple quotients have projective covers has a projective cover by a finite
  biproduct of projective modules with local endomorphism rings.

## References

* R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach (1991), 18.5(1), proof
  of (c) ⇒ (a) (the generation argument: a trace contained in a maximal submodule).
* H. Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. **33** (2015),
  535–549, Lemmas 3.1, 3.2 and Proposition 4.1.
-/

public section

universe w v u

open CategoryTheory Limits

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] {M : ModCat.{w} C}

/-- The images of the lifts to `M` of projective covers of the simple quotients of `M`. -/
private def coverImages (M : ModCat.{w} C) : Set (Submodule M) :=
  {U | ∃ (N : Submodule M) (_ : IsCoatom N) (P : ModCat.{w} C) (p : P ⟶ cokernel N.ι)
    (f : P ⟶ M), Projective P ∧ IsEssentialEpi p ∧ f ≫ cokernel.π N.ι = p ∧
      Submodule.range f = U}

/-- If the simple quotients of `M` have projective covers, the images of their lifts generate
`M`. -/
private theorem sSup_coverImages (hM : IsCompactElement (⊤ : Submodule M))
    (h : ∀ N : Submodule M, IsCoatom N → HasProjectiveCover (cokernel N.ι)) :
    sSup (coverImages M) = ⊤ := by
  have := CompleteLattice.coatomic_of_top_compact hM
  by_contra hne
  obtain ⟨L, hL, hle⟩ := (eq_top_or_exists_le_coatom (sSup (coverImages M))).resolve_left hne
  obtain ⟨P, p, hP, hp⟩ := (hasProjectiveCover_iff _).1 (h L hL)
  have := hp.epi
  have hfp := Projective.factorThru_comp p (cokernel.π L.ι)
  have hmem : Submodule.range (Projective.factorThru p (cokernel.π L.ι)) ∈ coverImages M := by
    rw [coverImages, Set.mem_ofPred_eq]
    exact ⟨L, hL, P, p, _, hP, hp, hfp, rfl⟩
  have hfL := (le_sSup hmem).trans hle
  -- The lift lands in `L`, so the cover of `M ⧸ L` vanishes, while `M ⧸ L ≠ 0`.
  refine (Submodule.isZero_cokernel_ι_iff.not.2 hL.1) (IsZero.of_epi_eq_zero p ?_)
  rw [← hfp, ← L.lift_ι _ hfL, Category.assoc, cokernel.condition, comp_zero]

/-- **Projective covers from covers of simple quotients.** If the top submodule of `M` is compact,
for instance if `M` is finitely generated, and every simple quotient `M ⧸ N` of `M` has a
projective cover, then `M` has a projective cover whose source is a finite biproduct of projective
modules with local endomorphism rings. -/
theorem exists_isEssentialEpi_biproduct_of_isCompactElement_top
    (hM : IsCompactElement (⊤ : Submodule M))
    (h : ∀ N : Submodule M, IsCoatom N → HasProjectiveCover (cokernel N.ι)) :
    ∃ (n : ℕ) (P : Fin n → ModCat.{w} C) (f : ⨁ P ⟶ M), (∀ i, Projective (P i)) ∧
      (∀ i, IsLocalRing (End (P i))) ∧ IsEssentialEpi f := by
  obtain ⟨n, U, hU, hsup, hirr⟩ := hM.exists_fin_iSup_eq_of_sSup_eq (sSup_coverImages hM h)
  choose N hN P p f hP hp _ hrange using hU
  have hloc (i : Fin n) : IsLocalRing (End (P i)) :=
    have := Submodule.simple_cokernel_ι_of_isCoatom (hN i)
    (hp i).isLocalRing_end_of_simple
  -- `V i` is the sum of all the images but the `i`-th one; it is proper by irredundancy.
  let V (i : Fin n) : Submodule M := ⨆ (j) (_ : j ≠ i), U j
  have hfV {i j : Fin n} (hj : j ≠ i) : f j ≫ cokernel.π (V i).ι = 0 := by
    have hle : Submodule.range (f j) ≤ V i :=
      (hrange j).le.trans (le_iSup₂ (f := fun j (_ : j ≠ i) ↦ U j) j hj)
    rw [← (V i).lift_ι _ hle, Category.assoc, cokernel.condition, comp_zero]
  -- Each lift, followed by the quotient by `V i`, is a projective cover.
  have hcover (i : Fin n) : IsEssentialEpi (f i ≫ cokernel.π (V i).ι) := by
    have := hP i
    have := hloc i
    have : Epi ((U i).ι ≫ cokernel.π (V i).ι) := (Submodule.range_eq_top_iff _).1
      (Submodule.range_ι_comp_eq_top_of_sup_eq_top ((iSup_split_single U i).symm.trans hsup) _
        (cokernel.condition _))
    have : Epi ((U i).lift (f i) (hrange i).le) :=
      ((U i).range_comp_ι_eq_iff _).1 (by rw [Submodule.lift_ι, hrange i])
    have : Epi (f i ≫ cokernel.π (V i).ι) := by
      rw [← (U i).lift_ι (f i) (hrange i).le, Category.assoc]
      infer_instance
    refine isEssentialEpi_of_isLocalRing_end fun h0 ↦ ?_
    exact Submodule.isZero_cokernel_ι_iff.not.2 (hirr i) (IsZero.of_epi_eq_zero _ h0)
  -- The sum of the lifts, followed by the quotients, is the biproduct of these covers.
  have hF : biproduct.desc f ≫ biproduct.lift (fun i ↦ cokernel.π (V i).ι) =
      biproduct.map fun i ↦ f i ≫ cokernel.π (V i).ι := by
    refine biproduct.hom_ext' _ _ fun j ↦ biproduct.hom_ext _ _ fun i ↦ ?_
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, biproduct.ι_map_assoc,
      biproduct.ι_π]
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hfV hji, hji]
  have : Epi (biproduct.desc f) := by
    rw [← Submodule.range_eq_top_iff, eq_top_iff, ← hsup]
    refine iSup_le fun i ↦ ?_
    rw [← hrange i, ← biproduct.ι_desc f i]
    exact Submodule.range_comp_le _ _
  exact ⟨n, P, biproduct.desc f, hP, hloc,
    IsEssentialEpi.of_comp (hF ▸ isEssentialEpi_biproduct_map hcover)⟩

end TauCeti.ModCat
