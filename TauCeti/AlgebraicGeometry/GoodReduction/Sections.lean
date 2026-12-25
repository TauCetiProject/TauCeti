/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.GoodReduction.Subscheme
import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.Morphisms.Etale.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.UnionOfSections

/-!
# Good reduction of a pair of points

Let `p : X ⟶ S` be a separated morphism to an integral scheme, for instance an abelian scheme over
a Dedekind scheme, with generic fibre `X_η`. Let `a` and `b` be two different points of `X_η` over
the function field that extend to sections `σ` and `τ` of `p`. The closed subscheme `H = {a} ⊔ {b}`
of `X_η` is defined by the ideal sheaf `a.ker ⊓ b.ker`, and its closure in `X` is the union of the
two sections (`AlgebraicGeometry.Scheme.IdealSheafData.map_ker_inf_ker_eq`).

The main result is that `H` has good reduction at `s` exactly when `σ s ≠ τ s`, that is, when the
reductions of `a` and `b` at `s` are different
(`AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReductionAt_ker_inf_ker_iff`). So good reduction
is a property of the embedding of `H`: as a scheme over the function field, `H` is always two
copies of the base.

When `p` is proper and the stalks of `S` are valuation rings, every point of `X_η` over the function
field extends to a section, by the valuative criterion, and the result applies to every pair of
points (`AlgebraicGeometry.Scheme.IdealSheafData.exists_forall_hasGoodReductionAt_iff_apply_ne`).

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §2.5, pp. 55–56 (schematic closures over a Dedekind base).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X S Xη η : Scheme.{u}} {p : X ⟶ S} {ι : Xη ⟶ X} {j : η ⟶ S}
  {σ τ : S ⟶ X} {a b : η ⟶ Xη}

/-- The closure of a point that extends to a section is contained in the section. -/
theorem ker_le_map_ker_of_comp_eq (ha : a ≫ ι = j ≫ σ) : σ.ker ≤ a.ker.map ι := by
  rw [← Scheme.Hom.ker_comp, ha]
  exact Scheme.Hom.le_ker_comp j σ

/-- **The closure of a point that extends to a section is the section.** Here `j : η ⟶ S` is
scheme-theoretically dominant, such as the generic point of an integral scheme. -/
theorem map_ker_eq_ker_of_comp_eq [IsSchemeTheoreticallyDominant j]
    (ha : a ≫ ι = j ≫ σ) : a.ker.map ι = σ.ker := by
  rw [← Scheme.Hom.ker_comp, ha, Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant]

/-- The closure of a pair of points that extend to sections is the union of the two sections. -/
theorem map_ker_inf_ker_eq [IsSchemeTheoreticallyDominant j]
    (ha : a ≫ ι = j ≫ σ) (hb : b ≫ ι = j ≫ τ) :
    (a.ker ⊓ b.ker).map ι = σ.ker ⊓ τ.ker := by
  rw [map_inf, map_ker_eq_ker_of_comp_eq ha, map_ker_eq_ker_of_comp_eq hb]

/-- **Good reduction of a pair of points.** Let `a` and `b` be points of the generic fibre of a
separated `p : X ⟶ S` over an integral scheme, extending to different sections `σ` and `τ`. The
closed subscheme `{a} ⊔ {b}` has good reduction at `s` exactly when the sections have different
values at `s`. -/
theorem hasGoodReductionAt_ker_inf_ker_iff [IsIntegral S] [IsSeparated p]
    [IsSchemeTheoreticallyDominant j]
    (hσ : σ ≫ p = 𝟙 S) (hτ : τ ≫ p = 𝟙 S) (hne : σ ≠ τ)
    (ha : a ≫ ι = j ≫ σ) (hb : b ≫ ι = j ≫ τ)
    [LocallyOfFinitePresentation (((a.ker ⊓ b.ker).map ι).subschemeι ≫ p)] {s : S} :
    (a.ker ⊓ b.ker).HasGoodReductionAt p ι s ↔ σ s ≠ τ s := by
  have key (I : X.IdealSheafData) (hI : I = σ.ker ⊓ τ.ker)
      [LocallyOfFinitePresentation (I.subschemeι ≫ p)] :
      (I.subschemeι ≫ p) ⁻¹' {s} ⊆ (I.subschemeι ≫ p).smoothLocus ↔ σ s ≠ τ s := by
    subst hI
    exact Scheme.Hom.preimage_subset_smoothLocus_ker_inf_ker_iff_apply_ne hσ hτ hne
  exact hasGoodReductionAt_iff.trans (key _ (map_ker_inf_ker_eq ha hb))

/-- A pair of points extending to different sections has good reduction over the whole base exactly
when the sections are disjoint. -/
theorem hasGoodReduction_ker_inf_ker_iff [IsIntegral S] [IsSeparated p]
    [IsSchemeTheoreticallyDominant j]
    (hσ : σ ≫ p = 𝟙 S) (hτ : τ ≫ p = 𝟙 S) (hne : σ ≠ τ)
    (ha : a ≫ ι = j ≫ σ) (hb : b ≫ ι = j ≫ τ)
    [LocallyOfFinitePresentation (((a.ker ⊓ b.ker).map ι).subschemeι ≫ p)] :
    (a.ker ⊓ b.ker).HasGoodReduction p ι ↔ ∀ s, σ s ≠ τ s := by
  simp only [hasGoodReduction_iff_forall_hasGoodReductionAt,
    hasGoodReductionAt_ker_inf_ker_iff hσ hτ hne ha hb]

/-- When a pair of points extending to sections has good reduction over the whole base, its closure
is étale over the base, and not only smooth. Here `j : η ⟶ S` need not be dominant. -/
theorem HasGoodReduction.etale_map_ker_inf_ker_subschemeι_comp [IsSeparated p]
    (h : (a.ker ⊓ b.ker).HasGoodReduction p ι) (hσ : σ ≫ p = 𝟙 S) (hτ : τ ≫ p = 𝟙 S)
    (ha : a ≫ ι = j ≫ σ) (hb : b ≫ ι = j ≫ τ) :
    Etale (((a.ker ⊓ b.ker).map ι).subschemeι ≫ p) := by
  have := σ.isClosedImmersion_of_comp_eq_id hσ
  have := τ.isClosedImmersion_of_comp_eq_id hτ
  rw [hasGoodReduction_iff] at h
  have hle : σ.ker ⊓ τ.ker ≤ (a.ker ⊓ b.ker).map ι := by
    rw [map_inf]
    exact inf_le_inf (ker_le_map_ker_of_comp_eq ha) (ker_le_map_ker_of_comp_eq hb)
  have := Scheme.Hom.locallyQuasiFinite_subschemeι_comp_of_ker_inf_ker_le hσ hτ hle
  exact TauCeti.AlgebraicGeometry.etale_of_smooth_of_locallyQuasiFinite _

/-- **Good reduction of any pair of rational points of the generic fibre.** Let `p : X ⟶ S` be
proper over an integral scheme whose stalks are valuation rings, for instance a Dedekind scheme.
Two different points `a` and `b` of the generic fibre over the function field extend to sections
`σ` and `τ` of `p`, and `{a} ⊔ {b}` has good reduction at `s` exactly when `σ s ≠ τ s`. -/
theorem exists_forall_hasGoodReductionAt_iff_apply_ne [IsIntegral S] [IsProper p]
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s)) {q : Xη ⟶ Spec S.functionField}
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S))) {a b : Spec S.functionField ⟶ Xη}
    (ha : a ≫ q = 𝟙 _) (hb : b ≫ q = 𝟙 _) (hab : a ≠ b)
    [LocallyOfFinitePresentation (((a.ker ⊓ b.ker).map ι).subschemeι ≫ p)] :
    ∃ σ τ : S ⟶ X, σ ≫ p = 𝟙 S ∧ τ ≫ p = 𝟙 S ∧
      a ≫ ι = S.fromSpecStalk (genericPoint S) ≫ σ ∧
      b ≫ ι = S.fromSpecStalk (genericPoint S) ≫ τ ∧
      ∀ s, (a.ker ⊓ b.ker).HasGoodReductionAt p ι s ↔ σ s ≠ τ s := by
  have : IsSchemeTheoreticallyDominant (S.fromSpecStalk (genericPoint S)) := .of_isDominant _
  obtain ⟨σ, ⟨hσ, hσa⟩, -⟩ := p.existsUnique_section_of_valuationRing hS (a ≫ ι)
    (by rw [Category.assoc, h.w, reassoc_of% ha])
  obtain ⟨τ, ⟨hτ, hτb⟩, -⟩ := p.existsUnique_section_of_valuationRing hS (b ≫ ι)
    (by rw [Category.assoc, h.w, reassoc_of% hb])
  have hne : σ ≠ τ := by
    rintro rfl
    exact hab (h.hom_ext (hσa.symm.trans hτb) (ha.trans hb.symm))
  exact ⟨σ, τ, hσ, hτ, hσa.symm, hτb.symm, fun s ↦
    hasGoodReductionAt_ker_inf_ker_iff hσ hτ hne hσa.symm hτb.symm⟩

end AlgebraicGeometry.Scheme.IdealSheafData
