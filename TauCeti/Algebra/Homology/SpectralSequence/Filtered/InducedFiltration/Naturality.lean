/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.InducedFiltration

/-!
# Naturality of the filtration of the cohomology of a filtered complex

Let `f : K ⟶ L` be a map of cochain complexes of `R`-modules sending stage `F^s K` of a filtration
by submodules into stage `G^s L` for every `s`. The map it induces on cohomology respects the
filtrations `CochainComplex.SubmoduleFiltration.homologyFiltration` of the cohomology, so it induces
maps between the graded pieces, and the comparison
`CochainComplex.SubmoduleFiltration.pageToHomologyGr` of the pages with the graded pieces is
natural.

## Main definitions

* `CochainComplex.SubmoduleFiltration.homologyGrMap`: the map of graded pieces of the cohomology.

## Main results

* `CochainComplex.SubmoduleFiltration.homologyMap_mem_homologyFiltration`: the map on cohomology
  respects the filtrations.
* `CochainComplex.SubmoduleFiltration.homologyGrMap_id`,
  `CochainComplex.SubmoduleFiltration.homologyGrMap_comp`: the maps of graded pieces are functorial.
* `CochainComplex.SubmoduleFiltration.pageToHomologyGr_pageMap`: the comparison of the pages with
  the graded pieces is natural.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2, Theorem 2.6 and the products of
  Theorem 2.14.
* J. P. May, *A primer on spectral sequences*: the spectral sequence of a filtered complex and its
  products.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace SubmoduleFiltration

section Naturality

variable {K L : CochainComplex (ModuleCat.{v} R) ℕ} {𝓕 : SubmoduleFiltration K}
  {𝓖 : SubmoduleFiltration L} (f : K ⟶ L)
  (hf : ∀ (s : ℤ) (n : ℕ) {x : K.X n}, x ∈ 𝓕.F s n → (f.f n).hom x ∈ 𝓖.F s n)

include hf in
/-- A filtered map sends cocycles of filtration `s` to cocycles of filtration `s`. -/
theorem map_mem_filtrationCycles {s : ℤ} {n : ℕ} {x : K.X n} (hx : x ∈ 𝓕.filtrationCycles s n) :
    (f.f n).hom x ∈ 𝓖.filtrationCycles s n :=
  𝓖.mem_filtrationCycles_iff.2 ⟨hf s n (𝓕.mem_filtrationCycles_iff.1 hx).1, by
    rw [Hom.comm_apply, (𝓕.mem_filtrationCycles_iff.1 hx).2, map_zero]⟩

/-- The map on cohomology induced by a filtered map sends the class of a cocycle of filtration `s`
to the class of its image. -/
theorem homologyMap_toHomology {s : ℤ} {n : ℕ} (x : 𝓕.filtrationCycles s n) :
    (homologyMap f n).hom (𝓕.toHomology s n x) =
      𝓖.toHomology s n ⟨(f.f n).hom x, map_mem_filtrationCycles f hf x.property⟩ := by
  rw [toHomology_apply, toHomology_apply]
  refine (moduleCat_homologyMap_homologyπ f n _).trans (congrArg _ ?_)
  exact L.moduleCat_iCycles_injective n (by simp)

include hf in
/-- **The map on cohomology induced by a filtered map respects the induced filtrations.** -/
theorem homologyMap_mem_homologyFiltration {s : ℤ} {n : ℕ} {a : K.homology n}
    (ha : a ∈ 𝓕.homologyFiltration s n) :
    (homologyMap f n).hom a ∈ 𝓖.homologyFiltration s n :=
  map_moduleCatHomologyImage_le f (Submodule.map_le_iff_le_comap.2 fun _ hx ↦ hf s n hx)
    ⟨a, ha, rfl⟩

/-- **The map of graded pieces** `gr^s Hⁿ(K) → gr^s Hⁿ(L)` of the cohomology induced by a filtered
map `f : K ⟶ L`. -/
def homologyGrMap (s : ℤ) (n : ℕ) : 𝓕.homologyGr s n →ₗ[R] 𝓖.homologyGr s n :=
  Submodule.mapQ _ _
    ((homologyMap f n).hom.restrict fun _ ha ↦ homologyMap_mem_homologyFiltration f hf ha)
    fun _ ha ↦ homologyMap_mem_homologyFiltration f hf ha

/-- The map of graded pieces on the class of an element of the induced filtration. -/
@[simp]
theorem homologyGrMap_mk (s : ℤ) (n : ℕ) (a : 𝓕.homologyFiltration s n) :
    homologyGrMap f hf s n (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ⟨(homologyMap f n).hom a,
        homologyMap_mem_homologyFiltration f hf a.property⟩ :=
  (rfl)

/-- The identity of a filtered complex induces the identity of the graded pieces. -/
@[simp]
theorem homologyGrMap_id (s : ℤ) (n : ℕ) :
    homologyGrMap (𝓕 := 𝓕) (𝟙 K) (fun _ _ _ hx ↦ hx) s n = LinearMap.id := by
  ext x
  exact (homologyGrMap_mk _ (fun _ _ _ hx ↦ hx) s n x).trans
    (congrArg _ (Subtype.ext (by simp)))

/-- The maps of graded pieces are functorial in the filtered map. -/
theorem homologyGrMap_comp {M : CochainComplex (ModuleCat.{v} R) ℕ} {𝓗 : SubmoduleFiltration M}
    (g : L ⟶ M) (hg : ∀ (s : ℤ) (n : ℕ) {x : L.X n}, x ∈ 𝓖.F s n → (g.f n).hom x ∈ 𝓗.F s n)
    (s : ℤ) (n : ℕ) :
    homologyGrMap (f ≫ g) (fun s n _ hx ↦ hg s n (hf s n hx)) s n =
      homologyGrMap g hg s n ∘ₗ homologyGrMap f hf s n := by
  ext x
  exact (homologyGrMap_mk (f ≫ g) (fun s n _ hx ↦ hg s n (hf s n hx)) s n x).trans
    (congrArg _ (Subtype.ext (by simp [homologyMap_comp])))

/-- **The limit of the pages is natural**: where the differentials `d_{r'}`, `r' ≥ r`, out of
`(s, n)` vanish for both filtered complexes, the maps from page `r` to the graded pieces of the
cohomology commute with the maps induced by a filtered map. -/
theorem pageToHomologyGr_pageMap {r s : ℤ} {n : ℕ}
    (hZ : 𝓕.F (s + r) (n + 1) ⊓ (𝓕.F s n).map (K.d n (n + 1)).hom = ⊥)
    (hZ' : 𝓖.F (s + r) (n + 1) ⊓ (𝓖.F s n).map (L.d n (n + 1)).hom = ⊥) (x : 𝓕.page r s n) :
    𝓖.pageToHomologyGr hZ' (pageMap f hf r s n x) =
      homologyGrMap f hf s n (𝓕.pageToHomologyGr hZ x) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, pageMap_mk, pageToHomologyGr_mk, pageToHomologyGr_mk,
    toHomologyGr_apply, toHomologyGr_apply, homologyGrMap_mk]
  refine congrArg _ (Subtype.ext (Eq.trans ?_ (homologyMap_toHomology f hf _).symm))
  exact 𝓖.toHomology_eq_toHomology_of_coe_eq (by simp)

end Naturality

end SubmoduleFiltration

end CochainComplex
