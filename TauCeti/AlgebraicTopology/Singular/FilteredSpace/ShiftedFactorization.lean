/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.ShiftedFactorization

/-!
# Maps of filtered spaces factoring through a map that raises the filtration

Let `Y₀`, `Y₁`, `P` and `Y'` be spaces filtered by increasing families of subsets, and let
`Y₀ ⟶ P ⟵ Y₁` be maps `u₀` and `u₁` of filtered spaces such that `u₁` induces quasi-isomorphisms on
all pieces of the filtrations of singular chains. Let `c : P ⟶ Y'` carry the piece `q` of `P` into
the piece `q + s` of `Y'`, and suppose that `f₀ = u₀ ≫ c` and `f₁ = u₁ ≫ c` preserve the
filtrations. Then on the pages `r ≥ s + 2` of the spectral sequences of filtered spaces, `f₀`
induces the map obtained from `u₀` and the inverse of `u₁`, followed by the map induced by `f₁`
(`TauCeti.comp_filteredSpaceSpectralSequenceMap_hom_eq`). For `Y₀ = Y₁` and `P` a cylinder, this
compares two homotopic maps; in general it compares maps from different spaces, such as the total
spaces of pullbacks of a fibration along two homotopic maps.

## Main results

* `TauCeti.comp_filteredSpaceSpectralSequenceMap_hom_eq`: the comparison on the pages `r ≥ s + 2`.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2.
-/

public section

open CategoryTheory Limits Set AlgebraicTopology HomologicalComplex

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{w} A] (R : A)
  {Y₀ Y₁ P Y' : TopCat.{w}} {X₀ : ℤ → Set Y₀} {X₁ : ℤ → Set Y₁} {Q : ℤ → Set P} {X' : ℤ → Set Y'}
  (hX₀ : Monotone X₀) (hX₁ : Monotone X₁) (hQ : Monotone Q) (hX' : Monotone X')

omit [HasCoproducts.{w} A] in
/-- A map `c` carrying each `Q q` into `X' (q + s)` carries the stage `q` of the filtration of the
chains of `P` into the stage `q + s` of the filtration of the chains of `Y'`. -/
private lemma factors_chainFiltration_add (F : TopCat.{w} ⥤ ChainComplex A ℕ)
    [∀ T : TopPair.{w}, Mono (F.map T.map)] {c : P ⟶ Y'} (s : ℤ)
    (hc : ∀ q, MapsTo c (Q q) (X' (q + s))) (q : ℤ) :
    (chainFiltration F X' (q + s)).Factors ((chainFiltration F Q q).arrow ≫
      extendMap (F.map c ≫ (𝟙 F : F ⟶ F).app Y') ComplexShape.embeddingDownNat) := by
  have h := factors_chainFiltration (X' := fun q ↦ X' (q + s)) (𝟙 F) c hc q
  have hι : chainFiltrationι F (fun q ↦ X' (q + s)) q = chainFiltrationι F X' (q + s) := by
    rw [chainFiltrationι_def, chainFiltrationι_def]
  rw [chainFiltration_def F X', Subobject.mk_factors_iff]
  exact ⟨Subobject.factorThru _ _ h ≫ (chainFiltrationIso F _ q).hom,
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ _ ≫ ·) hι.symm).trans <| by
      rw [chainFiltrationIso_hom_comp_chainFiltrationι, Subobject.factorThru_arrow]⟩

/-- **Maps of filtered spaces factoring through a map raising the filtration by `s` agree from page
`s + 2` on.** Let `u₀ : Y₀ ⟶ P` and `u₁ : Y₁ ⟶ P` be maps of filtered spaces, the second inducing
quasi-isomorphisms on all pieces of the filtrations of singular chains, and let `c : P ⟶ Y'` carry
each `Q q` into `X' (q + s)`. Suppose that `f₀ = u₀ ≫ c` and `f₁ = u₁ ≫ c` preserve the filtrations.
If `φ` is the morphism of pages `r ≥ s + 2` with `φ ≫ u₁ = u₀`, then `φ ≫ f₁ = f₀` on these pages.
In the classical homological numbering, in which page `r` is `E^{r - 1}`, this holds from
`E^{s + 1}` on. -/
theorem comp_filteredSpaceSpectralSequenceMap_hom_eq {u₀ : Y₀ ⟶ P} {u₁ : Y₁ ⟶ P} {c : P ⟶ Y'}
    {f₀ : Y₀ ⟶ Y'} {f₁ : Y₁ ⟶ Y'} (hu₀ : ∀ q, MapsTo u₀ (X₀ q) (Q q))
    (hu₁ : ∀ q, MapsTo u₁ (X₁ q) (Q q)) (hf₀ : ∀ q, MapsTo f₀ (X₀ q) (X' q))
    (hf₁ : ∀ q, MapsTo f₁ (X₁ q) (X' q))
    (hq : ∀ q : ℤ, QuasiIso ((chainFiltrationMap (𝟙 ((singularChainComplexFunctor A).obj R))
      hX₁ hQ u₁ hu₁).app q))
    (h₀ : u₀ ≫ c = f₀) (h₁ : u₁ ≫ c = f₁) (s : ℤ) (hc : ∀ q, MapsTo c (Q q) (X' (q + s)))
    (r : ℤ) (hr : 2 ≤ r) (hsr : s + 2 ≤ r)
    (φ : (filteredSpaceSpectralSequence R hX₀).page r ⟶
      (filteredSpaceSpectralSequence R hX₁).page r)
    (hφ : φ ≫ (filteredSpaceSpectralSequenceMap R hX₁ hQ u₁ hu₁).hom r hr =
      (filteredSpaceSpectralSequenceMap R hX₀ hQ u₀ hu₀).hom r hr) :
    φ ≫ (filteredSpaceSpectralSequenceMap R hX₁ hX' f₁ hf₁).hom r hr =
      (filteredSpaceSpectralSequenceMap R hX₀ hX' f₀ hf₀).hom r hr := by
  let F := (singularChainComplexFunctor A).obj R
  have hcomp {Y : TopCat.{w}} {j : Y ⟶ P} {f : Y ⟶ Y'} (hj : j ≫ c = f) :
      extendMap (F.map j ≫ (𝟙 F : F ⟶ F).app _) ComplexShape.embeddingDownNat ≫
          extendMap (F.map c ≫ (𝟙 F : F ⟶ F).app _) ComplexShape.embeddingDownNat =
        extendMap (F.map f ≫ (𝟙 F : F ⟶ F).app _) ComplexShape.embeddingDownNat := by
    simp [← extendMap_comp, ← hj]
  rw [filteredSpaceSpectralSequenceMap_def, filteredSpaceSpectralSequenceMap_def,
    chainFiltrationMap_def, chainFiltrationMap_def] at hφ ⊢
  simp only [chainFiltrationMap_def] at hq
  exact CochainComplex.comp_spectralSequenceMap_filtrationFunctorMap_hom_eq
    (factors_chainFiltration _ u₀ hu₀) (factors_chainFiltration _ u₁ hu₁) _ _ hq
    (hcomp h₀) (hcomp h₁) s
    (factors_chainFiltration_add F s hc) r hr hsr φ hφ

end TauCeti
