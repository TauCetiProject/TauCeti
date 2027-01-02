/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Basic

/-!
# Homotopy commutative squares with local coefficients

A homotopy between the two composites around a square identifies the pullbacks of a local
system at the opposite corner. If the coefficient maps around the square agree under this
identification, the induced square of twisted chain complexes commutes up to chain homotopy.
This lets one compare maps in both homology and cohomology when coefficients change along
all four sides, as in a change of group for classifying spaces.
-/

public section

open CategoryTheory TauCeti.LocalCoefficientSystem

universe u v w

namespace TopCat.Homotopy

variable {R : Type u} [Ring R] {X Y Z T : TopCat.{v}}
  {a : X ⟶ Y} {b : Y ⟶ T} {c : X ⟶ Z} {d : Z ⟶ T}
  {L : TauCeti.LocalCoefficientSystem.{u, v, max v w} R X}
  {M : TauCeti.LocalCoefficientSystem.{u, v, max v w} R Y}
  {N : TauCeti.LocalCoefficientSystem.{u, v, max v w} R Z}
  {P : TauCeti.LocalCoefficientSystem.{u, v, max v w} R T}

/-- A homotopy commutative square induces chain homotopic composites on twisted chains
when transport along the homotopy identifies the two composite coefficient maps. -/
theorem nonempty_twistedChainComplexHomotopy_square (H : TopCat.Homotopy (a ≫ b) (c ≫ d))
    (α : L ⟶ (pullback a.hom).obj M) (β : M ⟶ (pullback b.hom).obj P)
    (γ : L ⟶ (pullback c.hom).obj N) (δ : N ⟶ (pullback d.hom).obj P)
    (h : (α ≫ (pullback a.hom).map β ≫ (pullbackCompIso a.hom b.hom).inv.app P) ≫
        (pullbackHomotopyIso H).hom.app P =
      γ ≫ (pullback c.hom).map δ ≫ (pullbackCompIso c.hom d.hom).inv.app P) :
    Nonempty (_root_.Homotopy
      (twistedChainComplexCoefficientMap α ≫ twistedChainComplexMap a M ≫
        twistedChainComplexCoefficientMap β ≫ twistedChainComplexMap b P)
      (twistedChainComplexCoefficientMap γ ≫ twistedChainComplexMap c N ≫
        twistedChainComplexCoefficientMap δ ≫ twistedChainComplexMap d P)) := by
  -- Precompose the twisted prism homotopy by the first route's coefficient map.
  have K := (H.twistedChainComplexHomotopy P).compLeft (twistedChainComplexCoefficientMap
    (α ≫ (pullback a.hom).map β ≫ (pullbackCompIso a.hom b.hom).inv.app P))
  rw [← twistedChainComplexCoefficientMap_comp_assoc, h] at K
  -- Expand both composites and cancel the identifications of iterated pullbacks.
  simp only [twistedChainComplexMap_comp, ← twistedChainComplexCoefficientMap_comp_assoc,
    Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj, Category.comp_id] at K
  simp only [twistedChainComplexMap_naturality_assoc,
    ← twistedChainComplexCoefficientMap_comp_assoc]
  exact ⟨K⟩

end TopCat.Homotopy
