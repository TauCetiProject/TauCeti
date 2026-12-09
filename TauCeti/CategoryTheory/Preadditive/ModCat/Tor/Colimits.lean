/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Balance

import Mathlib.Algebra.Category.Grp.AB
import TauCeti.Algebra.Homology.ShortComplex.Colimit
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.LongExact

/-!
# Tor and colimits

Over an essentially small preadditive category `C`, `Tor⁽ᶜ⁾ₙ(G, F)` commutes in each variable
with small colimits of every shape whose colimits of abelian groups are exact; in particular
with small filtered colimits (AB5) and with direct sums (AB4). In the left module `F`, Tor is
computed as the homology of `P ⊗_C F` for a projective resolution `P` of the right module `G`;
each term `P_k ⊗_C -` is a left adjoint, and homology of complexes of abelian groups commutes
with colimits of exact shape. In the right module `G` the same argument applies to a projective
resolution of `F`.

Consequently, if `Tor_n` vanishes on every term of such a diagram, it vanishes on the colimit,
so vanishing of Tor passes from a class of modules to its filtered colimits (for instance from
finitely presented modules to all modules).

## Main results

* `TauCeti.ModCat.preservesColimitsOfShape_tor_obj` and
  `TauCeti.ModCat.preservesColimitsOfShape_tor_flip_obj`: `Tor_n(G, -)` and `Tor_n(-, F)`
  preserve small colimits of every shape with exact colimits of abelian groups.
* `TauCeti.ModCat.preservesFilteredColimits_tor_obj`: `Tor_n(G, -)` preserves small filtered
  colimits.
* `TauCeti.ModCat.preservesFilteredColimits_tor_flip_obj`: `Tor_n(-, F)` preserves small
  filtered colimits.
* `TauCeti.ModCat.isZero_tor_obj_of_isColimit` and
  `TauCeti.ModCat.isZero_tor_flip_obj_of_isColimit`: vanishing of Tor passes to such colimits.

## References

* U. Oberst and H. Röhrl, *Flat and coherent functors*, J. Algebra 14 (1970), 91–105,
  Lemma 3.1.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

variable {J : Type w} [Category.{w} J] [HasExactColimitsOfShape J AddCommGrpCat.{w}]

/-- For a fixed right module `G`, `Tor_n(G, -)` preserves small colimits of every shape whose
colimits of abelian groups are exact. -/
instance preservesColimitsOfShape_tor_obj (G : ModCat.{w} Cᵒᵖ) (n : ℕ) :
    PreservesColimitsOfShape J ((tor n).obj G) := by
  let P := projectiveResolution G
  have : PreservesColimitsOfShape J
      ((tensor.mapHomologicalComplex _).obj P.complex).asFunctor :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun k ↦
      -- Degree `k` of `HomologicalComplex.asFunctor` is the `k`-th term of the complex, which
      -- `Functor.mapHomologicalComplex` makes `tensor.obj (P.complex.X k)`; both are `rfl`.
      inferInstanceAs (PreservesColimitsOfShape J (tensor.obj (P.complex.X k)))
  exact preservesColimitsOfShape_of_natIso (torObjIsoHomologyRight P n).symm

/-- For a fixed left module `F`, `Tor_n(-, F)` preserves small colimits of every shape whose
colimits of abelian groups are exact. -/
instance preservesColimitsOfShape_tor_flip_obj (F : ModCat.{w} C) (n : ℕ) :
    PreservesColimitsOfShape J ((tor n).flip.obj F) := by
  let P := projectiveResolution F
  have : PreservesColimitsOfShape J (tensorChainComplex P.complex) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun k ↦
      -- `tensorChainComplex` is `HomologicalComplex.asFunctor` of the complex mapped by
      -- `tensor.flip`, so its degree `k` is `tensor.flip.obj (P.complex.X k)` by `rfl`.
      inferInstanceAs (PreservesColimitsOfShape J (tensor.flip.obj (P.complex.X k)))
  exact preservesColimitsOfShape_of_natIso (torResolutionIso P n).symm

/-- For a fixed right module `G`, `Tor_n(G, -)` commutes with small filtered colimits of left
modules. -/
instance preservesFilteredColimits_tor_obj (G : ModCat.{w} Cᵒᵖ) (n : ℕ) :
    PreservesFilteredColimitsOfSize.{w, w} ((tor n).obj G) where
  preserves_filtered_colimits _ _ _ := inferInstance

/-- For a fixed left module `F`, `Tor_n(-, F)` commutes with small filtered colimits of right
modules. -/
instance preservesFilteredColimits_tor_flip_obj (F : ModCat.{w} C) (n : ℕ) :
    PreservesFilteredColimitsOfSize.{w, w} ((tor n).flip.obj F) where
  preserves_filtered_colimits _ _ _ := inferInstance

/-- If `Tor_n(G, -)` vanishes on every term of a small diagram of left modules whose shape has
exact colimits of abelian groups, it vanishes on the colimit. -/
theorem isZero_tor_obj_of_isColimit {D : J ⥤ ModCat.{w} C} {c : Cocone D} (hc : IsColimit c)
    (G : ModCat.{w} Cᵒᵖ) (n : ℕ) (h : ∀ j, IsZero (((tor n).obj G).obj (D.obj j))) :
    IsZero (((tor n).obj G).obj c.pt) :=
  (isColimitOfPreserves ((tor n).obj G) hc).isZero_pt (Functor.isZero _ h)

/-- If `Tor_n(-, F)` vanishes on every term of a small diagram of right modules whose shape has
exact colimits of abelian groups, it vanishes on the colimit. -/
theorem isZero_tor_flip_obj_of_isColimit {D : J ⥤ ModCat.{w} Cᵒᵖ} {c : Cocone D}
    (hc : IsColimit c) (F : ModCat.{w} C) (n : ℕ)
    (h : ∀ j, IsZero (((tor n).obj (D.obj j)).obj F)) : IsZero (((tor n).obj c.pt).obj F) :=
  (isColimitOfPreserves ((tor n).flip.obj F) hc).isZero_pt (Functor.isZero _ h)

end TauCeti.ModCat
