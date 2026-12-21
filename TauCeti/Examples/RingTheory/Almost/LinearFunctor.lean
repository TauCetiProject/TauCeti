/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Linear.Yoneda
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Monoidal.Tor.Basic
import TauCeti.RingTheory.Almost.TowerLimit

/-!
# Examples of linear functors applied to almost-pro-zero towers

These examples apply `TauCeti.Almost.BasicSetup.IsAlmostProZero.comp` and
`TauCeti.Almost.BasicSetup.almostProIsomorphisms_whiskerRight` (Bhatt, Lemma 3.6) to the functors
`Hom_V(N, -)`, `N ⊗_V -`, `Ext^i_V(N, -)` and `Tor_i^V(N, -)` on `V`-modules, none of which is
exact in general:

* each of them sends an almost-pro-zero diagram of `V`-modules to an almost-pro-zero diagram, and
  an almost-pro-isomorphism to an almost-pro-isomorphism;
* for an almost-pro-zero tower `M`, the first derived limit of the tower `Hom_V(N, Mₙ)` is almost
  zero (Bhatt, Lemmas 3.4 and 3.6).
-/

open CategoryTheory Opposite MonoidalCategory TauCeti TauCeti.Almost TauCeti.Almost.BasicSetup

variable {V : Type} [CommRing V] (S : BasicSetup V) {J : Type} [Category J]
  {F : J ⥤ ModuleCat.{0} V} (hF : S.IsAlmostProZero F) (N : ModuleCat.{0} V)

include hF

-- `Hom_V(N, -)` preserves almost-pro-zero diagrams.
example : S.IsAlmostProZero (F ⋙ (linearCoyoneda V (ModuleCat V)).obj (op N)) :=
  hF.comp _

-- `N ⊗_V -` preserves almost-pro-zero diagrams.
example : S.IsAlmostProZero (F ⋙ tensorLeft N) :=
  hF.comp _

-- `Ext^i_V(N, -)` preserves almost-pro-zero diagrams.
example (i : ℕ) : S.IsAlmostProZero (F ⋙ Abelian.linearExtFunctorObj V N i) :=
  hF.comp _

-- `Tor_i^V(N, -)` preserves almost-pro-zero diagrams.
example (i : ℕ) : S.IsAlmostProZero (F ⋙ (Tor (ModuleCat V) i).obj N) :=
  hF.comp _

omit hF

-- `Ext^i_V(N, -)` and `Tor_i^V(N, -)` preserve almost-pro-isomorphisms of towers, for instance
-- from a constant tower.
example {L : ModuleCat.{0} V} {M : ℕᵒᵖ ⥤ ModuleCat.{0} V} {f : (Functor.const ℕᵒᵖ).obj L ⟶ M}
    (hf : S.almostProIsomorphisms ℕᵒᵖ (ModuleCat V) f) (i : ℕ) :
    S.almostProIsomorphisms ℕᵒᵖ (ModuleCat V)
        (Functor.whiskerRight f (Abelian.linearExtFunctorObj V N i)) ∧
      S.almostProIsomorphisms ℕᵒᵖ (ModuleCat V)
        (Functor.whiskerRight f ((Tor (ModuleCat V) i).obj N)) :=
  ⟨almostProIsomorphisms_whiskerRight hf _, almostProIsomorphisms_whiskerRight hf _⟩

-- For an almost-pro-zero tower `M`, `lim¹` of the tower `Hom_V(N, Mₙ)` is almost zero.
example {M : ModuleTower.{0} V} (hM : S.IsAlmostProZero M) :
    S.IsAlmostZero (ModuleTower.limOne (M ⋙ (linearCoyoneda V (ModuleCat V)).obj (op N))) :=
  (hM.comp _).isAlmostZero_limOne
