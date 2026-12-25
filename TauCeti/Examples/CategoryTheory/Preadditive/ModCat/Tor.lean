/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic

/-!
# Tests: Tor against representable modules

Over an essentially small preadditive category `C`, a representable module is projective and
tensoring with it is evaluation. So Tor against a representable, in either variable, is
evaluation in degree zero and vanishes in positive degrees:

* `Tor_0(G, Hom_C(-, X)) ≅ G(X)` and `Tor_{n+1}(G, Hom_C(-, X)) = 0`;
* `Tor_0(Hom_C(X, -), F) ≅ F(X)` and `Tor_{n+1}(Hom_C(X, -), F) = 0`.

The isomorphisms are natural in the other module.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §6, formula (1), p. 26, and
  p. 32.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

namespace TauCeti.ModCat

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C] (X : C)

/-- `Tor_0(G, Hom_C(-, X)) ≅ G(X)`, naturally in the right module `G`. -/
example : (tor 0).flip.obj ((yoneda C).obj X) ≅
    (additiveFunctor _ _).ι ⋙ (CategoryTheory.evaluation _ _).obj (op (op X)) :=
  torZeroYonedaIso X

/-- `Tor_{n+1}(G, Hom_C(-, X)) = 0`, as representables are projective. -/
example (G : ModCat.{v} Cᵒᵖ) (n : ℕ) : IsZero (((tor (n + 1)).obj G).obj ((yoneda C).obj X)) :=
  isZero_tor_succ_of_projective G _ n

/-- `Tor_0(Hom_C(X, -), F) ≅ F(X)`, naturally in the left module `F`. -/
example : (tor 0).obj ((yoneda Cᵒᵖ).obj (op X)) ≅
    (additiveFunctor _ _).ι ⋙ (CategoryTheory.evaluation _ _).obj (op X) :=
  yonedaTorZeroIso X

/-- `Tor_{n+1}(Hom_C(X, -), F) = 0`. -/
example (F : ModCat.{v} C) (n : ℕ) : IsZero (((tor (n + 1)).obj ((yoneda Cᵒᵖ).obj (op X))).obj F) :=
  isZero_tor_succ_obj_yoneda_obj X F n

end TauCeti.ModCat
