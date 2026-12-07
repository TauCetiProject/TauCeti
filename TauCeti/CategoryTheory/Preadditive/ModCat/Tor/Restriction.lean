/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Restriction
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic

import TauCeti.CategoryTheory.Abelian.LeftDerived.Comp

/-!
# Restricting `Tor` along an equivalence

Let `e : S ≌ C` be an additive equivalence of preadditive categories that are essentially small
in the universe `w` of the module values. Restricting a right and a left `C`-module along `e` and
taking `Tor` over `S` gives `Tor` over `C`
(`CategoryTheory.Equivalence.torRestrictIso`): the tensor products agree
(`CategoryTheory.Equivalence.tensorRestrictIso`), and left derived functors commute with
precomposition by the exact, projective-preserving equivalence `e.restrictModCat.functor`
(`CategoryTheory.Functor.leftDerivedPrecompIso`). In particular `Tor` over an essentially small
category can be computed over a small model
(`CategoryTheory.Equivalence.isZero_tor_restrictModCat_iff`).
-/

public section

open CategoryTheory Limits TauCeti.ModCat

universe w v u

namespace CategoryTheory.Equivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] {S : Type*} [Category* S] [Preadditive S]
  (e : S ≌ C) [e.functor.Additive] [EssentiallySmall.{w} S] [EssentiallySmall.{w} C]

/-- `Tor_n` over `S` of modules restricted along an additive equivalence `e : S ≌ C` is `Tor_n`
over `C`, naturally in the left module. -/
noncomputable def torRestrictIso (n : ℕ) (G : TauCeti.ModCat.{w} Cᵒᵖ) :
    e.restrictModCat.functor ⋙ (tor n).obj (e.op.restrictModCat.functor.obj G) ≅
      (tor n).obj G :=
  Functor.leftDerivedPrecompIso _ (e.tensorRestrictIso.app G) n

/-- `Tor_n` over `S` of modules restricted along an additive equivalence `e : S ≌ C` vanishes
exactly when `Tor_n` over `C` does. -/
theorem isZero_tor_restrictModCat_iff (n : ℕ) (G : TauCeti.ModCat.{w} Cᵒᵖ)
    (F : TauCeti.ModCat.{w} C) :
    IsZero (((tor n).obj (e.op.restrictModCat.functor.obj G)).obj
      (e.restrictModCat.functor.obj F)) ↔ IsZero (((tor n).obj G).obj F) :=
  ((e.torRestrictIso n G).app F).isZero_iff

end CategoryTheory.Equivalence
