/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/

public import TauCeti.CategoryTheory.Monoidal.Bimod.Enrichment
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite-dimensional morphisms of native bimodules

The native forgetful functor embeds each bimodule morphism space linearly into
its ambient carrier morphism space. This supplies the morphism-space condition
of DSPS, arXiv:1406.4204v3, Definition 1.2 (printed page 3). The first
step of Lemma 1.6 uses the same injective-map argument; this instance proves
only finite-dimensionality of morphism spaces.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace Bimod

universe v u

variable {k : Type*} [DivisionRing k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {A B : Mon C}
  [(tensorLeft A.X).Additive] [(tensorRight B.X).Additive]
  [(tensorLeft A.X).Linear k] [(tensorRight B.X).Linear k]

/-- Native bimodule morphisms are finite-dimensional when their ambient carrier
morphisms are finite-dimensional. -/
instance homFiniteDimensional (M N : Bimod A B)
    [FiniteDimensional k (M.X ⟶ N.X)] : FiniteDimensional k (M ⟶ N) :=
  by
    let f : (M ⟶ N) →ₗ[k] (M.X ⟶ N.X) :=
      (forget (A := A) (B := B)).mapLinearMap k
    exact FiniteDimensional.of_injective f (fun x y h ↦ hom_ext x y (by
      -- The native forgetful map is the carrier projection; its linear-map coercion is explicit.
      change (forget (A := A) (B := B)).map x = (forget (A := A) (B := B)).map y
      have hx := congrFun (Functor.coe_mapLinearMap k (forget (A := A) (B := B))) x
      have hy := congrFun (Functor.coe_mapLinearMap k (forget (A := A) (B := B))) y
      exact hx.symm.trans (h.trans hy)))

end Bimod
