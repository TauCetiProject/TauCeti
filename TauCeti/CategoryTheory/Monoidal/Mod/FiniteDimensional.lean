/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/

public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Enrichment
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite spaces of module morphisms

The linear forgetful functor embeds module morphisms in the ambient morphism space.
This is the injective-map argument for the morphism-space condition of Definition 1.2
in Douglas–Schommer-Pries–Snyder, [arXiv:1406.4204v3](https://arxiv.org/abs/1406.4204v3),
Lemma 1.6 (printed page 3). A Noetherian ambient hom module suffices for this argument
over a semiring.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace CategoryTheory.Mod

variable {R C D : Type*} [Semiring R]
  [Category* C] [MonoidalCategory C] [Category* D] [MonoidalLeftAction C D]
  [Preadditive D] [Linear R D] (A : C) [MonObj A]
  [(actionLeft D A).Additive] [(actionLeft D A).Linear R]

/-- Module homs are finitely generated when the ambient hom module is Noetherian. -/
instance homFinite (M N : Mod D A) [IsNoetherian R (M.X ⟶ N.X)] :
    Module.Finite R (M ⟶ N) := by
  let F : (M ⟶ N) →ₗ[R] (M.X ⟶ N.X) := (Mod.forget A).mapLinearMap R
  exact Module.Finite.of_injective F (Mod.forget A).map_injective

end CategoryTheory.Mod
