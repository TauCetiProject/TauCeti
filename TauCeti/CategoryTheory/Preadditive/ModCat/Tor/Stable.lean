/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Balance
import TauCeti.CategoryTheory.Exact.Projective

/-!
# `Tor` in positive degrees on the projective stable category

For an essentially small preadditive category `C`, `Tor_{n+1}(G, N)` vanishes when the right
module `G` is projective (`TauCeti.ModCat.isZero_tor_succ_of_projective_right`). Hence a morphism
of right modules that factors through a projective module induces zero on `Tor_{n+1}(-, N)`, and
`Tor_{n+1}(-, N)` only depends on the class of a morphism in the projective stable category of
right modules (`TauCeti.ModCat.tor_map_eq_of_projectiveStableFunctor_map_eq`). This is what makes
`Tor₁(Tr X, N)` well defined on stable maps of the Auslander–Bridger transpose `Tr X`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- **`Tor` in positive degrees is defined on stable maps of right modules.** Two morphisms of
right modules with the same class in the projective stable category induce the same map on
`Tor_{n+1}(-, N)`, since their difference factors through a projective module. -/
theorem tor_map_eq_of_projectiveStableFunctor_map_eq {G G' : ModCat.{w} Cᵒᵖ} {x y : G ⟶ G'}
    (h : (ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableFunctor.map x =
      (ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableFunctor.map y) (n : ℕ) :
    (tor (C := C) (n + 1)).map x = (tor (n + 1)).map y := by
  rw [MorphismIdeal.quotientFunctor_map_eq_iff, ExactStructure.mem_projectiveStableIdeal_iff,
    ObjectProperty.factorsThrough_iff] at h
  obtain ⟨Q, hQ, i, p, hip⟩ := h
  have := (ExactStructure.abelian_isProjective_iff Q).1 hQ
  rw [← sub_eq_zero, ← Functor.map_sub, hip, Functor.map_comp,
    (Functor.isZero _ fun N ↦ isZero_tor_succ_of_projective_right Q N n).eq_zero_of_tgt
      ((tor (n + 1)).map i), zero_comp]

end TauCeti.ModCat
