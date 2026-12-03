/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TauCeti.CategoryTheory.Preadditive.Tower.Lim

/-!
# The six-term exact sequence of `lim` and `lim¹`

Let `C` be an abelian category with countable products in which countable products are exact
(`CountableAB4Star`). A short exact sequence of towers `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` (levelwise short
exact, that is, short exact in `ℕᵒᵖ ⥤ C`) gives a short exact sequence of products
`0 ⟶ ∏ₙ F₁ₙ ⟶ ∏ₙ F₂ₙ ⟶ ∏ₙ F₃ₙ ⟶ 0`, and the product–difference maps `1 - s` form a morphism of it
to itself. The snake lemma then gives the six-term exact sequence
`0 ⟶ lim F₁ ⟶ lim F₂ ⟶ lim F₃ ⟶ lim¹ F₁ ⟶ lim¹ F₂ ⟶ lim¹ F₃ ⟶ 0`, with `lim` and `lim¹` the
kernel and the cokernel of `1 - s` (`CategoryTheory.Functor.towerLim`,
`CategoryTheory.Functor.towerLimOne`).

## Main declarations

* `CategoryTheory.Functor.towerProdShortComplex`: the short complex of products of a short complex
  of towers; `CategoryTheory.Functor.shortExact_towerProdShortComplex`: it is short exact under
  `CountableAB4Star`.
* `CategoryTheory.Functor.towerLimSnakeInput`: the snake input formed by the product–difference
  maps, with the short complexes of `lim` and `lim¹` as its kernel and cokernel rows.
* `CategoryTheory.Functor.towerLimδ`: the connecting morphism `lim F₃ ⟶ lim¹ F₁`.
* `CategoryTheory.Functor.towerLim_sixTerm_exact`: the sequence
  `lim F₁ ⟶ lim F₂ ⟶ lim F₃ ⟶ lim¹ F₁ ⟶ lim¹ F₂ ⟶ lim¹ F₃` is exact; with
  `CategoryTheory.Functor.mono_towerLimMap` and `CategoryTheory.Functor.epi_towerLimOneMap` it
  extends by zeros on both ends.

## References

* C. A. Weibel, *An introduction to homological algebra*, §3.5.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Limits Opposite

universe v u

namespace Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

section Prod

/-- The short complex `∏ₙ F₁ₙ ⟶ ∏ₙ F₂ₙ ⟶ ∏ₙ F₃ₙ` of products of the terms of a short complex
`F₁ ⟶ F₂ ⟶ F₃` of towers. -/
@[simps]
def towerProdShortComplex (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex C where
  X₁ := ∏ᶜ fun n : ℕ ↦ S.X₁.obj (op n)
  X₂ := ∏ᶜ fun n : ℕ ↦ S.X₂.obj (op n)
  X₃ := ∏ᶜ fun n : ℕ ↦ S.X₃.obj (op n)
  f := Limits.Pi.map fun n ↦ S.f.app (op n)
  g := Limits.Pi.map fun n ↦ S.g.app (op n)
  zero := by
    ext n
    simp [← NatTrans.comp_app]

/-- The product–difference maps `1 - s` of the three towers of a short complex of towers, as an
endomorphism of the short complex of products. -/
@[simps]
def towerDifferenceShortComplexHom (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    towerProdShortComplex S ⟶ towerProdShortComplex S where
  τ₁ := S.X₁.towerDifference
  τ₂ := S.X₂.towerDifference
  τ₃ := S.X₃.towerDifference
  comm₁₂ := towerDifference_naturality S.f
  comm₂₃ := towerDifference_naturality S.g

/-- Under `CountableAB4Star`, the product of a short exact sequence of towers is short exact. -/
theorem shortExact_towerProdShortComplex [CountableAB4Star C] {S : ShortComplex (ℕᵒᵖ ⥤ C)}
    (hS : S.ShortExact) : (towerProdShortComplex S).ShortExact := by
  have : PreservesFiniteLimits
      ((whiskeringLeft _ _ C).obj (Discrete.functor fun n : ℕ ↦ op n)) := by
    constructor
    intro J _ _
    infer_instance
  have : PreservesFiniteColimits
      ((whiskeringLeft _ _ C).obj (Discrete.functor fun n : ℕ ↦ op n)) := by
    constructor
    intro J _ _
    infer_instance
  let T : ShortComplex (Discrete ℕ ⥤ C) :=
    { X₁ := Discrete.functor fun n ↦ S.X₁.obj (op n)
      X₂ := Discrete.functor fun n ↦ S.X₂.obj (op n)
      X₃ := Discrete.functor fun n ↦ S.X₃.obj (op n)
      f := Discrete.natTrans fun n ↦ S.f.app (op n.as)
      g := Discrete.natTrans fun n ↦ S.g.app (op n.as)
      zero := by
        ext
        rw [NatTrans.comp_app]
        simp only [Discrete.natTrans_app]
        rw [← NatTrans.comp_app, S.zero]
        simp }
  have hT : T.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₂ := T)
      (S₁ := S.map ((whiskeringLeft _ _ C).obj (Discrete.functor fun n : ℕ ↦ op n)))
      (Discrete.natIso fun _ ↦ Iso.refl _) (Discrete.natIso fun _ ↦ Iso.refl _)
      (Discrete.natIso fun _ ↦ Iso.refl _)
      (by ext; simp [T]) (by ext; simp [T]))
    (hS.map_of_exact ((whiskeringLeft _ _ C).obj (Discrete.functor fun n : ℕ ↦ op n)))
  exact hT.map_of_exact lim

end Prod

section SixTerm

variable {S : ShortComplex (ℕᵒᵖ ⥤ C)}

/-- The composite `lim F₁ ⟶ lim F₂ ⟶ lim F₃` of a short complex of towers vanishes. -/
@[reassoc (attr := simp)]
lemma towerLimMap_comp_towerLimMap :
    towerLimMap S.f ≫ towerLimMap S.g = 0 := by
  rw [← towerLimMap_comp, S.zero]
  ext
  simp [towerLimMap]

/-- The composite `lim¹ F₁ ⟶ lim¹ F₂ ⟶ lim¹ F₃` of a short complex of towers vanishes. -/
@[reassoc (attr := simp)]
lemma towerLimOneMap_comp_towerLimOneMap :
    towerLimOneMap S.f ≫ towerLimOneMap S.g = 0 := by
  rw [← towerLimOneMap_comp, S.zero]
  ext
  rw [π_towerLimOneMap, comp_zero]
  convert zero_comp
  exact Pi.hom_ext _ _ fun n ↦ by simp

/-- The short complex `lim F₁ ⟶ lim F₂ ⟶ lim F₃` of a short complex of towers. -/
@[simps]
def towerLimShortComplex (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex C where
  X₁ := S.X₁.towerLim
  X₂ := S.X₂.towerLim
  X₃ := S.X₃.towerLim
  f := towerLimMap S.f
  g := towerLimMap S.g
  zero := towerLimMap_comp_towerLimMap

/-- The short complex `lim¹ F₁ ⟶ lim¹ F₂ ⟶ lim¹ F₃` of a short complex of towers. -/
@[simps]
def towerLimOneShortComplex (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex C where
  X₁ := S.X₁.towerLimOne
  X₂ := S.X₂.towerLimOne
  X₃ := S.X₃.towerLimOne
  f := towerLimOneMap S.f
  g := towerLimOneMap S.g
  zero := towerLimOneMap_comp_towerLimOneMap

/-- The inclusions `lim Fᵢ ⟶ ∏ₙ Fᵢₙ`, as a morphism of short complexes. -/
@[simps]
def towerLimShortComplexι (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    towerLimShortComplex S ⟶ towerProdShortComplex S where
  τ₁ := kernel.ι _
  τ₂ := kernel.ι _
  τ₃ := kernel.ι _
  comm₁₂ := (kernel.lift_ι _ _ _).symm
  comm₂₃ := (kernel.lift_ι _ _ _).symm

/-- The projections `∏ₙ Fᵢₙ ⟶ lim¹ Fᵢ`, as a morphism of short complexes. -/
@[simps]
def towerLimOneShortComplexπ (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    towerProdShortComplex S ⟶ towerLimOneShortComplex S where
  τ₁ := cokernel.π _
  τ₂ := cokernel.π _
  τ₃ := cokernel.π _
  comm₁₂ := π_towerLimOneMap S.f
  comm₂₃ := π_towerLimOneMap S.g

/-- The snake input of a short exact sequence of towers: the product–difference maps on the short
exact sequence of products, with the short complexes of `lim` and `lim¹` as kernel and cokernel. -/
@[simps]
def towerLimSnakeInput [CountableAB4Star C] (hS : S.ShortExact) : ShortComplex.SnakeInput C where
  L₀ := towerLimShortComplex S
  L₁ := towerProdShortComplex S
  L₂ := towerProdShortComplex S
  L₃ := towerLimOneShortComplex S
  v₀₁ := towerLimShortComplexι S
  v₁₂ := towerDifferenceShortComplexHom S
  v₂₃ := towerLimOneShortComplexπ S
  w₀₂ := by ext <;> exact kernel.condition _
  w₁₃ := by ext <;> exact cokernel.condition _
  h₀ := ShortComplex.isLimitOfIsLimitπ _
    ((KernelFork.isLimitMapConeEquiv _ _).symm (kernelIsKernel _))
    ((KernelFork.isLimitMapConeEquiv _ _).symm (kernelIsKernel _))
    ((KernelFork.isLimitMapConeEquiv _ _).symm (kernelIsKernel _))
  h₃ := ShortComplex.isColimitOfIsColimitπ _
    ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm (cokernelIsCokernel _))
    ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm (cokernelIsCokernel _))
    ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm (cokernelIsCokernel _))
  L₁_exact := (shortExact_towerProdShortComplex hS).exact
  epi_L₁_g := (shortExact_towerProdShortComplex hS).epi_g
  L₂_exact := (shortExact_towerProdShortComplex hS).exact
  mono_L₂_f := (shortExact_towerProdShortComplex hS).mono_f

variable [CountableAB4Star C] (hS : S.ShortExact)
include hS

/-- The connecting morphism `lim F₃ ⟶ lim¹ F₁` of a short exact sequence of towers. -/
def towerLimδ : S.X₃.towerLim ⟶ S.X₁.towerLimOne :=
  (towerLimSnakeInput hS).δ

/-- **The six-term exact sequence of `lim` and `lim¹`.** For a short exact sequence of towers
`0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0`, the sequence
`lim F₁ ⟶ lim F₂ ⟶ lim F₃ ⟶ lim¹ F₁ ⟶ lim¹ F₂ ⟶ lim¹ F₃` is exact. -/
theorem towerLim_sixTerm_exact :
    (ComposableArrows.mk₅ (towerLimMap S.f) (towerLimMap S.g) (towerLimδ hS)
      (towerLimOneMap S.f) (towerLimOneMap S.g)).Exact :=
  (towerLimSnakeInput hS).snake_lemma

/-- The first morphism `lim F₁ ⟶ lim F₂` of the six-term sequence is a monomorphism. -/
theorem mono_towerLimMap : Mono (towerLimMap S.f) := by
  have : Mono (towerLimSnakeInput hS).L₁.f := (shortExact_towerProdShortComplex hS).mono_f
  exact (towerLimSnakeInput hS).mono_L₀_f

/-- The last morphism `lim¹ F₂ ⟶ lim¹ F₃` of the six-term sequence is an epimorphism. -/
theorem epi_towerLimOneMap : Epi (towerLimOneMap S.g) := by
  have : Epi (towerLimSnakeInput hS).L₂.g := (shortExact_towerProdShortComplex hS).epi_g
  exact (towerLimSnakeInput hS).epi_L₃_g

/-- Exactness of `lim F₁ ⟶ lim F₂ ⟶ lim F₃`. -/
theorem towerLimShortComplex_exact : (towerLimShortComplex S).Exact :=
  (towerLimSnakeInput hS).L₀_exact

/-- Exactness of `lim F₂ ⟶ lim F₃ ⟶ lim¹ F₁`. -/
theorem towerLimMap_towerLimδ_exact :
    (ShortComplex.mk (towerLimMap S.g) (towerLimδ hS)
      (towerLimSnakeInput hS).L₀_g_δ).Exact :=
  (towerLimSnakeInput hS).L₁'_exact

/-- Exactness of `lim F₃ ⟶ lim¹ F₁ ⟶ lim¹ F₂`. -/
theorem towerLimδ_towerLimOneMap_exact :
    (ShortComplex.mk (towerLimδ hS) (towerLimOneMap S.f)
      (towerLimSnakeInput hS).δ_L₃_f).Exact :=
  (towerLimSnakeInput hS).L₂'_exact

/-- Exactness of `lim¹ F₁ ⟶ lim¹ F₂ ⟶ lim¹ F₃`. -/
theorem towerLimOneShortComplex_exact : (towerLimOneShortComplex S).Exact :=
  (towerLimSnakeInput hS).L₃_exact

/-- If `lim¹ F₁ = 0`, then `lim F₂ ⟶ lim F₃` is an epimorphism. -/
theorem epi_towerLimMap_of_isZero (h : IsZero S.X₁.towerLimOne) : Epi (towerLimMap S.g) :=
  (towerLimMap_towerLimδ_exact hS).epi_f (h.eq_of_tgt _ _)

/-- If `lim¹ F₁ = 0` and `lim¹ F₃ = 0`, then `lim¹ F₂ = 0`. -/
theorem isZero_towerLimOne_of_isZero (h₁ : IsZero S.X₁.towerLimOne)
    (h₃ : IsZero S.X₃.towerLimOne) : IsZero S.X₂.towerLimOne :=
  (towerLimOneShortComplex_exact hS).isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- If `lim F₃ = 0`, then `lim¹ F₁ ⟶ lim¹ F₂` is a monomorphism. -/
theorem mono_towerLimOneMap_of_isZero (h : IsZero S.X₃.towerLim) : Mono (towerLimOneMap S.f) :=
  (towerLimδ_towerLimOneMap_exact hS).mono_g (h.eq_of_src _ _)

end SixTerm

end Functor

end CategoryTheory
