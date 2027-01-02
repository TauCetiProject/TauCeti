/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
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

* `CategoryTheory.Functor.towerProdFunctor`: the product `∏ₙ Fₙ` of the terms of a tower, as a
  functor of `F`, with values computed by `CategoryTheory.Functor.towerProdFunctorObjIso`. It
  preserves finite limits, and finite colimits if products indexed by `ℕ` are exact.
* `CategoryTheory.ShortComplex.towerProd`: the short complex of products of a short complex of
  towers; `CategoryTheory.ShortComplex.map_towerProdFunctor`: it is the image of the short
  complex under `towerProdFunctor`; `CategoryTheory.ShortComplex.ShortExact.towerProd`: it is short
  exact under `CountableAB4Star`.
* `CategoryTheory.ShortComplex.towerLim`, `CategoryTheory.ShortComplex.towerLimOne`: the short
  complexes of `lim` and `lim¹` of a short complex of towers.
* `CategoryTheory.ShortComplex.ShortExact.towerLimSnakeInput`: the snake input formed by the
  product–difference maps, with the short complexes of `lim` and `lim¹` as its kernel and
  cokernel rows.
* `CategoryTheory.ShortComplex.ShortExact.towerLimδ`: the connecting morphism `lim F₃ ⟶ lim¹ F₁`,
  computed through lifts by `CategoryTheory.ShortComplex.ShortExact.towerLimδ_eq`, and
  elementwise in a concrete category by `CategoryTheory.ShortComplex.ShortExact.towerLimδ_apply`.
* `CategoryTheory.ShortComplex.ShortExact.towerLim_sixTerm_exact`: the sequence
  `lim F₁ ⟶ lim F₂ ⟶ lim F₃ ⟶ lim¹ F₁ ⟶ lim¹ F₂ ⟶ lim¹ F₃` is exact; with
  `CategoryTheory.ShortComplex.ShortExact.mono_towerLimMap` and
  `CategoryTheory.ShortComplex.ShortExact.epi_towerLimOneMap` it extends by zeros on both ends.
* `CategoryTheory.ShortComplex.ShortExact.towerLimδ_naturality`: the connecting morphism is natural
  in morphisms of short exact sequences of towers.

## References

* C. A. Weibel, *An introduction to homological algebra*, §3.5.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace CategoryTheory

universe v u

namespace Functor

variable (C : Type u) [Category.{v} C] [HasProductsOfShape ℕ C]

/-- The functor sending a tower `F` to the product `∏ₙ Fₙ` of its terms. -/
def towerProdFunctor : (ℕᵒᵖ ⥤ C) ⥤ C where
  obj F := ∏ᶜ fun n : ℕ ↦ F.obj (Opposite.op n)
  map f := Limits.Pi.map fun n ↦ f.app (Opposite.op n)

variable {C} in
/-- The value of `towerProdFunctor C` at a tower `F` is the product `∏ₙ Fₙ`. On morphisms this
isomorphism is computed by `towerProdFunctor_map_comp_towerProdFunctorObjIso_hom`. -/
def towerProdFunctorObjIso (F : ℕᵒᵖ ⥤ C) :
    (towerProdFunctor C).obj F ≅ ∏ᶜ fun n : ℕ ↦ F.obj (Opposite.op n) :=
  Iso.refl _

variable {C} in
/-- `towerProdFunctor C` sends a morphism of towers to the product of its components. -/
@[reassoc (attr := simp)]
lemma towerProdFunctor_map_comp_towerProdFunctorObjIso_hom {F G : ℕᵒᵖ ⥤ C} (f : F ⟶ G) :
    (towerProdFunctor C).map f ≫ (towerProdFunctorObjIso G).hom =
      (towerProdFunctorObjIso F).hom ≫ Limits.Pi.map fun n ↦ f.app (Opposite.op n) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The product of the terms of a tower is the limit of its restriction to the discrete category
on `ℕ`. -/
private def whiskeringLeftCompLimIsoTowerProdFunctor :
    (whiskeringLeft _ _ C).obj (Discrete.functor fun n : ℕ ↦ Opposite.op n) ⋙ lim ≅
      towerProdFunctor C :=
  NatIso.ofComponents (fun F ↦ HasLimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _))
    fun f ↦ Pi.hom_ext _ _ fun n ↦ by simp [towerProdFunctor]

/-- The product of the terms of a tower preserves finite limits. -/
instance towerProdFunctor_preservesFiniteLimits [HasFiniteLimits C] :
    PreservesFiniteLimits (towerProdFunctor C) := by
  have : PreservesFiniteLimits
      ((whiskeringLeft _ _ C).obj (Discrete.functor fun n : ℕ ↦ Opposite.op n)) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  exact preservesFiniteLimits_of_natIso (whiskeringLeftCompLimIsoTowerProdFunctor C)

/-- If products indexed by `ℕ` are exact, the product of the terms of a tower preserves finite
colimits. -/
instance towerProdFunctor_preservesFiniteColimits [HasFiniteColimits C]
    [HasExactLimitsOfShape (Discrete ℕ) C] :
    PreservesFiniteColimits (towerProdFunctor C) := by
  have : PreservesFiniteColimits
      ((whiskeringLeft _ _ C).obj (Discrete.functor fun n : ℕ ↦ Opposite.op n)) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  exact preservesFiniteColimits_of_natIso (whiskeringLeftCompLimIsoTowerProdFunctor C)

end Functor

namespace ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

section Prod

/-- The short complex `∏ₙ F₁ₙ ⟶ ∏ₙ F₂ₙ ⟶ ∏ₙ F₃ₙ` of products of the terms of a short complex
`F₁ ⟶ F₂ ⟶ F₃` of towers. -/
@[expose, simps]
def towerProd (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex C where
  X₁ := ∏ᶜ fun n : ℕ ↦ S.X₁.obj (Opposite.op n)
  X₂ := ∏ᶜ fun n : ℕ ↦ S.X₂.obj (Opposite.op n)
  X₃ := ∏ᶜ fun n : ℕ ↦ S.X₃.obj (Opposite.op n)
  f := Limits.Pi.map fun n ↦ S.f.app (Opposite.op n)
  g := Limits.Pi.map fun n ↦ S.g.app (Opposite.op n)
  zero := by
    ext n
    simp [← NatTrans.comp_app]

/-- The short complex of products is the image of `S` under `towerProdFunctor C`. -/
theorem map_towerProdFunctor (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    S.map (towerProdFunctor C) = S.towerProd := by
  rfl

/-- The product–difference maps `1 - s` of the three towers of a short complex of towers, as an
endomorphism of the short complex of products. -/
@[expose, simps]
def towerDifference (S : ShortComplex (ℕᵒᵖ ⥤ C)) : S.towerProd ⟶ S.towerProd where
  τ₁ := S.X₁.towerDifference
  τ₂ := S.X₂.towerDifference
  τ₃ := S.X₃.towerDifference
  comm₁₂ := towerDifference_naturality S.f
  comm₂₃ := towerDifference_naturality S.g

/-- Under `CountableAB4Star`, the product of a short exact sequence of towers is short exact. -/
theorem ShortExact.towerProd [CountableAB4Star C] {S : ShortComplex (ℕᵒᵖ ⥤ C)}
    (hS : S.ShortExact) : S.towerProd.ShortExact :=
  S.map_towerProdFunctor ▸ hS.map_of_exact (towerProdFunctor C)

end Prod

section SixTerm

variable (S : ShortComplex (ℕᵒᵖ ⥤ C))

/-- The short complex `lim F₁ ⟶ lim F₂ ⟶ lim F₃` of a short complex of towers. -/
@[expose, simps]
def towerLim : ShortComplex C where
  X₁ := S.X₁.towerLim
  X₂ := S.X₂.towerLim
  X₃ := S.X₃.towerLim
  f := towerLimMap S.f
  g := towerLimMap S.g
  zero := towerLimMap_comp_eq_zero S.zero

/-- The short complex `lim¹ F₁ ⟶ lim¹ F₂ ⟶ lim¹ F₃` of a short complex of towers. -/
@[expose, simps]
def towerLimOne : ShortComplex C where
  X₁ := S.X₁.towerLimOne
  X₂ := S.X₂.towerLimOne
  X₃ := S.X₃.towerLimOne
  f := towerLimOneMap S.f
  g := towerLimOneMap S.g
  zero := towerLimOneMap_comp_eq_zero S.zero

/-- The inclusions `lim Fᵢ ⟶ ∏ₙ Fᵢₙ`, as a morphism of short complexes. -/
@[expose, simps]
def towerLimι : S.towerLim ⟶ S.towerProd where
  τ₁ := kernel.ι _
  τ₂ := kernel.ι _
  τ₃ := kernel.ι _
  comm₁₂ := (kernel.lift_ι _ _ _).symm
  comm₂₃ := (kernel.lift_ι _ _ _).symm

/-- The projections `∏ₙ Fᵢₙ ⟶ lim¹ Fᵢ`, as a morphism of short complexes. -/
@[expose, simps]
def towerLimOneπ : S.towerProd ⟶ S.towerLimOne where
  τ₁ := cokernel.π _
  τ₂ := cokernel.π _
  τ₃ := cokernel.π _
  comm₁₂ := π_towerLimOneMap S.f
  comm₂₃ := π_towerLimOneMap S.g

variable {S}

namespace ShortExact

/-- The snake input of a short exact sequence of towers: the product–difference maps on the short
exact sequence of products, with the short complexes of `lim` and `lim¹` as kernel and cokernel. -/
@[expose, simps]
def towerLimSnakeInput [CountableAB4Star C] (hS : S.ShortExact) : SnakeInput C where
  L₀ := S.towerLim
  L₁ := S.towerProd
  L₂ := S.towerProd
  L₃ := S.towerLimOne
  v₀₁ := S.towerLimι
  v₁₂ := S.towerDifference
  v₂₃ := S.towerLimOneπ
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
  L₁_exact := hS.towerProd.exact
  epi_L₁_g := hS.towerProd.epi_g
  L₂_exact := hS.towerProd.exact
  mono_L₂_f := hS.towerProd.mono_f

variable [CountableAB4Star C] (hS : S.ShortExact)
include hS

/-- The connecting morphism `lim F₃ ⟶ lim¹ F₁` of a short exact sequence of towers. -/
def towerLimδ : S.X₃.towerLim ⟶ S.X₁.towerLimOne :=
  hS.towerLimSnakeInput.δ

/-- The connecting morphism `lim F₃ ⟶ lim¹ F₁` is the connecting morphism of the snake input. -/
lemma towerLimδ_eq_δ : hS.towerLimδ = hS.towerLimSnakeInput.δ :=
  (rfl)

/-- **The connecting morphism through lifts.** If `x₂` lifts `x₃ : A ⟶ lim F₃` to `∏ₙ F₂ₙ` and
`x₁` lifts `(1 - s) ∘ x₂` to `∏ₙ F₁ₙ`, then `x₃` followed by the connecting morphism is the class
of `x₁` in `lim¹ F₁`. -/
lemma towerLimδ_eq {A : C} (x₃ : A ⟶ S.X₃.towerLim)
    (x₂ : A ⟶ ∏ᶜ fun n : ℕ ↦ S.X₂.obj (Opposite.op n))
    (x₁ : A ⟶ ∏ᶜ fun n : ℕ ↦ S.X₁.obj (Opposite.op n))
    (h₂ : x₂ ≫ Limits.Pi.map (fun n ↦ S.g.app (Opposite.op n)) =
      x₃ ≫ kernel.ι S.X₃.towerDifference)
    (h₁ : x₁ ≫ Limits.Pi.map (fun n ↦ S.f.app (Opposite.op n)) = x₂ ≫ S.X₂.towerDifference) :
    x₃ ≫ hS.towerLimδ = x₁ ≫ cokernel.π S.X₁.towerDifference :=
  hS.towerLimSnakeInput.δ_eq x₃ x₂ x₁ h₂ h₁

section Concrete

variable {FC : C → C → Type*} {CC : C → Type v} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory.{v} C FC] [HasForget₂ C Ab] [(forget₂ C Ab).Additive]
  [(forget₂ C Ab).PreservesHomology]

/-- **The connecting morphism through lifts, elementwise.** In a concrete abelian category, if
`x₂ : ∏ₙ F₂ₙ` lifts `x₃ : lim F₃` and `x₁ : ∏ₙ F₁ₙ` lifts `(1 - s) x₂`, then the connecting
morphism sends `x₃` to the class of `x₁` in `lim¹ F₁`. -/
lemma towerLimδ_apply (x₃ : ToType S.X₃.towerLim)
    (x₂ : ToType (∏ᶜ fun n : ℕ ↦ S.X₂.obj (Opposite.op n)))
    (x₁ : ToType (∏ᶜ fun n : ℕ ↦ S.X₁.obj (Opposite.op n)))
    (h₂ : Limits.Pi.map (fun n ↦ S.g.app (Opposite.op n)) x₂ =
      kernel.ι S.X₃.towerDifference x₃)
    (h₁ : Limits.Pi.map (fun n ↦ S.f.app (Opposite.op n)) x₁ = S.X₂.towerDifference x₂) :
    hS.towerLimδ x₃ = cokernel.π S.X₁.towerDifference x₁ :=
  hS.towerLimSnakeInput.δ_apply x₃ x₂ x₁ h₂ h₁

end Concrete

/-- The composite `lim F₂ ⟶ lim F₃ ⟶ lim¹ F₁` vanishes. -/
@[reassoc (attr := simp)]
lemma towerLimMap_comp_towerLimδ : towerLimMap S.g ≫ hS.towerLimδ = 0 :=
  hS.towerLimSnakeInput.L₀_g_δ

/-- The composite `lim F₃ ⟶ lim¹ F₁ ⟶ lim¹ F₂` vanishes. -/
@[reassoc (attr := simp)]
lemma towerLimδ_comp_towerLimOneMap : hS.towerLimδ ≫ towerLimOneMap S.f = 0 :=
  hS.towerLimSnakeInput.δ_L₃_f

/-- **The six-term exact sequence of `lim` and `lim¹`.** For a short exact sequence of towers
`0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0`, the sequence
`lim F₁ ⟶ lim F₂ ⟶ lim F₃ ⟶ lim¹ F₁ ⟶ lim¹ F₂ ⟶ lim¹ F₃` is exact. -/
theorem towerLim_sixTerm_exact :
    (ComposableArrows.mk₅ (towerLimMap S.f) (towerLimMap S.g) hS.towerLimδ
      (towerLimOneMap S.f) (towerLimOneMap S.g)).Exact :=
  hS.towerLimSnakeInput.snake_lemma

/-- The first morphism `lim F₁ ⟶ lim F₂` of the six-term sequence is a monomorphism. -/
theorem mono_towerLimMap : Mono (towerLimMap S.f) := by
  have : Mono hS.towerLimSnakeInput.L₁.f := hS.towerProd.mono_f
  exact hS.towerLimSnakeInput.mono_L₀_f

/-- The last morphism `lim¹ F₂ ⟶ lim¹ F₃` of the six-term sequence is an epimorphism. -/
theorem epi_towerLimOneMap : Epi (towerLimOneMap S.g) := by
  have : Epi hS.towerLimSnakeInput.L₂.g := hS.towerProd.epi_g
  exact hS.towerLimSnakeInput.epi_L₃_g

/-- Exactness of `lim F₁ ⟶ lim F₂ ⟶ lim F₃`. -/
theorem towerLim_exact : S.towerLim.Exact :=
  hS.towerLimSnakeInput.L₀_exact

/-- Exactness of `lim F₂ ⟶ lim F₃ ⟶ lim¹ F₁`. -/
theorem towerLimMap_towerLimδ_exact :
    (ShortComplex.mk (towerLimMap S.g) hS.towerLimδ hS.towerLimMap_comp_towerLimδ).Exact :=
  hS.towerLimSnakeInput.L₁'_exact

/-- Exactness of `lim F₃ ⟶ lim¹ F₁ ⟶ lim¹ F₂`. -/
theorem towerLimδ_towerLimOneMap_exact :
    (ShortComplex.mk hS.towerLimδ (towerLimOneMap S.f) hS.towerLimδ_comp_towerLimOneMap).Exact :=
  hS.towerLimSnakeInput.L₂'_exact

/-- Exactness of `lim¹ F₁ ⟶ lim¹ F₂ ⟶ lim¹ F₃`. -/
theorem towerLimOne_exact : S.towerLimOne.Exact :=
  hS.towerLimSnakeInput.L₃_exact

/-- If `lim¹ F₁ = 0`, then `lim F₂ ⟶ lim F₃` is an epimorphism. -/
theorem epi_towerLimMap_of_isZero_towerLimOne (h : IsZero S.X₁.towerLimOne) :
    Epi (towerLimMap S.g) :=
  hS.towerLimMap_towerLimδ_exact.epi_f (h.eq_of_tgt _ _)

/-- If `lim¹ F₁ = 0`, then `0 ⟶ lim F₁ ⟶ lim F₂ ⟶ lim F₃ ⟶ 0` is short exact. -/
theorem towerLim_shortExact_of_isZero_towerLimOne (h : IsZero S.X₁.towerLimOne) :
    S.towerLim.ShortExact where
  exact := hS.towerLim_exact
  mono_f := hS.mono_towerLimMap
  epi_g := hS.epi_towerLimMap_of_isZero_towerLimOne h

/-- If `lim¹ F₁ = 0`, the map from a limit of `F₂` to a limit of `F₃` is an epimorphism. This is
`epi_towerLimMap_of_isZero_towerLimOne` for arbitrary limit cones. -/
theorem epi_isLimitMap_of_isZero_towerLimOne (h : IsZero S.X₁.towerLimOne) {c₂ : Cone S.X₂}
    {c₃ : Cone S.X₃} (hc₂ : IsLimit c₂) (hc₃ : IsLimit c₃) : Epi (hc₃.map c₂ S.g) := by
  have := hS.epi_towerLimMap_of_isZero_towerLimOne h
  have heq : hc₃.map c₂ S.g = (hc₂.conePointUniqueUpToIso S.X₂.isLimitTowerLimCone).hom ≫
      towerLimMap S.g ≫ (S.X₃.isLimitTowerLimCone.conePointUniqueUpToIso hc₃).hom :=
    hc₃.hom_ext fun ⟨n⟩ ↦ by
      have h₂ := hc₂.conePointUniqueUpToIso_hom_comp S.X₂.isLimitTowerLimCone (Opposite.op n)
      have h₃ := S.X₃.isLimitTowerLimCone.conePointUniqueUpToIso_hom_comp hc₃ (Opposite.op n)
      rw [IsLimit.map_π, Category.assoc, Category.assoc, h₃, ← h₂, Category.assoc]
      simp
  rw [heq]
  infer_instance

/-- If `lim¹ F₁ = 0` and `lim¹ F₃ = 0`, then `lim¹ F₂ = 0`. -/
theorem isZero_towerLimOne_of_isZero_towerLimOne_of_isZero_towerLimOne
    (h₁ : IsZero S.X₁.towerLimOne) (h₃ : IsZero S.X₃.towerLimOne) : IsZero S.X₂.towerLimOne :=
  hS.towerLimOne_exact.isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- If `lim F₃ = 0`, then `lim¹ F₁ ⟶ lim¹ F₂` is a monomorphism. -/
theorem mono_towerLimOneMap_of_isZero_towerLim (h : IsZero S.X₃.towerLim) :
    Mono (towerLimOneMap S.f) :=
  hS.towerLimδ_towerLimOneMap_exact.mono_g (h.eq_of_src _ _)

/-- If `lim F₃ = 0`, then `0 ⟶ lim¹ F₁ ⟶ lim¹ F₂ ⟶ lim¹ F₃ ⟶ 0` is short exact. -/
theorem towerLimOne_shortExact_of_isZero_towerLim (h : IsZero S.X₃.towerLim) :
    S.towerLimOne.ShortExact where
  exact := hS.towerLimOne_exact
  mono_f := hS.mono_towerLimOneMap_of_isZero_towerLim h
  epi_g := hS.epi_towerLimOneMap

/-- If `lim F₂ = 0` and `lim¹ F₂ = 0`, then the connecting morphism `lim F₃ ⟶ lim¹ F₁` is an
isomorphism. -/
theorem isIso_towerLimδ (h : IsZero S.X₂.towerLim) (h' : IsZero S.X₂.towerLimOne) :
    IsIso hS.towerLimδ := by
  rw [towerLimδ_eq_δ]
  exact hS.towerLimSnakeInput.isIso_δ h h'

end ShortExact

section Naturality

variable [CountableAB4Star C] {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (hS : S.ShortExact)
  (hS' : S'.ShortExact) (φ : S ⟶ S')

/-- A morphism of short exact sequences of towers induces a morphism of their snake inputs, given
by the induced morphisms of `lim`, of products and of `lim¹`. -/
private def ShortExact.towerLimSnakeInputMap : hS.towerLimSnakeInput ⟶ hS'.towerLimSnakeInput where
  -- The squares of `f₀` and `f₃` are stated between the objects `S.towerLim.X₁`, ..., which are
  -- `S.X₁.towerLim`, ... only after unfolding `ShortComplex.towerLim`; even after `simp only` with
  -- its `simps` lemmas, `rw` with `towerLimMap_comp` fails on those implicit objects. The squares
  -- are therefore composed as terms, from the squares of `φ` and `towerLimMap_comp`.
  f₀ := (homMk (towerLimMap φ.τ₁) (towerLimMap φ.τ₂) (towerLimMap φ.τ₃)
    ((towerLimMap_comp _ _).symm.trans
      ((congrArg towerLimMap φ.comm₁₂).trans (towerLimMap_comp _ _)))
    ((towerLimMap_comp _ _).symm.trans
      ((congrArg towerLimMap φ.comm₂₃).trans (towerLimMap_comp _ _))) : S.towerLim ⟶ S'.towerLim)
  f₁ := (towerProdFunctor C).mapShortComplex.map φ
  f₂ := (towerProdFunctor C).mapShortComplex.map φ
  f₃ := (homMk (towerLimOneMap φ.τ₁) (towerLimOneMap φ.τ₂) (towerLimOneMap φ.τ₃)
    ((towerLimOneMap_comp _ _).symm.trans
      ((congrArg towerLimOneMap φ.comm₁₂).trans (towerLimOneMap_comp _ _)))
    ((towerLimOneMap_comp _ _).symm.trans
      ((congrArg towerLimOneMap φ.comm₂₃).trans (towerLimOneMap_comp _ _))) :
      S.towerLimOne ⟶ S'.towerLimOne)
  comm₀₁ := by ext <;> exact kernel.lift_ι _ _ _
  comm₁₂ := by ext <;> exact (towerDifference_naturality _).symm
  comm₂₃ := by ext <;> exact (π_towerLimOneMap _).symm

/-- **Naturality of the connecting morphism.** For a morphism `φ` of short exact sequences of
towers, the connecting morphisms `lim F₃ ⟶ lim¹ F₁` commute with the morphisms induced by `φ`. -/
@[reassoc]
lemma ShortExact.towerLimδ_naturality :
    hS.towerLimδ ≫ towerLimOneMap φ.τ₁ = towerLimMap φ.τ₃ ≫ hS'.towerLimδ :=
  SnakeInput.naturality_δ (hS.towerLimSnakeInputMap hS' φ)

end Naturality

end SixTerm

end ShortComplex

end CategoryTheory
