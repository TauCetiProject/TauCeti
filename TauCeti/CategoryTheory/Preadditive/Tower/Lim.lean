/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import TauCeti.CategoryTheory.Preadditive.Tower.Difference
import Mathlib.Order.SuccPred.Nat
import TauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# `lim` and `lim¹` of a tower in a preadditive category

Let `F : ℕᵒᵖ ⥤ C` be a tower `F₀ ← F₁ ← ⋯` in a preadditive category whose terms have a product.
We define `lim F` and `lim¹ F` as the kernel and the cokernel of the product–difference map
`F.towerDifference = 1 - s` of `∏ₙ Fₙ`. The kernel is a limit of the tower; the cokernel agrees with
the first right derived functor of `lim` only under exactness hypotheses on countable products (see
the module docstring of `TauCeti.CategoryTheory.Preadditive.Tower.Difference`).

We prove that both constructions are functorial in morphisms of towers, that they vanish for
pro-zero towers, and that `lim¹` vanishes for a tower whose transitions are split epimorphisms
from some index on, in particular for a constant tower and for a tower whose transitions are
eventually isomorphisms. None of this uses exactness of products.

## Main declarations

* `CategoryTheory.Functor.towerLim`, `CategoryTheory.Functor.towerLimOne`: the kernel and the
  cokernel of the product–difference map.
* `CategoryTheory.Functor.towerLimCone`, `CategoryTheory.Functor.isLimitTowerLimCone`,
  `CategoryTheory.Functor.towerLimIsoLimit`: `towerLim F` with its projections is a limit of `F`.
* `CategoryTheory.Functor.towerLimMap`, `CategoryTheory.Functor.towerLimOneMap`: the morphisms
  induced by a morphism of towers, with their identity and composition laws.
* `CategoryTheory.Functor.towerLimMapIso`, `CategoryTheory.Functor.towerLimOneMapIso`: the
  isomorphisms induced by an isomorphism of towers.
* `CategoryTheory.Functor.isIso_towerLimCone_π_app`: if the transitions from index `n` on are
  isomorphisms, so is the projection `lim F ⟶ Fₙ`.
* `CategoryTheory.Functor.IsProZero.isZero_towerLim`,
  `CategoryTheory.Functor.IsProZero.isZero_towerLimOne`: pro-zero towers have `lim = lim¹ = 0`.
* `CategoryTheory.Functor.isSplitEpi_towerDifference_of_le`,
  `CategoryTheory.Functor.isZero_towerLimOne_of_isSplitEpi_of_le`: if every transition from
  index `N` on is a split epimorphism, the product–difference map is a split epimorphism and
  `lim¹` vanishes; `CategoryTheory.Functor.isSplitEpi_towerDifference` and
  `CategoryTheory.Functor.isZero_towerLimOne_of_isSplitEpi` are the case `N = 0`.
* `CategoryTheory.Functor.isZero_towerLimOne_of_isIso_of_le`: `lim¹` vanishes when the
  transitions are eventually isomorphisms.
* `CategoryTheory.Functor.IsEventuallyConstantTo.isSplitEpi_map_towerDifference`: an additive
  functor `H` that preserves the product sends the product–difference map of `F` to a split
  epimorphism when `F ⋙ H` is eventually constant.
* `CategoryTheory.Functor.towerLimComparisonIso` and
  `CategoryTheory.Functor.towerLimOneComparisonIso`: for an additive functor with invertible
  product comparison, identify the kernel and cokernel of the mapped difference with the limit
  and lim¹ of the image tower, when the respective kernels and cokernels exist.
* `CategoryTheory.Functor.towerLimConstIso`, `CategoryTheory.Functor.isZero_towerLimOne_const`:
  the constant tower on `A` has `lim ≅ A` and `lim¹ = 0`.
* `CategoryTheory.Functor.towerLimFunctor`, `CategoryTheory.Functor.towerLimOneFunctor`: `lim`
  and `lim¹` as functors `(ℕᵒᵖ ⥤ C) ⥤ C`; `CategoryTheory.Functor.constCompTowerLimFunctorIso`:
  `lim` of constant towers is the identity functor, and
  `CategoryTheory.Functor.compConstCompTowerLimFunctorIso` is its whiskering by a functor.
* `CategoryTheory.Functor.hasLimitsOfShape_nat_op`: towers have limits, and
  `CategoryTheory.Functor.towerLimFunctorIsoLim` identifies `towerLimFunctor` with `lim`.
* `CategoryTheory.Functor.isIso_towerDifference_comp_towerLimFunctor`: for a tower of towers
  `𝒯 : ℕᵒᵖ ⥤ ℕᵒᵖ ⥤ C`, if every tower `s ↦ 𝒯ₛᵣ` has invertible product–difference map, so does
  `s ↦ lim_r 𝒯ₛᵣ`.

## References

* C. A. Weibel, *An introduction to homological algebra*, §3.5.
-/

public section

noncomputable section

namespace CategoryTheory

open Limits Opposite

universe v u

namespace Functor

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Defs

variable (F : ℕᵒᵖ ⥤ C) [HasProduct fun n : ℕ ↦ F.obj (op n)]

/-- `lim F` of a tower `F`: the kernel of its product–difference map `1 - s` on `∏ₙ Fₙ`. It is a
limit of the tower (`isLimitTowerLimCone`). -/
abbrev towerLim [HasKernel F.towerDifference] : C :=
  Limits.kernel F.towerDifference

/-- `lim¹ F` of a tower `F`: the cokernel of its product–difference map `1 - s` on `∏ₙ Fₙ`. -/
abbrev towerLimOne [HasCokernel F.towerDifference] : C :=
  cokernel F.towerDifference

section Comparison

attribute [local instance] Limits.hasProduct_comp

variable {D : Type*} [Category* D] [Preadditive D] (H : C ⥤ D) [H.Additive]
  [HasProduct fun n : ℕ ↦ H.obj (F.obj (op n))]
  [IsIso (piComparison H (fun n : ℕ ↦ F.obj (op n)))]

local notation "cF" => piComparison H (fun n : ℕ ↦ F.obj (op n))

section Cokernel

variable [HasCokernel (H.map F.towerDifference)] [HasCokernel (F ⋙ H).towerDifference]

/-- An invertible product comparison for an additive functor identifies the cokernel of
the mapped tower difference with lim¹ of the image tower. -/
def towerLimOneComparisonIso :
    cokernel (H.map F.towerDifference) ≅ (F ⋙ H).towerLimOne :=
  cokernel.mapIso (H.map F.towerDifference) (F ⋙ H).towerDifference
    (asIso cF) (asIso cF) (map_towerDifference_comp_piComparison H F)

@[reassoc (attr := simp)]
lemma cokernel_π_towerLimOneComparisonIso_hom :
    cokernel.π (H.map F.towerDifference) ≫ (F.towerLimOneComparisonIso H).hom =
      cF ≫ cokernel.π (F ⋙ H).towerDifference := by
  simp [towerLimOneComparisonIso]

@[reassoc (attr := simp)]
lemma cokernel_π_towerLimOneComparisonIso_inv :
    cokernel.π (F ⋙ H).towerDifference ≫ (F.towerLimOneComparisonIso H).inv =
      CategoryTheory.inv cF ≫ cokernel.π (H.map F.towerDifference) := by
  simp [towerLimOneComparisonIso]

end Cokernel

section Kernel

variable [HasKernel (H.map F.towerDifference)] [HasKernel (F ⋙ H).towerDifference]

/-- An invertible product comparison for an additive functor identifies the kernel of
the mapped tower difference with the limit of the image tower. -/
def towerLimComparisonIso :
    Limits.kernel (H.map F.towerDifference) ≅ (F ⋙ H).towerLim :=
  kernel.mapIso (H.map F.towerDifference) (F ⋙ H).towerDifference
    (asIso cF) (asIso cF) (map_towerDifference_comp_piComparison H F)

@[reassoc (attr := simp)]
lemma towerLimComparisonIso_hom_kernel_ι :
    (F.towerLimComparisonIso H).hom ≫ kernel.ι (F ⋙ H).towerDifference =
      kernel.ι (H.map F.towerDifference) ≫ cF := by
  simp [towerLimComparisonIso]

@[reassoc (attr := simp)]
lemma towerLimComparisonIso_inv_kernel_ι :
    (F.towerLimComparisonIso H).inv ≫ kernel.ι (H.map F.towerDifference) =
      kernel.ι (F ⋙ H).towerDifference ≫ CategoryTheory.inv cF := by
  simp [towerLimComparisonIso]

end Kernel

end Comparison

variable [HasKernel F.towerDifference]

/-- The cone over a tower with vertex `towerLim F`, whose projections are the components of the
inclusion `towerLim F ⟶ ∏ₙ Fₙ`. -/
abbrev towerLimCone : Cone F :=
  coneOfTowerDifference (kernel.ι F.towerDifference) (kernel.condition _)

/-- `towerLim F`, with its projections, is a limit of the tower `F`. -/
def isLimitTowerLimCone : IsLimit F.towerLimCone :=
  isLimitConeOfTowerDifference (c := KernelFork.ofι (kernel.ι _) (kernel.condition _))
    (kernelIsKernel F.towerDifference)

/-- If the transitions `F_{m+1} ⟶ F_m` of a tower are isomorphisms for `m ≥ n`, the projection
`lim F ⟶ Fₙ` is an isomorphism. -/
theorem isIso_towerLimCone_π_app (n : ℕ)
    (h : ∀ m, n ≤ m → IsIso (F.map (homOfLE (Nat.le_succ m)).op)) :
    IsIso (F.towerLimCone.π.app (op n)) :=
  (isEventuallyConstantTo_of_isIso_map_succ (F := F) (m := n) fun m hm ↦ h m hm).isIso_π_of_isLimit
    F.isLimitTowerLimCone

/-- `towerLim F` is isomorphic to the categorical limit of the tower. -/
def towerLimIsoLimit [HasLimit F] : F.towerLim ≅ limit F :=
  F.isLimitTowerLimCone.conePointUniqueUpToIso (limit.isLimit F)

@[reassoc (attr := simp)]
lemma towerLimIsoLimit_hom_π [HasLimit F] (n : ℕ) :
    F.towerLimIsoLimit.hom ≫ limit.π F (op n) = kernel.ι F.towerDifference ≫ Pi.π _ n :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (op n)

@[reassoc (attr := simp)]
lemma towerLimIsoLimit_inv_ι_π [HasLimit F] (n : ℕ) :
    F.towerLimIsoLimit.inv ≫ kernel.ι F.towerDifference ≫ Pi.π _ n = limit.π F (op n) :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ (op n)

end Defs

section Map

variable {F G H : ℕᵒᵖ ⥤ C} [HasProduct fun n : ℕ ↦ F.obj (op n)]
  [HasProduct fun n : ℕ ↦ G.obj (op n)] [HasProduct fun n : ℕ ↦ H.obj (op n)]

/-- The morphism `lim F ⟶ lim G` induced by a morphism of towers. -/
abbrev towerLimMap [HasKernel F.towerDifference] [HasKernel G.towerDifference] (α : F ⟶ G) :
    F.towerLim ⟶ G.towerLim :=
  kernel.map _ _ (Limits.Pi.map fun n ↦ α.app (op n))
    (Limits.Pi.map fun n ↦ α.app (op n))
    (towerDifference_naturality α)

/-- The morphism `lim¹ F ⟶ lim¹ G` induced by a morphism of towers. -/
abbrev towerLimOneMap [HasCokernel F.towerDifference] [HasCokernel G.towerDifference]
    (α : F ⟶ G) : F.towerLimOne ⟶ G.towerLimOne :=
  cokernel.map _ _ (Limits.Pi.map fun n ↦ α.app (op n))
    (Limits.Pi.map fun n ↦ α.app (op n))
    (towerDifference_naturality α).symm

@[simp]
lemma towerLimMap_id [HasKernel F.towerDifference] : towerLimMap (𝟙 F) = 𝟙 _ := by
  ext
  simp [towerLimMap]

@[simp]
lemma towerLimOneMap_id [HasCokernel F.towerDifference] : towerLimOneMap (𝟙 F) = 𝟙 _ := by
  ext
  simp [towerLimOneMap]

@[reassoc]
lemma towerLimMap_comp [HasKernel F.towerDifference] [HasKernel G.towerDifference]
    [HasKernel H.towerDifference] (α : F ⟶ G) (β : G ⟶ H) :
    towerLimMap (α ≫ β) = towerLimMap α ≫ towerLimMap β := by
  ext
  simp [towerLimMap]

@[reassoc]
lemma towerLimOneMap_comp [HasCokernel F.towerDifference] [HasCokernel G.towerDifference]
    [HasCokernel H.towerDifference] (α : F ⟶ G) (β : G ⟶ H) :
    towerLimOneMap (α ≫ β) = towerLimOneMap α ≫ towerLimOneMap β := by
  ext
  simp [towerLimOneMap, ← Limits.Pi.map_comp_map]

@[simp]
lemma towerLimMap_zero [HasKernel F.towerDifference] [HasKernel G.towerDifference] :
    towerLimMap (0 : F ⟶ G) = 0 := by
  ext
  simp [towerLimMap]

@[simp]
lemma towerLimOneMap_zero [HasCokernel F.towerDifference] [HasCokernel G.towerDifference] :
    towerLimOneMap (0 : F ⟶ G) = 0 := by
  have : (Limits.Pi.map fun n ↦ (0 : F.obj (op n) ⟶ G.obj (op n))) = 0 :=
    Pi.hom_ext _ _ fun n ↦ by simp
  ext
  simp [towerLimOneMap, this]

/-- A vanishing composite of morphisms of towers induces a vanishing composite on `lim`. -/
lemma towerLimMap_comp_eq_zero [HasKernel F.towerDifference] [HasKernel G.towerDifference]
    [HasKernel H.towerDifference] {α : F ⟶ G} {β : G ⟶ H} (h : α ≫ β = 0) :
    towerLimMap α ≫ towerLimMap β = 0 := by
  rw [← towerLimMap_comp, h, towerLimMap_zero]

/-- A vanishing composite of morphisms of towers induces a vanishing composite on `lim¹`. -/
lemma towerLimOneMap_comp_eq_zero [HasCokernel F.towerDifference] [HasCokernel G.towerDifference]
    [HasCokernel H.towerDifference] {α : F ⟶ G} {β : G ⟶ H} (h : α ≫ β = 0) :
    towerLimOneMap α ≫ towerLimOneMap β = 0 := by
  rw [← towerLimOneMap_comp, h, towerLimOneMap_zero]

/-- The morphism induced on `lim` is the morphism of limits of the towers. -/
@[reassoc]
lemma towerLimMap_ι_π [HasKernel F.towerDifference] [HasKernel G.towerDifference] (α : F ⟶ G)
    (n : ℕ) :
    towerLimMap α ≫ kernel.ι G.towerDifference ≫ Pi.π _ n =
      kernel.ι F.towerDifference ≫ Pi.π _ n ≫ α.app (op n) := by
  simp [towerLimMap]

/-- A levelwise monomorphism of towers induces a monomorphism on `lim`. -/
instance mono_towerLimMap [HasKernel F.towerDifference] [HasKernel G.towerDifference]
    (α : F ⟶ G) [∀ n : ℕ, Mono (α.app (op n))] : Mono (towerLimMap α) :=
  mono_of_mono_fac (kernel.lift_ι _ _ _)

/-- The morphism induced on `lim¹` is induced by the morphism of products of the terms. -/
@[reassoc]
lemma π_towerLimOneMap [HasCokernel F.towerDifference] [HasCokernel G.towerDifference]
    (α : F ⟶ G) :
    cokernel.π F.towerDifference ≫ towerLimOneMap α =
      Limits.Pi.map (fun n ↦ α.app (op n)) ≫ cokernel.π G.towerDifference := by
  simp [towerLimOneMap]

/-- The morphism induced on `lim` by an integer multiple of a morphism of towers is that multiple
of the induced morphism. -/
@[simp]
lemma towerLimMap_zsmul [HasKernel F.towerDifference] [HasKernel G.towerDifference]
    (k : ℤ) (α : F ⟶ G) : towerLimMap (k • α) = k • towerLimMap α := by
  ext
  simp [towerLimMap]

/-- The morphism induced on `lim¹` by an integer multiple of a morphism of towers is that multiple
of the induced morphism. -/
@[simp]
lemma towerLimOneMap_zsmul [HasCokernel F.towerDifference] [HasCokernel G.towerDifference]
    (k : ℤ) (α : F ⟶ G) : towerLimOneMap (k • α) = k • towerLimOneMap α := by
  refine coequalizer.hom_ext ?_
  rw [π_towerLimOneMap, Preadditive.comp_zsmul, π_towerLimOneMap, ← Preadditive.zsmul_comp]
  congr 1
  ext n
  simp

/-- The isomorphism `lim F ≅ lim G` induced by an isomorphism of towers. -/
@[expose, simps]
def towerLimMapIso [HasKernel F.towerDifference] [HasKernel G.towerDifference] (e : F ≅ G) :
    F.towerLim ≅ G.towerLim where
  hom := towerLimMap e.hom
  inv := towerLimMap e.inv
  hom_inv_id := by rw [← towerLimMap_comp, e.hom_inv_id, towerLimMap_id]
  inv_hom_id := by rw [← towerLimMap_comp, e.inv_hom_id, towerLimMap_id]

/-- The isomorphism `lim¹ F ≅ lim¹ G` induced by an isomorphism of towers. -/
@[expose, simps]
def towerLimOneMapIso [HasCokernel F.towerDifference] [HasCokernel G.towerDifference]
    (e : F ≅ G) : F.towerLimOne ≅ G.towerLimOne where
  hom := towerLimOneMap e.hom
  inv := towerLimOneMap e.inv
  hom_inv_id := by rw [← towerLimOneMap_comp, e.hom_inv_id, towerLimOneMap_id]
  inv_hom_id := by rw [← towerLimOneMap_comp, e.inv_hom_id, towerLimOneMap_id]

end Map

section ProZero

variable {F : ℕᵒᵖ ⥤ C} [HasProduct fun n : ℕ ↦ F.obj (op n)]

/-- A pro-zero tower has `lim F = 0`. -/
theorem IsProZero.isZero_towerLim (hF : F.IsProZero) [HasKernel F.towerDifference] :
    IsZero F.towerLim := by
  have := hF.isIso_towerDifference
  exact isZero_kernel_of_mono _

/-- A pro-zero tower has `lim¹ F = 0`. -/
theorem IsProZero.isZero_towerLimOne (hF : F.IsProZero) [HasCokernel F.towerDifference] :
    IsZero F.towerLimOne := by
  have := hF.isIso_towerDifference
  exact isZero_cokernel_of_epi _

end ProZero

section SplitEpi

variable {F : ℕᵒᵖ ⥤ C} [HasProduct fun n : ℕ ↦ F.obj (op n)]

/-- **Eventually split towers.** If every transition `Fₙ₊₁ ⟶ Fₙ` with `n ≥ N` has a section,
the product–difference map of the tower is a split epimorphism. -/
theorem isSplitEpi_towerDifference_of_le (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1))))
    (ht : ∀ n (h : N ≤ n), t n h ≫ F.map (homOfLE (Nat.le_add_right n 1)).op = 𝟙 _) :
    IsSplitEpi F.towerDifference := by
  -- Lift all maps to the terms from N onwards and apply the result to the identity.
  obtain ⟨x, -, hx⟩ := F.exists_comp_towerDifference_eq N
    (fun r hr v ↦ ⟨v ≫ t r hr, by simp [ht r hr]⟩) 0 (𝟙 _)
  exact ⟨⟨x, hx⟩⟩

/-- If every transition `Fₙ₊₁ ⟶ Fₙ` of a tower has a section, the product–difference map is a
split epimorphism: given `y`, the family `x₀ = 0`, `xₙ₊₁ = t (xₙ - yₙ)` has `(1 - s) x = y`. -/
theorem isSplitEpi_towerDifference (t : ∀ n : ℕ, F.obj (op n) ⟶ F.obj (op (n + 1)))
    (ht : ∀ n, t n ≫ F.map (homOfLE (Nat.le_add_right n 1)).op = 𝟙 _) :
    IsSplitEpi F.towerDifference :=
  isSplitEpi_towerDifference_of_le 0 (fun n _ ↦ t n) fun n _ ↦ ht n

/-- If the transitions are split epimorphisms from `N` onwards, so is the tower difference. -/
theorem isSplitEpi_towerDifference_of_isSplitEpi_of_le (N : ℕ)
    (h : ∀ n, N ≤ n → IsSplitEpi (F.map (homOfLE (Nat.le_add_right n 1)).op)) :
    IsSplitEpi F.towerDifference := by
  exact isSplitEpi_towerDifference_of_le N
    (fun n hn ↦ have := h n hn; section_ (F.map (homOfLE (Nat.le_add_right n 1)).op))
    fun n hn ↦ by
      have := h n hn
      exact IsSplitEpi.id _

/-- If the transitions `Fₙ₊₁ ⟶ Fₙ` are split epimorphisms for all `n ≥ N`, then `lim¹ F = 0`. -/
theorem isZero_towerLimOne_of_isSplitEpi_of_le [HasCokernel F.towerDifference] (N : ℕ)
    (h : ∀ n, N ≤ n → IsSplitEpi (F.map (homOfLE (Nat.le_add_right n 1)).op)) :
    IsZero F.towerLimOne := by
  have := isSplitEpi_towerDifference_of_isSplitEpi_of_le N h
  exact isZero_cokernel_of_epi _

/-- If every transition of a tower is a split epimorphism, then `lim¹ F = 0`. -/
theorem isZero_towerLimOne_of_isSplitEpi [HasCokernel F.towerDifference]
    (h : ∀ n, IsSplitEpi (F.map (homOfLE (Nat.le_add_right n 1)).op)) : IsZero F.towerLimOne :=
  isZero_towerLimOne_of_isSplitEpi_of_le 0 fun n _ ↦ h n

/-- If the transitions `Fₙ₊₁ ⟶ Fₙ` are isomorphisms for all `n ≥ N`, then `lim¹ F = 0`. -/
theorem isZero_towerLimOne_of_isIso_of_le [HasCokernel F.towerDifference] (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_add_right n 1)).op)) :
    IsZero F.towerLimOne :=
  isZero_towerLimOne_of_isSplitEpi_of_le N fun n hn ↦ have := h n hn; inferInstance

omit [HasProduct fun n : ℕ ↦ F.obj (op n)] in
/-- Let `H` be an additive functor that preserves the product of the terms of a tower `F`. If the
transitions of `F ⋙ H` are split epimorphisms from `N` on, then `H` sends the
product–difference map of `F` to a split
epimorphism. -/
theorem isSplitEpi_map_towerDifference_of_isSplitEpi_of_le {D : Type*} [Category* D]
    [Preadditive D] {H : C ⥤ D} [H.Additive] [HasProduct fun n : ℕ ↦ F.obj (op n)]
    [PreservesLimit (Discrete.functor fun n : ℕ ↦ F.obj (op n)) H] (N : ℕ)
    (h : ∀ n, N ≤ n → IsSplitEpi ((F ⋙ H).map (homOfLE (Nat.le_add_right n 1)).op)) :
    IsSplitEpi (H.map F.towerDifference) := by
  have : HasProduct fun n : ℕ ↦ H.obj (F.obj (op n)) :=
    HasLimit.mk ⟨_, isLimitOfHasProductOfPreservesLimit H fun n : ℕ ↦ F.obj (op n)⟩
  have : HasProduct fun n : ℕ ↦ (F ⋙ H).obj (op n) :=
    inferInstanceAs (HasProduct fun n : ℕ ↦ H.obj (F.obj (op n)))
  have : IsSplitEpi (F ⋙ H).towerDifference :=
    isSplitEpi_towerDifference_of_isSplitEpi_of_le (F := F ⋙ H) N h
  rw [(IsIso.eq_comp_inv _).2 (map_towerDifference_comp_piComparison H F)]
  infer_instance

omit [HasProduct fun n : ℕ ↦ F.obj (op n)] in
/-- Let `H` be an additive functor that preserves the product of the terms of a tower `F`. If the
tower `F ⋙ H` is eventually constant, then `H` sends the product–difference map of `F` to a split
epimorphism. -/
theorem IsEventuallyConstantTo.isSplitEpi_map_towerDifference {D : Type*} [Category* D]
    [Preadditive D] {H : C ⥤ D} [H.Additive] [HasProduct fun n : ℕ ↦ F.obj (op n)]
    [PreservesLimit (Discrete.functor fun n : ℕ ↦ F.obj (op n)) H] {N : ℕ}
    (hF : (F ⋙ H).IsEventuallyConstantTo (op N)) : IsSplitEpi (H.map F.towerDifference) := by
  exact isSplitEpi_map_towerDifference_of_isSplitEpi_of_le N fun n hn ↦ by
    have := hF.isIso_map (homOfLE (Nat.le_add_right n 1)).op (homOfLE hn).op
    infer_instance

end SplitEpi

section Const

variable (A : C) [HasProduct fun n : ℕ ↦ ((Functor.const ℕᵒᵖ).obj A).obj (op n)]

/-- The constant tower on `A` has `lim ≅ A`. -/
def towerLimConstIso [HasKernel ((Functor.const ℕᵒᵖ).obj A).towerDifference] :
    ((Functor.const ℕᵒᵖ).obj A).towerLim ≅ A :=
  haveI : IsConnected ℕᵒᵖ := IsCofiltered.isConnected _
  ((Functor.const ℕᵒᵖ).obj A).isLimitTowerLimCone.conePointUniqueUpToIso (isLimitConstCone _ A)

/-- The isomorphism `lim ≅ A` for the constant tower on `A` is the projection to any term. -/
@[reassoc]
lemma towerLimConstIso_hom [HasKernel ((Functor.const ℕᵒᵖ).obj A).towerDifference] (n : ℕ) :
    (towerLimConstIso A).hom = kernel.ι _ ≫ Pi.π _ n := by
  have : IsConnected ℕᵒᵖ := IsCofiltered.isConnected _
  exact (Category.comp_id _).symm.trans
    (IsLimit.conePointUniqueUpToIso_hom_comp _ (isLimitConstCone _ A) (op n))

/-- The inverse of the isomorphism `lim ≅ A` for the constant tower on `A` is a section of every
projection. -/
@[reassoc]
lemma towerLimConstIso_inv_ι_π [HasKernel ((Functor.const ℕᵒᵖ).obj A).towerDifference] (n : ℕ) :
    (towerLimConstIso A).inv ≫ kernel.ι _ ≫ Pi.π _ n = 𝟙 A := by
  have : IsConnected ℕᵒᵖ := IsCofiltered.isConnected _
  exact IsLimit.conePointUniqueUpToIso_inv_comp _ (isLimitConstCone _ A) (op n)

/-- The constant tower on `A` has `lim¹ = 0`: its transitions are identities. -/
theorem isZero_towerLimOne_const [HasCokernel ((Functor.const ℕᵒᵖ).obj A).towerDifference] :
    IsZero ((Functor.const ℕᵒᵖ).obj A).towerLimOne :=
  isZero_towerLimOne_of_isSplitEpi fun _ ↦ by
    dsimp
    infer_instance

end Const

section Functor

variable (C) [HasProductsOfShape ℕ C]

/-- `lim` of towers, as a functor `(ℕᵒᵖ ⥤ C) ⥤ C`. Like `towerLim` and `towerLimMap` it is
reducible, so that its values are kernels of product–difference maps for unification. -/
@[simps]
abbrev towerLimFunctor [HasKernels C] : (ℕᵒᵖ ⥤ C) ⥤ C where
  obj F := F.towerLim
  map α := towerLimMap α
  map_id _ := towerLimMap_id
  map_comp := towerLimMap_comp

/-- `lim¹` of towers, as a functor `(ℕᵒᵖ ⥤ C) ⥤ C`, reducible like `towerLimFunctor`. -/
@[simps]
abbrev towerLimOneFunctor [HasCokernels C] : (ℕᵒᵖ ⥤ C) ⥤ C where
  obj F := F.towerLimOne
  map α := towerLimOneMap α
  map_id _ := towerLimOneMap_id
  map_comp := towerLimOneMap_comp

/-- A preadditive category with countable products and kernels has limits of towers, namely the
kernels of the product–difference maps. -/
theorem hasLimitsOfShape_nat_op [HasKernels C] : HasLimitsOfShape ℕᵒᵖ C where
  has_limit F := ⟨⟨⟨_, F.isLimitTowerLimCone⟩⟩⟩

/-- The functor `towerLimFunctor` is the categorical limit functor of towers, through
`towerLimIsoLimit`. -/
def towerLimFunctorIsoLim [HasKernels C] [HasLimitsOfShape ℕᵒᵖ C] :
    towerLimFunctor C ≅ (lim : (ℕᵒᵖ ⥤ C) ⥤ C) :=
  NatIso.ofComponents (fun F ↦ F.towerLimIsoLimit) fun α ↦ limit.hom_ext fun ⟨n⟩ ↦ by
    simp [towerLimIsoLimit_hom_π_assoc]

@[simp]
lemma towerLimFunctorIsoLim_hom_app [HasKernels C] [HasLimitsOfShape ℕᵒᵖ C] (F : ℕᵒᵖ ⥤ C) :
    (towerLimFunctorIsoLim C).hom.app F = F.towerLimIsoLimit.hom :=
  (rfl)

@[simp]
lemma towerLimFunctorIsoLim_inv_app [HasKernels C] [HasLimitsOfShape ℕᵒᵖ C] (F : ℕᵒᵖ ⥤ C) :
    (towerLimFunctorIsoLim C).inv.app F = F.towerLimIsoLimit.inv :=
  (rfl)

variable {C} in
/-- The isomorphisms `towerLimConstIso` are natural. -/
@[reassoc]
lemma towerLimMap_const_map_comp_towerLimConstIso_hom [HasKernels C] {A B : C} (f : A ⟶ B) :
    towerLimMap ((Functor.const ℕᵒᵖ).map f) ≫ (towerLimConstIso B).hom =
      (towerLimConstIso A).hom ≫ f := by
  rw [towerLimConstIso_hom B 0, towerLimMap_ι_π, towerLimConstIso_hom A 0, Category.assoc,
    Functor.const_map_app]

/-- `lim` of constant towers is the identity functor: the isomorphisms `towerLimConstIso` are
natural. -/
def constCompTowerLimFunctorIso [HasKernels C] : Functor.const ℕᵒᵖ ⋙ towerLimFunctor C ≅ 𝟭 C :=
  NatIso.ofComponents (fun A ↦ towerLimConstIso A) fun f ↦
    towerLimMap_const_map_comp_towerLimConstIso_hom f

@[simp]
lemma constCompTowerLimFunctorIso_hom_app [HasKernels C] (A : C) :
    (constCompTowerLimFunctorIso C).hom.app A = (towerLimConstIso A).hom :=
  (rfl)

@[simp]
lemma constCompTowerLimFunctorIso_inv_app [HasKernels C] (A : C) :
    (constCompTowerLimFunctorIso C).inv.app A = (towerLimConstIso A).inv :=
  (rfl)

variable {C} in
/-- For a functor `F : D ⥤ C`, the functor `d ↦ lim_r F(d)` of limits of the constant towers is
isomorphic to `F`, by the isomorphisms `towerLimConstIso`. -/
def compConstCompTowerLimFunctorIso [HasKernels C] {D : Type*} [Category* D] (F : D ⥤ C) :
    (F ⋙ Functor.const ℕᵒᵖ) ⋙ towerLimFunctor C ≅ F :=
  Functor.associator _ _ _ ≪≫ isoWhiskerLeft F (constCompTowerLimFunctorIso C) ≪≫ F.rightUnitor

variable {C} in
@[simp]
lemma compConstCompTowerLimFunctorIso_hom_app [HasKernels C] {D : Type*} [Category* D]
    (F : D ⥤ C) (d : D) :
    (compConstCompTowerLimFunctorIso F).hom.app d = (towerLimConstIso (F.obj d)).hom := by
  simp [compConstCompTowerLimFunctorIso]

variable {C} in
@[simp]
lemma compConstCompTowerLimFunctorIso_inv_app [HasKernels C] {D : Type*} [Category* D]
    (F : D ⥤ C) (d : D) :
    (compConstCompTowerLimFunctorIso F).inv.app d = (towerLimConstIso (F.obj d)).inv := by
  simp [compConstCompTowerLimFunctorIso]

end Functor

section Iterated

/-! ### Towers of towers

A functor `𝒯 : ℕᵒᵖ ⥤ ℕᵒᵖ ⥤ C` is a tower, indexed by `s`, of towers `r ↦ 𝒯ₛᵣ`. Applying `lim` to
the inner towers gives the tower `s ↦ lim_r 𝒯ₛᵣ`, which is `𝒯 ⋙ towerLimFunctor C`. If for every
`r` the tower `s ↦ 𝒯ₛᵣ` has invertible product–difference map, so does `s ↦ lim_r 𝒯ₛᵣ`: on
`∏ₛ lim_r 𝒯ₛᵣ ⊆ ∏ₛ ∏ᵣ 𝒯ₛᵣ` the inverse is computed separately in each inner index `r`. -/

variable [HasProductsOfShape ℕ C] [HasKernels C] (𝒯 : ℕᵒᵖ ⥤ ℕᵒᵖ ⥤ C)

/-- The morphism `∏ₛ lim_r 𝒯ₛᵣ ⟶ ∏ₛ 𝒯ₛᵣ` given by the projections of the `lim_r 𝒯ₛᵣ` to their
`r`-th terms. -/
private def towerLimProdProj (r : ℕ) :
    (∏ᶜ fun s : ℕ ↦ (𝒯 ⋙ towerLimFunctor C).obj (op s)) ⟶
      ∏ᶜ fun s : ℕ ↦ (𝒯.obj (op s)).obj (op r) :=
  Limits.Pi.map fun s ↦ kernel.ι (𝒯.obj (op s)).towerDifference ≫ Pi.π _ r

@[reassoc (attr := simp)]
private lemma towerLimProdProj_π (r s : ℕ) :
    towerLimProdProj 𝒯 r ≫ Pi.π _ s =
          (Pi.π (fun s : ℕ ↦ (𝒯 ⋙ towerLimFunctor C).obj (op s)) s ≫
        kernel.ι (𝒯.obj (op s)).towerDifference ≫ Pi.π _ r :) :=
  Limits.Pi.map_π _ _

-- The next two lemmas are `towerDifference_π` for the towers `s ↦ 𝒯ₛᵣ` and `s ↦ lim_r 𝒯ₛᵣ`, with
-- the products written in `simp` normal form, where `towerDifference_π` itself does not apply.
omit [HasKernels C] in
@[reassoc]
private lemma towerDifference_flip_π (r s : ℕ) :
    (𝒯.flip.obj (op r)).towerDifference ≫ Pi.π (fun s ↦ (𝒯.obj (op s)).obj (op r)) s =
      Pi.π _ s - Pi.π _ (s + 1) ≫ (𝒯.map (homOfLE (Nat.le_add_right s 1)).op).app (op r) :=
  towerDifference_π _ s

@[reassoc]
private lemma towerDifference_comp_towerLimFunctor_π (s : ℕ) :
    (𝒯 ⋙ towerLimFunctor C).towerDifference ≫ Pi.π (fun s ↦ (𝒯.obj (op s)).towerLim) s =
      Pi.π _ s - Pi.π _ (s + 1) ≫ towerLimMap (𝒯.map (homOfLE (Nat.le_add_right s 1)).op) :=
  towerDifference_π _ s

/-- The product–difference maps of `s ↦ lim_r 𝒯ₛᵣ` and of `s ↦ 𝒯ₛᵣ` are intertwined by the
projections to the `r`-th terms. -/
private lemma towerDifference_comp_towerLimProdProj (r : ℕ) :
    (𝒯 ⋙ towerLimFunctor C).towerDifference ≫ towerLimProdProj 𝒯 r =
      towerLimProdProj 𝒯 r ≫ (𝒯.flip.obj (op r)).towerDifference := by
  refine Pi.hom_ext _ _ fun s ↦ ?_
  simp [towerLimProdProj, towerDifference_flip_π, towerDifference_comp_towerLimFunctor_π_assoc,
    Preadditive.sub_comp]

/-- Morphisms into `∏ₛ lim_r 𝒯ₛᵣ` are determined by their projections to the `r`-th terms. -/
private lemma towerLimProdProj_hom_ext {X : C}
    {f g : X ⟶ ∏ᶜ fun s : ℕ ↦ (𝒯 ⋙ towerLimFunctor C).obj (op s)}
    (h : ∀ r, f ≫ towerLimProdProj 𝒯 r = g ≫ towerLimProdProj 𝒯 r) : f = g := by
  refine Pi.hom_ext _ _ fun s ↦ ?_
  refine (cancel_mono (kernel.ι (𝒯.obj (op s)).towerDifference)).1 (Pi.hom_ext _ _ fun r ↦ ?_)
  have := h r =≫ Pi.π _ s
  simp only [towerLimProdProj, Category.assoc, Limits.Pi.map_π] at this
  simpa using this

variable {𝒯} (h : ∀ r, IsIso (𝒯.flip.obj (op r)).towerDifference)
include h

/-- In each inner index `r`, the inverses of the product–difference maps of the towers `s ↦ 𝒯ₛᵣ`
give, at `s`, a morphism `∏ₛ lim_r 𝒯ₛᵣ ⟶ ∏ᵣ 𝒯ₛᵣ` landing in `lim_r 𝒯ₛᵣ`. -/
private lemma towerLimProdInv_comp_towerDifference (s : ℕ) :
    (Pi.lift (f := fun r ↦ (𝒯.obj (op s)).obj (op r)) fun r ↦ towerLimProdProj 𝒯 r ≫
      CategoryTheory.inv (𝒯.flip.obj (op r)).towerDifference ≫ Pi.π _ s) ≫
        (𝒯.obj (op s)).towerDifference = 0 := by
  refine ((𝒯.obj (op s)).comp_towerDifference_eq_zero_iff _).2 fun r ↦ ?_
  -- The inverses of the product–difference maps are natural in `r`, and the projections
  -- of `∏ₛ lim_r 𝒯ₛᵣ` to consecutive terms are compatible.
  have hn := towerDifference_naturality (𝒯.flip.map (homOfLE (Nat.le_add_right r 1)).op)
  have hinv : CategoryTheory.inv (𝒯.flip.obj (op (r + 1))).towerDifference ≫
      Limits.Pi.map (fun s ↦ (𝒯.flip.map (homOfLE (Nat.le_add_right r 1)).op).app (op s)) =
      Limits.Pi.map (fun s ↦ (𝒯.flip.map (homOfLE (Nat.le_add_right r 1)).op).app (op s)) ≫
        CategoryTheory.inv (𝒯.flip.obj (op r)).towerDifference := by
    rw [IsIso.eq_comp_inv, Category.assoc, ← hn, IsIso.inv_hom_id_assoc]
  have hproj : towerLimProdProj 𝒯 (r + 1) ≫
      Limits.Pi.map (fun s ↦ (𝒯.flip.map (homOfLE (Nat.le_add_right r 1)).op).app (op s)) =
      towerLimProdProj 𝒯 r := Pi.hom_ext _ _ fun s ↦ by
    simpa [towerLimProdProj] using Pi.π _ s ≫=
      ((𝒯.obj (op s)).comp_towerDifference_eq_zero_iff _).1 (kernel.condition _) r
  have := towerLimProdProj 𝒯 (r + 1) ≫= hinv =≫ Pi.π _ s
  simp only [Category.assoc, Limits.Pi.map_π, flip_map_app] at this hproj
  simp only [Pi.lift_comp_π_assoc, Pi.lift_comp_π, Category.assoc, this, reassoc_of% hproj]

/-- The candidate inverse of the product–difference map of `s ↦ lim_r 𝒯ₛᵣ`: in each inner index
`r` it is the inverse of the product–difference map of `s ↦ 𝒯ₛᵣ`. -/
private def towerLimProdInv :
    (∏ᶜ fun s : ℕ ↦ (𝒯 ⋙ towerLimFunctor C).obj (op s)) ⟶
      ∏ᶜ fun s : ℕ ↦ (𝒯 ⋙ towerLimFunctor C).obj (op s) :=
  Pi.lift fun s ↦ kernel.lift _ _ (towerLimProdInv_comp_towerDifference h s)

private lemma towerLimProdInv_comp_towerLimProdProj (r : ℕ) :
    towerLimProdInv h ≫ towerLimProdProj 𝒯 r =
      towerLimProdProj 𝒯 r ≫ CategoryTheory.inv (𝒯.flip.obj (op r)).towerDifference :=
  Pi.hom_ext _ _ fun s ↦ by simp [towerLimProdInv]

/-- **Towers of towers.** If for every `r` the tower `s ↦ 𝒯ₛᵣ` has invertible product–difference
map, so does the tower `s ↦ lim_r 𝒯ₛᵣ`. In particular both its `lim` and its `lim¹` vanish
(`CategoryTheory.Limits.isZero_kernel_of_mono`, `CategoryTheory.Limits.isZero_cokernel_of_epi`). -/
theorem isIso_towerDifference_comp_towerLimFunctor :
    IsIso (𝒯 ⋙ towerLimFunctor C).towerDifference :=
  ⟨towerLimProdInv h,
    towerLimProdProj_hom_ext 𝒯 fun r ↦ by
      rw [Category.assoc, towerLimProdInv_comp_towerLimProdProj,
        reassoc_of% towerDifference_comp_towerLimProdProj, IsIso.hom_inv_id, Category.comp_id,
        Category.id_comp],
    towerLimProdProj_hom_ext 𝒯 fun r ↦ by
      rw [Category.assoc, towerDifference_comp_towerLimProdProj,
        reassoc_of% towerLimProdInv_comp_towerLimProdProj, IsIso.inv_hom_id, Category.comp_id,
        Category.id_comp]⟩

end Iterated

end Functor

end CategoryTheory
