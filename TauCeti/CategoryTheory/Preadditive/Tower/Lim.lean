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
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.CategoryTheory.Functor.InverseSystem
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
* `CategoryTheory.Functor.towerLimConstIso`, `CategoryTheory.Functor.isZero_towerLimOne_const`:
  the constant tower on `A` has `lim ≅ A` and `lim¹ = 0`.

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

/-- Given sections `t n` of the transitions for `n ≥ N`, the part of a section of the
product–difference map above `N`: `0` up to `N`, and
`eventualComponent (n + 1) = (eventualComponent n - πₙ) ≫ t n` from `N` on. -/
private def eventualComponent (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1)))) :
    ∀ n : ℕ, (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ F.obj (op n)
  | 0 => 0
  | n + 1 => if h : N ≤ n then (eventualComponent N t n - Pi.π _ n) ≫ t n h else 0

private lemma eventualComponent_eq_zero (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1)))) :
    ∀ n, n ≤ N → eventualComponent N t n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp [eventualComponent, show ¬N ≤ n by lia]

/-- The components of a section of the product–difference map. -/
private def splitComponent (N : ℕ) (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1))))
    (n : ℕ) : (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ F.obj (op n) :=
  eventualComponent N t n +
    ∑ j ∈ Finset.Ico n N, if h : n ≤ j then Pi.π _ j ≫ F.map (homOfLE h).op else 0

/-- From `N` on, the components follow the recursion `σ (n + 1) = (σ n - πₙ) ≫ t n`. -/
private lemma splitComponent_succ_of_le (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1)))) {n : ℕ} (hn : N ≤ n) :
    splitComponent N t (n + 1) = (splitComponent N t n - Pi.π _ n) ≫ t n hn := by
  simp [splitComponent, eventualComponent, hn, Finset.Ico_eq_empty_of_le, show N ≤ n + 1 by lia]

/-- Below `N`, the components follow the recursion `σ n = πₙ + σ (n + 1) ≫ (Fₙ₊₁ ⟶ Fₙ)`. -/
private lemma splitComponent_of_lt (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1)))) {n : ℕ} (hn : n < N) :
    splitComponent N t n =
      Pi.π _ n + splitComponent N t (n + 1) ≫ F.map (homOfLE (Nat.le_add_right n 1)).op := by
  simp only [splitComponent, eventualComponent_eq_zero N t n hn.le,
    eventualComponent_eq_zero N t (n + 1) hn, zero_add, Finset.sum_eq_sum_Ico_succ_bot hn,
    le_refl, ↓reduceDIte, homOfLE_refl, op_id, F.map_id, Category.comp_id, Preadditive.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : n + 1 ≤ j := (Finset.mem_Ico.1 hj).1
  simp [hj', show n ≤ j by lia, F.map_homOfLE_op_comp_map_homOfLE_op]

/-- **Eventually split towers.** If every transition `Fₙ₊₁ ⟶ Fₙ` with `n ≥ N` has a section,
the product–difference map of the tower is a split epimorphism. Given `y`, a preimage `x` is
`xₙ = Σ_{n ≤ j < N} yⱼ` (pushed to `Fₙ`) below `N`, and `x_N = 0`, `xₙ₊₁ = t (xₙ - yₙ)` from `N`
on. -/
theorem isSplitEpi_towerDifference_of_le (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1))))
    (ht : ∀ n (h : N ≤ n), t n h ≫ F.map (homOfLE (Nat.le_add_right n 1)).op = 𝟙 _) :
    IsSplitEpi F.towerDifference := by
  refine ⟨⟨Pi.lift (splitComponent N t), Pi.hom_ext _ _ fun n ↦ ?_⟩⟩
  rcases le_or_gt N n with hn | hn
  · simp [Preadditive.comp_sub, splitComponent_succ_of_le N t hn, ht n hn]
  · simp [Preadditive.comp_sub, splitComponent_of_lt N t hn]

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
theorem isSplitEpi_map_towerDifference_of_le {D : Type*} [Category* D]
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
  exact isSplitEpi_map_towerDifference_of_le N fun n hn ↦ by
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

end Functor

end CategoryTheory
