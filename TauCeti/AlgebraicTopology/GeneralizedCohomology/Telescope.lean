/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Ring.Parity

/-!
# Ordered overlaps in the Milnor sequence

For the alternating cylinder cover of a telescope, index the two products of
piece groups together by cylinder number. Overlap `n` sees the identity from
piece `n` and the transition from piece `n + 1`. Taking the even restriction
minus the odd one therefore reverses every other difference.

We compute the kernel and cokernel of this ordered map using
`TauCeti.ModuleTower.shift`. The resulting injection from lim¹ for an exact
Mayer–Vietoris segment applies the alternating sign *before* the boundary.
For the Milnor sequence for CW unions, see Hatcher,
*Algebraic Topology*, Theorem 3F.8.
-/

public section

noncomputable section

open CategoryTheory Opposite

namespace TauCeti.ModuleTower

universe v u

variable {R : Type u} [Ring R] (F : ModuleTower.{v} R)

/-- Change coordinates on odd overlaps, leaving the first overlap positive. -/
def overlapSign : F.Product ≃ₗ[R] F.Product :=
  LinearEquiv.piCongrRight fun n : ℕ =>
    if Even n then LinearEquiv.refl R (F.obj (op n)) else LinearEquiv.neg R

@[simp]
theorem overlapSign_apply (x : F.Product) (n : ℕ) :
    F.overlapSign x n = (-1 : ℤ) ^ n • x n := by
  by_cases h : Even n <;> simp [overlapSign, neg_one_pow_eq_ite, h]

@[simp]
theorem overlapSign_symm : F.overlapSign.symm = F.overlapSign := by
  ext x n
  simp only [overlapSign, LinearEquiv.piCongrRight_symm, LinearEquiv.piCongrRight_apply]
  split <;> rfl

/-- Even restriction minus odd restriction, with piece groups indexed together. -/
def overlapDifference : F.Product →ₗ[R] F.Product :=
  LinearMap.pi fun n =>
    let left : F.Product →ₗ[R] F.obj (op n) := LinearMap.proj n
    let right : F.Product →ₗ[R] F.obj (op n) := F.transition n ∘ₗ LinearMap.proj (n + 1)
    if Even n then left - right else right - left

@[simp]
theorem overlapDifference_apply (x : F.Product) (n : ℕ) :
    F.overlapDifference x n =
      if Even n then x n - F.transition n (x (n + 1))
      else F.transition n (x (n + 1)) - x n := by
  by_cases h : Even n <;> simp [overlapDifference, h]

/-- From the standard tower coordinates to the ordered overlap coordinates. -/
theorem overlapSign_comp_shift :
    F.overlapSign.toLinearMap ∘ₗ F.shift = F.overlapDifference := by
  ext x n
  by_cases h : Even n <;> simp [shift_apply, neg_one_pow_eq_ite, h]

/-- The compatible families are exactly those with zero ordered difference. -/
@[simp]
theorem ker_overlapDifference : LinearMap.ker F.overlapDifference = F.lim := by
  rw [← overlapSign_comp_shift, LinearEquiv.ker_comp, lim_eq_ker]

/-- Identify lim¹ with the ordered Mayer–Vietoris cokernel. -/
def limOneEquivOverlapCoker :
    F.limOne ≃ₗ[R] (F.Product ⧸ LinearMap.range F.overlapDifference) :=
  Submodule.Quotient.equiv _ _ F.overlapSign (by
    rw [← LinearMap.range_comp, overlapSign_comp_shift])

@[simp]
theorem limOneEquivOverlapCoker_mk (x : F.Product) :
    F.limOneEquivOverlapCoker (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (F.overlapSign x) := by
  rfl

@[simp]
theorem limOneEquivOverlapCoker_symm_mk (x : F.Product) :
    F.limOneEquivOverlapCoker.symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (F.overlapSign x) := by
  apply F.limOneEquivOverlapCoker.symm_apply_eq.mpr
  rw [limOneEquivOverlapCoker_mk]
  congr 1
  simpa only [overlapSign_symm] using (F.overlapSign.symm_apply_apply x).symm

variable {F} {G : ModuleTower.{v} R}

/-- The sign change commutes with maps of towers. -/
theorem overlapSign_natural (f : F ⟶ G) (x : F.Product) :
    G.overlapSign (productMap f x) = productMap f (F.overlapSign x) := by
  ext n
  simp [productMap_apply]

/-- Ordered differences commute with maps of towers. -/
theorem overlapDifference_natural (f : F ⟶ G) (x : F.Product) :
    G.overlapDifference (productMap f x) = productMap f (F.overlapDifference x) := by
  rw [← overlapSign_comp_shift, ← overlapSign_comp_shift]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, shift_natural_apply,
    overlapSign_natural]

variable {M : Type*} [AddCommGroup M] [Module R M]
  {δ : F.Product →ₗ[R] M} (hδ : Function.Exact F.overlapDifference δ)

/-- The map from lim¹ induced by an ordered Mayer–Vietoris boundary. -/
def telescopeBoundary : F.limOne →ₗ[R] M :=
  ((LinearMap.range F.overlapDifference).liftQ δ hδ.linearMap_ker_eq.ge) ∘ₗ
    F.limOneEquivOverlapCoker.toLinearMap

@[simp]
theorem telescopeBoundary_mk (x : F.Product) :
    telescopeBoundary hδ (Submodule.Quotient.mk x) = δ (F.overlapSign x) := by
  simp [telescopeBoundary]

/-- The normalized boundary embeds lim¹. -/
theorem telescopeBoundary_injective : Function.Injective (telescopeBoundary hδ) := by
  exact (LinearMap.injective_range_liftQ_of_exact hδ).comp F.limOneEquivOverlapCoker.injective

/-- Sign normalization preserves the image of the connecting map. -/
theorem range_telescopeBoundary :
    LinearMap.range (telescopeBoundary hδ) = LinearMap.range δ := by
  rw [telescopeBoundary, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    Submodule.range_liftQ]

/-- Exactness at `M` and `G.Product` in the ordered sequence is equivalent to
exactness at `M` and surjectivity onto the limit in the Milnor sequence.
The towers can be in adjacent degrees. -/
theorem exact_overlapDifference_iff (r : M →ₗ[R] G.lim) :
    (Function.Exact δ (G.lim.subtype ∘ₗ r) ∧
      Function.Exact (G.lim.subtype ∘ₗ r) G.overlapDifference) ↔
    Function.Exact (telescopeBoundary hδ) r ∧ Function.Surjective r := by
  simp only [LinearMap.exact_iff, LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot,
    range_telescopeBoundary, ← LinearMap.range_eq_top, LinearMap.range_comp, ker_overlapDifference]
  apply and_congr Iff.rfl
  rw [eq_comm, ← (Submodule.map_injective_of_injective G.lim.subtype_injective).eq_iff,
    Submodule.map_subtype_top]

/-- A commuting square for ordered boundaries descends to the corresponding
square for the Milnor injections. -/
theorem telescopeBoundary_natural {N : Type*} [AddCommGroup N] [Module R N]
    {δ' : G.Product →ₗ[R] N} (hδ' : Function.Exact G.overlapDifference δ')
    (f : F ⟶ G) (g : M →ₗ[R] N) (h : g ∘ₗ δ = δ' ∘ₗ productMap f) :
    g ∘ₗ telescopeBoundary hδ = telescopeBoundary hδ' ∘ₗ limOneMap f := by
  ext x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, telescopeBoundary_mk, limOneMap_mk,
    overlapSign_natural]
  exact LinearMap.congr_fun h _

end TauCeti.ModuleTower
