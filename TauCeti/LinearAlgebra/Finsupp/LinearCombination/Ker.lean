/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Dimension.Submodule
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Localization
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Kernels of finite linear combinations

Given a finite family `v : ι → N` of vectors in an `R`-module `N`, let
`V = Fintype.linearCombination R v : (ι → R) →ₗ[R] N`. Saturation for torsion-free `N` follows
from the quotient torsion-freeness instance in `TauCeti.LinearAlgebra.Quotient.Basic`.

Over a ring `R` satisfying `StrongRankCondition` and `HasRankNullity` (such as a division ring
or a commutative domain), if `v` spans `N`, then `LinearMap.ker V` has rank
`#ι - finrank R N`. Over `ℤ`, if the image of `v` in `ℚ ⊗[ℤ] N` spans `ℚ ⊗[ℤ] N`, then
`LinearMap.ker V` has `ℤ`-rank `#ι - finrank ℤ N` (in particular `#ι - 2` when `N` has rank two).

## Main results

* `Fintype.finrank_ker_linearCombination`: rank of `ker V` for a spanning family over a ring
  satisfying `StrongRankCondition` and `HasRankNullity`.
* `Fintype.finrank_ker_linearCombination_of_span_baseChange`: kernel rank for a family spanning
  after extension to the fraction field.
-/

public section

open Module TensorProduct

namespace Fintype

section Ring

universe u v

variable {R : Type u} {N : Type*} {ι : Type v} [Ring R] [StrongRankCondition R]
  [HasRankNullity.{max v u} R] [AddCommGroup N] [Module R N] [Fintype ι]

/-- Over a ring satisfying `StrongRankCondition` and `HasRankNullity`, if `v` spans `N`, then
`ker V` has rank `#ι - finrank R N`. -/
theorem finrank_ker_linearCombination {v : ι → N}
    (hspan : Submodule.span R (Set.range v) = ⊤) :
    Module.finrank R (LinearMap.ker (Fintype.linearCombination R v)) =
      Fintype.card ι - Module.finrank R N := by
  rw [(Fintype.linearCombination R v).finrank_ker_eq_sub_of_surjective
    (LinearMap.range_eq_top.mp (by rw [Fintype.range_linearCombination, hspan])),
    Module.finrank_fintype_fun_eq_card]

end Ring

section FractionField

variable {R K N ι : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup N] [Module R N] [Fintype ι]

/-- If the image of `v` spans `K ⊗[R] N` over `K`, then `ker V` has `R`-rank
`#ι - finrank R N`. -/
theorem finrank_ker_linearCombination_of_span_baseChange {v : ι → N}
    (hspan : Submodule.span K (Set.range fun i ↦ (1 : K) ⊗ₜ[R] v i) = ⊤) :
    Module.finrank R (LinearMap.ker (Fintype.linearCombination R v)) =
      Fintype.card ι - Module.finrank R N := by
  let V := Fintype.linearCombination R v
  have htop : (LinearMap.range V).baseChange K = ⊤ := by
    rw [Submodule.baseChange_eq_span, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span
      ⟨v i, Fintype.range_linearCombination R v ▸ Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  let : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  let e := (Submodule.toBaseChange.toLinearEquiv K (LinearMap.range V)).trans
    (LinearEquiv.ofTop _ htop)
  have hfin_range : Module.finrank R (LinearMap.range V) = Module.finrank R N := by
    rw [← (TensorProduct.isBaseChange R (LinearMap.range V) K).finrank_eq, e.finrank_eq,
      (TensorProduct.isBaseChange R N K).finrank_eq]
  have hfn := (Fintype.linearCombination R v).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, hfin_range] at hfn
  omega

end FractionField

/-! ### Concrete checks -/

section Checks

-- For an empty sequence of rays (`Fin 0`), the kernel of `V` is trivial.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] (v : Fin 0 → N) :
    LinearMap.ker (Fintype.linearCombination R v) = ⊥ := by
  ext x; rw [Submodule.mem_bot, Subsingleton.elim x 0, LinearMap.mem_ker, map_zero]; simp

-- For a single nonzero ray in a torsion-free module, the kernel of `V` is trivial.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] [IsDomain R]
    [Module.IsTorsionFree R N] {u : N} (hu : u ≠ 0) :
    LinearMap.ker (Fintype.linearCombination R ![u]) = ⊥ := by
  ext x
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_one,
    Matrix.cons_val_zero, Submodule.mem_bot, smul_eq_zero, hu, or_false]
  exact ⟨fun h ↦ funext fun i ↦ Fin.fin_one_eq_zero i ▸ h, fun h ↦ by simp [h]⟩

-- For two copies of a nonzero vector, `ker V` consists of `(x₀, x₁)` with `x₀ + x₁ = 0`.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] [IsDomain R]
    [Module.IsTorsionFree R N] {u : N} (hu : u ≠ 0) (x : Fin 2 → R) :
    x ∈ LinearMap.ker (Fintype.linearCombination R ![u, u]) ↔ x 0 + x 1 = 0 := by
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← add_smul,
    smul_eq_zero, hu, or_false]

-- For `m ≥ 1` copies of a nonzero vector `u`, `ker V` has rank `m - 1`.
example {N : Type*} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {m : ℕ}
    (hm : 1 ≤ m) {u : N} (hu : u ≠ 0) :
    Module.finrank ℤ (LinearMap.ker (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) =
      m - 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hle : Module.finrank ℤ
      (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) ≤ 1 := by
    rw [Fintype.range_linearCombination, Set.range_const]
    exact (finrank_span_le_card (R := ℤ) ({u} : Set N)).trans (by simp)
  have hge : 1 ≤ Module.finrank ℤ
      (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) := by
    have hu_mem : u ∈ LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u)) :=
      ⟨Pi.single ⟨0, hm⟩ 1, by simp [Fintype.linearCombination_apply]⟩
    have hpos : 0 < Module.finrank ℤ
        (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) :=
      Module.finrank_pos_iff.mpr ⟨⟨u, hu_mem⟩, 0, by simp [hu]⟩
    omega
  have hfn := (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u)).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hfn
  omega

end Checks

end Fintype
