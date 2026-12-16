/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.Base
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Kostant

/-!
# The Levi dominant cone of the Siegel parabolic of `Sp₄`

Write a character of the diagonal torus of `Sp₄` as `a e₀ + b e₁`, with the base of the simple
roots `α₁ = e₀ - e₁` and `α₂ = 2 e₁` (`TauCeti.Symplectic.diagonalRootBase 2`), and let `s₁`, `s₂`
be their reflections. The Siegel parabolic has Levi subgroup `GL₂`, with the simple root `α₁`, and
its cone of weights dominant for `GL₂` is the half-space `a ≥ b`. The chambers of `1`, `s₂`,
`s₂ s₁` and `s₂ s₁ s₂` are

```text
C₀ = {a ≥ b ≥ 0},  C₁ = {a ≥ -b ≥ 0},  C₂ = {-b ≥ a ≥ 0},  C₃ = {-b ≥ -a ≥ 0},
```

and they cover exactly the half-space `a ≥ b`.

## Main results

* `TauCeti.Symplectic.weylChamber_diagonalRootBase_two`: the chambers `C₀`, `C₁`, `C₂`, `C₃`.
* `TauCeti.Symplectic.leviDominantChamber_diagonalRootBase_two`: the half-space `a ≥ b`.
* `TauCeti.Symplectic.union_weylChamber_diagonalRootBase_two`: the four chambers cover it.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, §1.3.3.
-/

public section

namespace TauCeti.Symplectic

open GLSymplecticFin RootPairing

universe u

/-! ### Coordinates on the characters of `Sp₄` -/

/-- The coroot of `α₁ = e₀ - e₁` pairs `a e₀ + b e₁` to `a - b`. -/
private theorem coroot'_zero (x : ULift.{u} (Fin 2) →₀ ℤ) :
    (diagonalRootDatum.{u} 2).coroot' (diagonalSimpleRootIndex 2 0) x =
      x (ULift.up 0) - x (ULift.up 1) := by
  simp [diagonalSimpleRootIndex_of_lt (0 : Fin 2) (by decide),
    diagonalRootDatum_coroot_difference, SplitTorus.dotPairing_apply, Finsupp.sum_fintype,
    Pi.single_apply, mul_sub, Finset.sum_sub_distrib]

/-- The coroot of `α₂ = 2 e₁` pairs `a e₀ + b e₁` to `b`. -/
private theorem coroot'_one (x : ULift.{u} (Fin 2) →₀ ℤ) :
    (diagonalRootDatum.{u} 2).coroot' (diagonalSimpleRootIndex 2 1) x = x (ULift.up 1) := by
  simp [diagonalSimpleRootIndex_of_not_lt (1 : Fin 2) (by decide),
    diagonalRootDatum_coroot_positiveLong, SplitTorus.dotPairing_apply, Finsupp.sum_fintype,
    Pi.single_apply]

/-- `s₁` exchanges the coordinates of `a e₀ + b e₁`. -/
private theorem ofIdx_zero_smul_apply (x : ULift.{u} (Fin 2) →₀ ℤ) :
    (weylGroup.ofIdx (diagonalRootDatum.{u} 2) (diagonalSimpleRootIndex 2 0) • x) (ULift.up 0) =
        x (ULift.up 1) ∧
      (weylGroup.ofIdx (diagonalRootDatum.{u} 2) (diagonalSimpleRootIndex 2 0) • x)
        (ULift.up 1) = x (ULift.up 0) := by
  simp [weylGroup.ofIdx_smul, diagonalSimpleRootIndex_of_lt (0 : Fin 2) (by decide)]

/-- `s₂` negates the coordinate `b` of `a e₀ + b e₁`. -/
private theorem ofIdx_one_smul_apply (x : ULift.{u} (Fin 2) →₀ ℤ) :
    (weylGroup.ofIdx (diagonalRootDatum.{u} 2) (diagonalSimpleRootIndex 2 1) • x) (ULift.up 0) =
        x (ULift.up 0) ∧
      (weylGroup.ofIdx (diagonalRootDatum.{u} 2) (diagonalSimpleRootIndex 2 1) • x)
        (ULift.up 1) = -x (ULift.up 1) := by
  simp [weylGroup.ofIdx_smul, diagonalSimpleRootIndex_of_not_lt (1 : Fin 2) (by decide)]

/-- The dominant chamber of `Sp₄` is `a ≥ b ≥ 0`. -/
private theorem mem_dominantChamber_iff (x : ULift.{u} (Fin 2) →₀ ℤ) :
    x ∈ dominantChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2) ↔
      x (ULift.up 1) ≤ x (ULift.up 0) ∧ 0 ≤ x (ULift.up 1) := by
  rw [mem_dominantChamber, ← sub_nonneg, ← coroot'_zero, ← coroot'_one]
  refine ⟨fun h ↦ ⟨h _ ((mem_diagonalRootBase_support _).mpr ⟨0, rfl⟩),
    h _ ((mem_diagonalRootBase_support _).mpr ⟨1, rfl⟩)⟩, fun h i hi ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (mem_diagonalRootBase_support _).mp hi
  fin_cases k
  exacts [h.1, h.2]

/-! ### The chambers covering the Levi dominant cone -/

/-- **The chambers of `1`, `s₂`, `s₂ s₁` and `s₂ s₁ s₂` in `Sp₄`.** Writing a
character as `a e₀ + b e₁`, the chambers of `1`, `s₂`, `s₂ s₁` and `s₂ s₁ s₂` are
`C₀ = {a ≥ b ≥ 0}`, `C₁ = {a ≥ -b ≥ 0}`, `C₂ = {-b ≥ a ≥ 0}` and `C₃ = {-b ≥ -a ≥ 0}`, where
`s₁` and `s₂` are the reflections in `α₁ = e₀ - e₁` and `α₂ = 2 e₁`. -/
theorem weylChamber_diagonalRootBase_two :
    weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2) 1 =
        {x | x (ULift.up 1) ≤ x (ULift.up 0) ∧ 0 ≤ x (ULift.up 1)} ∧
      weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1)) =
        {x | -x (ULift.up 1) ≤ x (ULift.up 0) ∧ 0 ≤ -x (ULift.up 1)} ∧
      weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1) *
            weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 0)) =
        {x | x (ULift.up 0) ≤ -x (ULift.up 1) ∧ 0 ≤ x (ULift.up 0)} ∧
      weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1) *
            weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 0) *
            weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1)) =
        {x | -x (ULift.up 0) ≤ -x (ULift.up 1) ∧ 0 ≤ -x (ULift.up 0)} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
    simp only [mem_weylChamber, Set.mem_ofPred_eq, inv_one, one_smul, mul_inv_rev,
      weylGroup.ofIdx_inv_eq, mul_smul, mem_dominantChamber_iff, ofIdx_zero_smul_apply,
      ofIdx_one_smul_apply]

/-- **The Levi dominant cone of the Siegel parabolic of `Sp₄`**, whose Levi subgroup `GL₂` has the
simple root `α₁ = e₀ - e₁`, is the half-space `a ≥ b`. -/
theorem leviDominantChamber_diagonalRootBase_two :
    leviDominantChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
        {i | (i : RootSubgroupIndex 2) = diagonalSimpleRootIndex 2 0} =
      {x | x (ULift.up 1) ≤ x (ULift.up 0)} := by
  ext x
  rw [mem_leviDominantChamber, Set.mem_ofPred_eq, ← sub_nonneg, ← coroot'_zero]
  refine ⟨fun h ↦ h ⟨_, (mem_diagonalRootBase_support _).mpr ⟨0, rfl⟩⟩ rfl, ?_⟩
  rintro h ⟨i, hi⟩ (rfl : i = _)
  exact h

/-- **Four chambers cover the Levi dominant cone of the Siegel parabolic of `Sp₄`**: the
chambers `C₀ = {a ≥ b ≥ 0}`, `C₁ = {a ≥ -b ≥ 0}`, `C₂ = {-b ≥ a ≥ 0}` and `C₃ = {-b ≥ -a ≥ 0}`
of `1`, `s₂`, `s₂ s₁` and `s₂ s₁ s₂` cover exactly the half-space `a ≥ b`. -/
theorem union_weylChamber_diagonalRootBase_two :
    weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2) 1 ∪
        weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1)) ∪
        weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1) *
            weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 0)) ∪
        weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1) *
            weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 0) *
            weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1)) =
      leviDominantChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
        {i | (i : RootSubgroupIndex 2) = diagonalSimpleRootIndex 2 0} := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := weylChamber_diagonalRootBase_two.{u}
  rw [h₀, h₁, h₂, h₃, leviDominantChamber_diagonalRootBase_two]
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  omega

end TauCeti.Symplectic
