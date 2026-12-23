/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.AlgebraicTopology.Singular.Cubical.Normalized

/-!
# The augmentation of cubical chains

The **augmentation** `ε : C^□_0(X; R) → R` sends every singular `0`-cube, a point of `X`, to `1`.
It vanishes on boundaries: the boundary of a `1`-cube, a path, is its end point minus its starting
point.  No `0`-cube is degenerate, so the augmentation of the unnormalized chains descends to the
normalized ones without any condition.

## Main definitions

* `TauCeti.CubicalChain.augment X R`, `TauCeti.NormalizedCubicalChain.augment X R`: the
  augmentations.

## Main results

* `TauCeti.NormalizedCubicalChain.augment_boundary`: `ε ∘ ∂ = 0`.
* `TauCeti.NormalizedCubicalChain.augment_map`: the augmentation is natural.
* `TauCeti.NormalizedCubicalChain.augment_eq_sum_zeroEquiv`: the augmentation of a `0`-chain is
  the sum of its coefficients as a formal combination of points.
* `TauCeti.NormalizedCubicalChain.augment_eq_natCard_of_forall_zeroEquiv_eq_one`: a `0`-chain
  giving every point of a finite space the coefficient `1` has as augmentation the number of points.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter II.
-/

public section

noncomputable section

open Finsupp unitInterval

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace CubicalChain

section Semiring

variable (R : Type*) [Semiring R]

variable (X) in
/-- The augmentation of the unnormalized `0`-chains: the sum of the coefficients. -/
def augment : CubicalChain X R 0 →ₗ[R] R :=
  linearCombination R fun _ ↦ 1

@[simp]
theorem augment_single (c : SingularCube X 0) (a : R) : augment X R (single c a) = a := by
  rw [augment, linearCombination_single, smul_eq_mul, mul_one]

theorem degenerate_le_ker_augment : degenerate X R 0 ≤ LinearMap.ker (augment X R) := by
  rw [degenerate_zero]
  exact bot_le

theorem augment_map (f : C(X, Y)) : augment Y R ∘ₗ map R f 0 = augment X R := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp

end Semiring

variable (R : Type*) [Ring R]

/-- The augmentation vanishes on boundaries: a path contributes its end point minus its starting
point. -/
theorem augment_boundary : augment X R ∘ₗ boundary X R R 0 = 0 := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp [boundary_single]

end CubicalChain

namespace NormalizedCubicalChain

open CubicalChain

variable (R : Type*) [Ring R]

variable (X) in
/-- The augmentation of the normalized `0`-chains. -/
def augment : NormalizedCubicalChain X R 0 →ₗ[R] R :=
  Submodule.liftQ _ (CubicalChain.augment X R) (degenerate_le_ker_augment R)

@[simp]
theorem augment_mk (f : CubicalChain X R 0) :
    augment X R (Submodule.Quotient.mk f) = CubicalChain.augment X R f :=
  Submodule.liftQ_apply _ _ f

@[simp]
theorem augment_ofCube (c : SingularCube X 0) : augment X R (ofCube X R c) = 1 := by
  rw [ofCube_def, augment_mk, augment_single]

/-- The augmentation vanishes on boundaries. -/
theorem augment_boundary : augment X R ∘ₗ boundary X R 0 = 0 := by
  refine LinearMap.ext ((Submodule.Quotient.mk_surjective _).forall.2 fun f ↦ ?_)
  rw [LinearMap.comp_apply, boundary_mk, augment_mk, ← LinearMap.comp_apply,
    CubicalChain.augment_boundary, LinearMap.zero_apply, LinearMap.zero_apply]

/-- The augmentation is natural. -/
theorem augment_map (f : C(X, Y)) : augment Y R ∘ₗ map R f 0 = augment X R := by
  refine LinearMap.ext ((Submodule.Quotient.mk_surjective _).forall.2 fun g ↦ ?_)
  rw [LinearMap.comp_apply, map_mk, augment_mk, augment_mk, ← LinearMap.comp_apply,
    CubicalChain.augment_map]

/-- On 0-chains, a constant map multiplies the class of its value by the augmentation. -/
@[simp]
theorem map_const_zero (y : Y) (c : NormalizedCubicalChain X R 0) :
    map R (ContinuousMap.const X y) 0 c = augment X R c • ofCube Y R (SingularCube.point y) := by
  induction c using Submodule.Quotient.induction_on with
  | H c =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simpa [← Submodule.mkQ_apply, add_smul] using congrArg₂ (· + ·) ha hb
    | single c a =>
      have h : (ContinuousMap.const X y).comp c = SingularCube.point y := by
        ext x
        simp
      rw [map_mk, CubicalChain.map_single, augment_mk, CubicalChain.augment_single,
        h, ofCube_def, ← smul_single_one]
      simp only [← Submodule.mkQ_apply, map_smul]

/-- The augmentation of a formal combination of points is the sum of its coefficients. -/
@[simp]
theorem augment_zeroEquiv_symm (f : X →₀ R) :
    augment X R ((zeroEquiv X R).symm f) = f.sum fun _ r ↦ r := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl]
  | single x r => simp

/-- The augmentation of a `0`-chain is the sum of its coefficients, read as a formal combination
of points through `TauCeti.NormalizedCubicalChain.zeroEquiv`. -/
theorem augment_eq_sum_zeroEquiv (c : NormalizedCubicalChain X R 0) :
    augment X R c = (zeroEquiv X R c).sum fun _ r ↦ r := by
  rw [← augment_zeroEquiv_symm, LinearEquiv.symm_apply_apply]

/-- On a space with at most one point, the augmentation of a `0`-chain is its coefficient at any
point. -/
theorem augment_eq_zeroEquiv_apply [Subsingleton X] (c : NormalizedCubicalChain X R 0) (x : X) :
    augment X R c = zeroEquiv X R c x := by
  rw [augment_eq_sum_zeroEquiv,
    Finsupp.sum_eq_single x (fun y _ hyx ↦ absurd (Subsingleton.elim y x) hyx) fun _ ↦ rfl]

/-- On a finite space, a `0`-chain giving every point the coefficient `1` has as augmentation the
number of points. -/
theorem augment_eq_natCard_of_forall_zeroEquiv_eq_one [Finite X] {c : NormalizedCubicalChain X R 0}
    (h : ∀ x, zeroEquiv X R c x = 1) : augment X R c = Nat.card X := by
  have := Fintype.ofFinite X
  rw [augment_eq_sum_zeroEquiv, Finsupp.sum_fintype _ _ fun _ ↦ rfl]
  simp [h, Nat.card_eq_fintype_card]

/-- The augmentation is surjective when a point of the space is given. -/
theorem augment_surjective (x : X) : Function.Surjective (augment X R) := by
  intro r
  exact ⟨r • ofCube X R (SingularCube.point x), by simp⟩

end NormalizedCubicalChain

end TauCeti

end
