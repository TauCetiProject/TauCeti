/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Finsupp

/-!
# The sum-zero subrepresentation of finitely supported functions

Let a monoid `G` act on a set `S` and on a module `Y`. The sum of the coefficients is an
intertwining map from `S →₀ Y`, with the action of `Representation.permFinsupp`, to `Y`. Its kernel
is the subrepresentation of the elements whose coefficients sum to zero. For coefficients in the
base ring with the trivial action see `TauCeti.augmentationSubrepresentation`.

## Main definitions

* `Representation.permFinsuppSum`: the sum of the coefficients as an intertwining map.
* `Representation.sumZeroSubrepresentation`: its kernel.
-/

public section

open Finsupp

namespace Representation

variable {k G S Y : Type*} [CommSemiring k] [Monoid G] [MulAction G S] [AddCommMonoid Y]
  [Module k Y] (ρ : Representation k G Y)

variable (S) in
/-- The sum of the coefficients, as an intertwining map from `S →₀ Y` to `Y`. -/
noncomputable def permFinsuppSum : IntertwiningMap (permFinsupp S ρ) ρ where
  toLinearMap := lsum k fun _ : S ↦ LinearMap.id
  isIntertwining' g := lhom_ext fun w y ↦ by simp

/-- The value of the sum of the coefficients. -/
@[simp]
theorem permFinsuppSum_apply (x : S →₀ Y) : permFinsuppSum S ρ x = x.sum fun _ y ↦ y :=
  lsum_apply k (fun _ : S ↦ (LinearMap.id : Y →ₗ[k] Y)) x

variable (S) in
/-- The subrepresentation of `S →₀ Y` formed by the elements whose coefficients sum to zero. -/
noncomputable def sumZeroSubrepresentation : Subrepresentation (permFinsupp S ρ) :=
  (permFinsuppSum S ρ).ker

/-- An element belongs to the sum-zero subrepresentation exactly when its coefficients sum to
zero. -/
@[simp]
theorem mem_sumZeroSubrepresentation_iff {x : S →₀ Y} :
    x ∈ sumZeroSubrepresentation S ρ ↔ (x.sum fun _ y ↦ y) = 0 := by
  rw [sumZeroSubrepresentation, IntertwiningMap.mem_ker, permFinsuppSum_apply]

end Representation
