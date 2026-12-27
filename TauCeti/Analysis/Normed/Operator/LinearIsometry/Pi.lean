/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Coordinatewise linear isometries of finite products

A family of linear isometries `f i : E i →ₗᵢ[R] F i` over a finite index acts coordinatewise on
the products `(∀ i, E i) → (∀ i, F i)`, which carry the supremum norm; this is again a linear
isometry (`LinearIsometry.piMap`). It is the linear-isometry counterpart of `LinearMap.piMap`,
and as a continuous linear map it is `ContinuousLinearMap.piMap`
(`LinearIsometry.toContinuousLinearMap_piMap`). For instance, the coordinatewise inclusion of
real scalars is an isometric real embedding of the real space `ℓ∞_N` into the complex one.
-/

public section

namespace LinearIsometry

variable {R ι : Type*} [Semiring R] [Fintype ι] {E F : ι → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, SeminormedAddCommGroup (F i)]
  [∀ i, Module R (E i)] [∀ i, Module R (F i)]

/-- The coordinatewise map `x ↦ fun i ↦ f i (x i)` of a finite family of linear isometries, a
linear isometry for the supremum norms of the products. -/
def piMap (f : ∀ i, E i →ₗᵢ[R] F i) : (∀ i, E i) →ₗᵢ[R] ∀ i, F i where
  toLinearMap := LinearMap.piMap fun i ↦ (f i).toLinearMap
  norm_map' x := by simp [Pi.norm_def]

@[simp]
theorem piMap_apply (f : ∀ i, E i →ₗᵢ[R] F i) (x : ∀ i, E i) (i : ι) :
    piMap f x i = f i (x i) :=
  (rfl)

theorem coe_piMap (f : ∀ i, E i →ₗᵢ[R] F i) : ⇑(piMap f) = Pi.map fun i ↦ f i :=
  (rfl)

/-- As a continuous linear map, the coordinatewise map of a family of linear isometries is the
coordinatewise map of the continuous linear maps. -/
@[simp]
theorem toContinuousLinearMap_piMap (f : ∀ i, E i →ₗᵢ[R] F i) :
    (piMap f).toContinuousLinearMap =
      ContinuousLinearMap.piMap fun i ↦ (f i).toContinuousLinearMap :=
  (rfl)

end LinearIsometry
