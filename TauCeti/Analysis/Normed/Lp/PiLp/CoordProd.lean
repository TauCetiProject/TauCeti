/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Products of coordinates of a finite family of vectors

Let `x = (x_v)` be a finite family of vectors, `x_v` having coordinates indexed by `I_v`. For a
tuple `i = (i_v)` of indices, `TauCeti.coordProd x i = ∏_v (x_v)_{i_v}`. As `i` varies these are the
coordinates of the pure tensor `⊗_v x_v` in the product basis.

Applied to the values `x_v = W_v(y_v)` of a finite family of vector-valued functions `W_v`, this is
the coordinate at `i` of the tensor product function `y ↦ ⊗_v W_v(y_v)`.

## Main definitions

* `TauCeti.coordProd`: the product `∏_v (x_v)_{i_v}`.

## Main results

* `TauCeti.continuous_coordProd`: continuity in the family `x`.
* `TauCeti.norm_coordProd`: the norm as the product of the norms of the coordinates.
* `TauCeti.nnNorm_coordProd_le`: the bound of the norm by the product of the `ℓᵖ` norms of the
  vectors, where the exponent may depend on `v`.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {T : Type*} [Fintype T] {I : T → Type*} {p : T → ℝ≥0∞} {𝕜 : Type*}

/-- The product `∏_v (x_v)_{i_v}` of one coordinate of each vector of a finite family `x = (x_v)`:
the coordinate at the tuple `i = (i_v)` of the pure tensor `⊗_v x_v`. -/
def coordProd [CommMonoid 𝕜] (x : ∀ v, PiLp (p v) fun _ : I v ↦ 𝕜) (i : ∀ v, I v) : 𝕜 :=
  ∏ v, x v (i v)

/-- The defining product of `TauCeti.coordProd`. -/
theorem coordProd_apply [CommMonoid 𝕜] (x : ∀ v, PiLp (p v) fun _ : I v ↦ 𝕜) (i : ∀ v, I v) :
    coordProd x i = ∏ v, x v (i v) :=
  (rfl)

/-- A product of coordinates is continuous in the family of vectors. -/
@[fun_prop]
theorem continuous_coordProd [CommMonoid 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜]
    (i : ∀ v, I v) :
    Continuous fun x : ∀ v, PiLp (p v) fun _ : I v ↦ 𝕜 ↦ coordProd x i := by
  simp only [coordProd]
  fun_prop

/-- The norm of a product of coordinates is the product of the norms of the coordinates. -/
theorem norm_coordProd [SeminormedCommRing 𝕜] [NormMulClass 𝕜] [NormOneClass 𝕜]
    (x : ∀ v, PiLp (p v) fun _ : I v ↦ 𝕜) (i : ∀ v, I v) :
    ‖coordProd x i‖ = ∏ v, ‖x v (i v)‖ := by
  rw [coordProd_apply, norm_prod]

/-- The norm of a product of coordinates is at most the product of the norms of the vectors, a
single coordinate being bounded by the norm of its vector. -/
theorem nnNorm_coordProd_le [SeminormedCommRing 𝕜] [NormOneClass 𝕜] [∀ v, Fintype (I v)]
    [∀ v, Fact (1 ≤ p v)] (x : ∀ v, PiLp (p v) fun _ : I v ↦ 𝕜) (i : ∀ v, I v) :
    ‖coordProd x i‖₊ ≤ ∏ v, ‖x v‖₊ := by
  rw [coordProd_apply]
  refine (Finset.nnNorm_prod_le _ _).trans ?_
  gcongr with v
  exact PiLp.nnNorm_apply_le _ _

end TauCeti
