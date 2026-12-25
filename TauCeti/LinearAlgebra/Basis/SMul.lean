/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Span.UnitsSMul

/-!
# Rescaled basis vectors

Rescaling the vectors of a basis by units, as in `Module.Basis.unitsSMul`, changes no span of a
subfamily of basis vectors, and multiplies the matrices of linear maps on the left and on the right
by diagonal matrices.

## Main results

* `Module.Basis.smulOfIsRightRegular` gives a basis of the span of a family rescaled by
  right-regular weights over a possibly noncommutative semiring.
* `Module.Basis.span_image_unitsSMul`: the vectors of `v.unitsSMul u` indexed by a set `S` span
  the same submodule as the vectors of `v` indexed by `S`.
* `LinearMap.toMatrix_unitsSMul_unitsSMul`: rescaling the bases of the source and the target by
  units `u₁` and `u₂` multiplies the matrix of a linear map by the diagonal matrix of the `u₂⁻¹`
  on the left and by that of the `u₁` on the right.
-/

public section

namespace Module.Basis

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

section Regular

variable (b : Basis ι R M) (w : ι → R) (hw : ∀ i, IsRightRegular (w i))
  {L : Submodule R M} (hL : Submodule.span R (Set.range fun i ↦ w i • b i) = L)

/-- Rescaling by right-regular weights gives a basis of the submodule they span. -/
noncomputable def smulOfIsRightRegular : Basis ι R L :=
  (Basis.span (b.linearIndependent.smul_of_isRightRegular hw)).map (LinearEquiv.ofEq _ _ hL)

@[simp]
theorem coe_smulOfIsRightRegular_apply (i : ι) :
    (b.smulOfIsRightRegular w hw hL i : M) = w i • b i := by
  rw [smulOfIsRightRegular, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]
  rfl

/-- Inclusion multiplies each coordinate on the right by its weight. -/
theorem repr_coe_eq_smulOfIsRightRegular_repr_mul (x : L) (i : ι) :
    b.repr (x : M) i = (b.smulOfIsRightRegular w hw hL).repr x i * w i := by
  classical
  have he : (b.coord i).comp L.subtype =
      (LinearMap.mulRight R (w i)).comp ((b.smulOfIsRightRegular w hw hL).coord i) := by
    apply (b.smulOfIsRightRegular w hw hL).ext
    intro j
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, coe_smulOfIsRightRegular_apply,
      map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
      LinearMap.mulRight_apply]
    split_ifs with h <;> simp [h]
  exact DFunLike.congr_fun he x

end Regular

open Submodule in
/-- Rescaling the vectors of a basis by units does not change the span of the vectors indexed by
any set `S`. -/
theorem span_image_unitsSMul (v : Basis ι R M) (u : ι → Rˣ) (S : Set ι) :
    span R (v.unitsSMul u '' S) = span R (v '' S) := by
  simpa only [← unitsSMul_apply] using span_image_units_smul (v : ι → M) u S

end Module.Basis

namespace LinearMap

open Matrix

variable {ι κ R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Rescaled bases.** Rescaling the vectors of the bases of the source and the target by units
`u₁` and `u₂` changes the matrix `A` of a linear map to `diag(u₂)⁻¹ A diag(u₁)`: the entry in the
column of `i` and the row of `k` is multiplied by `u₂ k⁻¹` and by `u₁ i`. -/
theorem toMatrix_unitsSMul_unitsSMul (v₁ : Module.Basis ι R M) (v₂ : Module.Basis κ R N)
    (u₁ : ι → Rˣ) (u₂ : κ → Rˣ) (f : M →ₗ[R] N) :
    toMatrix (v₁.unitsSMul u₁) (v₂.unitsSMul u₂) f =
      diagonal (fun k ↦ (↑(u₂ k)⁻¹ : R)) * toMatrix v₁ v₂ f * diagonal (fun i ↦ (u₁ i : R)) := by
  ext k i
  simp only [toMatrix_apply, Module.Basis.unitsSMul_apply, Module.Basis.repr_unitsSMul,
    Units.smul_def, map_smul, _root_.smul_apply, smul_eq_mul, diagonal_mul, mul_diagonal]
  ring

end LinearMap
