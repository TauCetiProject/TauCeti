/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space.ElementaryTensor
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Coordinatewise Hilbert bases of vector-valued L²

Given an orthonormal basis of the value space, expand each component of an `L²` function
in a separate scalar Hilbert basis. The index types can depend on the component, as happens
when the boundary conditions of a differential form differ between its coefficients.

The construction uses `MeasureTheory.Lp.inner_toSpanSingleton_compLp` for orthonormality
and `ContinuousLinearMap.adjoint_compLpL` to extract the scalar coefficients.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace OrthonormalBasis

variable {α 𝕜 E ι : Type*} [MeasurableSpace α] {μ : Measure α}
  [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
  {κ : ι → Type*} (b : OrthonormalBasis ι 𝕜 E)
  (u : ∀ i, HilbertBasis (κ i) 𝕜 (Lp 𝕜 2 μ))

private theorem orthonormal_coordinates :
    Orthonormal 𝕜 (fun p : Σ i, κ i ↦
      (toSpanSingleton 𝕜 (b p.1)).compLp (u p.1 p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, k⟩ ⟨j, l⟩
  rw [Lp.inner_toSpanSingleton_compLp]
  by_cases hij : i = j
  · subst j
    simp [orthonormal_iff_ite.mp (u i).orthonormal]
  · simp [b.inner_eq_zero hij, hij]

private theorem inner_coordinate (f : Lp E 2 μ) (i : ι) (k : κ i) :
    ⟪(toSpanSingleton 𝕜 (b i)).compLp (u i k), f⟫_𝕜 =
      (u i).repr ((innerSL 𝕜 (b i)).compLp f) k := by
  let := b.toBasis.finiteDimensional_of_finite
  let := FiniteDimensional.completeSpace 𝕜 E
  rw [HilbertBasis.repr_apply_apply, ← compLpL_apply, ← adjoint_inner_right,
    adjoint_compLpL, adjoint_toSpanSingleton, compLpL_apply]

private theorem orthogonal_span_coordinates_eq_bot :
    (Submodule.span 𝕜 (Set.range fun p : Σ i, κ i ↦
      (toSpanSingleton 𝕜 (b p.1)).compLp (u p.1 p.2)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  have hz (i : ι) : (innerSL 𝕜 (b i)).compLp f = 0 := by
    apply (u i).repr.injective
    ext k
    rw [← b.inner_coordinate u, map_zero, FunLike.coe_zero, Pi.zero_apply]
    exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨⟨i, k⟩, rfl⟩)
  have h (i : ι) : ∀ᵐ x ∂μ, ⟪b i, f x⟫_𝕜 = 0 := by
    filter_upwards [(innerSL 𝕜 (b i)).coeFn_compLp f, Lp.coeFn_zero 𝕜 2 μ] with x hx hx'
    rw [hz, hx', Pi.zero_apply, innerSL_apply_apply] at hx
    exact hx.symm
  rw [Lp.ext_iff]
  filter_upwards [ae_all_iff.mpr h, Lp.coeFn_zero E 2 μ] with x hx hx'
  rw [hx', Pi.zero_apply]
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply, hx, map_zero, PiLp.zero_apply]

/-- A Hilbert basis of vector-valued `L²`, using the scalar basis `u i` for the component
along `b i`. -/
def l2HilbertBasis : HilbertBasis (Σ i, κ i) 𝕜 (Lp E 2 μ) :=
  let := b.toBasis.finiteDimensional_of_finite
  let := FiniteDimensional.completeSpace 𝕜 E
  HilbertBasis.mkOfOrthogonalEqBot (b.orthonormal_coordinates u)
    (b.orthogonal_span_coordinates_eq_bot u)

/-- Each vector has one nonzero component, given by the corresponding scalar basis vector. -/
@[simp]
theorem l2HilbertBasis_apply (p : Σ i, κ i) :
    b.l2HilbertBasis u p = (toSpanSingleton 𝕜 (b p.1)).compLp (u p.1 p.2) := by
  let := b.toBasis.finiteDimensional_of_finite
  let := FiniteDimensional.completeSpace 𝕜 E
  rw [l2HilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Coordinates in the vector-valued basis are the scalar coordinates of the components. -/
@[simp]
theorem l2HilbertBasis_repr_apply (f : Lp E 2 μ) (p : Σ i, κ i) :
    (b.l2HilbertBasis u).repr f p = (u p.1).repr ((innerSL 𝕜 (b p.1)).compLp f) p.2 := by
  rw [HilbertBasis.repr_apply_apply, l2HilbertBasis_apply, b.inner_coordinate]

end OrthonormalBasis
