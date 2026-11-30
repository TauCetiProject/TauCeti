/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Complexification

/-!
# Orthonormal bases of a Hilbert-space complexification

An orthonormal basis of a real inner product space `X` is, under the inclusion `x ↦ x + i 0`, a
complex orthonormal basis of the Hilbert-space complexification `WithLp 2 (Complexification X)`.
The coordinates of a complex vector `z` in this basis are its components `⟪bᵢ, z⟫` along the real
basis vectors, so vectors of the complexification can be compared, and their inner products
expanded, using real basis vectors.

## Main declarations

* `OrthonormalBasis.complexifyL2`: the orthonormal basis of the complexification given by a real
  orthonormal basis.
* `OrthonormalBasis.inner_toLp_ofReal_eq_sum`: the inner product of a real vector `x` with a
  complex vector `z` is `∑ᵢ ⟪x, bᵢ⟫ ⟪bᵢ, z⟫`.
-/

public section

noncomputable section

open TauCeti WithLp
open scoped InnerProductSpace

namespace OrthonormalBasis

variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A real orthonormal basis is orthonormal in the complexification. -/
private theorem orthonormal_toLp_ofReal (b : OrthonormalBasis ι ℝ X) :
    Orthonormal ℂ fun i ↦ toLp 2 (Complexification.ofReal (b i)) := by
  classical
  refine orthonormal_iff_ite.2 fun i j ↦ ?_
  rw [complexification_inner_toLp_ofReal, b.inner_eq_ite]
  split_ifs <;> simp

/-- A real orthonormal basis spans the complexification over `ℂ`. -/
private theorem top_le_span_toLp_ofReal (b : OrthonormalBasis ι ℝ X) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun i ↦ toLp 2 (Complexification.ofReal (b i))) := by
  intro z _
  have hreal (x : X) : complexificationOfRealₗᵢ X x ∈
      Submodule.span ℂ (Set.range fun i ↦ toLp 2 (Complexification.ofReal (b i))) := by
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, by simp⟩)
  have hz : z = complexificationOfRealₗᵢ X z.ofLp.re +
      Complex.I • complexificationOfRealₗᵢ X z.ofLp.im := by
    simp [← toLp_smul, ← toLp_add, Complexification.re_add_I_smul_im]
  rw [hz]
  exact add_mem (hreal _) (Submodule.smul_mem _ _ (hreal _))

/-- A real orthonormal basis of `X`, as a complex orthonormal basis of the Hilbert-space
complexification of `X`. -/
def complexifyL2 (b : OrthonormalBasis ι ℝ X) :
    OrthonormalBasis ι ℂ (WithLp 2 (Complexification X)) :=
  .mk b.orthonormal_toLp_ofReal b.top_le_span_toLp_ofReal

@[simp]
theorem complexifyL2_apply (b : OrthonormalBasis ι ℝ X) (i : ι) :
    b.complexifyL2 i = toLp 2 (Complexification.ofReal (b i)) := by
  simp [complexifyL2]

/-- The inner product of a real vector `x` with a complex vector `z`, expanded in a real
orthonormal basis: `⟪x, z⟫ = ∑ᵢ ⟪x, bᵢ⟫ ⟪bᵢ, z⟫`. -/
theorem inner_toLp_ofReal_eq_sum (b : OrthonormalBasis ι ℝ X) (x : X)
    (z : WithLp 2 (Complexification X)) :
    ⟪toLp 2 (Complexification.ofReal x), z⟫_ℂ =
      ∑ i, (⟪x, b i⟫_ℝ : ℂ) * ⟪toLp 2 (Complexification.ofReal (b i)), z⟫_ℂ := by
  simp [← b.complexifyL2.sum_inner_mul_inner (toLp 2 (Complexification.ofReal x)) z]

end OrthonormalBasis
