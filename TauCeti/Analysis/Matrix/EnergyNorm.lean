/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The energy norm of a matrix

For a square matrix `W` over `ℝ` or `ℂ`, the energy norm of a vector `v` is
`Matrix.energyNorm W v = √(Re (v* W v))`. For positive semidefinite `W` it is the seminorm of
Mathlib's `Matrix.toSeminormedAddCommGroup`, the one induced by the inner product
`⟪x, y⟫ = x* W y` (`Matrix.PosSemidef.norm_eq_energyNorm`), and for `W = 1` it is the Euclidean
norm (`Matrix.energyNorm_one`). When `W` is not positive semidefinite the square root of a
negative real number is `0` by convention.

Energy norms are how the errors of iterative methods for `A x = b` with positive definite `A` are
measured: the conjugate gradient iterate minimises the energy norm of the error over an affine
Krylov space, and Chebyshev iteration contracts it. Such a minimiser is characterised by
`A`-orthogonality of the error to the subspace, and the existence of an `A`-orthogonal
projection onto any subspace
(`Matrix.PosDef.exists_mem_forall_star_dotProduct_mulVec_sub_eq_zero`) gives the existence of
the minimiser.

## Main definitions

* `Matrix.energyNorm W v`: the energy norm `√(Re (v* W v))`.

## Main results

* `Matrix.PosSemidef.norm_eq_energyNorm`: for positive semidefinite `W`, the energy norm is the
  norm of `Matrix.toSeminormedAddCommGroup`.
* `Matrix.inner_toInnerProductSpace`: the inner product of `Matrix.toInnerProductSpace` is
  `⟪x, y⟫ = x* W y`.
* `Matrix.energyNorm_one`: the energy norm of the identity is the Euclidean norm.
* `Matrix.energyNorm_smul`, `Matrix.PosSemidef.energyNorm_add_le`: absolute homogeneity and, for
  positive semidefinite `W`, the triangle inequality.
* `Matrix.PosSemidef.energyNorm_add_sq`: the expansion
  `‖u + w‖_W² = ‖u‖_W² + 2 Re (u* W w) + ‖w‖_W²`.
* `Matrix.PosDef.exists_mem_forall_star_dotProduct_mulVec_sub_eq_zero`: for positive definite
  `W`, every vector `e` has a `W`-orthogonal projection `p` onto any subspace `K`, a point of `K`
  with `v* W (e − p) = 0` for every `v ∈ K`.
-/

public section

open RCLike
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- The energy norm `‖v‖_W = √(Re (v* W v))` of a vector `v` with respect to a square matrix `W`.
It is a seminorm for positive semidefinite `W`, a norm for positive definite `W`, and the
Euclidean norm for `W = 1`. -/
noncomputable def energyNorm (W : Matrix ι ι 𝕜) (v : ι → 𝕜) : ℝ :=
  √(re (star v ⬝ᵥ (W *ᵥ v)))

variable {W : Matrix ι ι 𝕜}

/-- Unfolding lemma for `Matrix.energyNorm`. -/
theorem energyNorm_def (W : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    energyNorm W v = √(re (star v ⬝ᵥ (W *ᵥ v))) := (rfl)

/-- The energy norm is nonnegative. -/
theorem energyNorm_nonneg (W : Matrix ι ι 𝕜) (v : ι → 𝕜) : 0 ≤ energyNorm W v :=
  Real.sqrt_nonneg _

/-- The energy norm of the zero vector is zero. -/
@[simp]
theorem energyNorm_zero (W : Matrix ι ι 𝕜) : energyNorm W 0 = 0 := by
  simp [energyNorm_def]

/-- For positive semidefinite `W`, the square of the energy norm is `Re (v* W v)`. -/
theorem PosSemidef.energyNorm_sq (hW : W.PosSemidef) (v : ι → 𝕜) :
    energyNorm W v ^ 2 = re (star v ⬝ᵥ (W *ᵥ v)) :=
  Real.sq_sqrt (hW.re_dotProduct_nonneg v)

/-- The inner product of `Matrix.toInnerProductSpace` induced by a positive semidefinite `W` is
`⟪x, y⟫ = x* W y`. -/
theorem inner_toInnerProductSpace (hW : W.PosSemidef) (x y : ι → 𝕜) :
    @inner 𝕜 _ (W.toInnerProductSpace hW).toInner x y = star x ⬝ᵥ (W *ᵥ y) :=
  -- `Matrix.toInnerProductSpace` is `InnerProductSpace.ofCore` of a core whose inner product is
  -- defined as `(W *ᵥ y) ⬝ᵥ star x`, so the left side unfolds to that by definition.
  dotProduct_comm (W *ᵥ y) (star x)

/-- For positive semidefinite `W`, the energy norm is the norm of the seminormed group structure
`Matrix.toSeminormedAddCommGroup` induced by `W`. -/
theorem PosSemidef.norm_eq_energyNorm (hW : W.PosSemidef) (v : ι → 𝕜) :
    @Norm.norm _ (W.toSeminormedAddCommGroup hW).toNorm v = energyNorm W v := by
  let := W.toSeminormedAddCommGroup hW
  let := W.toInnerProductSpace hW
  rw [@norm_eq_sqrt_re_inner 𝕜, inner_toInnerProductSpace hW, energyNorm_def]

/-- The energy norm of the identity matrix is the Euclidean norm. -/
theorem energyNorm_one [DecidableEq ι] (v : ι → 𝕜) :
    energyNorm 1 v = ‖WithLp.toLp 2 v‖ := by
  rw [energyNorm_def, one_mulVec, norm_eq_sqrt_re_inner (𝕜 := 𝕜), EuclideanSpace.inner_toLp_toLp,
    dotProduct_comm]

/-- The energy norm is invariant under negation. -/
@[simp]
theorem energyNorm_neg (W : Matrix ι ι 𝕜) (v : ι → 𝕜) : energyNorm W (-v) = energyNorm W v := by
  simp [energyNorm_def, mulVec_neg]

/-- The energy norm of `u − w` equals that of `w − u`. -/
theorem energyNorm_sub_comm (W : Matrix ι ι 𝕜) (u w : ι → 𝕜) :
    energyNorm W (u - w) = energyNorm W (w - u) := by
  rw [← energyNorm_neg, neg_sub]

/-- The energy norm is absolutely homogeneous: `‖c • v‖_W = ‖c‖ ‖v‖_W`. -/
theorem energyNorm_smul (W : Matrix ι ι 𝕜) (c : 𝕜) (v : ι → 𝕜) :
    energyNorm W (c • v) = ‖c‖ * energyNorm W v := by
  have h : star (c • v) ⬝ᵥ (W *ᵥ (c • v)) = ((‖c‖ ^ 2 : ℝ) : 𝕜) * (star v ⬝ᵥ (W *ᵥ v)) := by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      RCLike.star_def, RCLike.conj_mul, ofReal_pow]
  rw [energyNorm_def, energyNorm_def, h, re_ofReal_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

/-- The expansion `‖u + w‖_W² = ‖u‖_W² + 2 Re (u* W w) + ‖w‖_W²` of the energy norm of a sum, for
positive semidefinite `W`. -/
theorem PosSemidef.energyNorm_add_sq (hW : W.PosSemidef) (u w : ι → 𝕜) :
    energyNorm W (u + w) ^ 2 =
      energyNorm W u ^ 2 + 2 * re (star u ⬝ᵥ (W *ᵥ w)) + energyNorm W w ^ 2 := by
  simp only [← hW.norm_eq_energyNorm]
  let := W.toSeminormedAddCommGroup hW
  let := W.toInnerProductSpace hW
  rw [@norm_add_sq 𝕜, inner_toInnerProductSpace hW]

/-- The triangle inequality `‖u + w‖_W ≤ ‖u‖_W + ‖w‖_W` for positive semidefinite `W`. -/
theorem PosSemidef.energyNorm_add_le (hW : W.PosSemidef) (u w : ι → 𝕜) :
    energyNorm W (u + w) ≤ energyNorm W u + energyNorm W w := by
  simp only [← hW.norm_eq_energyNorm]
  exact @norm_add_le _ (W.toSeminormedAddCommGroup hW).toSeminormedAddGroup u w

/-- For positive definite `W`, the energy norm of `v` vanishes only for `v = 0`. -/
theorem PosDef.energyNorm_eq_zero_iff (hW : W.PosDef) {v : ι → 𝕜} :
    energyNorm W v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ energyNorm_zero W⟩
  by_contra hv
  have := hW.posSemidef.energyNorm_sq v
  rw [h] at this
  exact (hW.re_dotProduct_pos hv).ne (by simpa using this)

/-- For positive definite `W`, every vector `e` has a `W`-orthogonal projection onto every
subspace `K`: a point `p ∈ K` with `v* W (e − p) = 0` for every `v ∈ K`. -/
theorem PosDef.exists_mem_forall_star_dotProduct_mulVec_sub_eq_zero (hW : W.PosDef)
    (K : Submodule 𝕜 (ι → 𝕜)) (e : ι → 𝕜) :
    ∃ p ∈ K, ∀ v ∈ K, star v ⬝ᵥ (W *ᵥ (e - p)) = 0 := by
  classical
  -- The columns of `V` form a basis of `K`; the projection is `V c` with `c` solving the normal
  -- equations `(Vᴴ W V) c = Vᴴ W e`, whose matrix is positive definite.
  let b := Module.finBasis 𝕜 K
  let V := LinearMap.toMatrix' (K.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hV (a : Fin (Module.finrank 𝕜 K) → 𝕜) : V *ᵥ a = b.equivFun.symm a := by
    simp [V, ← mulVecLin_apply]
  have hinj : Function.Injective V.mulVec := fun a a' h ↦ by
    simp only [hV] at h
    exact b.equivFun.symm.injective (Subtype.ext h)
  have hG := (isUnit_iff_isUnit_det _).1 (hW.conjTranspose_mul_mul_same hinj).isUnit
  set c := (Vᴴ * W * V)⁻¹ *ᵥ (Vᴴ *ᵥ (W *ᵥ e)) with hc
  -- The normal equations `(Vᴴ W V) c = Vᴴ W e`.
  have hnormal : Vᴴ *ᵥ (W *ᵥ (V *ᵥ c)) = Vᴴ *ᵥ (W *ᵥ e) := by
    rw [show Vᴴ *ᵥ (W *ᵥ (V *ᵥ c)) = (Vᴴ * W * V) *ᵥ c by
        simp only [mulVec_mulVec, Matrix.mul_assoc], hc, mulVec_mulVec, mul_nonsing_inv _ hG,
      one_mulVec]
  refine ⟨V *ᵥ c, hV _ ▸ Submodule.coe_mem _, fun v hv ↦ ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, V *ᵥ a = v := ⟨b.equivFun ⟨v, hv⟩, by simp [hV]⟩
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_sub, mulVec_sub, hnormal, sub_self,
    dotProduct_zero]

end Matrix
