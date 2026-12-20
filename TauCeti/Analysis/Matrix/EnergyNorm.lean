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
Krylov space, and Chebyshev iteration contracts it. Such a minimiser over a translate of a
subspace is characterised by `A`-orthogonality of the error to the subspace
(`Matrix.PosSemidef.forall_energyNorm_sub_le_iff`), and for positive definite `A` it exists and is
unique (`Matrix.PosDef.existsUnique_forall_energyNorm_sub_le`).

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
* `Matrix.PosSemidef.forall_energyNorm_sub_le_iff`: for positive semidefinite `W`, a point `x` of
  `x₀ + K` minimises `‖· − e‖_W` there if and only if `v* W (x − e) = 0` for every `v ∈ K`.
* `Matrix.PosDef.existsUnique_forall_energyNorm_sub_le`: for positive definite `W`, the minimiser
  of `‖· − e‖_W` on `x₀ + K` exists and is unique.
* `Matrix.energyNorm_mul_mul_conjTranspose`: `‖v‖_(P W Pᴴ) = ‖Pᴴ v‖_W`.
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
theorem energyNorm_sub_rev (W : Matrix ι ι 𝕜) (u w : ι → 𝕜) :
    energyNorm W (u - w) = energyNorm W (w - u) := by
  rw [← energyNorm_neg, neg_sub]

/-- The energy norm is absolutely homogeneous: `‖c • v‖_W = ‖c‖ ‖v‖_W`. -/
theorem energyNorm_smul (W : Matrix ι ι 𝕜) (c : 𝕜) (v : ι → 𝕜) :
    energyNorm W (c • v) = ‖c‖ * energyNorm W v := by
  have h : star (c • v) ⬝ᵥ (W *ᵥ (c • v)) = ((‖c‖ ^ 2 : ℝ) : 𝕜) * (star v ⬝ᵥ (W *ᵥ v)) := by
    simp [mulVec_smul, ← mul_assoc, RCLike.mul_conj]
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
    simp [hc, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hG]
  refine ⟨V *ᵥ c, hV _ ▸ Submodule.coe_mem _, fun v hv ↦ ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, V *ᵥ a = v := ⟨b.equivFun ⟨v, hv⟩, by simp [hV]⟩
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_sub, mulVec_sub, hnormal, sub_self,
    dotProduct_zero]

/-- The energy norm of a congruence: `‖v‖_(P W Pᴴ) = ‖Pᴴ v‖_W`, for any rectangular `P`. -/
theorem energyNorm_mul_mul_conjTranspose {κ : Type*} [Fintype κ] (P : Matrix κ ι 𝕜)
    (W : Matrix ι ι 𝕜) (v : κ → 𝕜) : energyNorm (P * W * Pᴴ) v = energyNorm W (Pᴴ *ᵥ v) := by
  rw [energyNorm_def, energyNorm_def, star_mulVec, conjTranspose_conjTranspose,
    ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

/-- **Pythagoras for the energy norm.** If `W` is positive semidefinite and `y − x` is
`W`-orthogonal to `x − e`, then `‖y − e‖_W² = ‖x − e‖_W² + ‖y − x‖_W²`. -/
theorem PosSemidef.energyNorm_sub_sq_of_star_dotProduct_mulVec_eq_zero (hW : W.PosSemidef)
    {x y e : ι → 𝕜} (h : star (y - x) ⬝ᵥ (W *ᵥ (x - e)) = 0) :
    energyNorm W (y - e) ^ 2 = energyNorm W (x - e) ^ 2 + energyNorm W (y - x) ^ 2 := by
  rw [← sub_add_sub_cancel y x e, hW.energyNorm_add_sq, h, map_zero, mul_zero, add_zero, add_comm]

/-- For positive semidefinite `W` and a subspace `K`, a point `x` of `x₀ + K` minimises the energy
norm `‖y − e‖_W` over `y ∈ x₀ + K` if and only if `x − e` is `W`-orthogonal to `K`. -/
theorem PosSemidef.forall_energyNorm_sub_le_iff (hW : W.PosSemidef) {K : Submodule 𝕜 (ι → 𝕜)}
    {x₀ x e : ι → 𝕜} (hx : x - x₀ ∈ K) :
    (∀ y, y - x₀ ∈ K → energyNorm W (x - e) ≤ energyNorm W (y - e)) ↔
      ∀ v ∈ K, star v ⬝ᵥ (W *ᵥ (x - e)) = 0 := by
  refine ⟨fun hmin v hv ↦ ?_, fun horth y hy ↦ ?_⟩
  · -- Compare `x` with `x − t a v`, where `a = v* W (x − e)` and `t = 1 / (‖v‖_W² + 1)`.
    by_contra ha
    obtain ⟨a, hva⟩ : ∃ a, star v ⬝ᵥ (W *ᵥ (x - e)) = a := ⟨_, rfl⟩
    rw [hva] at ha
    obtain ⟨t, ht, htq⟩ : ∃ t : ℝ, 0 < t ∧ t * energyNorm W v ^ 2 ≤ 1 := by
      have hq : 0 < energyNorm W v ^ 2 + 1 := by positivity
      exact ⟨(energyNorm W v ^ 2 + 1)⁻¹, inv_pos.2 hq, (inv_mul_le_one₀ hq).2 (by linarith)⟩
    have hle := hmin ((-(t * a) : 𝕜) • v + x) (by
      rw [add_sub_assoc]
      exact add_mem (K.smul_mem _ hv) hx)
    have hcross : star ((-(t * a) : 𝕜) • v) ⬝ᵥ (W *ᵥ (x - e)) = ((-(t * ‖a‖ ^ 2) : ℝ) : 𝕜) := by
      rw [star_smul, smul_dotProduct, hva, smul_eq_mul, star_neg, star_mul', star_def, conj_ofReal,
        neg_mul, mul_assoc, RCLike.conj_mul, ofReal_neg, ofReal_mul, ofReal_pow]
    have hw : energyNorm W ((-(t * a) : 𝕜) • v) ^ 2 = t ^ 2 * ‖a‖ ^ 2 * energyNorm W v ^ 2 := by
      rw [energyNorm_smul, norm_neg, norm_mul, norm_ofReal, abs_of_pos ht, mul_pow, mul_pow]
    have hsq := pow_le_pow_left₀ (energyNorm_nonneg _ _) hle 2
    rw [add_sub_assoc, hW.energyNorm_add_sq, hcross, ofReal_re, hw] at hsq
    have hta : 0 < t * ‖a‖ ^ 2 := by have := norm_pos_iff.2 ha; positivity
    nlinarith [mul_le_mul_of_nonneg_left htq hta.le]
  · have hyx : y - x ∈ K := by simpa using sub_mem hy hx
    have h := hW.energyNorm_sub_sq_of_star_dotProduct_mulVec_eq_zero (horth _ hyx)
    refine (pow_le_pow_iff_left₀ (energyNorm_nonneg _ _) (energyNorm_nonneg _ _) two_ne_zero).1 ?_
    exact h ▸ le_add_of_nonneg_right (sq_nonneg _)

/-- For positive definite `W`, every translate `x₀ + K` of a subspace contains exactly one point
`x` that minimises the energy norm `‖x − e‖_W` of the difference to a given vector `e`. -/
theorem PosDef.existsUnique_forall_energyNorm_sub_le (hW : W.PosDef) (K : Submodule 𝕜 (ι → 𝕜))
    (x₀ e : ι → 𝕜) :
    ∃! x, x - x₀ ∈ K ∧ ∀ y, y - x₀ ∈ K → energyNorm W (x - e) ≤ energyNorm W (y - e) := by
  obtain ⟨p, hp, hpo⟩ := hW.exists_mem_forall_star_dotProduct_mulVec_sub_eq_zero K (x₀ - e)
  have hx : x₀ - p - x₀ ∈ K := by simpa using hp
  have horth : ∀ v ∈ K, star v ⬝ᵥ (W *ᵥ (x₀ - p - e)) = 0 := by
    simpa only [sub_right_comm] using hpo
  refine ⟨x₀ - p, ⟨hx, (hW.posSemidef.forall_energyNorm_sub_le_iff hx).2 horth⟩, fun z hz ↦ ?_⟩
  have hzx : z - (x₀ - p) ∈ K := by
    rw [← sub_sub_sub_cancel_right z _ x₀]
    exact sub_mem hz.1 hx
  have h := hW.posSemidef.energyNorm_sub_sq_of_star_dotProduct_mulVec_eq_zero (horth _ hzx)
  have hle := pow_le_pow_left₀ (energyNorm_nonneg _ _) (hz.2 _ hx) 2
  have hzero : energyNorm W (z - (x₀ - p)) = 0 := by
    nlinarith [energyNorm_nonneg W (z - (x₀ - p))]
  exact sub_eq_zero.1 (hW.energyNorm_eq_zero_iff.1 hzero)

end Matrix
