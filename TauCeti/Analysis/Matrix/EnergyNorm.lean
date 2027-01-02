/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic

/-!
# The energy norm of a matrix

For a square matrix `W` over `ℝ` or `ℂ`, the energy norm of a vector `v` is
`Matrix.energyNorm W v = √(Re (v* W v))`. For positive semidefinite `W` it is the seminorm of
Mathlib's `Matrix.toSeminormedAddCommGroup`, the one induced by the inner product
`⟪x, y⟫ = x* W y` (`Matrix.PosSemidef.norm_eq_energyNorm`), and for `W = 1` it is the Euclidean
norm (`Matrix.energyNorm_one`). When `W` is not positive semidefinite the square root of a
negative real number is `0` by convention.

The energy operator norm `Matrix.energyOpNorm A M` is the least nonnegative constant bounding
`‖M v‖_A` by a multiple of `‖v‖_A`, with value zero when no such constant exists. For positive
definite `A` it bounds matrix-vector multiplication and is at most `‖A^{1/2} M A^{-1/2}‖`.

Energy norms are how the errors of iterative methods for `A x = b` with positive definite `A` are
measured: the conjugate gradient iterate minimises the energy norm of the error over an affine
Krylov space, and Chebyshev iteration contracts it. Such a minimiser over a translate of a
subspace is characterised by `A`-orthogonality of the error to the subspace
(`Matrix.PosSemidef.forall_energyNorm_sub_le_iff`), and for positive definite `A` it exists and is
unique (`Matrix.PosDef.existsUnique_forall_energyNorm_sub_le`).

## Main definitions

* `Matrix.energyNorm W v`: the energy norm `√(Re (v* W v))`.
* `Matrix.energyOpNorm A M`: the operator norm of `M` in the energy norm of `A`.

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
* `Matrix.energyNorm_mul_mul_conjTranspose`: `‖v‖_(P W Pᴴ) = ‖Pᴴ v‖_W`, and
  `Matrix.energyNorm_mulVec_of_conjTranspose_mul_mul_eq`: `‖M v‖_W = ‖v‖_W` if `Mᴴ W M = W`.
* `Matrix.energyNorm_conjTranspose_mul_self`, `Matrix.PosSemidef.energyNorm_eq_norm_sqrt_mulVec`:
  the energy norm of `v` for `Lᴴ L` is `‖L v‖`, and for a positive semidefinite `A` it is
  `‖A^{1/2} v‖`.
* `Matrix.PosSemidef.l2_opNorm_le_sq_iff_forall_energyNorm_le`: for a positive semidefinite `A`
  and `c ≥ 0`, `‖A‖ ≤ c²` if and only if `‖v‖_A ≤ c ‖v‖` for every `v`.
* `Matrix.PosDef.energyNorm_mulVec_le`, `Matrix.PosDef.energyOpNorm_eq_l2_opNorm`: for positive
  definite `A`, `‖M v‖_A ≤ ‖M‖_A ‖v‖_A` and `‖M‖_A = ‖A^{1/2} M A^{-1/2}‖`.
* `Matrix.PosDef.energyOpNorm_mul_le`, `Matrix.PosDef.energyOpNorm_add_le`,
  `Matrix.PosDef.energyOpNorm_pow_le`: for positive definite `A`, the energy operator norm is
  submultiplicative, satisfies the triangle inequality and bounds powers.
* `Matrix.PosDef.energyOpNorm_eq_l2_opNorm_of_commute`: for positive definite `A`, a matrix
  commuting with `A` has energy operator norm equal to its spectral norm.
* `Matrix.PosDef.isGreatest_energyOpNorm`: if `A` is positive definite and `A M` is Hermitian, then
  on a nonempty index type `‖M‖_A` is the largest modulus of an eigenvalue of `M`.
* `Matrix.energyOpNorm_le_of_posSemidef`: if `0 ≤ c` and `-c A ≤ A M ≤ c A` in the Loewner order,
  then `‖M‖_A ≤ c`.
* `Matrix.PosDef.energyNorm_pow_mulVec_le`: `‖M^k v‖_A ≤ ‖M‖_A^k ‖v‖_A` for positive definite `A`.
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

/-- For a Gram matrix `Lᴴ L`, the energy norm of `v` is the Euclidean norm of `L v`. -/
theorem energyNorm_conjTranspose_mul_self {κ : Type*} [Fintype κ] (L : Matrix κ ι 𝕜)
    (v : ι → 𝕜) : energyNorm (Lᴴ * L) v = ‖WithLp.toLp 2 (L *ᵥ v)‖ := by
  rw [energyNorm_def, EuclideanSpace.norm_eq, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  congr 1
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, map_sum]
  norm_cast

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

/-- A matrix preserving the sesquilinear form of `W` preserves the energy norm of `W`. -/
theorem energyNorm_mulVec_of_conjTranspose_mul_mul_eq {M : Matrix ι ι 𝕜} (hM : Mᴴ * W * M = W)
    (v : ι → 𝕜) : energyNorm W (M *ᵥ v) = energyNorm W v := by
  simpa [hM] using (energyNorm_mul_mul_conjTranspose Mᴴ W v).symm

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
      rw [star_smul, smul_dotProduct, hva, smul_eq_mul]
      simp [star_def, mul_assoc, RCLike.conj_mul]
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

section EnergyOpNorm

open scoped Matrix.Norms.L2Operator MatrixOrder

open scoped Classical in
/-- For a positive semidefinite matrix, the energy norm is the Euclidean norm after applying
its square root. -/
theorem PosSemidef.energyNorm_eq_norm_sqrt_mulVec {A : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    (v : ι → 𝕜) : energyNorm A v = ‖WithLp.toLp 2 (CFC.sqrt A *ᵥ v)‖ := by
  classical
  have h := energyNorm_conjTranspose_mul_self (CFC.sqrt A) v
  simpa only [← star_eq_conjTranspose, (CFC.sqrt_nonneg A).star_eq,
    CFC.sqrt_mul_sqrt_self A hA.nonneg] using h

/-- The operator norm `‖M‖_A` of a matrix `M` in the energy norm of `A`: the least `c ≥ 0` with
`‖M v‖_A ≤ c ‖v‖_A` for every `v`, and the junk value `0` when there is no such `c` (which does
not happen for positive definite `A`). -/
noncomputable def energyOpNorm (A M : Matrix ι ι 𝕜) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ v, energyNorm A (M *ᵥ v) ≤ c * energyNorm A v}

/-- The defining formula of `Matrix.energyOpNorm`. -/
theorem energyOpNorm_def (A M : Matrix ι ι 𝕜) :
    energyOpNorm A M = sInf {c : ℝ | 0 ≤ c ∧ ∀ v, energyNorm A (M *ᵥ v) ≤ c * energyNorm A v} :=
  (rfl)

/-- The energy operator norm is nonnegative. -/
theorem energyOpNorm_nonneg (A M : Matrix ι ι 𝕜) : 0 ≤ energyOpNorm A M :=
  Real.sInf_nonneg fun _ hc ↦ hc.1

/-- A constant `c ≥ 0` with `‖M v‖_A ≤ c ‖v‖_A` for every `v` bounds `‖M‖_A`. -/
theorem energyOpNorm_le {A M : Matrix ι ι 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, energyNorm A (M *ᵥ v) ≤ c * energyNorm A v) : energyOpNorm A M ≤ c :=
  csInf_le ⟨0, fun _ hd ↦ hd.1⟩ ⟨hc, h⟩

variable [DecidableEq ι]

/-- For a positive semidefinite matrix `A` and `c ≥ 0`, the spectral norm satisfies `‖A‖ ≤ c²`
exactly when the energy norm is bounded by `c` times the Euclidean norm, `‖v‖_A ≤ c ‖v‖` for every
`v`. -/
theorem PosSemidef.l2_opNorm_le_sq_iff_forall_energyNorm_le {A : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ^ 2 ↔ ∀ v, energyNorm A v ≤ c * ‖WithLp.toLp 2 v‖ := by
  -- Both sides say that the square root `A^{1/2}`, whose norm squared is `‖A‖`, has norm at most
  -- `c`.
  have hsq : ‖A‖ = ‖CFC.sqrt A‖ ^ 2 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, ← star_eq_conjTranspose,
      (CFC.sqrt_nonneg A).star_eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  rw [hsq, sq_le_sq₀ (norm_nonneg _) hc]
  simp only [hA.energyNorm_eq_norm_sqrt_mulVec]
  exact ⟨fun h v ↦ (l2_opNorm_mulVec _ v).trans (by gcongr),
    fun h ↦ l2_opNorm_le_of_forall_norm_mulVec_le _ hc fun x ↦ h _⟩

/-- For positive definite `A`, `‖M v‖_A ≤ ‖A^{1/2} M A^{-1/2}‖ ‖v‖_A` for every `v`. -/
theorem PosDef.energyNorm_mulVec_le_l2_opNorm_mul {A : Matrix ι ι 𝕜} (hA : A.PosDef)
    (M : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    energyNorm A (M *ᵥ v) ≤ ‖CFC.sqrt A * M * (CFC.sqrt A)⁻¹‖ * energyNorm A v := by
  have hX : (CFC.sqrt A * M * (CFC.sqrt A)⁻¹) *ᵥ (CFC.sqrt A *ᵥ v) = CFC.sqrt A *ᵥ (M *ᵥ v) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA.isUnit_det_sqrt,
      Matrix.mul_one, mulVec_mulVec]
  have h := l2_opNorm_mulVec (CFC.sqrt A * M * (CFC.sqrt A)⁻¹) (WithLp.toLp 2 (CFC.sqrt A *ᵥ v))
  rw [WithLp.ofLp_toLp, hX] at h
  simpa only [hA.posSemidef.energyNorm_eq_norm_sqrt_mulVec,
    PiLp.coe_symm_continuousLinearEquiv] using h

omit [DecidableEq ι] in
/-- For positive definite `A`, `‖M v‖_A ≤ ‖M‖_A ‖v‖_A` for every `v`. -/
theorem PosDef.energyNorm_mulVec_le {A : Matrix ι ι 𝕜} (hA : A.PosDef) (M : Matrix ι ι 𝕜)
    (v : ι → 𝕜) : energyNorm A (M *ᵥ v) ≤ energyOpNorm A M * energyNorm A v := by
  classical
  have hmem : ‖CFC.sqrt A * M * (CFC.sqrt A)⁻¹‖ ∈
      {c : ℝ | 0 ≤ c ∧ ∀ v, energyNorm A (M *ᵥ v) ≤ c * energyNorm A v} :=
    ⟨norm_nonneg _, hA.energyNorm_mulVec_le_l2_opNorm_mul M⟩
  rcases (energyNorm_nonneg A v).eq_or_lt with h0 | hpos
  · have h := hA.energyNorm_mulVec_le_l2_opNorm_mul M v
    rw [← h0, mul_zero] at h ⊢
    exact h
  rw [← div_le_iff₀ hpos, energyOpNorm_def]
  exact le_csInf ⟨_, hmem⟩ fun c hc ↦ (div_le_iff₀ hpos).2 (hc.2 v)

/-- For positive definite `A`, the energy operator norm of `M` equals the spectral norm of
`A^{1/2} M A^{-1/2}`. -/
theorem PosDef.energyOpNorm_eq_l2_opNorm {A : Matrix ι ι 𝕜} (hA : A.PosDef) (M : Matrix ι ι 𝕜) :
    energyOpNorm A M = ‖CFC.sqrt A * M * (CFC.sqrt A)⁻¹‖ := by
  refine le_antisymm (energyOpNorm_le (norm_nonneg _) (hA.energyNorm_mulVec_le_l2_opNorm_mul M)) ?_
  refine l2_opNorm_le_of_forall_norm_mulVec_le _ (energyOpNorm_nonneg _ _) fun w ↦ ?_
  have h := hA.energyNorm_mulVec_le M ((CFC.sqrt A)⁻¹ *ᵥ WithLp.ofLp w)
  simpa only [hA.posSemidef.energyNorm_eq_norm_sqrt_mulVec, PiLp.coe_symm_continuousLinearEquiv,
    mulVec_mulVec, Matrix.mul_nonsing_inv _ hA.isUnit_det_sqrt, one_mulVec,
    WithLp.toLp_ofLp, Matrix.mul_assoc] using h

omit [DecidableEq ι] in
/-- The energy operator norm of the zero matrix is zero. -/
@[simp]
theorem energyOpNorm_zero (A : Matrix ι ι 𝕜) : energyOpNorm A 0 = 0 := by
  apply le_antisymm _ (energyOpNorm_nonneg _ _)
  exact energyOpNorm_le le_rfl fun v ↦ by simp

/-- The energy operator norm of the identity is at most one, including on an empty index type. -/
theorem energyOpNorm_one_le (A : Matrix ι ι 𝕜) : energyOpNorm A 1 ≤ 1 :=
  energyOpNorm_le zero_le_one fun v ↦ by simp

omit [DecidableEq ι] in
/-- The energy operator norm of a product is at most the product of the energy operator norms. -/
theorem PosDef.energyOpNorm_mul_le {A : Matrix ι ι 𝕜} (hA : A.PosDef) (M N : Matrix ι ι 𝕜) :
    energyOpNorm A (M * N) ≤ energyOpNorm A M * energyOpNorm A N := by
  apply energyOpNorm_le (mul_nonneg (energyOpNorm_nonneg _ _) (energyOpNorm_nonneg _ _))
  intro v
  rw [← mulVec_mulVec, mul_assoc]
  exact (hA.energyNorm_mulVec_le M _).trans
    (mul_le_mul_of_nonneg_left (hA.energyNorm_mulVec_le N v) (energyOpNorm_nonneg _ _))

omit [DecidableEq ι] in
/-- The energy operator norm of a sum is at most the sum of the energy operator norms. -/
theorem PosDef.energyOpNorm_add_le {A : Matrix ι ι 𝕜} (hA : A.PosDef) (M N : Matrix ι ι 𝕜) :
    energyOpNorm A (M + N) ≤ energyOpNorm A M + energyOpNorm A N := by
  apply energyOpNorm_le (add_nonneg (energyOpNorm_nonneg _ _) (energyOpNorm_nonneg _ _))
  intro v
  rw [add_mulVec, add_mul]
  exact (hA.posSemidef.energyNorm_add_le _ _).trans
    (add_le_add (hA.energyNorm_mulVec_le M v) (hA.energyNorm_mulVec_le N v))

/-- For positive definite `A`, a matrix commuting with `A` has energy operator norm equal to its
spectral norm. -/
theorem PosDef.energyOpNorm_eq_l2_opNorm_of_commute {A M : Matrix ι ι 𝕜} (hA : A.PosDef)
    (h : Commute A M) : energyOpNorm A M = ‖M‖ := by
  rw [hA.energyOpNorm_eq_l2_opNorm, h.cfcSqrt.eq,
    Matrix.mul_nonsing_inv_cancel_right _ _ hA.isUnit_det_sqrt]

/-- For positive definite `A`, `‖M ^ k v‖_A ≤ ‖M‖_A ^ k ‖v‖_A`. -/
theorem PosDef.energyNorm_pow_mulVec_le {A : Matrix ι ι 𝕜} (hA : A.PosDef) (M : Matrix ι ι 𝕜)
    (k : ℕ) (v : ι → 𝕜) :
    energyNorm A (M ^ k *ᵥ v) ≤ energyOpNorm A M ^ k * energyNorm A v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', ← mulVec_mulVec, mul_assoc]
    exact (hA.energyNorm_mulVec_le M _).trans
      (mul_le_mul_of_nonneg_left ih (energyOpNorm_nonneg _ _))

/-- The energy operator norm of a matrix power is at most the power of the energy operator norm,
including for the zeroth power. -/
theorem PosDef.energyOpNorm_pow_le {A : Matrix ι ι 𝕜} (hA : A.PosDef)
    (M : Matrix ι ι 𝕜) (k : ℕ) : energyOpNorm A (M ^ k) ≤ energyOpNorm A M ^ k := by
  exact energyOpNorm_le (pow_nonneg (energyOpNorm_nonneg _ _) k) (hA.energyNorm_pow_mulVec_le M k)

/-- **The energy norm is the spectral radius.** If `A` is positive definite and `A * M` is
Hermitian, that is, `M` is self-adjoint for the energy inner product, then on a nonempty index
type the energy operator norm of `M` is the largest modulus of an eigenvalue of `M`. -/
theorem PosDef.isGreatest_energyOpNorm [Nonempty ι] {A M : Matrix ι ι 𝕜} (hA : A.PosDef)
    (hM : (A * M).IsHermitian) :
    IsGreatest ((fun μ : 𝕜 ↦ ‖μ‖) '' spectrum 𝕜 M) (energyOpNorm A M) := by
  -- `M` is similar to the Hermitian matrix `A^{1/2} M A^{-1/2}`, whose spectral norm is `‖M‖_A`.
  have hB : (CFC.sqrt A * M * (CFC.sqrt A)⁻¹).IsHermitian := by
    convert isHermitian_inv_sqrt_mul_mul_inv_sqrt A hM using 2
    calc
      _ = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A * M) := by
        simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hA.isUnit_det_sqrt]
      _ = _ := by rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hu : IsUnit (CFC.sqrt A) := (isUnit_iff_isUnit_det _).2 hA.isUnit_det_sqrt
  have hspec : spectrum 𝕜 M = spectrum 𝕜 (CFC.sqrt A * M * (CFC.sqrt A)⁻¹) := by
    rw [← hu.unit_spec, ← coe_units_inv, spectrum.units_conjugate]
  rw [hspec, hA.energyOpNorm_eq_l2_opNorm, hB.l2_opNorm_eq_norm_eigenvalues,
    hB.spectrum_eq_image_range]
  simpa only [← Set.range_comp, Function.comp_def, RCLike.norm_ofReal, Real.norm_eq_abs] using
    IsGreatest.pi_norm hB.eigenvalues

omit [DecidableEq ι] in
/-- If `-c A ≤ A M ≤ c A` in the Loewner order, with `0 ≤ c`, then the energy operator norm of `M`
is at most `c`. -/
theorem energyOpNorm_le_of_posSemidef {A M : Matrix ι ι 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (hlower : (c • A + A * M).PosSemidef) (hupper : (c • A - A * M).PosSemidef) :
    energyOpNorm A M ≤ c := by
  refine energyOpNorm_le hc fun v ↦ ?_
  set w := M *ᵥ v with hw
  have hG : (A * M).IsHermitian := by
    have h := (hlower.isHermitian.sub hupper.isHermitian).smul (IsSelfAdjoint.all (2⁻¹ : ℝ))
    convert h using 1
    module
  -- `2 Re (w* A M y) ≤ c (w* A w + y* A y)`, by polarization of the form of `A M`.
  have key (y : ι → 𝕜) : 2 * re (star w ⬝ᵥ ((A * M) *ᵥ y)) ≤
      c * (re (star w ⬝ᵥ (A *ᵥ w)) + re (star y ⬝ᵥ (A *ᵥ y))) := by
    have h₁ := hupper.re_dotProduct_nonneg (w + y)
    have h₂ := hlower.re_dotProduct_nonneg (w - y)
    have hsymm : re (star y ⬝ᵥ ((A * M) *ᵥ w)) = re (star w ⬝ᵥ ((A * M) *ᵥ y)) := by
      rw [← hG.star_dotProduct_mulVec_comm w y, ← starRingEnd_apply, RCLike.conj_re]
    simp only [sub_mulVec, add_mulVec, smul_mulVec, mulVec_add, mulVec_sub, star_add, star_sub,
      dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_smul, map_add,
      map_sub, RCLike.smul_re] at h₁ h₂
    linarith
  have hself : re (star w ⬝ᵥ ((A * M) *ᵥ v)) = re (star w ⬝ᵥ (A *ᵥ w)) := by
    rw [hw, mulVec_mulVec]
  rw [energyNorm_def, energyNorm_def]
  rcases hc.eq_or_lt with rfl | hc
  · have h := key v
    rw [hself] at h
    rw [Real.sqrt_eq_zero'.2 (by linarith), zero_mul]
  · -- Take `y = c v`.
    have h := key (c • v)
    simp only [mulVec_smul, dotProduct_smul, star_smul, star_trivial, smul_dotProduct,
      RCLike.smul_re, hself] at h
    rw [← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg c)]
    exact Real.sqrt_le_sqrt (le_of_mul_le_mul_left (by linarith) hc)

end EnergyOpNorm

end Matrix
