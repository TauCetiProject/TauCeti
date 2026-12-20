/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Sqrt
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
Krylov space, and Chebyshev iteration contracts it. Such a minimiser is characterised by
`A`-orthogonality of the error to the subspace, and the existence of an `A`-orthogonal
projection onto any subspace
(`Matrix.PosDef.exists_mem_forall_star_dotProduct_mulVec_sub_eq_zero`) gives the existence of
the minimiser.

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
* `Matrix.energyNorm_conjTranspose_mul_self`, `Matrix.PosSemidef.energyNorm_eq_norm_sqrt_mulVec`:
  the energy norm of `v` for `Lᴴ L` is `‖L v‖`, and for a positive semidefinite `A` it is
  `‖A^{1/2} v‖`.
* `Matrix.PosDef.energyNorm_mulVec_le`, `Matrix.PosDef.energyOpNorm_eq_l2_opNorm`: for positive
  definite `A`, `‖M v‖_A ≤ ‖M‖_A ‖v‖_A` and `‖M‖_A = ‖A^{1/2} M A^{-1/2}‖`.
* `Matrix.PosDef.energyOpNorm_mul_le`, `Matrix.PosDef.energyOpNorm_add_le`,
  `Matrix.PosDef.energyOpNorm_pow_le`: for positive definite `A`, the energy operator norm is
  submultiplicative, satisfies the triangle inequality and bounds powers.
* `Matrix.PosDef.energyOpNorm_eq_l2_opNorm_of_commute`: for positive definite `A`, a matrix
  commuting with `A` has energy operator norm equal to its spectral norm.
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

/-- The energy operator norm of a matrix power is at most the power of the energy operator norm,
including for the zeroth power. -/
theorem PosDef.energyOpNorm_pow_le {A : Matrix ι ι 𝕜} (hA : A.PosDef)
    (M : Matrix ι ι 𝕜) (k : ℕ) : energyOpNorm A (M ^ k) ≤ energyOpNorm A M ^ k := by
  induction k with
  | zero => simpa using energyOpNorm_one_le A
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (hA.energyOpNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (energyOpNorm_nonneg _ _))

/-- For positive definite `A`, a matrix commuting with `A` has energy operator norm equal to its
spectral norm. -/
theorem PosDef.energyOpNorm_eq_l2_opNorm_of_commute {A M : Matrix ι ι 𝕜} (hA : A.PosDef)
    (h : Commute A M) : energyOpNorm A M = ‖M‖ := by
  rw [hA.energyOpNorm_eq_l2_opNorm, h.cfcSqrt.eq, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hA.isUnit_det_sqrt, Matrix.mul_one]

end EnergyOpNorm

end Matrix
