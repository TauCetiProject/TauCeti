/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Conjugation
public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.QuantumGroups.FreeOrthogonal.Admissible

/-!
# The antilinear map of a free orthogonal parameter

For a matrix satisfying `F * F.map star = c • 1`, with real nonzero `c`, the normalized
antilinear map is `J(v) = F conjugate(v) / sqrt(abs(c))`. It squares to the sign of `c`.
It preserves the Hilbert norm exactly when `F` is proportional to a unitary matrix,
equivalently when the Hilbert–Schmidt bound is an equality. Thus the signed self-duality
associated with a free orthogonal parameter need not be antiunitary on the underlying
Hilbert space.

## References

* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  §2.5, for signed self-conjugate objects.
* S. Malacarne, *Woronowicz's Tannaka–Krein duality and free orthogonal quantum groups*,
  §2, for the matrix parameter and its conjugate equations.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The normalized antilinear map `v ↦ F conjugate(v) / sqrt(abs(c))` of a free orthogonal
parameter. Its definition also makes sense without the parameter relation. -/
def normalizedConjugation (F : Matrix n n 𝕜) (c : ℝ) :
    EuclideanSpace 𝕜 n →ₗ⋆[𝕜] EuclideanSpace 𝕜 n :=
  (toEuclideanCLM (𝕜 := 𝕜) (((Real.sqrt |c| : ℝ) : 𝕜)⁻¹ • F)).toLinearMap.comp
    (EuclideanSpace.basisFun n 𝕜).conjugation.toLinearEquiv.toLinearMap

/-- The normalized antilinear map is the normalized matrix operator after coordinate
conjugation in the standard orthonormal basis. -/
theorem normalizedConjugation_apply (F : Matrix n n 𝕜) (c : ℝ)
    (x : EuclideanSpace 𝕜 n) :
    F.normalizedConjugation c x =
      toEuclideanCLM (𝕜 := 𝕜) (((Real.sqrt |c| : ℝ) : 𝕜)⁻¹ • F)
        ((EuclideanSpace.basisFun n 𝕜).conjugation x) := (rfl)

/-- The coordinates of the normalized antilinear map. -/
@[simp] theorem normalizedConjugation_apply_apply (F : Matrix n n 𝕜) (c : ℝ)
    (x : EuclideanSpace 𝕜 n) (i : n) :
    F.normalizedConjugation c x i =
      ((Real.sqrt |c| : ℝ) : 𝕜)⁻¹ * ∑ j, F i j * star (x j) := by
  rw [normalizedConjugation_apply, toEuclideanCLM_apply_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (EuclideanSpace.basisFun n 𝕜).conjugation x j = star (x j) := by
    rw [← EuclideanSpace.basisFun_inner, OrthonormalBasis.inner_conjugation,
      EuclideanSpace.basisFun_inner, starRingEnd_apply]
  simp [hj, mul_assoc]

/-- The square of the normalized antilinear map is multiplication by the sign of `c`.
The formula also holds at `c = 0`, using totalized inversion. -/
theorem normalizedConjugation_normalizedConjugation (F : Matrix n n 𝕜) {c : ℝ}
    (hF : F * F.map star = (c : 𝕜) • 1) (x : EuclideanSpace 𝕜 n) :
    F.normalizedConjugation c (F.normalizedConjugation c x) = ((c / |c| : ℝ) : 𝕜) • x := by
  let A := ((Real.sqrt |c| : ℝ) : 𝕜)⁻¹ • F
  have hA : A * A.map star = ((c / |c| : ℝ) : 𝕜) • 1 := by
    dsimp only [A]
    rw [Matrix.map_smul' star _ _ star_mul', smul_mul_smul_comm, hF,
      smul_smul, star_inv₀, RCLike.star_def, RCLike.conj_ofReal]
    congr 1
    rw [← sq, inv_pow, ← RCLike.ofReal_pow, Real.sq_sqrt (abs_nonneg c)]
    simp [div_eq_mul_inv, mul_comm]
  have hj (y : EuclideanSpace 𝕜 n) :
      WithLp.ofLp (F.normalizedConjugation c y) = A *ᵥ star (WithLp.ofLp y) := by
    ext i
    simp [A, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hstar : star (A *ᵥ star (WithLp.ofLp x)) = A.map star *ᵥ WithLp.ofLp x := by
    rw [star_mulVec, star_star, ← mulVec_transpose, conjTranspose_transpose]
  apply WithLp.ofLp_injective
  rw [hj, hj, hstar, mulVec_mulVec, hA, smul_mulVec, one_mulVec]
  rfl

/-- The normalized antilinear map of an admissible parameter is bijective, even when it
does not preserve the Hilbert norm. -/
theorem bijective_normalizedConjugation (F : Matrix n n 𝕜) {c : ℝ}
    (hF : F * F.map star = (c : 𝕜) • 1) (hc : c ≠ 0) :
    Function.Bijective (F.normalizedConjugation c) := by
  have hs : ((c / |c| : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast div_ne_zero hc (abs_ne_zero.2 hc)
  have hJJ : Function.Bijective (F.normalizedConjugation c ∘ F.normalizedConjugation c) := by
    simpa only [Function.comp_def, normalizedConjugation_normalizedConjugation F hF] using
      (isUnit_iff_ne_zero.2 hs).smul_bijective (β := EuclideanSpace 𝕜 n)
  exact ⟨hJJ.injective.of_comp, hJJ.surjective.of_comp⟩

/-- The normalized antilinear map is isometric exactly when its normalized matrix is unitary. -/
theorem isometry_normalizedConjugation_iff_mem_unitaryGroup (F : Matrix n n 𝕜) (c : ℝ) :
    Isometry (F.normalizedConjugation c) ↔
      ((Real.sqrt |c| : ℝ) : 𝕜)⁻¹ • F ∈ unitaryGroup n 𝕜 := by
  rw [AddMonoidHomClass.isometry_iff_norm,
    mem_unitaryGroup_iff_inner_toEuclideanCLM,
    ← LinearMap.norm_map_iff_inner_map_map]
  constructor
  · intro h x
    simpa only [normalizedConjugation_apply, OrthonormalBasis.conjugation_conjugation,
      LinearIsometryEquiv.norm_map] using h ((EuclideanSpace.basisFun n 𝕜).conjugation x)
  · intro h x
    rw [normalizedConjugation_apply, h, LinearIsometryEquiv.norm_map]

/-- For an admissible free orthogonal parameter, the normalized antilinear map is isometric
exactly when the Hilbert–Schmidt bound is an equality. -/
theorem isometry_normalizedConjugation_iff_sum_norm_sq_eq (F : Matrix n n 𝕜) {c : ℝ}
    (hF : F * F.map star = (c : 𝕜) • 1) (hc : c ≠ 0) :
    Isometry (F.normalizedConjugation c) ↔
      ∑ i, ∑ j, ‖F i j‖ ^ 2 = Fintype.card n * |c| := by
  rw [isometry_normalizedConjugation_iff_mem_unitaryGroup]
  constructor
  · intro hU
    have hs : F = ((Real.sqrt |c| : ℝ) : 𝕜) •
        (((Real.sqrt |c| : ℝ) : 𝕜)⁻¹ • F) := by
      rw [smul_inv_smul₀ (by exact_mod_cast (Real.sqrt_pos.2 (abs_pos.2 hc)).ne')]
    exact (F.sum_norm_sq_eq_card_mul_abs_iff hF).2 ⟨_, _, hU, hs⟩
  · intro h
    exact inv_sqrt_smul_mem_unitaryGroup_of_mul_conjTranspose_eq (abs_pos.2 hc)
      (F.mul_conjTranspose_eq_of_sum_norm_sq_eq hF h)

/-- For an admissible free orthogonal parameter, the normalized antilinear map is isometric
exactly when the parameter is proportional to a unitary matrix. -/
theorem isometry_normalizedConjugation_iff_exists_unitary (F : Matrix n n 𝕜) {c : ℝ}
    (hF : F * F.map star = (c : 𝕜) • 1) (hc : c ≠ 0) :
    Isometry (F.normalizedConjugation c) ↔
      ∃ r : 𝕜, ∃ U ∈ unitaryGroup n 𝕜, F = r • U := by
  rw [isometry_normalizedConjugation_iff_sum_norm_sq_eq F hF hc,
    sum_norm_sq_eq_card_mul_abs_iff F hF]

/-- The antiunitary map of an admissible free orthogonal parameter proportional to a unitary
matrix, bundled as a conjugate-linear isometric equivalence. -/
def normalizedConjugationIsometryEquiv (F : Matrix n n 𝕜) {c : ℝ}
    (hF : F * F.map star = (c : 𝕜) • 1) (hc : c ≠ 0)
    (hU : ∃ r : 𝕜, ∃ U ∈ unitaryGroup n 𝕜, F = r • U) :
    EuclideanSpace 𝕜 n ≃ₗᵢ⋆[𝕜] EuclideanSpace 𝕜 n :=
  { LinearEquiv.ofBijective (F.normalizedConjugation c)
      (F.bijective_normalizedConjugation hF hc) with
    norm_map' := (AddMonoidHomClass.isometry_iff_norm _).1
      ((F.isometry_normalizedConjugation_iff_exists_unitary hF hc).2 hU) }

/-- The bundled antiunitary acts by the normalized antilinear map. -/
@[simp] theorem normalizedConjugationIsometryEquiv_apply (F : Matrix n n 𝕜) {c : ℝ}
    (hF : F * F.map star = (c : 𝕜) • 1) (hc : c ≠ 0)
    (hU : ∃ r : 𝕜, ∃ U ∈ unitaryGroup n 𝕜, F = r • U) (x : EuclideanSpace 𝕜 n) :
    F.normalizedConjugationIsometryEquiv hF hc hU x = F.normalizedConjugation c x := (rfl)

end Matrix
