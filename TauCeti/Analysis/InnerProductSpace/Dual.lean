/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
-- Private: the norms of `re` and `im` are used only in proofs.
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Complex.Basic

/-!
# The Riesz isomorphism and the positive dual metric

On a Hilbert space `E`, the Riesz isomorphism `InnerProductSpace.toDual 𝕜 E` is the map
`innerSL 𝕜 : E →L⋆[𝕜] StrongDual 𝕜 E`, upgraded to a conjugate-linear isometric equivalence. So its
inverse undoes `innerSL` on either side. Over `ℝ`, the Riesz representatives of the real and
imaginary parts of a complex-valued covector are its two gradients.

The Riesz operator `InnerProductSpace.continuousLinearMapOfBilin B` of a sesquilinear form `B`
depends continuously on `B`. Over `ℝ`, the Riesz operator of a bilinear form `k` is natural:
pulling `k` back along a linear isometry equivalence conjugates it.

In finite dimension, `InnerProductSpace.dualMetric` is the positive Hermitian form on the
algebraic dual transported through Riesz duality. Since Riesz duality is conjugate-linear,
its formula reverses the two slots. For these metrics, the adjoint of the transpose
`T.dualMap` is the transpose of the Hermitian adjoint, `T.adjoint.dualMap`.
No inner product instance on the algebraic dual is installed.

## Main results

* `InnerProductSpace.toDual_eq_innerSL`: `toDual 𝕜 E w = innerSL 𝕜 w`.
* `InnerProductSpace.toDual_symm_innerSL`: `(toDual 𝕜 E).symm (innerSL 𝕜 w) = w`.
* `InnerProductSpace.innerSL_toDual_symm`: `innerSL 𝕜 ((toDual 𝕜 E).symm q) = q`.
* `InnerProductSpace.inner_toDual_symm_right`: `⟪x, (toDual 𝕜 E).symm q⟫ = conj (q x)`.
* `InnerProductSpace.inner_toDual_symm_comp_inr`: for a functional `φ` on `F × E`,
  `⟪(toDual 𝕜 E).symm (φ ∘ inr), w⟫ = φ (0, w)`.
* `InnerProductSpace.apply_eq_apply_zero_add_inner_toDual_symm_comp_inr`: for a functional `φ`
  on `F × E`, `φ (a, w) = φ (a, 0) + ⟪(toDual 𝕜 E).symm (φ ∘ inr), w⟫`.
* `InnerProductSpace.toDual_self_symm_apply`: on the scalar field,
  `(toDual 𝕜 𝕜).symm q = conj (q 1)`.
* `InnerProductSpace.reRiesz`, `InnerProductSpace.re_inner_reRiesz`: for a complex isomorphism
  `e : W ≃L[ℂ] W'` onto a complex Hilbert space, the real-linear map sending a real functional `f`
  on `W` to the vector `w` of `W'` with `Re ⟪w', w⟫ = f (e⁻¹ w')` for every `w'`.
* `InnerProductSpace.apply_toDual_symm_eq_conj`: `β(α♯) = conj (α(β♯))`, writing `α♯` for
  `(toDual 𝕜 E).symm α`.
* `InnerProductSpace.apply_toDual_symm_self`: `q(q♯) = ‖q‖²`.
* `InnerProductSpace.toDual_symm_eq_sum`: `q♯ = ∑ᵢ conj (q(eᵢ)) eᵢ` in an orthonormal basis `eᵢ`.
* `InnerProductSpace.toDualSymmL`: over `ℝ`, the inverse Riesz map `q ↦ q♯` as a continuous
  linear map.
* `InnerProductSpace.isInvertible_of_apply_apply_eq_mul_inner`: over `ℝ`, a bilinear form that is
  a nonzero multiple of the inner product is invertible as a map to the dual.
* `InnerProductSpace.continuousLinearMapOfBilin_innerSL`: the Riesz operator of the real inner
  product is the identity.
* `InnerProductSpace.continuous_continuousLinearMapOfBilin`: the Riesz operator depends
  continuously on the sesquilinear form.
* `InnerProductSpace.ker_continuousLinearMapOfBilin`: the Riesz operator of a form has the kernel
  of the form.
* `InnerProductSpace.continuousLinearMapOfBilin_neg`: the Riesz operator of `-B` is the negative
  of that of `B`.
* `InnerProductSpace.continuousLinearMapOfBilin_smul`: the Riesz operator of `w • B` is
  `conj w` times that of `B`.
* `InnerProductSpace.adjoint_continuousLinearMapOfBilin_of_eq_star`: the adjoint of the Riesz
  operator of `B` represents the adjoint form `(u, v) ↦ conj (B v u)`.
* `InnerProductSpace.adjoint_continuousLinearMapOfBilin`: over `ℝ`, the adjoint of the Riesz
  operator represents the transposed form.
* `InnerProductSpace.isSelfAdjoint_continuousLinearMapOfBilin` and
  `InnerProductSpace.isUnit_continuousLinearMapOfBilin`: over `ℝ`, the Riesz operator of a
  symmetric form is self-adjoint, and in finite dimension that of a nondegenerate form is
  invertible.
* `InnerProductSpace.isSymmetric_continuousLinearMapOfBilin`: over `ℝ`, the Riesz operator of a
  symmetric form is symmetric.
* `InnerProductSpace.norm_continuousLinearMapOfBilin_apply`: the Riesz representative of a
  partially evaluated form has the same norm as the resulting covector.
* `InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_pos`: a strictly positive real form
  in finite dimension has an invertible Riesz operator.
* `ContinuousLinearMap.continuousLinearMapOfBilin_bilinearComp`: pulling a real bilinear form back
  along a linear isometry equivalence conjugates its Riesz operator.
* `ContinuousLinearMap.reGradient P`, `ContinuousLinearMap.imGradient P`: the vectors
  representing the real and imaginary parts of a complex-valued covector `P`, with
  `⟪P.reGradient, v⟫ = Re (P v)`, `⟪P.imGradient, v⟫ = Im (P v)` and norms at most `‖P‖`.
* `ContinuousLinearMap.reGradient_restrictScalars`: for a complex linear functional `φ` on a
  complex Hilbert space, `φ.reGradient` is the vector representing `φ`.
* `ContinuousLinearMap.exists_spatial_representative`: the spatial part of a covector on `ℝ × ℝⁿ`
  is represented by a vector with the same norm.
* `OrthonormalBasis.exists_inner_eq_re_and_inner_eq_im`: in a space with a finite orthonormal
  basis, the real and imaginary parts of a complex-valued covector are represented by vectors.
* `OrthonormalBasis.sum_smul_apply_eq_add`: if `g₁` and `p` represent the real and imaginary parts
  of `L : E → ℂ`, then `∑ᵢ L(bᵢ) T(bᵢ) = T g₁ + i T p` for every real-linear `T`.
* `InnerProductSpace.dualMetric`: the Hermitian form on the algebraic dual transported by Riesz.
* `InnerProductSpace.dualMetric_innerₛₗ`: its value on Riesz functionals is `⟪y, x⟫`.
* `InnerProductSpace.isPosSemidef_dualMetric`: the dual metric is Hermitian and
  positive semidefinite.
* `InnerProductSpace.dualMetric_self_eq_zero_iff`: a functional has zero square norm iff it is zero.
* `LinearMap.dualMetric_dualMap_left`: transposition and Hermitian adjunction commute.
* `TauCeti.toDualRealL`, `TauCeti.toDualSymmRealL`: for a complex inner product space `W`, the
  conjugate-linear Riesz map `♭ w = ⟪w, ·⟫` and, for complete `W`, its inverse, as continuous
  real-linear maps between `W` and `StrongDual ℂ W`.
* `LinearIndependent.innerSL`: the functionals `⟪vᵢ, ·⟫` of a linearly independent family are
  linearly independent.
-/

public section

open scoped ContDiff

namespace InnerProductSpace

/-- The Riesz operator of the reference inner product is the identity. -/
@[simp]
theorem continuousLinearMapOfBilin_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    continuousLinearMapOfBilin (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) = 1 := by
  ext v
  exact ext_inner_right ℝ fun w ↦ by simp

/-- The Riesz operator depends smoothly on a bounded real bilinear form on a Hilbert space.
No finite-dimensionality or positivity is required. -/
theorem contDiff_continuousLinearMapOfBilin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : WithTop ℕ∞} :
    ContDiff ℝ n (continuousLinearMapOfBilin : (E →L[ℝ] E →L[ℝ] ℝ) → E →L[ℝ] E) := by
  -- The Riesz operator is composition with the fixed inverse Riesz map.
  unfold continuousLinearMapOfBilin
  exact (ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) E
    (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff
      (𝕜 := ℝ) (E := E →L[ℝ] StrongDual ℝ E) (F := E →L[ℝ] E)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

section Complete

variable [CompleteSpace E]

/-- The Riesz isomorphism sends `w` to the functional `innerSL 𝕜 w = ⟪w, ·⟫`. -/
-- Not a simp lemma: simp lemmas such as `IsCoercive.solutionOfFunctional_toDual` have
-- `toDual 𝕜 E w` in their left-hand sides.
theorem toDual_eq_innerSL (w : E) : toDual 𝕜 E w = innerSL 𝕜 w :=
  ContinuousLinearMap.ext fun v ↦ by rw [toDual_apply_apply, innerSL_apply_apply]

/-- The inverse Riesz isomorphism sends the functional `innerSL 𝕜 w = ⟪w, ·⟫` back to `w`. -/
@[simp]
theorem toDual_symm_innerSL (w : E) : (toDual 𝕜 E).symm (innerSL 𝕜 w) = w :=
  (toDual 𝕜 E).symm_apply_eq.2 (toDual_eq_innerSL w).symm

/-- The functional `⟪(toDual 𝕜 E).symm q, ·⟫` represented by the inverse Riesz isomorphism is
`q`. -/
@[simp]
theorem innerSL_toDual_symm (q : StrongDual 𝕜 E) : innerSL 𝕜 ((toDual 𝕜 E).symm q) = q := by
  ext v; simp [toDual_symm_apply]

/-- The inner product with the vector `(toDual 𝕜 E).symm q` representing a functional `q`, in the
second slot, is the conjugate of `q`: `⟪x, (toDual 𝕜 E).symm q⟫ = conj (q x)`. -/
@[simp]
theorem inner_toDual_symm_right (x : E) (q : StrongDual 𝕜 E) :
    inner 𝕜 x ((toDual 𝕜 E).symm q) = starRingEnd 𝕜 (q x) := by
  rw [← inner_conj_symm, toDual_symm_apply]

/-- The vector representing the restriction `φ ∘ inr` of a functional `φ` on `F × E` to the second
factor represents `φ` on vectors `(0, w)`: `⟪(toDual 𝕜 E).symm (φ ∘ inr), w⟫ = φ (0, w)`. -/
theorem inner_toDual_symm_comp_inr {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (φ : StrongDual 𝕜 (F × E)) (w : E) :
    inner 𝕜 ((toDual 𝕜 E).symm (φ.comp (ContinuousLinearMap.inr 𝕜 F E))) w = φ (0, w) := by
  rw [toDual_symm_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

/-- A functional `φ` on `F × E` splits at `(a, w)` into its value at `(a, 0)` and the inner
product with `w` of the vector representing its restriction `φ ∘ inr` to the second factor:
`φ (a, w) = φ (a, 0) + ⟪(toDual 𝕜 E).symm (φ ∘ inr), w⟫`. -/
theorem apply_eq_apply_zero_add_inner_toDual_symm_comp_inr {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (φ : StrongDual 𝕜 (F × E)) (a : F) (w : E) :
    φ (a, w) =
      φ (a, 0) + inner 𝕜 ((toDual 𝕜 E).symm (φ.comp (ContinuousLinearMap.inr 𝕜 F E))) w := by
  rw [inner_toDual_symm_comp_inr, ← map_add]
  simp

/-- On the scalar field itself, the vector `(toDual 𝕜 𝕜).symm q` representing a functional `q` is
the conjugate `conj (q 1)` of its value at `1`. -/
@[simp]
theorem toDual_self_symm_apply (q : StrongDual 𝕜 𝕜) :
    (toDual 𝕜 𝕜).symm q = starRingEnd 𝕜 (q 1) := by
  simpa using inner_toDual_symm_right (1 : 𝕜) q

/-- The Riesz operator `continuousLinearMapOfBilin B` depends continuously on the sesquilinear
form `B`: it is the composite of `B` with the inverse Riesz isomorphism. -/
theorem continuous_continuousLinearMapOfBilin :
    Continuous (continuousLinearMapOfBilin (𝕜 := 𝕜) (E := E)) :=
  (ContinuousLinearMap.compSL _ _ _ _ _
    (toDual 𝕜 E).symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous

/-- The Fréchet–Riesz operator of a bounded sesquilinear form has the same kernel as the form:
`u` lies in it exactly when `B(u, v) = 0` for every `v`. -/
@[simp]
theorem ker_continuousLinearMapOfBilin (B : E →L⋆[𝕜] E →L[𝕜] 𝕜) :
    (continuousLinearMapOfBilin B).ker = B.ker := by
  ext u
  simp [continuousLinearMapOfBilin]

/-- The Fréchet–Riesz operator of the negative of a form is the negative of its Riesz operator. -/
@[simp]
theorem continuousLinearMapOfBilin_neg (B : E →L⋆[𝕜] E →L[𝕜] 𝕜) :
    continuousLinearMapOfBilin (-B) = -continuousLinearMapOfBilin B :=
  ContinuousLinearMap.comp_neg _ _

/-- The Fréchet–Riesz operator of a scalar multiple `w • B` is `conj w` times the Riesz operator
of `B`: both sides pair with `v` to `w * B u v`. -/
@[simp]
theorem continuousLinearMapOfBilin_smul (w : 𝕜) (B : E →L⋆[𝕜] E →L[𝕜] 𝕜) :
    continuousLinearMapOfBilin (w • B) = starRingEnd 𝕜 w • continuousLinearMapOfBilin B :=
  ContinuousLinearMap.comp_smulₛₗ _ _ _

/-- The adjoint of the Fréchet–Riesz operator of a sesquilinear form `B` is the Fréchet–Riesz
operator of the adjoint form of `B`, the form `B'` with `B' u v = conj (B v u)` for all `u v`. -/
theorem adjoint_continuousLinearMapOfBilin_of_eq_star {B B' : E →L⋆[𝕜] E →L[𝕜] 𝕜}
    (h : ∀ u v, B' u v = star (B v u)) :
    ContinuousLinearMap.adjoint (continuousLinearMapOfBilin B) = continuousLinearMapOfBilin B' := by
  ext u
  refine unique_continuousLinearMapOfBilin (B := B') (v := u) fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, continuousLinearMapOfBilin_apply,
    h, RCLike.star_def]

/-- Evaluating functionals at each other's Riesz representatives is conjugate-symmetric:
`β(α♯) = conj (α(β♯))`. Over `ℝ` this says `β(α♯) = α(β♯)`. -/
theorem apply_toDual_symm_eq_conj (α β : StrongDual 𝕜 E) :
    β ((toDual 𝕜 E).symm α) = starRingEnd 𝕜 (α ((toDual 𝕜 E).symm β)) := by
  rw [← toDual_symm_apply (y := β), ← toDual_symm_apply (y := α), inner_conj_symm]

/-- A functional evaluated at its own Riesz representative is its squared norm. -/
theorem apply_toDual_symm_self (q : StrongDual 𝕜 E) :
    q ((toDual 𝕜 E).symm q) = (‖q‖ : 𝕜) ^ 2 := by
  rw [← toDual_symm_apply, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map]

/-- The Riesz representative in an orthonormal basis `eᵢ`: `q♯ = ∑ᵢ conj (q(eᵢ)) eᵢ`. -/
theorem toDual_symm_eq_sum (q : StrongDual 𝕜 E) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) :
    (toDual 𝕜 E).symm q = ∑ i, starRingEnd 𝕜 (q (b i)) • b i := by
  conv_lhs => rw [← b.sum_repr' ((toDual 𝕜 E).symm q)]
  simp only [← inner_conj_symm (b _), toDual_symm_apply]

section Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- On a real Hilbert space the inverse Riesz isomorphism `q ↦ q♯ = (toDual ℝ F).symm q` is
linear; this is it as a continuous linear map. -/
noncomputable def toDualSymmL : StrongDual ℝ F →L[ℝ] F :=
  (toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem toDualSymmL_apply (q : StrongDual ℝ F) : toDualSymmL q = (toDual ℝ F).symm q :=
  (rfl)

/-- On a real Hilbert space, a bounded bilinear form `B(b, a) = c ⟪b, a⟫` with `c ≠ 0`, viewed as
a map to the dual, is invertible: it is `c` times the Riesz isomorphism. -/
theorem isInvertible_of_apply_apply_eq_mul_inner {c : ℝ} (hc : c ≠ 0)
    {B : F →L[ℝ] StrongDual ℝ F} (hB : ∀ b a, B b a = c * inner ℝ b a) : B.IsInvertible := by
  let e : F ≃L[ℝ] StrongDual ℝ F := (toDual ℝ F).toContinuousLinearEquiv
  refine ⟨(Units.mk0 c hc) • e,
    ContinuousLinearMap.ext fun b ↦ ContinuousLinearMap.ext fun a ↦ ?_⟩
  simpa [e] using (hB b a).symm

/-- The real Riesz map to the continuous dual is invertible on every Hilbert space. -/
theorem isInvertible_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    (innerSL ℝ (E := E)).IsInvertible :=
  isInvertible_of_apply_apply_eq_mul_inner one_ne_zero fun b a ↦ by
    rw [one_mul]
    exact innerSL_apply_apply ℝ b a

/-- The adjoint of the Fréchet–Riesz operator of a real bilinear form represents the transposed
form. -/
@[simp]
theorem adjoint_continuousLinearMapOfBilin (B : F →L[ℝ] F →L[ℝ] ℝ) :
    ContinuousLinearMap.adjoint (continuousLinearMapOfBilin B) =
      continuousLinearMapOfBilin B.flip :=
  adjoint_continuousLinearMapOfBilin_of_eq_star fun u v ↦ by
    rw [ContinuousLinearMap.flip_apply, star_trivial]

/-- The Fréchet–Riesz operator of a symmetric real bilinear form is self-adjoint. -/
theorem isSelfAdjoint_continuousLinearMapOfBilin {B : F →L[ℝ] F →L[ℝ] ℝ}
    (hB : ∀ v w, B v w = B w v) : IsSelfAdjoint (continuousLinearMapOfBilin B) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_continuousLinearMapOfBilin]
  congr 1
  ext v w
  exact hB w v

/-- In finite dimension, the Fréchet–Riesz operator of a nondegenerate real bilinear form is
invertible. -/
theorem isUnit_continuousLinearMapOfBilin [FiniteDimensional ℝ F] {B : F →L[ℝ] F →L[ℝ] ℝ}
    (hB : Function.Injective B) : IsUnit (continuousLinearMapOfBilin B) := by
  refine ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    ((LinearMap.isUnit_iff_ker_eq_bot _).mpr ?_)
  rw [LinearMap.ker_eq_bot]
  exact LinearMap.ker_eq_bot.mp
    ((ker_continuousLinearMapOfBilin B).trans (LinearMap.ker_eq_bot.mpr hB))

/-- The Fréchet–Riesz operator of a symmetric real bilinear form is symmetric. -/
theorem isSymmetric_continuousLinearMapOfBilin {B : F →L[ℝ] F →L[ℝ] ℝ}
    (hB : ∀ u v, B u v = B v u) : (continuousLinearMapOfBilin B : F →ₗ[ℝ] F).IsSymmetric :=
  fun u v ↦ by
    rw [ContinuousLinearMap.coe_coe, continuousLinearMapOfBilin_apply, real_inner_comm,
      continuousLinearMapOfBilin_apply, hB]

/-- The Riesz operator preserves the norm of the covector obtained by fixing the first argument. -/
@[simp]
theorem norm_continuousLinearMapOfBilin_apply (B : F →L[ℝ] F →L[ℝ] ℝ) (v : F) :
    ‖continuousLinearMapOfBilin B v‖ = ‖B v‖ := by
  simp [continuousLinearMapOfBilin]

/-- A strictly positive real bilinear form in finite dimension has an invertible Riesz operator. -/
theorem isUnit_continuousLinearMapOfBilin_of_pos
    [FiniteDimensional ℝ F] {B : F →L[ℝ] F →L[ℝ] ℝ}
    (hpos : ∀ v : F, v ≠ 0 → 0 < B v v) : IsUnit (continuousLinearMapOfBilin B) := by
  apply isUnit_continuousLinearMapOfBilin
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra hne
  have hvv : B v v = 0 := congrArg (fun l : F →L[ℝ] ℝ ↦ l v) hv
  exact (hpos v hne).ne' hvv

end Real

end Complete

section FiniteDimensional

variable (𝕜 E) [FiniteDimensional 𝕜 E]

local instance : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E

/-- The Hermitian metric on the algebraic dual transported through the conjugate-linear Riesz
isomorphism. Its value on `⟪x, ·⟫` and `⟪y, ·⟫` is `⟪y, x⟫`. -/
noncomputable def dualMetric : Module.Dual 𝕜 E →ₗ⋆[𝕜] Module.Dual 𝕜 E →ₗ[𝕜] 𝕜 :=
  let r : Module.Dual 𝕜 E →ₗ⋆[𝕜] E :=
    (toDual 𝕜 E).symm.toLinearEquiv.toLinearMap.comp
      LinearMap.toContinuousLinearMap.toLinearMap
  ((innerₛₗ 𝕜).flip.comp r).compl₂ r

/-- Evaluation of the dual metric in terms of the inverse Riesz isomorphism. -/
theorem dualMetric_apply (φ ψ : Module.Dual 𝕜 E) :
    dualMetric 𝕜 E φ ψ =
      inner 𝕜 ((toDual 𝕜 E).symm (LinearMap.toContinuousLinearMap ψ))
        ((toDual 𝕜 E).symm (LinearMap.toContinuousLinearMap φ)) :=
  (rfl)

/-- Riesz duality is antiunitary for the dual metric. -/
@[simp]
theorem dualMetric_innerₛₗ (x y : E) :
    dualMetric 𝕜 E (innerₛₗ 𝕜 x) (innerₛₗ 𝕜 y) = inner 𝕜 y x := by
  have h (z : E) : LinearMap.toContinuousLinearMap (innerₛₗ 𝕜 z) = toDual 𝕜 E z := by
    ext w
    simp
  simp [dualMetric_apply, h]

variable {𝕜 E}

/-- Every algebraic functional on a finite-dimensional inner product space is represented by
a unique vector. This is the algebraic form of Riesz representation. -/
theorem _root_.Module.Dual.existsUnique_innerₛₗ_eq (φ : Module.Dual 𝕜 E) :
    ∃! x : E, innerₛₗ 𝕜 x = φ := by
  obtain ⟨x, hx⟩ := (toDual 𝕜 E).surjective (LinearMap.toContinuousLinearMap φ)
  have hx' : innerₛₗ 𝕜 x = φ := by
    ext y
    exact DFunLike.congr_fun hx y
  refine ⟨x, hx', fun y hy ↦ ?_⟩
  apply (toDual 𝕜 E).injective
  ext z
  exact LinearMap.congr_fun (hy.trans hx'.symm) z

open scoped ComplexOrder

variable (𝕜 E)

/-- The transported dual metric is Hermitian and positive semidefinite. -/
theorem isPosSemidef_dualMetric : (dualMetric 𝕜 E).IsPosSemidef where
  eq φ ψ := by
    obtain ⟨x, rfl, _⟩ := φ.existsUnique_innerₛₗ_eq
    obtain ⟨y, rfl, _⟩ := ψ.existsUnique_innerₛₗ_eq
    simp [inner_conj_symm]
  nonneg φ := by
    obtain ⟨x, rfl, _⟩ := φ.existsUnique_innerₛₗ_eq
    simp

/-- The dual metric is definite, including on the zero space. -/
@[simp]
theorem dualMetric_self_eq_zero_iff (φ : Module.Dual 𝕜 E) :
    dualMetric 𝕜 E φ φ = 0 ↔ φ = 0 := by
  obtain ⟨x, rfl, _⟩ := φ.existsUnique_innerₛₗ_eq
  rw [dualMetric_innerₛₗ, inner_self_eq_zero]
  constructor
  · rintro rfl
    simp
  · intro h
    apply (toDual 𝕜 E).injective
    ext y
    simpa using LinearMap.congr_fun h y

variable {𝕜 E} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

local instance : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F

/-- The transpose of an operator acts on Riesz functionals through its Hermitian adjoint. -/
@[simp]
theorem _root_.LinearMap.dualMap_innerₛₗ (T : E →ₗ[𝕜] F) (x : F) :
    T.dualMap (innerₛₗ 𝕜 x) = innerₛₗ 𝕜 (T.adjoint x) := by
  ext y
  exact (LinearMap.adjoint_inner_left T y x).symm

/-- Transposition and Hermitian adjunction commute for the transported dual metrics. -/
theorem _root_.LinearMap.dualMetric_dualMap_left (T : E →ₗ[𝕜] F)
    (φ : Module.Dual 𝕜 F) (ψ : Module.Dual 𝕜 E) :
    dualMetric 𝕜 E (T.dualMap φ) ψ = dualMetric 𝕜 F φ (T.adjoint.dualMap ψ) := by
  obtain ⟨x, rfl, _⟩ := φ.existsUnique_innerₛₗ_eq
  obtain ⟨y, rfl, _⟩ := ψ.existsUnique_innerₛₗ_eq
  simp only [LinearMap.dualMap_innerₛₗ, dualMetric_innerₛₗ, LinearMap.adjoint_adjoint]
  exact LinearMap.adjoint_inner_right T y x

end FiniteDimensional

section ReRiesz

open Complex
open scoped InnerProductSpace

variable {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W']

/-- **The real Riesz representative.** For a complex isomorphism `e : W ≃L[ℂ] W'` onto a complex
Hilbert space, the vector `w ∈ W'` representing a real functional `f` on `W` through the real part
of the inner product: `Re ⟪w', w⟫ = f (e⁻¹ w')` for every `w'` (`re_inner_reRiesz`). It is the
Riesz representative of the complex-linear extension of `f ∘ e⁻¹`. -/
noncomputable def reRiesz (e : W ≃L[ℂ] W') : (W →L[ℝ] ℝ) →L[ℝ] W' :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ (toDual ℂ W').symm
        (StrongDual.extendRCLike (f ∘L (e.symm : W' →L[ℂ] W).restrictScalars ℝ))
      map_add' := fun f g ↦ ext_inner_left ℂ fun w ↦ by
        simp [StrongDual.extendRCLike_apply, inner_add_right]
        ring
      map_smul' := fun r f ↦ ext_inner_left ℂ fun w ↦ by
        simp [StrongDual.extendRCLike_apply, inner_smul_right_eq_smul]
        ring }

theorem reRiesz_apply (e : W ≃L[ℂ] W') (f : W →L[ℝ] ℝ) :
    reRiesz e f = (toDual ℂ W').symm
      (StrongDual.extendRCLike (f ∘L (e.symm : W' →L[ℂ] W).restrictScalars ℝ)) :=
  (rfl)

/-- The real Riesz representative of `f` represents `f ∘ e⁻¹` through the real part of the inner
product. -/
@[simp]
theorem re_inner_reRiesz (e : W ≃L[ℂ] W') (f : W →L[ℝ] ℝ) (w : W') :
    re ⟪w, reRiesz e f⟫_ℂ = f (e.symm w) := by
  simp [reRiesz_apply, ← RCLike.re_to_complex]

end ReRiesz

end InnerProductSpace

/-! ### The Riesz map as a real-linear map -/

namespace TauCeti

open scoped InnerProductSpace

section Riesz

variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The conjugate-linear **Riesz map** `♭ w = ⟪w, ·⟫` of a complex inner product space `W` into its
dual `W*`, as a continuous real-linear map; it is `InnerProductSpace.toDualMap`. -/
noncomputable def toDualRealL : W →L[ℝ] StrongDual ℂ W :=
  (InnerProductSpace.toDualMap ℂ W : W →+ StrongDual ℂ W).toRealLinearMap
    (InnerProductSpace.toDualMap ℂ W).continuous

/-- The inverse `♭⁻¹ : W* → W` of the Riesz map of a complete complex inner product space, as a
continuous real-linear map; it is the inverse of `InnerProductSpace.toDual`. -/
noncomputable def toDualSymmRealL [CompleteSpace W] : StrongDual ℂ W →L[ℝ] W :=
  ((InnerProductSpace.toDual ℂ W).symm : StrongDual ℂ W →+ W).toRealLinearMap
    (InnerProductSpace.toDual ℂ W).symm.continuous

variable {W}

/-- The Riesz map `♭` is `InnerProductSpace.toDualMap`. -/
theorem toDualRealL_apply (w : W) : toDualRealL W w = InnerProductSpace.toDualMap ℂ W w :=
  (rfl)

/-- The inverse Riesz map `♭⁻¹` is the inverse of `InnerProductSpace.toDual`. -/
theorem toDualSymmRealL_apply [CompleteSpace W] (φ : StrongDual ℂ W) :
    toDualSymmRealL W φ = (InnerProductSpace.toDual ℂ W).symm φ :=
  (rfl)

/-- The Riesz map evaluates as `♭ w x = ⟪w, x⟫`. -/
@[simp]
theorem toDualRealL_apply_apply (w x : W) : toDualRealL W w x = ⟪w, x⟫_ℂ := by
  rw [toDualRealL_apply, InnerProductSpace.toDualMap_apply_apply]

/-- `♭⁻¹ φ` represents `φ`: `⟪♭⁻¹ φ, x⟫ = φ x`. -/
@[simp]
theorem inner_toDualSymmRealL_left [CompleteSpace W] (φ : StrongDual ℂ W) (x : W) :
    ⟪toDualSymmRealL W φ, x⟫_ℂ = φ x := by
  rw [toDualSymmRealL_apply, InnerProductSpace.toDual_symm_apply]

/-- `♭⁻¹` is a left inverse of `♭`. -/
@[simp]
theorem toDualSymmRealL_toDualRealL [CompleteSpace W] (w : W) :
    toDualSymmRealL W (toDualRealL W w) = w := by
  rw [toDualSymmRealL_apply, toDualRealL_apply,
    ← InnerProductSpace.toDual_apply_eq_toDualMap_apply, LinearIsometryEquiv.symm_apply_apply]

/-- `♭⁻¹` is a right inverse of `♭`. -/
@[simp]
theorem toDualRealL_toDualSymmRealL [CompleteSpace W] (φ : StrongDual ℂ W) :
    toDualRealL W (toDualSymmRealL W φ) = φ := by
  ext x
  rw [toDualRealL_apply_apply, inner_toDualSymmRealL_left]

/-- The Riesz map `♭` is injective. -/
theorem toDualRealL_injective : Function.Injective (toDualRealL W) := fun w w' h ↦
  (InnerProductSpace.toDualMap ℂ W).injective <| by
    rwa [toDualRealL_apply, toDualRealL_apply] at h

end Riesz

end TauCeti

/-- The inner-product functionals `⟪vᵢ, ·⟫` of a linearly independent family `vᵢ` are linearly
independent, since `v ↦ ⟪v, ·⟫` is injective and conjugate-linear. -/
theorem LinearIndependent.innerSL {𝕜 F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {v : ι → F} (hv : LinearIndependent 𝕜 v) :
    LinearIndependent 𝕜 fun i ↦ _root_.innerSL 𝕜 (v i) :=
  -- `_root_` is needed because `innerSL` alone would refer to this theorem.
  hv.map_of_surjective_injectiveₛ (starRingEnd 𝕜)
    (_root_.innerSL 𝕜 : F →L⋆[𝕜] StrongDual 𝕜 F).toLinearMap.toAddMonoidHom
    (starRingEnd 𝕜).surjective (fun _ _ ↦ innerSL_inj.mp) fun _ _ ↦ by simp

namespace ContinuousLinearMap

open InnerProductSpace
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Pulling a bilinear form `k` on `F` back along a linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F`
conjugates its Riesz operator by `e`. -/
theorem continuousLinearMapOfBilin_bilinearComp (e : E ≃ₗᵢ[ℝ] F) (k : F →L[ℝ] F →L[ℝ] ℝ) :
    continuousLinearMapOfBilin (𝕜 := ℝ) (k.bilinearComp (e : E →L[ℝ] F) (e : E →L[ℝ] F)) =
      e.symm.conjStarAlgEquiv (continuousLinearMapOfBilin (𝕜 := ℝ) k) := by
  ext v
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [continuousLinearMapOfBilin_apply, bilinearComp_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
    ← LinearIsometryEquiv.inner_map_map e, e.apply_symm_apply, continuousLinearMapOfBilin_apply]
  -- Only the coercion of `e` to a continuous linear map remains to be unfolded.
  simp

/-- The vector representing the real part of a complex-valued covector `P`:
`⟪P.reGradient, v⟫ = Re (P v)`. -/
noncomputable def reGradient (P : E →L[ℝ] ℂ) : E :=
  (InnerProductSpace.toDual ℝ E).symm (Complex.reCLM.comp P)

/-- The vector representing the imaginary part of a complex-valued covector `P`:
`⟪P.imGradient, v⟫ = Im (P v)`. -/
noncomputable def imGradient (P : E →L[ℝ] ℂ) : E :=
  (InnerProductSpace.toDual ℝ E).symm (Complex.imCLM.comp P)

/-- `⟪p₁, v⟫ = Re (P v)` for the gradient `p₁` of the real part of `P`. -/
@[simp]
theorem inner_reGradient (P : E →L[ℝ] ℂ) (v : E) : ⟪P.reGradient, v⟫ = (P v).re := by
  simp [reGradient, InnerProductSpace.toDual_symm_apply]

/-- `⟪p₂, v⟫ = Im (P v)` for the gradient `p₂` of the imaginary part of `P`. -/
@[simp]
theorem inner_imGradient (P : E →L[ℝ] ℂ) (v : E) : ⟪P.imGradient, v⟫ = (P v).im := by
  simp [imGradient, InnerProductSpace.toDual_symm_apply]

/-- For a Hermitian inner product and a real inner product with the same norm, the gradient of the
real part of a complex linear functional `φ` is the vector which represents `φ`. -/
theorem reGradient_restrictScalars [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] (φ : E →L[ℂ] ℂ) :
    (φ.restrictScalars ℝ).reGradient = (InnerProductSpace.toDual ℂ E).symm φ := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_reGradient, TauCeti.inner_real_eq_re_inner ℂ, InnerProductSpace.toDual_symm_apply,
    coe_restrictScalars', RCLike.re_eq_complex_re]

/-- The gradient of the real part of `P` has norm at most `‖P‖`. -/
theorem norm_reGradient_le (P : E →L[ℝ] ℂ) : ‖P.reGradient‖ ≤ ‖P‖ := by
  rw [reGradient, LinearIsometryEquiv.norm_map]
  exact (Complex.reCLM.opNorm_comp_le P).trans (by rw [Complex.reCLM_norm, one_mul])

/-- The gradient of the imaginary part of `P` has norm at most `‖P‖`. -/
theorem norm_imGradient_le (P : E →L[ℝ] ℂ) : ‖P.imGradient‖ ≤ ‖P‖ := by
  rw [imGradient, LinearIsometryEquiv.norm_map]
  exact (Complex.imCLM.opNorm_comp_le P).trans (by rw [Complex.imCLM_norm, one_mul])

/-- The spatial part of a covector `ζ` on spacetime `ℝ × ℝⁿ` is represented by a vector `k` with the
same norm. -/
theorem exists_spatial_representative {n : ℕ} (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ∃ k : EuclideanSpace ℝ (Fin n), ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ = ‖k‖ ∧
      (∀ i, ζ (0, EuclideanSpace.single i 1) = k i) ∧
        ∀ w, ζ (1, w) = ζ (1, 0) + inner ℝ k w := by
  refine ⟨_, ((InnerProductSpace.toDual ℝ _).symm.norm_map _).symm, fun i ↦ ?_, fun w ↦ ?_⟩
  · rw [← InnerProductSpace.inner_toDual_symm_comp_inr, EuclideanSpace.inner_single_right]
    simp
  · exact InnerProductSpace.apply_eq_apply_zero_add_inner_toDual_symm_comp_inr ζ 1 w

end ContinuousLinearMap

namespace OrthonormalBasis

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- A space with a finite orthonormal basis is complete, so the real and imaginary parts of a
real-linear `P : E → ℂ` are represented by vectors `g₁` and `p`: `⟪g₁, v⟫ = Re (P v)` and
`⟪p, v⟫ = Im (P v)`. -/
theorem exists_inner_eq_re_and_inner_eq_im (b : OrthonormalBasis ι ℝ E) (P : E →L[ℝ] ℂ) :
    ∃ g₁ p : E, (∀ v, ⟪g₁, v⟫ = (P v).re) ∧ ∀ v, ⟪p, v⟫ = (P v).im := by
  have := Module.Finite.of_basis b.toBasis
  have := FiniteDimensional.completeSpace ℝ E
  exact ⟨P.reGradient, P.imGradient, P.inner_reGradient, P.inner_imGradient⟩

/-- **A complex-valued covector expanded in an orthonormal basis.** If `g₁` and `p` represent the
real and imaginary parts of `L : E → ℂ`, then for every real-linear `T` into a complex vector space,
`∑ᵢ L(bᵢ) T(bᵢ) = T g₁ + i T p`. In particular the sum does not depend on the basis. -/
theorem sum_smul_apply_eq_add (b : OrthonormalBasis ι ℝ E) {M : Type*} [AddCommGroup M]
    [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] (T : E →ₗ[ℝ] M) {L : E → ℂ} {g₁ p : E}
    (h₁ : ∀ v, ⟪g₁, v⟫ = (L v).re) (h₂ : ∀ v, ⟪p, v⟫ = (L v).im) :
    ∑ i, L (b i) • T (b i) = T g₁ + Complex.I • T p := by
  -- Expand `g₁` and `p` in the basis `b`.
  have hexp (g : E) : T g = ∑ i, ⟪g, b i⟫ • T (b i) := by
    conv_lhs => rw [← b.sum_repr' g]
    simp only [map_sum, map_smul, real_inner_comm g]
  rw [hexp, hexp, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h₁, h₂, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul, ← add_smul]
  conv_lhs => rw [← Complex.re_add_im (L (b i))]
  simp [mul_comm]

end OrthonormalBasis
