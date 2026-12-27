/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# The finite symmetric calculus and modulus agree with the continuous functional calculus

On a finite-dimensional inner product space `E` over `𝕜 = ℝ` or `ℂ`, there are two functional
calculi for a symmetric operator `T`: the spectral sum `LinearMap.IsSymmetric.cfc`, defined for
every real function through an orthonormal eigenbasis, and Mathlib's continuous functional
calculus `cfc f T` of the self-adjoint bounded operator `T`. Likewise there are two square roots
of a positive operator and two moduli `√(A† A)` of a linear map. This file proves that the two
constructions coincide after the identification `LinearMap.toContinuousLinearMap` of linear maps
with bounded operators, so that results proved for either can be used for both.

The comparison rests on the eigenvector description of the continuous functional calculus
(`IsSelfAdjoint.cfc_apply_of_apply_eq_smul`). The spectrum of a finite-dimensional operator is
finite, so every `f` is continuous on it and `cfc f T` acts on every eigenvector of `T` for the
eigenvalue `μ` as multiplication by `f μ`, which characterizes the spectral sum
(`LinearMap.IsSymmetric.eq_cfc_iff`). In particular no continuity of `f` is needed.

The same eigenvector description applies to a finite-dimensional subspace `K` invariant under a
self-adjoint operator `T` on an arbitrary Hilbert space: `K` has an orthonormal basis of
eigenvectors of `T`, so on `K` the operator `cfc f T` only depends on the values of `f` at their
eigenvalues (`IsSelfAdjoint.cfc_apply_congr_of_mem`). Here `f` must be continuous on the
spectrum of `T`.

The statements are uniform in the scalar field. They assume a real algebra structure on
`E →L[𝕜] E` compatible with the `𝕜`-scalars, which gives the continuous functional calculus over
`ℝ` for self-adjoint operators
(`ContinuousLinearMap.instContinuousFunctionalCalculusRCLikeIsSelfAdjoint`). The square-root and
modulus statements about endomorphisms of `E` or their Gram operators instead assume a real algebra
structure with such a calculus, and that Mathlib's star order on bounded operators
(`Mathlib.Analysis.InnerProductSpace.StarOrder`) makes `E →L[𝕜] E` a star-ordered ring.
Completeness of `E`, automatic in finite dimension, is assumed because Mathlib's adjoint on
`E →L[𝕜] E` requires it. The exception is `LinearMap.toContinuousLinearMap_operatorAbs_eq_modulus`,
which omits the real-algebra, functional-calculus and star-ordered-ring instances and needs only
completeness of both `E` and `F`.

## Main results

* `ContinuousLinearMap.cfc_apply_of_apply_eq_smul`: if `T x = μ x`, then `f(T) x = f(μ) x`.
* `IsSelfAdjoint.cfc_apply_congr_of_mem`: on a finite-dimensional subspace invariant under a
  self-adjoint operator `T` on any Hilbert space, `f(T)` depends only on the values of `f` at the
  eigenvalues of `T` with eigenvectors in the subspace.
* `LinearMap.IsSymmetric.toContinuousLinearMap_cfc`: the finite spectral calculus `f(T)` is the
  continuous functional calculus `cfc f T`.
* `ContinuousLinearMap.cfc_indicator_eq_starProjection`: the spectral projector
  `cfc (Ω.indicator 1) T` of a self-adjoint `T` is the orthogonal projection onto the point-spectral
  subspace `Module.End.pointSpectralSubspace T Ω`.
* `LinearMap.IsPositive.toContinuousLinearMap_sqrt`: the finite positive square root is
  `CFC.sqrt`.
* `LinearMap.toContinuousLinearMap_operatorAbs`: the finite modulus of a rectangular map `A` is
  the square root `CFC.sqrt (A† A)` of its source Gram operator.
* `LinearMap.toContinuousLinearMap_operatorAbs_eq_cfcAbs`: the finite modulus of an endomorphism
  is its absolute value `CFC.abs` in the `C⋆`-algebra sense.
* `LinearMap.toContinuousLinearMap_operatorAbs_eq_modulus`: the finite and bounded modulus
  constructions coincide for every finite-dimensional real or complex inner product space.
-/

public section

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

namespace ContinuousLinearMap

variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- **Eigenvector action of the continuous functional calculus.** On a finite-dimensional space,
if a self-adjoint operator `T` satisfies `T x = μ x`, then `f(T) x = f(μ) x` for every real
function `f`. -/
theorem cfc_apply_of_apply_eq_smul (f : ℝ → ℝ) {T : E →L[𝕜] E} {x : E} {μ : ℝ}
    (hx : T x = (μ : 𝕜) • x) (hT : IsSelfAdjoint T := by cfc_tac) :
    cfc f T x = (f μ : 𝕜) • x :=
  hT.cfc_apply_of_apply_eq_smul f hx ((T.finite_spectrum ℝ).continuousOn _)

end ContinuousLinearMap

namespace LinearMap

variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- **Agreement of the finite and continuous functional calculi.** For a symmetric operator `T`
on a finite-dimensional space and any real function `f`, the spectral sum `f(T)` is the
continuous functional calculus `cfc f T` of `T` viewed as a bounded operator. -/
theorem IsSymmetric.toContinuousLinearMap_cfc {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (f : ℝ → ℝ) : toContinuousLinearMap (hT.cfc f) = _root_.cfc f (toContinuousLinearMap T) := by
  have hT' : IsSelfAdjoint (toContinuousLinearMap T) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hT
  have h : hT.cfc f = (_root_.cfc f (toContinuousLinearMap T) : E →L[𝕜] E).toLinearMap :=
    ((hT.eq_cfc_iff f).mpr fun _ _ hx ↦
      ContinuousLinearMap.cfc_apply_of_apply_eq_smul f (by rwa [coe_toContinuousLinearMap'])).symm
  ext x
  simp [h]

variable [ContinuousFunctionalCalculus ℝ (E →L[𝕜] E) IsSelfAdjoint]
  [StarOrderedRing (E →L[𝕜] E)]

omit [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
/-- The finite positive square root of a positive operator is the continuous-functional-calculus
square root `CFC.sqrt`. -/
theorem IsPositive.toContinuousLinearMap_sqrt {T : E →ₗ[𝕜] E} (hT : T.IsPositive) :
    toContinuousLinearMap hT.sqrt = CFC.sqrt (toContinuousLinearMap T) := by
  refine (CFC.sqrt_unique ?_ ?_).symm
  · rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_mul, Module.End.mul_eq_comp]
    simp
  · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr hT.sqrt_isPositive

omit [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
/-- The finite modulus `|A|` of a rectangular linear map `A` is the continuous-functional-calculus
square root of the source Gram operator `A† A`. -/
theorem toContinuousLinearMap_operatorAbs (A : E →ₗ[𝕜] F) :
    toContinuousLinearMap A.operatorAbs =
      CFC.sqrt (toContinuousLinearMap A.adjoint ∘L toContinuousLinearMap A) := by
  rw [(isPositive_adjoint_comp_self A).sqrt_unique A.isPositive_operatorAbs A.operatorAbs_sq]
  exact (isPositive_adjoint_comp_self A).toContinuousLinearMap_sqrt.trans
    (congrArg CFC.sqrt (by ext; simp))

omit [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
/-- **The finite modulus is the absolute value.** For an endomorphism `A` of a finite-dimensional
space, the finite modulus `|A| = √(A† A)` is the absolute value `CFC.abs A` of `A` in the
bounded operators. -/
theorem toContinuousLinearMap_operatorAbs_eq_cfcAbs (A : E →ₗ[𝕜] E) :
    toContinuousLinearMap A.operatorAbs = CFC.abs (toContinuousLinearMap A) := by
  rw [toContinuousLinearMap_operatorAbs, CFC.abs, ContinuousLinearMap.star_eq_adjoint,
    ← adjoint_toContinuousLinearMap, ContinuousLinearMap.mul_def]

omit [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
  [ContinuousFunctionalCalculus ℝ (E →L[𝕜] E) IsSelfAdjoint] [StarOrderedRing (E →L[𝕜] E)] in
/-- **Agreement of the finite and bounded moduli.** For a linear map between
finite-dimensional real or complex inner product spaces, the finite spectral modulus is the
bounded-operator modulus after converting the maps to continuous linear maps. -/
theorem toContinuousLinearMap_operatorAbs_eq_modulus [CompleteSpace F]
    (A : E →ₗ[𝕜] F) :
    toContinuousLinearMap A.operatorAbs = (toContinuousLinearMap A).modulus := by
  refine ContinuousLinearMap.eq_modulus_iff.2
    ⟨(LinearMap.isPositive_toContinuousLinearMap_iff _).mpr A.isPositive_operatorAbs, ?_⟩
  ext x
  have h := congr($(A.operatorAbs_sq) x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  simpa [← adjoint_toContinuousLinearMap] using h

end LinearMap

namespace ContinuousLinearMap

variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- **The spectral projector is an orthogonal projection.** For a self-adjoint operator `T` on a
finite-dimensional space and a set `Ω ⊆ ℝ`, `cfc (Ω.indicator 1) T` is the orthogonal projection
onto the sum of the eigenspaces of `T` at the eigenvalues in `Ω`. -/
theorem cfc_indicator_eq_starProjection (Ω : Set ℝ) {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) :
    cfc (Ω.indicator 1) T =
      (Module.End.pointSpectralSubspace (T : E →ₗ[𝕜] E) Ω).starProjection := by
  have hs : (T : E →ₗ[𝕜] E).IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hT
  have h := hs.toContinuousLinearMap_cfc (Ω.indicator 1)
  have hT' : LinearMap.toContinuousLinearMap (T : E →ₗ[𝕜] E) = T := by
    ext
    simp
  rw [← hs.coe_starProjection_pointSpectralSubspace, hT'] at h
  ext v
  simpa using congr($h v).symm

end ContinuousLinearMap

section InvariantSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- **The functional calculus on a finite-dimensional invariant subspace.** Let `K` be a
finite-dimensional subspace invariant under a self-adjoint operator `T` on a Hilbert space. If two
real functions, continuous on the spectrum of `T`, agree at every eigenvalue of `T` with an
eigenvector in `K`, then `cfc f T` and `cfc g T` agree on `K`. -/
theorem IsSelfAdjoint.cfc_apply_congr_of_mem {T : H →L[𝕜] H} (hT : IsSelfAdjoint T)
    {K : Submodule 𝕜 H} [FiniteDimensional 𝕜 K] (hK : ∀ x ∈ K, T x ∈ K) {f g : ℝ → ℝ}
    (hfg : ∀ μ : ℝ, ∀ x ∈ K, x ≠ 0 → T x = (μ : 𝕜) • x → f μ = g μ)
    (hf : ContinuousOn f (spectrum ℝ T) := by cfc_cont_tac)
    (hg : ContinuousOn g (spectrum ℝ T) := by cfc_cont_tac) {x : H} (hx : x ∈ K) :
    cfc f T x = cfc g T x := by
  -- Expand `x` in an orthonormal basis of `K` of eigenvectors of the restriction of `T`.
  have hs : ((T : H →ₗ[𝕜] H).restrict hK).IsSymmetric := hT.isSymmetric.restrict_invariant hK
  set b := hs.eigenvectorBasis rfl
  have hb (i) : T (b i : H) = ((hs.eigenvalues rfl i : ℝ) : 𝕜) • (b i : H) :=
    congrArg Subtype.val (hs.apply_eigenvectorBasis rfl i)
  have hx' : x = ∑ i, inner 𝕜 (b i : H) x • (b i : H) := by
    simpa using (congrArg Subtype.val (b.sum_repr' ⟨x, hx⟩)).symm
  rw [hx', map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, hT.cfc_apply_of_apply_eq_smul f (hb i) hf,
    hT.cfc_apply_of_apply_eq_smul g (hb i) hg,
    hfg _ _ (b i).property (fun h ↦ b.orthonormal.ne_zero i (Subtype.ext h)) (hb i)]

end InvariantSubspace
