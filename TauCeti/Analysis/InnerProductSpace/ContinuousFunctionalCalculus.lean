/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, OpenAI GPT-5.6 Thinking, Claude Opus 5,
  OpenAI GPT-6
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Subalgebra
public import TauCeti.Analysis.InnerProductSpace.Complexification
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Resolvent
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart

/-!
# The continuous functional calculus on real and `RCLike` Hilbert spaces

Mathlib's continuous functional calculus for bounded self-adjoint operators comes from the
complex `C⋆`-algebra structure of `E →L[ℂ] E`, so it is available only on complex Hilbert spaces.
This file supplies the instance

`ContinuousFunctionalCalculus ℝ (E →L[𝕜] E) IsSelfAdjoint`

for every Hilbert space `E` over `RCLike 𝕜`, in any dimension, for every real algebra structure on
`E →L[𝕜] E` compatible with the `𝕜`-action (`IsScalarTower ℝ 𝕜 (E →L[𝕜] E)`), and with it
Mathlib's star order (`ContinuousLinearMap.instStarOrderedRingRCLike`). Hence `cfc f T` and the
positive square root `CFC.sqrt T` of a positive operator are available on Hilbert spaces over
every `RCLike 𝕜`, as is the absolute value `CFC.abs T = √(T† T)` of every bounded operator. Over
an abstract `RCLike` field, the real algebra structure is `ContinuousLinearMap.realAlgebra`,
obtained by restricting scalars along `ℝ → 𝕜`; at `𝕜 = ℝ` and `𝕜 = ℂ` it is Mathlib's own, and any
two compatible real algebra structures coincide by `Algebra.restrictScalars_eq`.

The real calculus is pulled back from the complexification. Complexification
`T ↦ T_ℂ` (`ContinuousLinearMap.complexifyL2StarAlgHom`) is an isometric unital `⋆`-homomorphism
from `X →L[ℝ] X` into the complex `C⋆`-algebra `X_ℂ →L[ℂ] X_ℂ`, so it is a closed embedding,
and `StarAlgHom.isometricContinuousFunctionalCalculus_of_isometry` applies. Consequently
complexification preserves the spectrum of a self-adjoint operator
(`ContinuousLinearMap.spectrum_complexifyL2`) and intertwines the two calculi
(`ContinuousLinearMap.complexifyL2_cfc`): `(f(T))_ℂ = f(T_ℂ)`. Since the calculus of the complex
`C⋆`-algebra is isometric, so is the real one.

The calculus over `RCLike 𝕜` is in turn pulled back from the real one along realification. A
Hilbert space `E` over `𝕜` is a real Hilbert space for the inner product `re ⟪x, y⟫`
(`InnerProductSpace.rclikeToReal`), and restricting scalars `T ↦ T.restrictScalars ℝ` is an
isometric unital `⋆`-homomorphism from `E →L[𝕜] E` into the real operators on `E`
(`ContinuousLinearMap.restrictScalarsStarAlgHom`): the adjoint for `re ⟪·, ·⟫` of the restriction
of `T` is the restriction of `T†` (`ContinuousLinearMap.adjoint_restrictScalars`). Realification
preserves the spectrum of an operator, on any Banach space, by the inverse mapping theorem
(`ContinuousLinearMap.spectrum_restrictScalars`, in `TauCeti.Analysis.Normed.Operator.Banach`), and
so it intertwines the two calculi (`ContinuousLinearMap.restrictScalars_cfc`).

## Main declarations

* `ContinuousLinearMap.instContinuousFunctionalCalculusRealIsSelfAdjoint`: the continuous
  functional calculus for bounded self-adjoint operators on a real Hilbert space.
* `ContinuousLinearMap.instContinuousFunctionalCalculusRCLikeIsSelfAdjoint`: the continuous
  functional calculus for bounded self-adjoint operators on a Hilbert space over `RCLike 𝕜`.
* `ContinuousLinearMap.instStarOrderedRingRCLike`: Mathlib's star order on bounded operators,
  registered here as an instance.
* `ContinuousLinearMap.instIsometricContinuousFunctionalCalculusRealIsSelfAdjoint`: the real
  calculus is isometric, hence continuous in the operator.
* `ContinuousLinearMap.spectrum_complexifyL2`: complexification preserves the spectrum of a
  self-adjoint operator.
* `ContinuousLinearMap.complexifyL2_cfc`: complexification commutes with the continuous
  functional calculus.
* `ContinuousLinearMap.restrictScalarsStarAlgHom`: realification of the bounded operators on a
  Hilbert space over `RCLike 𝕜`, as a `⋆`-algebra homomorphism over `ℝ`.
* `IsSelfAdjoint.cfc_apply_of_apply_eq_smul`: if `a x = μ x` for a self-adjoint operator `a`, then
  `cfc f a` multiplies `x` by `f μ`, for `f` continuous on the spectrum of `a`.
* `ContinuousLinearMap.cfc_apply_congr_of_mem`: on a finite-dimensional subspace invariant under
  a self-adjoint operator `T`, `cfc f T` depends only on the values of `f` at the eigenvalues of
  `T` with eigenvectors in the subspace, since the subspace has an orthonormal basis of
  eigenvectors.
* `IsSelfAdjoint.inner_cfc_apply_of_apply_eq_smul`: the corresponding eigenvector coordinate
  is multiplied by the value of the function at the eigenvalue.
* `ContinuousLinearMap.cfc_adjoint_comp_self_sub_mem_orthogonal_ker`: subtracting the action
  at zero from `f(K* K)` gives vectors orthogonal to the kernel of `K`.
* `ContinuousLinearMap.restrictScalars_cfc`: realification commutes with the continuous functional
  calculus.
* `ContinuousLinearMap.instIsometricContinuousFunctionalCalculusRCLikeIsSelfAdjoint`:
  realification transfers the isometry to operators over any `RCLike` field.
* `ContinuousLinearMap.smul_one_add_mul_cfc_div`: cancellation of an invertible shift in the
  real functional calculus.
* `ContinuousLinearMap.IsPositive.adjoint_comp_cfc_sqrt`: `(C^{1/2})† C^{1/2} = C` for a positive
  operator `C`.
* `ContinuousLinearMap.IsPositive.inner_cfc_sqrt_apply_cfc_sqrt_apply`,
  `ContinuousLinearMap.IsPositive.sq_norm_cfc_sqrt_apply`: `⟪C^{1/2} x, C^{1/2} y⟫ = ⟪C x, y⟫` and
  `‖C^{1/2} x‖² = ⟪C x, x⟫` for a positive operator `C`.
* `ContinuousLinearMap.IsPositive.ker_cfc_sqrt`: `C^{1/2}` and `C` have the same kernel for a
  positive operator `C`.
* `LinearIsometryEquiv.cfcₙ_conjStarAlgEquiv`, `LinearIsometryEquiv.posPart_conjStarAlgEquiv`,
  `LinearIsometryEquiv.negPart_conjStarAlgEquiv`: isometric conjugation commutes with the
  non-unital continuous functional calculus and with positive and negative parts.
* `LinearIsometryEquiv.cfc_conjStarAlgEquiv`, `LinearIsometryEquiv.spectrum_conjStarAlgEquiv`,
  `LinearIsometryEquiv.finrank_range_conjStarAlgEquiv`: isometric conjugation commutes with the
  continuous functional calculus and preserves spectra and ranks, so it preserves the ranks of
  spectral projections.

## Acknowledgements

A real continuous functional calculus for bounded operators, also obtained from the
complexification, appears in
`ForTauCeti/Analysis/InnerProductSpace/RealContinuousFunctionalCalculus.lean` of the
[AIQ DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization)
(Kitware, Inc.; Apache-2.0). There the calculus is descended through the conjugation of the
complexification; here it is restricted to the closed range of the complexification map.
The normal-operator half-plane bound
`ContinuousLinearMap.nonneg_add_star_sub_smul_of_spectrum_re` is adapted from
`DavisKahan/InfiniteDimensional/TanTwoTheta/QuarterAcuteFormGap.lean`, Kitware DKPS
(Jon Crall, OpenAI GPT-5.6 Thinking and Claude Opus 5; Apache-2.0). It turns a lower
bound `a` on real parts of the spectrum into `W + W† ≥ 2 a I`.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **The continuous functional calculus for bounded self-adjoint operators on a real Hilbert
space**, pulled back from the complexification. -/
instance instContinuousFunctionalCalculusRealIsSelfAdjoint :
    ContinuousFunctionalCalculus ℝ (X →L[ℝ] X) IsSelfAdjoint :=
  (complexifyL2StarAlgHom X).continuousFunctionalCalculus_of_isClosedEmbedding
    (isClosedEmbedding_complexifyL2StarAlgHom X) fun _ ↦ by simp

/-- Complexification preserves the spectrum of a self-adjoint operator on a real Hilbert space. -/
theorem spectrum_complexifyL2 {T : X →L[ℝ] X} (hT : IsSelfAdjoint T) :
    spectrum ℝ T.complexifyL2 = spectrum ℝ T := by
  -- Instance search finds `StarModule ℝ` on the complex operators only for the real scalar
  -- action restricted from `ℂ`, not for the action of `ContinuousLinearMap.algebra`.
  have : StarModule ℝ (WithLp 2 (TauCeti.Complexification X) →L[ℂ]
      WithLp 2 (TauCeti.Complexification X)) :=
    StarModule.complexToReal (E := WithLp 2 (TauCeti.Complexification X) →L[ℂ]
      WithLp 2 (TauCeti.Complexification X))
  have hφ := isClosedEmbedding_complexifyL2StarAlgHom X
  simpa using (complexifyL2StarAlgHom X).spectrum_apply_eq_of_injective_of_isClosed_range
    hφ.injective hφ.isClosed_range (q := IsSelfAdjoint) (by simpa using hT)

/-- Complexification commutes with the continuous functional calculus: for a bounded
operator `T` on a real Hilbert space, `(f(T))_ℂ = f(T_ℂ)`. -/
theorem complexifyL2_cfc (f : ℝ → ℝ) (T : X →L[ℝ] X) :
    (cfc f T).complexifyL2 = cfc f T.complexifyL2 := by
  by_cases hT : IsSelfAdjoint T
  · by_cases hf : ContinuousOn f (spectrum ℝ T)
    · simpa using (complexifyL2StarAlgHom X).map_cfc f T hf
        (isClosedEmbedding_complexifyL2StarAlgHom X).continuous hT (by simpa using hT)
    · rw [cfc_apply_of_not_continuousOn _ hf, cfc_apply_of_not_continuousOn,
        complexifyL2_zero]
      rwa [spectrum_complexifyL2 hT]
  · rw [cfc_apply_of_not_predicate _ hT, cfc_apply_of_not_predicate, complexifyL2_zero]
    simpa using hT

/-- The continuous functional calculus for bounded self-adjoint operators on a real Hilbert space
is isometric: `‖f(T)‖` is the supremum of `|f|` on the spectrum of `T`. This is what makes the
calculus continuous in the operator, as in `CFC.continuousOn_rpow` and `CFC.continuousOn_sqrt`. -/
instance instIsometricContinuousFunctionalCalculusRealIsSelfAdjoint :
    IsometricContinuousFunctionalCalculus ℝ (X →L[ℝ] X) IsSelfAdjoint := by
  -- See `spectrum_complexifyL2` for this instance.
  have : StarModule ℝ (WithLp 2 (TauCeti.Complexification X) →L[ℂ]
      WithLp 2 (TauCeti.Complexification X)) :=
    StarModule.complexToReal (E := WithLp 2 (TauCeti.Complexification X) →L[ℂ]
      WithLp 2 (TauCeti.Complexification X))
  have hφ : Isometry (complexifyL2StarAlgHom X) :=
    AddMonoidHomClass.isometry_of_norm (complexifyL2StarAlgHom X) fun T ↦ by
      rw [complexifyL2StarAlgHom_apply, norm_complexifyL2]
  exact (complexifyL2StarAlgHom X).isometricContinuousFunctionalCalculus_of_isometry hφ
    (isClosedEmbedding_complexifyL2StarAlgHom X).isClosed_range fun _ ↦ by simp

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

-- The declarations below are stated for the real Hilbert space underlying `E`, with inner product
-- `re ⟪x, y⟫` (`InnerProductSpace.rclikeToReal`). It cannot be a local instance, since `𝕜` does
-- not appear in `InnerProductSpace ℝ E`.

/-- For the real inner product `re ⟪x, y⟫`, the adjoint of the realification of a bounded
operator is the realification of its adjoint. -/
@[simp]
theorem adjoint_restrictScalars {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (T : E →L[𝕜] F) :
    letI := InnerProductSpace.rclikeToReal 𝕜 E
    letI := InnerProductSpace.rclikeToReal 𝕜 F
    adjoint (T.restrictScalars ℝ) = (adjoint T).restrictScalars ℝ := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  let := InnerProductSpace.rclikeToReal 𝕜 F
  refine ((eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simp only [real_inner_eq_re_inner 𝕜, coe_restrictScalars', adjoint_inner_left]

/-- A bounded operator on a Hilbert space over `RCLike 𝕜` is self-adjoint exactly when its
realification is, for the real inner product `re ⟪x, y⟫`. -/
@[simp]
theorem isSelfAdjoint_restrictScalars_iff {T : E →L[𝕜] E} :
    letI := InnerProductSpace.rclikeToReal 𝕜 E
    IsSelfAdjoint (T.restrictScalars ℝ) ↔ IsSelfAdjoint T := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  simp only [isSelfAdjoint_iff', adjoint_restrictScalars, ContinuousLinearMap.ext_iff,
    coe_restrictScalars']

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

variable (𝕜 E) in
/-- Realification `T ↦ T.restrictScalars ℝ` of the bounded operators on a Hilbert space over
`RCLike 𝕜`, as a `⋆`-algebra homomorphism over `ℝ` into the bounded operators on the underlying
real Hilbert space, for any real algebra structure compatible with the `𝕜`-action. -/
noncomputable def restrictScalarsStarAlgHom :
    letI := InnerProductSpace.rclikeToReal 𝕜 E
    (E →L[𝕜] E) →⋆ₐ[ℝ] (E →L[ℝ] E) :=
  letI := InnerProductSpace.rclikeToReal 𝕜 E
  { toFun := restrictScalars ℝ
    map_one' := rfl
    map_mul' _ _ := rfl
    map_zero' := rfl
    map_add' _ _ := rfl
    commutes' r := by
      ext x
      simp [IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E), Algebra.algebraMap_eq_smul_one]
    map_star' T := (adjoint_restrictScalars T).symm }

@[simp]
theorem restrictScalarsStarAlgHom_apply (T : E →L[𝕜] E) :
    letI := InnerProductSpace.rclikeToReal 𝕜 E
    restrictScalarsStarAlgHom 𝕜 E T = T.restrictScalars ℝ := (rfl)

variable (𝕜 E) in
/-- Realification of the bounded operators on a Hilbert space over `RCLike 𝕜` is an isometry. -/
theorem isometry_restrictScalarsStarAlgHom :
    letI := InnerProductSpace.rclikeToReal 𝕜 E
    Isometry (restrictScalarsStarAlgHom 𝕜 E) :=
  letI := InnerProductSpace.rclikeToReal 𝕜 E
  (restrictScalarsIsometry 𝕜 E E ℝ ℝ).isometry

variable (𝕜 E) in
/-- Realification of the bounded operators on a Hilbert space over `RCLike 𝕜` is a closed
embedding. -/
theorem isClosedEmbedding_restrictScalarsStarAlgHom :
    letI := InnerProductSpace.rclikeToReal 𝕜 E
    Topology.IsClosedEmbedding (restrictScalarsStarAlgHom 𝕜 E) :=
  letI := InnerProductSpace.rclikeToReal 𝕜 E
  (isometry_restrictScalarsStarAlgHom 𝕜 E).isClosedEmbedding

/-- **The continuous functional calculus for bounded self-adjoint operators on a Hilbert space
over `RCLike 𝕜`**, for any real algebra structure on the operators compatible with the `𝕜`-action,
pulled back from the real calculus along realification. -/
instance instContinuousFunctionalCalculusRCLikeIsSelfAdjoint :
    ContinuousFunctionalCalculus ℝ (E →L[𝕜] E) IsSelfAdjoint :=
  letI := InnerProductSpace.rclikeToReal 𝕜 E
  (restrictScalarsStarAlgHom 𝕜 E).continuousFunctionalCalculus_of_isClosedEmbedding
    (isClosedEmbedding_restrictScalarsStarAlgHom 𝕜 E) fun _ ↦
      isSelfAdjoint_restrictScalars_iff.symm

/-- Realification commutes with the continuous functional calculus: for an operator `T` on a
Hilbert space over `RCLike 𝕜`, `(f(T)).restrictScalars ℝ = f(T.restrictScalars ℝ)`. -/
theorem restrictScalars_cfc (f : ℝ → ℝ) (T : E →L[𝕜] E) :
    letI := InnerProductSpace.rclikeToReal 𝕜 E
    (cfc f T).restrictScalars ℝ = cfc f (T.restrictScalars ℝ) := by
  -- Synthesized before the real inner product is introduced, since `NormedSpace ℝ E` then gives
  -- a second action of `ℝ` on `E →L[𝕜] E`, and instance search would pick that one instead.
  have : IsScalarTower ℝ ℝ (E →L[𝕜] E) := inferInstance
  let := InnerProductSpace.rclikeToReal 𝕜 E
  by_cases hT : IsSelfAdjoint T
  · by_cases hf : ContinuousOn f (spectrum ℝ T)
    · simpa using (restrictScalarsStarAlgHom 𝕜 E).map_cfc f T hf
        (isClosedEmbedding_restrictScalarsStarAlgHom 𝕜 E).continuous hT
        (isSelfAdjoint_restrictScalars_iff.2 hT)
    · rw [cfc_apply_of_not_continuousOn _ hf, cfc_apply_of_not_continuousOn]
      · rfl
      · rwa [spectrum_restrictScalars]
  · rw [cfc_apply_of_not_predicate _ hT, cfc_apply_of_not_predicate]
    · rfl
    · exact fun h ↦ hT (isSelfAdjoint_restrictScalars_iff.1 h)

/-- The real functional calculus for self-adjoint operators over `RCLike 𝕜` is isometric:
restricting scalars preserves both the operator norm and the real spectrum. -/
instance (priority := low) instIsometricContinuousFunctionalCalculusRCLikeIsSelfAdjoint :
    IsometricContinuousFunctionalCalculus ℝ (E →L[𝕜] E) IsSelfAdjoint :=
  letI := InnerProductSpace.rclikeToReal 𝕜 E
  (restrictScalarsStarAlgHom 𝕜 E).isometricContinuousFunctionalCalculus_of_isometry
    (isometry_restrictScalarsStarAlgHom 𝕜 E)
    (isClosedEmbedding_restrictScalarsStarAlgHom 𝕜 E).isClosed_range
    fun _ ↦ isSelfAdjoint_restrictScalars_iff.symm

/-- Multiplication by an invertible shift cancels the denominator in the real calculus.
The shift need not be positive, and the function need not be continuous. -/
theorem smul_one_add_mul_cfc_div {T : E →L[𝕜] E} {α : ℝ}
    (hA : IsUnit ((α : 𝕜) • (1 : E →L[𝕜] E) + T)) (f : ℝ → ℝ) :
    ((α : 𝕜) • (1 : E →L[𝕜] E) + T) * cfc (fun t ↦ α * f t / (α + t)) T =
      (α : 𝕜) • cfc f T := by
  have hcast : algebraMap ℝ (E →L[𝕜] E) α = (α : 𝕜) • (1 : E →L[𝕜] E) := by
    rw [IsScalarTower.algebraMap_apply ℝ 𝕜, Algebra.algebraMap_eq_smul_one]
  rw [← hcast] at hA ⊢
  rw [TauCeti.algebraMap_add_mul_cfc_div hA, IsScalarTower.algebraMap_smul 𝕜]

/-- The eigenvector action on a real Hilbert space, the case `𝕜 = ℝ` of
`IsSelfAdjoint.cfc_apply_of_apply_eq_smul`. -/
private theorem cfc_apply_of_apply_eq_smul_real {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {a : X →L[ℝ] X} (ha : IsSelfAdjoint a) {x : X}
    {μ : ℝ} (f : ℝ → ℝ) (hx : a x = μ • x) (hf : ContinuousOn f (spectrum ℝ a)) :
    cfc f a x = f μ • x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  have : Nontrivial X := ⟨x, 0, hx0⟩
  set b := algebraMap ℝ (X →L[ℝ] X) μ with hb
  have hbs : IsSelfAdjoint b := .algebraMap _ (.all μ)
  -- The rank-one operator onto the line of `x` intertwines the scalar `μ` with `a`.
  set P := InnerProductSpace.rankOne ℝ x x
  have hP : P ∘L b = a ∘L P := by
    ext; simp [P, hb, Algebra.algebraMap_eq_smul_one, hx, smul_smul, mul_comm]
  have h := P.comp_cfc_eq_cfc_comp (a := b) (b := a) hP (by rwa [hbs.star_eq, ha.star_eq]) f
    (by rw [spectrum.scalar_eq]; exact continuousOn_singleton _ _) hf hbs ha
  rw [cfc_algebraMap μ f] at h
  have key : inner ℝ x x • f μ • x = inner ℝ x x • cfc f a x := by
    simpa [P, Algebra.algebraMap_eq_smul_one, inner_smul_right, smul_smul, mul_comm] using
      DFunLike.congr_fun h x
  exact (smul_right_injective X (inner_self_ne_zero.2 hx0) key).symm

/-- If `a x = μ x` for a self-adjoint operator `a` on a Hilbert space over `RCLike 𝕜`, then
`cfc f a` multiplies `x` by `f μ`, for every real function `f` continuous on the spectrum of
`a`. -/
theorem _root_.IsSelfAdjoint.cfc_apply_of_apply_eq_smul {a : E →L[𝕜] E} (ha : IsSelfAdjoint a)
    {x : E} {μ : ℝ} (f : ℝ → ℝ) (hx : a x = (μ : 𝕜) • x)
    (hf : ContinuousOn f (spectrum ℝ a) := by cfc_cont_tac) :
    cfc f a x = (f μ : 𝕜) • x := by
  -- Synthesized before the real inner product is introduced, as in `restrictScalars_cfc`.
  have : IsScalarTower ℝ ℝ (E →L[𝕜] E) := inferInstance
  have h := restrictScalars_cfc f a
  let := InnerProductSpace.rclikeToReal 𝕜 E
  have hreal := cfc_apply_of_apply_eq_smul_real (isSelfAdjoint_restrictScalars_iff.2 ha) f
    (x := x) (μ := μ) (hx.trans (RCLike.real_smul_eq_coe_smul (K := 𝕜) μ x).symm)
    (by rwa [spectrum_restrictScalars])
  rw [← h] at hreal
  exact hreal.trans (RCLike.real_smul_eq_coe_smul (K := 𝕜) (f μ) x)

/-- **The functional calculus on a finite-dimensional invariant subspace.** Let `K` be a
finite-dimensional subspace invariant under an operator `T` on a Hilbert space. If two real
functions, continuous on the spectrum of `T`, agree at every eigenvalue of `T` with an eigenvector
in `K`, then `cfc f T` and `cfc g T` agree on `K`. This is only of interest for self-adjoint `T`;
otherwise both sides are `0`. -/
theorem cfc_apply_congr_of_mem {T : E →L[𝕜] E} {K : Submodule 𝕜 E} [FiniteDimensional 𝕜 K]
    (hK : ∀ x ∈ K, T x ∈ K) {f g : ℝ → ℝ}
    (hfg : ∀ μ : ℝ, ∀ x ∈ K, x ≠ 0 → T x = (μ : 𝕜) • x → f μ = g μ)
    (hf : ContinuousOn f (spectrum ℝ T) := by cfc_cont_tac)
    (hg : ContinuousOn g (spectrum ℝ T) := by cfc_cont_tac) {x : E} (hx : x ∈ K) :
    cfc f T x = cfc g T x := by
  by_cases hT : ¬IsSelfAdjoint T
  · rw [cfc_apply_of_not_predicate T hT, cfc_apply_of_not_predicate T hT]
  rw [not_not] at hT
  -- Expand `x` in an orthonormal basis of `K` of eigenvectors of the restriction of `T`.
  have hs : ((T : E →ₗ[𝕜] E).restrict hK).IsSymmetric := hT.isSymmetric.restrict_invariant hK
  set b := hs.eigenvectorBasis rfl
  have hb (i) : T (b i : E) = ((hs.eigenvalues rfl i : ℝ) : 𝕜) • (b i : E) :=
    congrArg Subtype.val (hs.apply_eigenvectorBasis rfl i)
  have hx' : x = ∑ i, inner 𝕜 (b i : E) x • (b i : E) := by
    simpa using (congrArg Subtype.val (b.sum_repr' ⟨x, hx⟩)).symm
  rw [hx', map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, hT.cfc_apply_of_apply_eq_smul f (hb i) hf,
    hT.cfc_apply_of_apply_eq_smul g (hb i) hg,
    hfg _ _ (b i).property (fun h ↦ b.orthonormal.ne_zero i (Subtype.ext h)) (hb i)]

-- The bounded operators on a Hilbert space over `RCLike 𝕜` form a star-ordered ring for the
-- Loewner order: the positive operators are exactly the sums of operators `S† S`. Mathlib proves
-- this from the real continuous functional calculus, which is now available for every `𝕜`.
attribute [instance] instStarOrderedRingRCLike

/-- The real functional calculus multiplies the coordinate along an eigenvector of a
self-adjoint operator by the value of the function at the eigenvalue. -/
theorem _root_.IsSelfAdjoint.inner_cfc_apply_of_apply_eq_smul {A : E →L[𝕜] E}
    (hA : IsSelfAdjoint A)
    {x : E} {μ : ℝ} (hx : A x = (μ : 𝕜) • x) (f : ℝ → ℝ) (w : E)
    (hf : ContinuousOn f (spectrum ℝ A) := by cfc_cont_tac) :
    ⟪x, cfc f A w⟫_𝕜 = (f μ : 𝕜) * ⟪x, w⟫_𝕜 := by
  rw [← adjoint_inner_left, IsSelfAdjoint.cfc.adjoint_eq,
    hA.cfc_apply_of_apply_eq_smul f hx hf, inner_smul_left, RCLike.conj_ofReal]

/-- Subtracting the action at zero removes the kernel component of `f(K* K) w`.
No singular system is needed. -/
theorem cfc_adjoint_comp_self_sub_mem_orthogonal_ker {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (K : E →L[𝕜] F)
    (f : ℝ → ℝ) (w : E) (hf : ContinuousOn f (spectrum ℝ (adjoint K ∘L K)) := by cfc_cont_tac) :
    cfc f (adjoint K ∘L K) w - (f 0 : 𝕜) • w ∈ (LinearMap.ker (K : E →ₗ[𝕜] F))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  have h0 : (adjoint K ∘L K) x = ((0 : ℝ) : 𝕜) • x := by simp [hx]
  rw [inner_sub_right, inner_smul_right,
    K.isPositive_adjoint_comp_self.isSelfAdjoint.inner_cfc_apply_of_apply_eq_smul h0 f w hf,
    sub_self]

/-- **A positive operator is the Gram operator of its square root**: `(C^{1/2})† C^{1/2} = C`,
where `C^{1/2} = cfc Real.sqrt C`. -/
theorem IsPositive.adjoint_comp_cfc_sqrt {C : E →L[𝕜] E} (hC : C.IsPositive) :
    adjoint (cfc Real.sqrt C) ∘L cfc Real.sqrt C = C := by
  -- `C^{1/2}` is self-adjoint, and `√x * √x = x` on the spectrum of `C`, which is nonnegative.
  conv_rhs => rw [← cfc_id' ℝ C hC.isSelfAdjoint]
  rw [IsSelfAdjoint.cfc.adjoint_eq, ← mul_def, ← cfc_mul Real.sqrt Real.sqrt C]
  exact cfc_congr fun x hx ↦
    Real.mul_self_sqrt (spectrum_nonneg_of_nonneg (nonneg_iff_isPositive.2 hC) hx)

/-- `⟪C^{1/2} x, C^{1/2} y⟫ = ⟪C x, y⟫` for a positive operator `C`, where
`C^{1/2} = cfc Real.sqrt C`. -/
theorem IsPositive.inner_cfc_sqrt_apply_cfc_sqrt_apply {C : E →L[𝕜] E} (hC : C.IsPositive)
    (x y : E) : ⟪cfc Real.sqrt C x, cfc Real.sqrt C y⟫_𝕜 = ⟪C x, y⟫_𝕜 := by
  conv_rhs => rw [← hC.adjoint_comp_cfc_sqrt]
  rw [comp_apply, adjoint_inner_left]

/-- `‖C^{1/2} x‖² = ⟪C x, x⟫` for a positive operator `C`, where `C^{1/2} = cfc Real.sqrt C`. -/
theorem IsPositive.sq_norm_cfc_sqrt_apply {C : E →L[𝕜] E} (hC : C.IsPositive) (x : E) :
    ‖cfc Real.sqrt C x‖ ^ 2 = RCLike.re ⟪C x, x⟫_𝕜 := by
  rw [← hC.inner_cfc_sqrt_apply_cfc_sqrt_apply, inner_self_eq_norm_sq]

/-- A positive operator `C` and its square root `C^{1/2} = cfc Real.sqrt C` have the same kernel. -/
theorem IsPositive.ker_cfc_sqrt {C : E →L[𝕜] E} (hC : C.IsPositive) :
    (cfc Real.sqrt C).ker = C.ker := by
  rw [← ker_adjoint_comp_self, hC.adjoint_comp_cfc_sqrt]

end RCLike

/-- The inner product of two images under a positive operator's square root. -/
theorem inner_sqrt_apply_sqrt_apply_eq_inner {T : X →L[ℝ] X} (hT : 0 ≤ T) (u v : X) :
    ⟪CFC.sqrt T u, CFC.sqrt T v⟫_ℝ = ⟪T u, v⟫_ℝ := by
  rw [← (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).inner_left_eq_inner_right,
    ← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self T hT]

open scoped ComplexOrder in
/-- A strictly positive operator on an inner product space is positive definite. -/
theorem _root_.IsStrictlyPositive.inner_pos_left {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {T : E →L[𝕜] E} (hT : IsStrictlyPositive T) {x : E} (hx : x ≠ 0) :
    0 < ⟪T x, x⟫_𝕜 := by
  have hT' := nonneg_iff_isPositive.mp hT.nonneg
  refine (hT'.inner_nonneg_left x).lt_of_ne fun h0 ↦ hx ?_
  -- `T x = 0`, and `T` is invertible.
  have hTx := LinearMap.IsPositive.apply_eq_zero_of_inner_map_self_eq_zero hT' h0.symm
  obtain ⟨u, hu⟩ := hT.isUnit
  rw [coe_coe, ← hu] at hTx
  have := congr(($(u.inv_mul) : E →L[𝕜] E) x)
  rwa [mul_apply_eq_comp, hTx, map_zero, one_apply_eq_self, eq_comm] at this

/-- **Uniqueness of square roots with nonnegative quadratic form.** An operator on a real Hilbert
space whose quadratic form is nonnegative and whose square is the square of a positive operator `B`
is `B` itself. Unlike `CFC.mul_self_eq_mul_self_iff`, `S` need not be self-adjoint. -/
theorem eq_of_mul_self_eq_mul_self_of_inner_nonneg {S B : X →L[ℝ] X} (hB : 0 ≤ B)
    (hS : ∀ x, 0 ≤ ⟪S x, x⟫_ℝ) (h : S * S = B * B) : S = B := by
  have hB' := nonneg_iff_isPositive.mp hB
  -- `S` commutes with `B * B = S * S`, hence with `B = √(B * B)`.
  have hSB : Commute B S := by
    have hBS : Commute (B * B) S := h ▸ (Commute.refl S).mul_left (Commute.refl S)
    have := hBS.cfc_nnreal NNReal.sqrt
    rwa [← CFC.sqrt_eq_cfc, CFC.sqrt_mul_self B hB] at this
  refine sub_eq_zero.mp (ContinuousLinearMap.ext fun x ↦ ?_)
  set y := (S - B) x
  -- `S + B` kills `y`, as `(S + B) (S - B) = S * S - B * B = 0`. Both quadratic forms are
  -- nonnegative, so `B y = 0` and `S y = 0`.
  have hy : S y + B y = 0 := by
    have hzero : (S + B) * (S - B) = 0 := by
      rw [add_mul, mul_sub, mul_sub, hSB.eq, h]
      abel
    rw [← add_apply, ← mul_apply_eq_comp, hzero, zero_apply]
  have hBy : B y = 0 := by
    refine LinearMap.IsPositive.apply_eq_zero_of_inner_map_self_eq_zero hB' ?_
    have := congr(⟪$hy, y⟫_ℝ)
    rw [inner_add_left, inner_zero_left] at this
    rw [coe_coe]
    exact le_antisymm (by linarith [hS y]) (hB'.inner_nonneg_left y)
  have hSy : S y = 0 := by rwa [hBy, add_zero] at hy
  -- Along the line `x + t • y`, the quadratic form of `S` is `⟪S x, x⟫ + t * ‖y‖ ^ 2`.
  have hline (t : ℝ) : 0 ≤ ⟪S x, x⟫_ℝ + t * ‖y‖ ^ 2 := by
    have hxy : ⟪S x, y⟫_ℝ = ‖y‖ ^ 2 := by
      rw [show S x = y + B x by simp [y], inner_add_left, hB'.inner_left_eq_inner_right, hBy,
        inner_zero_right, add_zero, real_inner_self_eq_norm_sq]
    have := hS (x + t • y)
    rwa [map_add, map_smul, hSy, smul_zero, add_zero, inner_add_right, inner_smul_right,
      hxy] at this
  rw [zero_apply, ← norm_eq_zero]
  by_contra hne
  have hpos : 0 < ‖y‖ ^ 2 := by positivity
  have := hline (-(⟪S x, x⟫_ℝ + 1) / ‖y‖ ^ 2)
  rw [div_mul_cancel₀ _ hpos.ne'] at this
  linarith

/-- Negative real powers of a positive real Hilbert space operator above the identity are
contractions in operator norm. -/
theorem norm_rpow_le_one_of_one_le_of_nonpos (P : X →L[ℝ] X) (hP : 1 ≤ P)
    {s : ℝ} (hs : s ≤ 0) : ‖P ^ s‖ ≤ 1 := by
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  rw [CFC.rpow_eq_cfc_real hP₀]
  -- Complexification is isometric and intertwines the calculi. Mathlib supplies the
  -- isometric calculus on complex operators, whereas the real calculus is only bundled
  -- as a continuous calculus.
  have hself := (nonneg_iff_isPositive.mp hP₀).isSelfAdjoint
  have _ : ContinuousOn (fun r : ℝ ↦ r ^ s) (spectrum ℝ P) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl
      (ne_of_gt (zero_lt_one.trans_le ((CFC.one_le_iff (R := ℝ) P).mp hP r hr)))
  rw [← norm_complexifyL2, complexifyL2_cfc (fun r : ℝ ↦ r ^ s) P]
  apply norm_cfc_le zero_le_one
  intro r hr
  rw [spectrum_complexifyL2 (nonneg_iff_isPositive.mp hP₀).isSelfAdjoint] at hr
  have hr₁ : 1 ≤ r := (CFC.one_le_iff (R := ℝ) P).mp hP r hr
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) s)] using
    Real.rpow_le_one_of_one_le_of_nonpos hr₁ hs

/-- Nonpositive real powers of an operator above the identity do not increase vector norms. -/
theorem norm_rpow_apply_le_of_one_le_of_nonpos (P : X →L[ℝ] X) (hP : 1 ≤ P)
    {s : ℝ} (hs : s ≤ 0) (y : X) : ‖(P ^ s) y‖ ≤ ‖y‖ := by
  simpa only [one_mul] using (P ^ s).le_of_opNorm_le
    (P.norm_rpow_le_one_of_one_le_of_nonpos hP hs) y

open scoped ComplexOrder ComplexStarModule

/-- A spectral half-plane bound for a normal operator is an order bound
for its Hermitian part. -/
theorem nonneg_add_star_sub_smul_of_spectrum_re
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (W : E →L[ℂ] E) [IsStarNormal W] {a : ℝ}
    (hspec : ∀ z ∈ spectrum ℂ W, a ≤ z.re) :
    0 ≤ W + star W - ((2 * a : ℝ) : ℂ) • 1 := by
  have hreal : algebraMap ℝ (E →L[ℂ] E) a ≤ (ℜ W : E →L[ℂ] E) := by
    apply (algebraMap_le_iff_le_spectrum (ha := (ℜ W).property)).2
    rw [spectrum_realPart' W]
    rintro _ ⟨z, hz, rfl⟩
    exact hspec z hz
  have hpos := smul_nonneg (a := (2 : ℝ)) (by norm_num) (sub_nonneg.mpr hreal)
  simpa only [smul_sub, realPart_apply_coe, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul, Algebra.algebraMap_eq_smul_one, Complex.coe_smul] using hpos

end ContinuousLinearMap

namespace LinearIsometryEquiv

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Conjugation of bounded operators by a linear isometric equivalence is continuous. -/
@[fun_prop]
theorem continuous_conjStarAlgEquiv (e : E ≃ₗᵢ[𝕜] F) : Continuous e.conjStarAlgEquiv :=
  e.toContinuousLinearEquiv.conjContinuousAlgEquiv.continuous.congr fun _ ↦ rfl

/-- The range of the conjugate `e ∘ A ∘ e⁻¹` of an operator `A` is the image of its range
under `e`. -/
theorem range_conjStarAlgEquiv (e : E ≃ₗᵢ[𝕜] F) (A : E →L[𝕜] E) :
    (e.conjStarAlgEquiv A).range = A.range.map (e.toLinearEquiv : E →ₗ[𝕜] F) := by
  ext y
  simp [e.symm.surjective.exists, ← e.eq_symm_apply]

/-- Conjugation by a linear isometric equivalence preserves the rank of an operator. -/
@[simp]
theorem finrank_range_conjStarAlgEquiv (e : E ≃ₗᵢ[𝕜] F) (A : E →L[𝕜] E) :
    Module.finrank 𝕜 (e.conjStarAlgEquiv A).range = Module.finrank 𝕜 A.range := by
  rw [range_conjStarAlgEquiv, LinearEquiv.finrank_map_eq]

/-- Conjugation by a linear isometric equivalence preserves finiteness of the rank of an
operator. -/
@[simp]
theorem finiteDimensional_range_conjStarAlgEquiv_iff (e : E ≃ₗᵢ[𝕜] F) (A : E →L[𝕜] E) :
    FiniteDimensional 𝕜 (e.conjStarAlgEquiv A).range ↔ FiniteDimensional 𝕜 A.range := by
  rw [range_conjStarAlgEquiv]
  exact ⟨fun _ ↦ (Submodule.equivMapOfInjective _ e.injective A.range).symm.finiteDimensional,
    fun _ ↦ (Submodule.equivMapOfInjective _ e.injective A.range).finiteDimensional⟩

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
  [Algebra ℝ (F →L[𝕜] F)] [IsScalarTower ℝ 𝕜 (F →L[𝕜] F)]

/-- Conjugation by a linear isometric equivalence commutes with the non-unital continuous
functional calculus. -/
theorem cfcₙ_conjStarAlgEquiv (e : E ≃ₗᵢ[𝕜] F) (f : ℝ → ℝ) (A : E →L[𝕜] E) :
    cfcₙ f (e.conjStarAlgEquiv A) = e.conjStarAlgEquiv (cfcₙ f A) :=
  (cfcₙ_eq_cfcₙ_transfer (p := IsSelfAdjoint) (q := IsSelfAdjoint)
    (e.conjStarAlgEquiv.restrictScalars ℝ) e.continuous_conjStarAlgEquiv
    (fun _ ↦ (e.conjStarAlgEquiv.injective.isSelfAdjoint_apply_iff e.conjStarAlgEquiv).symm)
    f (e.conjStarAlgEquiv A)).trans
    (congrArg (fun X ↦ e.conjStarAlgEquiv (cfcₙ f X)) (e.conjStarAlgEquiv.symm_apply_apply A))

/-- Conjugation by a linear isometric equivalence preserves the real spectrum of an operator. -/
@[simp]
theorem spectrum_conjStarAlgEquiv (e : E ≃ₗᵢ[𝕜] F) (A : E →L[𝕜] E) :
    spectrum ℝ (e.conjStarAlgEquiv A) = spectrum ℝ A :=
  AlgEquiv.spectrum_eq (e.conjStarAlgEquiv.restrictScalars ℝ) A

/-- Conjugation by a linear isometric equivalence commutes with the continuous functional calculus
for self-adjoint operators, for any such calculi on the two operator algebras. -/
theorem cfc_conjStarAlgEquiv [ContinuousFunctionalCalculus ℝ (E →L[𝕜] E) IsSelfAdjoint]
    [ContinuousFunctionalCalculus ℝ (F →L[𝕜] F) IsSelfAdjoint] (e : E ≃ₗᵢ[𝕜] F) (f : ℝ → ℝ)
    (A : E →L[𝕜] E) : cfc f (e.conjStarAlgEquiv A) = e.conjStarAlgEquiv (cfc f A) :=
  (cfc_eq_cfc_transfer (p := IsSelfAdjoint) (q := IsSelfAdjoint)
    (e.conjStarAlgEquiv.restrictScalars ℝ) e.continuous_conjStarAlgEquiv
    (fun _ ↦ (e.conjStarAlgEquiv.injective.isSelfAdjoint_apply_iff e.conjStarAlgEquiv).symm)
    f (e.conjStarAlgEquiv A)).trans
    (congrArg (fun X ↦ e.conjStarAlgEquiv (cfc f X)) (e.conjStarAlgEquiv.symm_apply_apply A))

/-- Conjugation by a linear isometric equivalence commutes with the positive part of a bounded
operator. -/
@[simp]
theorem posPart_conjStarAlgEquiv (e : E ≃ₗᵢ[𝕜] F) (A : E →L[𝕜] E) :
    (e.conjStarAlgEquiv A)⁺ = e.conjStarAlgEquiv A⁺ := by
  simpa [CFC.posPart_def] using e.cfcₙ_conjStarAlgEquiv _ A

/-- Conjugation by a linear isometric equivalence commutes with the negative part of a bounded
operator. -/
@[simp]
theorem negPart_conjStarAlgEquiv (e : E ≃ₗᵢ[𝕜] F) (A : E →L[𝕜] E) :
    (e.conjStarAlgEquiv A)⁻ = e.conjStarAlgEquiv A⁻ := by
  simpa [CFC.negPart_def] using e.cfcₙ_conjStarAlgEquiv _ A

end LinearIsometryEquiv
