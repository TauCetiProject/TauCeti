/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Quantization
import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.FunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Positive.Similarity
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Section.Gram
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Real powers of positive principal symbols on a Hermitian bundle

Let `M` be a manifold modelled on `ℝⁿ` and `E` a smooth complex vector bundle over `M` with
finite-dimensional model fibre `V`, whose fibres carry Hermitian inner products depending smoothly
on the base point. A smooth positively homogeneous `Hom(E, E)`-valued symbol `s` of degree `m` on
the cotangent bundle (`TauCeti.sectionHomogeneousCotangentSymbols`), such as the principal symbol
of a classical pseudodifferential operator `Γ(E) → Γ(E)` of order `m`, assigns an endomorphism
`s(x, ξ)` of `E_x` to every covector `ξ ∈ T*ₓM`. If `s(x, ξ)` is positive and injective at every
nonzero covector, as for the principal symbol of a formally self-adjoint positive elliptic
operator, its real powers `s(x, ξ) ^ z` by the continuous functional calculus of the Hilbert space
`E_x` (`TauCeti.sectionSymbolRpow`) are again a smooth positively homogeneous symbol, of degree
`m z` (`TauCeti.sectionSymbolRpow_mem_sectionHomogeneousCotangentSymbols`). In Seeley's theory of
complex powers this is the principal symbol `σ(A) ^ z` of the power `A ^ z` of a positive elliptic
operator `A` between bundles, and the symbol `σ(P) (σ(P)† σ(P)) ^ (-1 / 2)` normalizes an elliptic
operator `P` to order `0`. It is the bundle counterpart of `TauCeti.HomogeneousSymbol.rpow`.

Homogeneity is that of the real powers, `(c ^ m a) ^ z = c ^ (m z) a ^ z` for `c > 0`
(`CFC.smul_rpow`). Smoothness is the substance: the readings of `s` in a frame of `E` are not
self-adjoint matrices unless the frame is orthonormal, so their powers are not the readings of
the powers of `s`. Near a point, read `s` in a local trivialization `t` of `E` through an
identification of the model fibre with `ℂʳ`, giving `T : E_x ≃ ℂʳ`. With the Gram operator
`G = (T⁻¹)† T⁻¹` of the frame, which depends smoothly on `x` since the metric does
(`Bundle.Trivialization.exists_contMDiffOn_gram`),

`T s(x, ξ) ^ z T⁻¹ = G ^ (-1/2) (G ^ (1/2) (T s(x, ξ) T⁻¹) G ^ (-1/2)) ^ z G ^ (1/2)`

(`ContinuousLinearEquiv.comp_rpow_comp_symm`, with `G = ContinuousLinearEquiv.gram T.symm`),
where the operator inside the power is strictly positive
(`ContinuousLinearEquiv.isStrictlyPositive_rpow_mul_comp_mul_rpow`): it is `s(x, ξ)` read in the
orthonormal frame `G ^ (1/2) T`. The real powers are smooth on the strictly positive
operators of `ℂʳ` (`ContinuousLinearMap.contDiffOn_rpow`), and every factor depends smoothly on
`(x, ξ)`; the readings in other trivializations differ by the smooth transition maps of `E`.

## Main definitions

* `TauCeti.sectionSymbolRpow V s z`: the fibrewise real power `s(x, ξ) ^ z` at nonzero covectors,
  and `0` at the zero covector.

## Main results

* `TauCeti.sectionSymbolRpow_mem_sectionHomogeneousCotangentSymbols`: the real powers of a smooth
  homogeneous symbol of degree `m` that is positive and injective at nonzero covectors are smooth
  homogeneous symbols of degree `m z`.
* `TauCeti.sectionSymbolRpow_zero`, `TauCeti.sectionSymbolRpow_one`,
  `TauCeti.sectionSymbolRpow_comp_sectionSymbolRpow`: `s ^ 0 = 1` and `s ^ 1 = s` at nonzero
  covectors, and `s ^ z ∘ s ^ w = s ^ (z + w)`; at a single nonzero covector where `s(x, ξ)` is
  positive and injective, `TauCeti.sectionSymbolRpow_comp_sectionSymbolRpow_of_ne_zero`.
* `TauCeti.sectionSymbolRpow_smul_covector`: the powers are positively homogeneous of degree `m z`.
* `TauCeti.isPositive_sectionSymbolRpow`, `TauCeti.sectionSymbolRpow_injective`,
  `TauCeti.sectionSymbolRpow_bijective`: the powers are again positive, injective and bijective at
  nonzero covectors.
* `TauCeti.sectionSymbolRpow_apply_of_apply_eq_smul`, `TauCeti.eq_sectionSymbolRpow_iff`: at a
  nonzero covector `s(x, ξ) ^ z` acts by `μ ^ z` on the eigenvectors of `s(x, ξ)` with eigenvalue
  `μ`, and this determines it.
* `TauCeti.sectionSymbolRpow_eq_smul_of_eq_smul`: at a nonzero covector, the real powers of a
  scalar symbol `r • 1` with `r ≥ 0` are `r ^ z • 1`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307 (the principal symbol of `A ^ z` is
  `σ(A) ^ z`).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E] {m : ℝ}
  {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] E x}

/-! ### The fibrewise real powers -/

variable (V s) in
/-- The **real powers of a smooth homogeneous `Hom(E, E)`-valued symbol** `s`: at a nonzero
covector `ξ ∈ T*ₓM`, the real power `s(x, ξ) ^ z` of the endomorphism `s(x, ξ)` of the
finite-dimensional Hilbert space `E_x` by the continuous functional calculus, and `0` at the zero
covector, the value of every homogeneous symbol there. When `s(x, ξ)` is not positive,
`s(x, ξ) ^ z` is the junk value `0` of the functional calculus. -/
def sectionSymbolRpow (z : ℝ) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    E x →ₗ[ℂ] E x :=
  haveI := VectorBundle.finiteDimensional ℂ V E x
  open Classical in
  if ξ = 0 then 0 else (LinearMap.toContinuousLinearMap (s x ξ) ^ z : E x →L[ℂ] E x)

/-- The real powers vanish at the zero covector. -/
@[simp]
theorem sectionSymbolRpow_zero_covector (z : ℝ) (x : M) :
    sectionSymbolRpow V s z x 0 = 0 := by
  simp [sectionSymbolRpow]

/-- At a nonzero covector, the real power is that of the continuous functional calculus of the
fibre. -/
theorem sectionSymbolRpow_of_ne_zero (z : ℝ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    [FiniteDimensional ℂ (E x)] :
    sectionSymbolRpow V s z x ξ =
      (LinearMap.toContinuousLinearMap (s x ξ) ^ z : E x →L[ℂ] E x) := by
  simp [sectionSymbolRpow, hξ]

/-- The zeroth power of a symbol that is positive at a nonzero covector is the identity there. -/
theorem sectionSymbolRpow_zero {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hξ : ξ ≠ 0) (hs : (s x ξ).IsPositive) : sectionSymbolRpow V s 0 x ξ = LinearMap.id := by
  have := VectorBundle.finiteDimensional ℂ V E x
  rw [sectionSymbolRpow_of_ne_zero 0 hξ,
    CFC.rpow_zero _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((LinearMap.isPositive_toContinuousLinearMap_iff _).mpr hs)),
    ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id]

/-- The first power of a symbol that is positive at a nonzero covector is the symbol itself
there. -/
theorem sectionSymbolRpow_one {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hξ : ξ ≠ 0) (hs : (s x ξ).IsPositive) : sectionSymbolRpow V s 1 x ξ = s x ξ := by
  have := VectorBundle.finiteDimensional ℂ V E x
  rw [sectionSymbolRpow_of_ne_zero 1 hξ,
    CFC.rpow_one _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((LinearMap.isPositive_toContinuousLinearMap_iff _).mpr hs)),
    LinearMap.coe_toContinuousLinearMap]

/-- The real powers of a symbol are positive at every covector: real powers are nonnegative, and
the junk value `0` is positive. -/
theorem isPositive_sectionSymbolRpow (z : ℝ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    (sectionSymbolRpow V s z x ξ).IsPositive := by
  have := VectorBundle.finiteDimensional ℂ V E x
  by_cases hξ : ξ = 0
  · simp [hξ]
  rw [sectionSymbolRpow_of_ne_zero z hξ]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg).toLinearMap

/-- **Eigenvector action of the real powers.** If `s(x, ξ)` is positive at a nonzero covector `ξ`
and `s(x, ξ) v = μ v`, then `s(x, ξ) ^ z v = μ ^ z v`. -/
theorem sectionSymbolRpow_apply_of_apply_eq_smul (z : ℝ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) (hs : (s x ξ).IsPositive)
    {v : E x} {μ : ℝ} (hv : s x ξ v = (μ : ℂ) • v) :
    sectionSymbolRpow V s z x ξ v = ((μ ^ z : ℝ) : ℂ) • v := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have h0 : 0 ≤ LinearMap.toContinuousLinearMap (s x ξ) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((LinearMap.isPositive_toContinuousLinearMap_iff _).mpr hs)
  rw [sectionSymbolRpow_of_ne_zero z hξ, ContinuousLinearMap.coe_coe, CFC.rpow_eq_cfc_real h0]
  exact ContinuousLinearMap.cfc_apply_of_apply_eq_smul _
    (by rwa [LinearMap.coe_toContinuousLinearMap']) (IsSelfAdjoint.of_nonneg h0)

/-- **The real powers are determined by their action on eigenvectors.** At a nonzero covector `ξ`
at which `s(x, ξ)` is positive, an endomorphism `L` of `E_x` is `s(x, ξ) ^ z` exactly when
`L v = μ ^ z v` for every eigenvector `v` of `s(x, ξ)` with eigenvalue `μ`. The eigenvalues of
the positive `s(x, ξ)` are nonnegative, so it suffices to test the nonnegative ones. -/
theorem eq_sectionSymbolRpow_iff (z : ℝ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) (hs : (s x ξ).IsPositive)
    {L : E x →ₗ[ℂ] E x} :
    L = sectionSymbolRpow V s z x ξ ↔ ∀ (μ : ℝ) (v : E x), 0 ≤ μ →
      Module.End.HasEigenvector (s x ξ) (μ : ℂ) v → L v = ((μ ^ z : ℝ) : ℂ) • v := by
  have := VectorBundle.finiteDimensional ℂ V E x
  refine ⟨fun hL μ v _ hv ↦ hL ▸ sectionSymbolRpow_apply_of_apply_eq_smul z hξ hs hv.apply_eq_smul,
    fun hL ↦ (hs.isSymmetric.eigenvectorBasis rfl).toBasis.ext fun i ↦ ?_⟩
  have hi := hs.isSymmetric.hasEigenvector_eigenvectorBasis rfl i
  rw [OrthonormalBasis.coe_toBasis, hL _ _ (hs.nonneg_eigenvalues rfl i) hi,
    sectionSymbolRpow_apply_of_apply_eq_smul (μ := hs.isSymmetric.eigenvalues rfl i) z hξ hs
      hi.apply_eq_smul]

open scoped ComplexOrder in
/-- **Real powers of a scalar symbol.** If `s(x, ξ) = r • 1` with `r ≥ 0` at a nonzero covector
`ξ`, then `s(x, ξ) ^ z = r ^ z • 1`. -/
theorem sectionSymbolRpow_eq_smul_of_eq_smul (z : ℝ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hs : s x ξ = (r : ℂ) • LinearMap.id) :
    sectionSymbolRpow V s z x ξ = ((r ^ z : ℝ) : ℂ) • LinearMap.id := by
  have hpos : (s x ξ).IsPositive :=
    hs ▸ LinearMap.isPositive_id.smul_of_nonneg (Complex.zero_le_real.2 hr)
  -- Every vector is an eigenvector of `s(x, ξ)` with eigenvalue `r`.
  exact LinearMap.ext fun v ↦ by
    simpa using sectionSymbolRpow_apply_of_apply_eq_smul z hξ hpos (v := v) (by simp [hs])

/-- **Powers add under composition at a covector**: if `s(x, ξ)` is positive and injective at a
nonzero covector `ξ`, then `s(x, ξ) ^ z ∘ s(x, ξ) ^ w = s(x, ξ) ^ (z + w)`. -/
theorem sectionSymbolRpow_comp_sectionSymbolRpow_of_ne_zero (z w : ℝ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hs : (s x ξ).IsPositive ∧ Function.Injective (s x ξ)) :
    sectionSymbolRpow V s z x ξ ∘ₗ sectionSymbolRpow V s w x ξ =
      sectionSymbolRpow V s (z + w) x ξ := by
  have := VectorBundle.finiteDimensional ℂ V E x
  rw [sectionSymbolRpow_of_ne_zero z hξ, sectionSymbolRpow_of_ne_zero w hξ,
    sectionSymbolRpow_of_ne_zero (z + w) hξ,
    CFC.rpow_add (LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.mpr hs).isUnit,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.toLinearMap_comp]

variable (hpos : ∀ x ξ, ξ ≠ 0 → (s x ξ).IsPositive ∧ Function.Injective (s x ξ))
include hpos

/-- At a nonzero covector, a positive injective symbol is strictly positive. -/
private theorem isStrictlyPositive_toContinuousLinearMap {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    [FiniteDimensional ℂ (E x)] : IsStrictlyPositive (LinearMap.toContinuousLinearMap (s x ξ)) :=
  LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.mpr (hpos x ξ hξ)

/-- At a nonzero covector, the real powers of a positive injective symbol are strictly positive. -/
private theorem isStrictlyPositive_toContinuousLinearMap_sectionSymbolRpow (z : ℝ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    [FiniteDimensional ℂ (E x)] :
    IsStrictlyPositive (LinearMap.toContinuousLinearMap (sectionSymbolRpow V s z x ξ)) := by
  have h : LinearMap.toContinuousLinearMap (sectionSymbolRpow V s z x ξ) =
      LinearMap.toContinuousLinearMap (s x ξ) ^ z := by
    ext v
    rw [LinearMap.coe_toContinuousLinearMap', sectionSymbolRpow_of_ne_zero z hξ,
      ContinuousLinearMap.coe_coe]
  rw [h]
  exact (isStrictlyPositive_toContinuousLinearMap hpos hξ).rpow _ z

/-- **Powers add under composition**: `s ^ z ∘ s ^ w = s ^ (z + w)`. -/
theorem sectionSymbolRpow_comp_sectionSymbolRpow (z w : ℝ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionSymbolRpow V s z x ξ ∘ₗ sectionSymbolRpow V s w x ξ =
      sectionSymbolRpow V s (z + w) x ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  exact sectionSymbolRpow_comp_sectionSymbolRpow_of_ne_zero z w hξ (hpos x ξ hξ)

/-- The real powers of a positive injective symbol are injective at nonzero covectors. -/
theorem sectionSymbolRpow_injective (z : ℝ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective (sectionSymbolRpow V s z x ξ) := by
  have := VectorBundle.finiteDimensional ℂ V E x
  exact (LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.mp
    (isStrictlyPositive_toContinuousLinearMap_sectionSymbolRpow hpos z hξ)).2

/-- The real powers of a positive injective symbol are bijective at nonzero covectors. -/
theorem sectionSymbolRpow_bijective (z : ℝ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Bijective (sectionSymbolRpow V s z x ξ) := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have hinj := sectionSymbolRpow_injective (V := V) hpos z hξ
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

omit hpos

/-- **Homogeneity of the powers.** The real powers of a smooth homogeneous symbol `s` of degree `m`
satisfy `s(x, c ξ) ^ z = c ^ (m z) s(x, ξ) ^ z` for every `c > 0`, since
`s(x, c ξ) = c ^ m s(x, ξ)`. Where `s(x, ξ)` is not positive, both sides are the junk value `0`. -/
theorem sectionSymbolRpow_smul_covector [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E V E m) (z : ℝ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    sectionSymbolRpow V s z x (c • ξ) = ((c ^ (m * z) : ℝ) : ℂ) • sectionSymbolRpow V s z x ξ := by
  have := VectorBundle.finiteDimensional ℂ V E x
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hcξ : c • ξ ≠ 0 := smul_ne_zero hc.ne' hξ
  rw [sectionSymbolRpow_of_ne_zero z hcξ, sectionSymbolRpow_of_ne_zero z hξ,
    apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs x ξ hc, map_smul,
    Complex.coe_smul, Complex.coe_smul, Real.rpow_mul hc.le]
  set a := LinearMap.toContinuousLinearMap (s x ξ)
  have hcm : 0 < c ^ m := Real.rpow_pos_of_pos hc m
  by_cases ha : 0 ≤ a
  · rw [CFC.smul_rpow hcm.le a z ha, ContinuousLinearMap.toLinearMap_smul]
  have hca : ¬0 ≤ c ^ m • a := fun h ↦ ha <| by
    simpa [smul_smul, inv_mul_cancel₀ hcm.ne'] using smul_nonneg (inv_nonneg.2 hcm.le) h
  simp [CFC.rpow_def, cfc_apply_of_not_predicate _ ha, cfc_apply_of_not_predicate _ hca]

/-! ### Smoothness of the real powers -/

section Smooth

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The matrix of the real powers in a frame.** Let `s` be a smooth homogeneous symbol that is
positive and injective at nonzero covectors, `t` a trivialization of `E` in its atlas, `φ` a
smooth cutoff supported in its base set and equal to `1` on a set `U`, and `L` an identification of
the model fibre with `ℂʳ`. In a chart `e` of the maximal atlas there is a smooth family `C(y, η)`
of operators on `ℂʳ` over the points of `e.target × {η ≠ 0}` lying over `U` which reads the real
power `s(x, ξ) ^ z` in the frame `L ∘ t`, with `x = e⁻¹ y` and `ξ = ⟪η, ·⟫ ∘ de_x`.

It is `G ^ (-1/2) (G ^ (1/2) B G ^ (-1/2)) ^ z G ^ (1/2)` for the matrix `B` of `s` and the Gram
operator `G` of the frame (`ContinuousLinearEquiv.comp_rpow_comp_symm`), both smooth. -/
private theorem exists_contDiffOn_rpow_frameMatrix
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E V E m)
    (hpos : ∀ x ξ, ξ ≠ 0 → (s x ξ).IsPositive ∧ Function.Injective (s x ξ))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E) (z : ℝ)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    {φ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hφ : tsupport φ ⊆ t.baseSet) {U : Set M}
    (hU : ∀ x ∈ U, φ x = 1) {r : ℕ} (L : V ≃L[ℂ] EuclideanSpace ℂ (Fin r)) :
    ∃ C : CoordinateSpace n × CoordinateSpace n →
        EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r),
      ContDiffOn ℝ ∞ C ((e.target ∩ e.symm ⁻¹' U) ×ˢ {η | η ≠ 0}) ∧
      ∀ q ∈ (e.target ∩ e.symm ⁻¹' U) ×ˢ {η | η ≠ 0}, ∀ w,
        C q w = L (t.continuousLinearMapAt ℂ (e.symm q.1) (sectionSymbolRpow V s z (e.symm q.1)
          ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1)))
          (t.symm (e.symm q.1) (L.symm w)))) := by
  set O := (e.target ∩ e.symm ⁻¹' U) ×ˢ {η : CoordinateSpace n | η ≠ 0}
  have hfin : ∀ x, FiniteDimensional ℂ (E x) := fun x ↦ VectorBundle.finiteDimensional ℂ V E x
  obtain ⟨A, hA, hAs⟩ := exists_contDiffOn_frameMatrix hs he (t' := t) (t := t) (by simpa using hφ)
  obtain ⟨K, hK, hKs⟩ := t.exists_contMDiffOn_gram hE L
  have hOt : ∀ q ∈ O, e.symm q.1 ∈ t.baseSet := fun q hq ↦
    hφ (subset_tsupport _ (by simp [hU _ hq.1.2]))
  -- At a point of `O`, the frame `T = L ∘ tₓ` turns `K` into its Gram operator and `B` into `s`.
  have hT : ∀ q ∈ O, ∃ T : E (e.symm q.1) ≃L[ℂ] EuclideanSpace ℂ (Fin r),
      (∀ w, T.symm w = t.symm (e.symm q.1) (L.symm w)) ∧
      (∀ v, T v = L (t.continuousLinearMapAt ℂ (e.symm q.1) v)) ∧
      K (e.symm q.1) = T.symm.gram ∧ (L.arrowCongr L) (A q) = (T : E (e.symm q.1) →L[ℂ] _) ∘L
        LinearMap.toContinuousLinearMap (s (e.symm q.1) ((innerSL ℝ q.2).comp
          (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1)))) ∘L
        (T.symm : _ →L[ℂ] E (e.symm q.1)) := fun q hq ↦
    ⟨(t.continuousLinearEquivAt ℂ _ (hOt q hq)).trans L, fun w ↦ by simp,
      fun v ↦ by simp [Trivialization.coe_linearMapAt_of_mem t (hOt q hq)],
      (t.gram_symm_continuousLinearEquivAt_trans (hOt q hq) L (hKs _ (hOt q hq))).symm,
      t.arrowCongr_eq_comp_continuousLinearEquivAt_trans t _ _ L L fun v ↦ by
        simpa using hAs q (hU _ hq.1.2) v⟩
  have hξ : ∀ q ∈ O, (innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1)) ≠ 0 :=
    fun q hq ↦ (innerSL_comp_mvfderiv_eq_zero_iff
      (IsManifold.maximalAtlas_subset_of_le (by simp) he) (e.map_target hq.1.1)).not.2 hq.2
  have hKpos : ∀ q ∈ O, IsStrictlyPositive (K (e.symm q.1)) := fun q hq ↦
    (hT q hq).elim fun T hT ↦ hT.2.2.1 ▸ T.symm.isStrictlyPositive_gram
  have hK' : ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦ K (e.symm q.1)) O :=
    (contMDiffOn_iff_contDiffOn.1 (hK.comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono
      inter_subset_left) fun y hy ↦ hy.2)).comp contDiffOn_fst fun q hq ↦ ⟨hq.1.1, hOt q hq⟩
  have hpow : ∀ y : ℝ, ContDiffOn ℝ ∞
      (fun q : CoordinateSpace n × CoordinateSpace n ↦ K (e.symm q.1) ^ y) O := fun y ↦
    ((ContinuousLinearMap.contDiffOn_rpow y).restrict_scalars ℝ).comp hK' hKpos
  set B := fun q ↦ (L.arrowCongr L) (A q)
  have hB : ContDiffOn ℝ ∞ B O :=
    ((L.arrowCongr L).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
      (hA.mono (prod_mono inter_subset_left subset_rfl))
  set H := fun q ↦ K (e.symm q.1) ^ (1 / 2 : ℝ) * B q * K (e.symm q.1) ^ (-(1 / 2) : ℝ)
  have hHpos : ∀ q ∈ O, IsStrictlyPositive (H q) := fun q hq ↦ by
    obtain ⟨T, -, -, hK, hBq⟩ := hT q hq
    simp only [H, B, hBq, hK]
    exact T.isStrictlyPositive_rpow_mul_comp_mul_rpow
      (isStrictlyPositive_toContinuousLinearMap hpos (hξ q hq))
  have hH : ContDiffOn ℝ ∞ H O := ((hpow _).mul hB).mul (hpow _)
  refine ⟨fun q ↦ K (e.symm q.1) ^ (-(1 / 2) : ℝ) * H q ^ z * K (e.symm q.1) ^ (1 / 2 : ℝ),
    ((hpow _).mul (((ContinuousLinearMap.contDiffOn_rpow z).restrict_scalars ℝ).comp hH
      hHpos)).mul (hpow _), fun q hq w ↦ ?_⟩
  obtain ⟨T, hTs, hTa, hK, hBq⟩ := hT q hq
  have h := congr($(T.comp_rpow_comp_symm (LinearMap.toContinuousLinearMap (s (e.symm q.1)
    ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1))))) z) w)
  simp only [H, B, hBq, hK] at h ⊢
  rw [← h, sectionSymbolRpow_of_ne_zero z (hξ q hq)]
  simp [hTs, hTa]

/-- **The real powers of a positive symbol are smooth homogeneous symbols.** Let `E` be a smooth
complex vector bundle whose fibres carry Hermitian inner products depending smoothly on the base
point, that is, whose underlying real inner products make `E` a smooth Riemannian bundle. If a
smooth positively homogeneous `Hom(E, E)`-valued symbol `s` of degree `m` is positive and injective
at every nonzero covector, then for every real `z` its fibrewise real powers `s(x, ξ) ^ z` form a
smooth positively homogeneous `Hom(E, E)`-valued symbol of degree `m z`. This is the bundle
counterpart of `TauCeti.HomogeneousSymbol.rpow`. -/
theorem sectionSymbolRpow_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E V E m)
    (hpos : ∀ x ξ, ξ ≠ 0 → (s x ξ).IsPositive ∧ Function.Injective (s x ξ))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E) (z : ℝ) :
    sectionSymbolRpow V s z ∈ sectionHomogeneousCotangentSymbols n V E V E (m * z) := by
  refine mem_sectionHomogeneousCotangentSymbols_of_contDiffOn_frameMatrix (fun x ↦ by simp)
    (fun x ξ _ hc ↦ sectionSymbolRpow_smul_covector hs z x ξ hc) fun x₀ e he ↦ ?_
  -- A cutoff `φ` supported in the base set of the preferred trivialization at `x₀`, equal to `1`
  -- near `x₀`, and the matrix `C` of the powers in the frame `L ∘ t` where `φ = 1`, for the
  -- preferred trivialization `t` at `x₀`.
  obtain ⟨φ, hφt, hφ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    ((trivializationAt V E x₀).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))
  set L : V ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
    .ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨C, hC, hCs⟩ := exists_contDiffOn_rpow_frameMatrix hs hpos hE z he _ hφt
    (U := {x | φ x = 1}) (fun _ hx ↦ hx) L
  refine ⟨{x | φ x = 1}, hφ1, fun q ↦ (L.arrowCongr L).symm (C q),
    ((L.arrowCongr L).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn hC,
    fun q hq v ↦ ?_⟩
  simp [ContinuousLinearEquiv.arrowCongr_apply, hCs q hq]

end Smooth

end TauCeti
