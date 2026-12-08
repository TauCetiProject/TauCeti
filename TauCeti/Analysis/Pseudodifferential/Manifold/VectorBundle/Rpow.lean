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
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SymbolQuantization
import TauCeti.Analysis.InnerProductSpace.Positive.FunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Positive.Similarity
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame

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
`G = (T⁻¹)† T⁻¹` of the frame, which depends smoothly on `x` since the metric does,

`T s(x, ξ) ^ z T⁻¹ = G ^ (-1/2) (G ^ (1/2) (T s(x, ξ) T⁻¹) G ^ (-1/2)) ^ z G ^ (1/2)`

(`ContinuousLinearEquiv.comp_rpow_comp_symm`), where the operator inside the power is strictly
positive (`ContinuousLinearEquiv.isStrictlyPositive_rpow_mul_comp_mul_rpow`): it is `s(x, ξ)` read
in the orthonormal frame `G ^ (1/2) T`. The real powers are smooth on the strictly positive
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
  covectors, and `s ^ z ∘ s ^ w = s ^ (z + w)`.
* `TauCeti.isPositive_sectionSymbolRpow`, `TauCeti.injective_sectionSymbolRpow`: the powers are
  again positive and injective at nonzero covectors.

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

variable (hpos : ∀ x ξ, ξ ≠ 0 → (s x ξ).IsPositive ∧ Function.Injective (s x ξ))
include hpos

/-- The zeroth power of a positive injective symbol is the identity at nonzero covectors. -/
theorem sectionSymbolRpow_zero {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hξ : ξ ≠ 0) : sectionSymbolRpow V s 0 x ξ = LinearMap.id := by
  have := VectorBundle.finiteDimensional ℂ V E x
  rw [sectionSymbolRpow_of_ne_zero 0 hξ, CFC.rpow_zero _
    (LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.mpr (hpos x ξ hξ)).nonneg,
    ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id]

/-- The first power of a positive injective symbol is the symbol itself at nonzero covectors. -/
theorem sectionSymbolRpow_one {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hξ : ξ ≠ 0) : sectionSymbolRpow V s 1 x ξ = s x ξ := by
  have := VectorBundle.finiteDimensional ℂ V E x
  rw [sectionSymbolRpow_of_ne_zero 1 hξ, CFC.rpow_one _
    (LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.mpr (hpos x ξ hξ)).nonneg,
    LinearMap.coe_toContinuousLinearMap]

/-- **Powers add under composition**: `s ^ z ∘ s ^ w = s ^ (z + w)`. -/
theorem sectionSymbolRpow_comp_sectionSymbolRpow (z w : ℝ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionSymbolRpow V s z x ξ ∘ₗ sectionSymbolRpow V s w x ξ =
      sectionSymbolRpow V s (z + w) x ξ := by
  have := VectorBundle.finiteDimensional ℂ V E x
  by_cases hξ : ξ = 0
  · simp [hξ]
  rw [sectionSymbolRpow_of_ne_zero z hξ, sectionSymbolRpow_of_ne_zero w hξ,
    sectionSymbolRpow_of_ne_zero (z + w) hξ, CFC.rpow_add
      (LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.mpr (hpos x ξ hξ)).isUnit,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.toLinearMap_comp]

/-- The real powers of a positive injective symbol are positive at every covector. -/
theorem isPositive_sectionSymbolRpow (z : ℝ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    (sectionSymbolRpow V s z x ξ).IsPositive := by
  have := VectorBundle.finiteDimensional ℂ V E x
  by_cases hξ : ξ = 0
  · simp [hξ]
  rw [sectionSymbolRpow_of_ne_zero z hξ]
  exact (LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.mp
    ((LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.mpr (hpos x ξ hξ)).rpow _ z)).1

/-- The real powers of a positive injective symbol are injective at nonzero covectors. -/
theorem injective_sectionSymbolRpow (z : ℝ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective (sectionSymbolRpow V s z x ξ) := by
  have := VectorBundle.finiteDimensional ℂ V E x
  rw [sectionSymbolRpow_of_ne_zero z hξ]
  exact (LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.mp
    ((LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.mpr (hpos x ξ hξ)).rpow _ z)).2

omit hpos

/-! ### Smoothness of the real powers -/

section Smooth

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

omit [FiniteDimensional ℂ V] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The metric read in a cut-off frame is smooth.** For a trivialization `t` of `E` in its atlas,
a smooth cutoff `φ` supported in its base set and vectors `u`, `w` of the model fibre, the Hermitian
inner product `⟪φ(x) t⁻¹ₓ u, φ(x) t⁻¹ₓ w⟫` depends smoothly on `x`. Its real part is the inner
product of the Riemannian bundle underlying `E`, and its imaginary part is that of
`i φ(x) t⁻¹ₓ u = φ(x) t⁻¹ₓ (i u)` and `φ(x) t⁻¹ₓ w`. -/
private theorem contMDiff_inner_smul_symm
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (φ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hφ : tsupport φ ⊆ t.baseSet) (u w : V) :
    ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℂ) ∞
      (fun x ↦ inner ℂ (φ x • t.symm x u) (φ x • t.symm x w)) := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have hre : ∀ a b, ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞
      (fun x ↦ inner ℝ (φ x • t.symm x a) (φ x • t.symm x b)) := fun a b ↦ by
    simpa only [Trivialization.cutoffFrameSection_apply] using
      ContMDiff.inner_bundle (t.cutoffFrameSection φ hφ a).contMDiff
        (t.cutoffFrameSection φ hφ b).contMDiff
  have hI : ∀ x, Complex.I • (φ x • t.symm x u) = φ x • t.symm x (Complex.I • u) := fun x ↦ by
    by_cases hx : x ∈ t.baseSet
    · rw [t.symm_apply_smul hx, smul_comm]
    · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφ h)
      simp [this]
  have h := ((Complex.ofRealCLM.contDiff.contMDiff).comp (hre u w)).add
    (((Complex.ofRealCLM.contDiff.contMDiff).comp (hre (Complex.I • u) w)).mul
      (contMDiff_const (c := Complex.I)))
  refine h.congr fun x ↦ ?_
  apply Complex.ext
  · simp [real_inner_eq_re_inner ℂ]
  · simp [real_inner_eq_re_inner ℂ, ← hI, inner_smul_left]

omit [FiniteDimensional ℂ V] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The Gram operator of a frame in a chart.** For a trivialization `t` of `E` in its atlas, a
smooth cutoff `φ` supported in its base set, an identification `L` of the model fibre with `ℂʳ` and
a chart `e` of the maximal atlas, there is a smooth family `K(y)` of operators on `ℂʳ` over
`e.target` which, wherever `φ(x) = 1` with `x = e⁻¹ y`, is the Gram operator of the frame
`a ↦ tₓ⁻¹ (L⁻¹ a)`: `⟪a, K(y) b⟫ = ⟪tₓ⁻¹ (L⁻¹ a), tₓ⁻¹ (L⁻¹ b)⟫`. Its matrix entries in the
standard basis are the inner products of cut-off frame sections. -/
private theorem exists_contDiffOn_gram
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    {φ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hφ : tsupport φ ⊆ t.baseSet) {r : ℕ}
    (L : V ≃L[ℂ] EuclideanSpace ℂ (Fin r)) :
    ∃ K : CoordinateSpace n → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r),
      ContDiffOn ℝ ∞ K e.target ∧ ∀ y, φ (e.symm y) = 1 → ∀ a b,
        inner ℂ a (K y b) =
          inner ℂ (t.symm (e.symm y) (L.symm a)) (t.symm (e.symm y) (L.symm b)) := by
  set B := EuclideanSpace.basisFun (Fin r) ℂ
  set F := fun (j k : Fin r) (y : CoordinateSpace n) ↦ inner ℂ
    (φ (e.symm y) • t.symm (e.symm y) (L.symm (B j)))
    (φ (e.symm y) • t.symm (e.symm y) (L.symm (B k)))
  have hF : ∀ j k, ContDiffOn ℝ ∞ (F j k) e.target := fun j k ↦
    contMDiffOn_iff_contDiffOn.1 ((contMDiff_inner_smul_symm hE t φ hφ _ _).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas he))
  refine ⟨fun y ↦ ∑ j, ∑ k, F j k y • (innerSL ℂ (B k)).smulRight (B j),
    ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun k _ ↦ (hF j k).smul contDiffOn_const,
    fun y hy a b ↦ ?_⟩
  have hx : e.symm y ∈ t.baseSet := hφ (subset_tsupport _ (by simp [hy]))
  simp only [F, hy, one_smul, ← t.symmL_apply (R := ℂ) hx]
  -- Expand `a` and `b` in the standard orthonormal basis.
  conv_rhs => rw [← B.sum_repr' a, ← B.sum_repr' b]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_conj_symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

omit [FiniteDimensional ℂ V] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- **A frame at a point.** At a point `x` of the base set of a trivialization `t` of `E`, the frame
`T = L ∘ tₓ : E_x ≃ ℂʳ` turns an operator `K` with the inner products of the frame vectors
`tₓ⁻¹ (L⁻¹ a)` as matrix entries into the Gram operator `(T⁻¹)† T⁻¹`, and the matrix `A` of an
endomorphism `a` of `E_x` in `t` into `T a T⁻¹` read through `L`. -/
private theorem exists_frame {t : Trivialization V (π V E)} [MemTrivializationAtlas t] {x : M}
    (hx : x ∈ t.baseSet) {r : ℕ} (L : V ≃L[ℂ] EuclideanSpace ℂ (Fin r))
    [FiniteDimensional ℂ (E x)] {K : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)}
    (hK : ∀ a b, inner ℂ a (K b) = inner ℂ (t.symm x (L.symm a)) (t.symm x (L.symm b)))
    {A : V →L[ℂ] V} {a : E x →ₗ[ℂ] E x}
    (hA : ∀ v, A v = t.continuousLinearMapAt ℂ x (a (t.symm x v))) :
    ∃ T : E x ≃L[ℂ] EuclideanSpace ℂ (Fin r),
      (∀ w, T.symm w = t.symm x (L.symm w)) ∧ (∀ v, T v = L (t.continuousLinearMapAt ℂ x v)) ∧
      K = ContinuousLinearMap.adjoint (T.symm : _ →L[ℂ] E x) ∘L (T.symm : _ →L[ℂ] E x) ∧
      (L.arrowCongr L) A =
        (T : E x →L[ℂ] _) ∘L LinearMap.toContinuousLinearMap a ∘L (T.symm : _ →L[ℂ] E x) := by
  set T := (t.continuousLinearEquivAt ℂ x hx).trans L
  have hTs : ∀ w, T.symm w = t.symm x (L.symm w) := fun w ↦ by simp [T]
  refine ⟨T, hTs, fun v ↦ by simp [T, Trivialization.coe_linearMapAt_of_mem t hx], ?_, ?_⟩
  · ext1 b
    refine ext_inner_left ℂ fun c ↦ ?_
    rw [hK, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    simp only [ContinuousLinearEquiv.coe_coe, hTs]
  · ext1 w
    simp [ContinuousLinearEquiv.arrowCongr_apply, hA, hTs, T,
      Trivialization.coe_linearMapAt_of_mem t hx]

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
  obtain ⟨A, hA, hAs⟩ := exists_contDiffOn_frameMatrix hs he (t' := t) (t := t)
    (by simpa using hφ)
  obtain ⟨K, hK, hKs⟩ := exists_contDiffOn_gram hE he t hφ L
  -- At a point of `O`, the frame `T = L ∘ tₓ` turns `K` into its Gram operator and `B` into `s`.
  have hT : ∀ q ∈ O, ∃ T : E (e.symm q.1) ≃L[ℂ] EuclideanSpace ℂ (Fin r),
      (∀ w, T.symm w = t.symm (e.symm q.1) (L.symm w)) ∧
      (∀ v, T v = L (t.continuousLinearMapAt ℂ (e.symm q.1) v)) ∧
      K q.1 = ContinuousLinearMap.adjoint (T.symm : _ →L[ℂ] E (e.symm q.1)) ∘L
        (T.symm : _ →L[ℂ] E (e.symm q.1)) ∧
      (L.arrowCongr L) (A q) = (T : E (e.symm q.1) →L[ℂ] _) ∘L
        LinearMap.toContinuousLinearMap (s (e.symm q.1) ((innerSL ℝ q.2).comp
          (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1)))) ∘L
        (T.symm : _ →L[ℂ] E (e.symm q.1)) := fun q hq ↦ by
    have hφq : φ (e.symm q.1) = 1 := hU _ hq.1.2
    exact exists_frame (hφ (subset_tsupport _ (by simp [hφq]))) L (hKs q.1 hφq) (hAs q hφq)
  have hKpos : ∀ q ∈ O, IsStrictlyPositive (K q.1) := fun q hq ↦ by
    obtain ⟨T, -, -, hK, -⟩ := hT q hq
    exact hK ▸ T.isStrictlyPositive_adjoint_symm_comp_symm
  have hK' : ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦ K q.1) O :=
    hK.comp contDiffOn_fst fun q hq ↦ hq.1.1
  have hpow : ∀ y : ℝ, ContDiffOn ℝ ∞
      (fun q : CoordinateSpace n × CoordinateSpace n ↦ K q.1 ^ y) O := fun y ↦
    ((ContinuousLinearMap.contDiffOn_rpow y).restrict_scalars ℝ).comp hK' hKpos
  set B := fun q ↦ (L.arrowCongr L) (A q)
  have hB : ContDiffOn ℝ ∞ B O :=
    ((L.arrowCongr L).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
      (hA.mono (prod_mono inter_subset_left subset_rfl))
  set H := fun q ↦ K q.1 ^ (1 / 2 : ℝ) * B q * K q.1 ^ (-(1 / 2) : ℝ)
  have hHpos : ∀ q ∈ O, IsStrictlyPositive (H q) := fun q hq ↦ by
    obtain ⟨T, -, -, hK, hBq⟩ := hT q hq
    have hξ := (innerSL_comp_mvfderiv_eq_zero_iff
      (IsManifold.maximalAtlas_subset_of_le (by simp) he) (e.map_target hq.1.1)).not.2 hq.2
    simp only [H, B, hBq, hK]
    exact T.isStrictlyPositive_rpow_mul_comp_mul_rpow
      (LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.mpr (hpos _ _ hξ))
  have hH : ContDiffOn ℝ ∞ H O := ((hpow _).mul hB).mul (hpow _)
  refine ⟨fun q ↦ K q.1 ^ (-(1 / 2) : ℝ) * H q ^ z * K q.1 ^ (1 / 2 : ℝ),
    ((hpow _).mul (((ContinuousLinearMap.contDiffOn_rpow z).restrict_scalars ℝ).comp hH
      hHpos)).mul (hpow _), fun q hq w ↦ ?_⟩
  obtain ⟨T, hTs, hTa, hK, hBq⟩ := hT q hq
  have hξ := (innerSL_comp_mvfderiv_eq_zero_iff
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) (e.map_target hq.1.1)).not.2 hq.2
  have h := congr($(T.comp_rpow_comp_symm (LinearMap.toContinuousLinearMap (s (e.symm q.1)
    ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1))))) z) w)
  simp only [H, B, hBq, hK] at h ⊢
  rw [← h, sectionSymbolRpow_of_ne_zero z hξ]
  simp [hTs, hTa]

/-- **Smoothness of the readings of the powers at a point of the support.** Let `s` be a smooth
homogeneous symbol that is positive and injective at nonzero covectors. In a chart `e` of the
maximal atlas, let `g` be a smooth function supported in the common base set of trivializations
`t'` and `t` of `E`. The reading `(y, η) ↦ g(x) ℓ(t'ₓ (s(x, ξ) ^ z (tₓ⁻¹ v)))`, with `x = e⁻¹ y` and
`ξ = ⟪η, ·⟫ ∘ de_x`, is smooth near every point of `e.target × {η ≠ 0}` over the support of `g`:
near such a point it is the matrix of the powers in the preferred frame there
(`exists_contDiffOn_rpow_frameMatrix`), composed with the smooth transition maps to `t` and `t'`. -/
private theorem contDiffWithinAt_sectionSymbolRpow_reading
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E V E m)
    (hpos : ∀ x ξ, ξ ≠ 0 → (s x ξ).IsPositive ∧ Function.Injective (s x ξ))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E) (z : ℝ)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t t' : Trivialization V (π V E)} [MemTrivializationAtlas t] [MemTrivializationAtlas t']
    {g : M → ℝ} (hg : ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞ g)
    (hgt : tsupport g ⊆ t'.baseSet ∩ t.baseSet) (v : V) (ℓ : V →L[ℂ] ℂ)
    {p : CoordinateSpace n × CoordinateSpace n} (hp : p ∈ e.target ×ˢ {η | η ≠ 0})
    (hpg : e.symm p.1 ∈ tsupport g) :
    ContDiffWithinAt ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (g (e.symm q.1) : ℂ) * ℓ (t'.continuousLinearMapAt ℂ (e.symm q.1)
        (sectionSymbolRpow V s z (e.symm q.1) ((innerSL ℝ q.2).comp
          (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1))) (t.symm (e.symm q.1) v))))
      (e.target ×ˢ {η | η ≠ 0}) p := by
  -- A cutoff `φ` equal to `1` on an open neighbourhood `U` of `e⁻¹ p.1`, supported in the base
  -- sets of `t`, `t'` and of the preferred trivialization `t₀` there.
  set t₀ := trivializationAt V E (e.symm p.1)
  obtain ⟨φ, hφU, hφ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (((t'.open_baseSet.inter t.open_baseSet).inter
      t₀.open_baseSet).mem_nhds ⟨hgt hpg, FiberBundle.mem_baseSet_trivializationAt' _⟩)
  obtain ⟨U, hU1, hUo, hpU⟩ := eventually_nhds_iff.1 hφ1
  have hUb : U ⊆ (t'.baseSet ∩ t.baseSet) ∩ t₀.baseSet := fun x hx ↦
    hφU (subset_tsupport _ (by simp [hU1 x hx]))
  set L : V ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
    (finBasis ℂ V).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (finrank ℂ V)) ℂ).symm
  obtain ⟨C, hC, hCs⟩ := exists_contDiffOn_rpow_frameMatrix hs hpos hE z he t₀
    (hφU.trans inter_subset_right) hU1 L
  set O := (e.target ∩ e.symm ⁻¹' U) ×ˢ {η : CoordinateSpace n | η ≠ 0}
  have hpO : p ∈ O := ⟨⟨hp.1, hpU⟩, hp.2⟩
  refine (ContDiffOn.contDiffAt ?_
    (((e.isOpen_inter_preimage_symm hUo).prod isOpen_ne).mem_nhds hpO)).contDiffWithinAt
  -- The transition maps between trivializations are smooth over `U`.
  have hcc : ∀ (t₁ t₂ : Trivialization V (π V E)) [MemTrivializationAtlas t₁]
      [MemTrivializationAtlas t₂], U ⊆ t₁.baseSet ∩ t₂.baseSet →
      ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
        (t₁.coordChangeL ℝ t₂ (e.symm q.1) : V →L[ℝ] V)) O := fun t₁ t₂ _ _ h ↦
    (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_coordChangeL t₁ t₂).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left)
      fun y hy ↦ h hy.2)).comp contDiffOn_fst fun q hq ↦ hq.1
  have hge : ContDiffOn ℝ ∞ (g ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have hin := (hcc t t₀ fun x hx ↦ ⟨(hUb hx).1.2, (hUb hx).2⟩).clm_apply
    (contDiffOn_const (c := v))
  have hmid := ((ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).contDiff.comp_contDiffOn
    hC).clm_apply (((L : V →L[ℂ] _).restrictScalars ℝ).contDiff.comp_contDiffOn hin)
  have hout := (hcc t₀ t' fun x hx ↦ ⟨(hUb hx).2, (hUb hx).1.1⟩).clm_apply
    (((L.symm : _ →L[ℂ] V).restrictScalars ℝ).contDiff.comp_contDiffOn hmid)
  refine ((Complex.ofRealCLM.contDiff.comp_contDiffOn
    (hge.comp contDiffOn_fst fun q (hq : q ∈ O) ↦ hq.1.1)).mul
    ((ℓ.restrictScalars ℝ).contDiff.comp_contDiffOn hout)).congr fun q hq ↦ ?_
  -- On `O`, the reading is that of the matrix `C` of the powers, between transition maps.
  have hx := hUb hq.1.2
  have h := hCs q hq (L (t.coordChangeL ℝ t₀ (e.symm q.1) v))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  simp only [Function.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_restrict_scalarsL',
    ContinuousLinearEquiv.coe_coe, h, ContinuousLinearEquiv.symm_apply_apply]
  rw [t.coordChangeL_apply t₀ ⟨hx.1.2, hx.2⟩, t₀.coordChangeL_apply t' ⟨hx.2, hx.1.1⟩,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) t₀ hx.2,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) t' hx.1.1]
  simp only [t₀.symm_apply_apply_mk hx.2]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- **Pointwise homogeneity of the powers.** At a point `x` where cutoffs `ψ` and `χ`, supported in
the base sets of trivializations `t` and `t'` of `E`, do not vanish, the real powers of a smooth
homogeneous symbol `s` of degree `m` that is positive and injective at nonzero covectors satisfy
`s(x, c ξ) ^ z = c ^ (m z) s(x, ξ) ^ z` for `c > 0`. -/
private theorem sectionSymbolRpow_smul_covector
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E V E m)
    (hpos : ∀ x ξ, ξ ≠ 0 → (s x ξ).IsPositive ∧ Function.Injective (s x ξ))
    {t : Trivialization V (π V E)} [MemTrivializationAtlas t]
    {ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hψ : tsupport ψ ⊆ t.baseSet)
    {t' : Trivialization V (π V E)} [MemTrivializationAtlas t']
    {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hχ : tsupport χ ⊆ t'.baseSet) {x : M}
    (hx : χ x * ψ x ≠ 0) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) {c : ℝ}
    (hc : 0 < c) (z : ℝ) :
    sectionSymbolRpow V s z x (c • ξ) = ((c ^ (m * z) : ℝ) : ℂ) • sectionSymbolRpow V s z x ξ := by
  have := VectorBundle.finiteDimensional ℂ V E x
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hcξ : c • ξ ≠ 0 := smul_ne_zero hc.ne' hξ
  rw [sectionSymbolRpow_of_ne_zero z hcξ, sectionSymbolRpow_of_ne_zero z hξ,
    apply_smul_covector_of_mul_ne_zero hs hψ hχ hx ξ hc, map_smul, Complex.coe_smul,
    CFC.smul_rpow (Real.rpow_nonneg hc.le m) _ z
      (LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.mpr (hpos x ξ hξ)).nonneg,
    ← Real.rpow_mul hc.le]
  ext v
  simp [Complex.coe_smul]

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
  refine mem_sectionHomogeneousCotangentSymbols_iff.2 fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_
  refine mem_homogeneousCotangentSymbols_iff.2 ⟨fun x ↦ ?_, fun x ξ c hc ↦ ?_, fun e he p hp ↦ ?_⟩
  · simp
  · by_cases hx : χ x * ψ x = 0
    · simp [hx]
    rw [sectionSymbolRpow_smul_covector hs hpos hψ hχ hx ξ hc z, LinearMap.smul_apply, map_smul,
      map_smul, smul_eq_mul]
    ring
  have hgt : tsupport (fun y ↦ χ y * ψ y) ⊆ t'.baseSet ∩ t.baseSet := fun y hy ↦
    ⟨hχ (tsupport_mul_subset_left hy), hψ (tsupport_mul_subset_right hy)⟩
  by_cases hpg : e.symm p.1 ∈ tsupport (fun y ↦ χ y * ψ y)
  · exact (contDiffWithinAt_sectionSymbolRpow_reading hs hpos hE z he
      (χ.contMDiff.mul ψ.contMDiff) hgt v ℓ hp hpg).congr
        (fun q _ ↦ chartCotangentSymbol_apply _ e q) (chartCotangentSymbol_apply _ e p)
  · -- Off the support of `χ ψ`, the reading vanishes near `p`.
    have hc : ∀ᶠ q in 𝓝 p, χ (e.symm (q : CoordinateSpace n × CoordinateSpace n).1) *
        ψ (e.symm q.1) = 0 := by
      filter_upwards [((e.continuousAt_symm hp.1).comp continuousAt_fst).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hpg)] with q hq
      exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ χ y * ψ y) hq
    exact (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds
        (hc.mono fun q hq ↦ by rw [chartCotangentSymbol_apply]; simp [hq]))
      (by rw [chartCotangentSymbol_apply]; simp [image_eq_zero_of_notMem_tsupport hpg])

end Smooth

end TauCeti
