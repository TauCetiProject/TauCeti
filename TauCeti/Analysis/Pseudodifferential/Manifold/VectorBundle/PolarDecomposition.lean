/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Quantization
import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
import TauCeti.Analysis.InnerProductSpace.Polar.Smooth
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.InnerProductSpace.Positive.Similarity
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.LinearAlgebra.LinearMap.Segment
import TauCeti.Geometry.Manifold.VectorBundle.Section.Gram
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# The polar decomposition of a symbol between Hermitian bundles

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres, whose fibres carry Hermitian inner products depending smoothly on
the base point. A smooth positively homogeneous `Hom(E, F)`-valued symbol `s` of degree `m` on the
cotangent bundle (`TauCeti.sectionHomogeneousCotangentSymbols`), such as the principal symbol of an
elliptic classical pseudodifferential operator `Γ(E) → Γ(F)`, assigns a linear map
`s(x, ξ) : E_x → F_x` to every covector `ξ ∈ T*ₓM`. At a covector where `s(x, ξ)` is injective it
has the polar decomposition `s(x, ξ) = U(x, ξ) |s(x, ξ)|` into an isometry `U(x, ξ)` and the
strictly positive modulus `|s(x, ξ)| = (s(x, ξ)† s(x, ξ)) ^ (1/2)`, where `†` is the adjoint for the
Hermitian structures of the fibres. The **polar factor** `U = s (s† s) ^ (-1/2)`
(`TauCeti.sectionSymbolPolarFactor`) is again a smooth positively homogeneous symbol, of degree
`0` (`TauCeti.sectionSymbolPolarFactor_mem_sectionHomogeneousCotangentSymbols`).

Multiplying the polar factor by a positive scalar symbol `w` of degree `m`, for instance the
`m`-th power `|ξ| ^ m` of the length of covectors for a Riemannian metric, normalizes `s` without
leaving its class: `n = w U` is a smooth homogeneous symbol of degree `m` with

`n† n = |w| ^ 2` and `n n† = |w| ^ 2`

at nonzero covectors where `s` is bijective
(`TauCeti.adjoint_smul_sectionSymbolPolarFactor_comp_smul_sectionSymbolPolarFactor`,
`TauCeti.smul_sectionSymbolPolarFactor_comp_adjoint_smul_sectionSymbolPolarFactor`), and the
straight line from `s` to `n` consists of bijective symbols, since
`(1 - τ) s + τ w U = U ((1 - τ) |s| + τ w)` with `U` unitary and the second factor strictly
positive. The same holds after rescaling `s` by a positive weight `r`, which changes its order
(`TauCeti.bijective_smul_smul_add_smul_smul_sectionSymbolPolarFactor`). For `m = 1` and
`w = |ξ|` these are the normalizations `σ† σ = σ σ† = |ξ| ^ 2` of the two principal symbols
entering the external product of elliptic symbols. On a compact manifold the straight line is an
elliptic homotopy, so an elliptic operator has the index of an operator whose principal symbol is
its normalization
(`TauCeti.IsSectionClassicalElliptic.exists_principalSymbol_eq_smul_polarFactor_and_index_eq`).
This is the bundle counterpart of `TauCeti.HomogeneousSymbol.normalize`.

Smoothness is the substance. The readings of `s` in frames of `E` and `F` are not those of an
operator between Hilbert spaces unless the frames are orthonormal, so the polar factor of the
matrix of `s` is not the matrix of the polar factor of `s`. Near a point read `s` in frames
`T : E_x ≃ ℂʳ` and `T' : F_x ≃ ℂʳ'` coming from local trivializations. With the Gram operators
`G = (T⁻¹)† T⁻¹` and `G' = (T'⁻¹)† T'⁻¹`, which depend smoothly on `x` since the metrics do
(`Bundle.Trivialization.exists_contMDiffOn_gram`),

`T' U T⁻¹ = G' ^ (-1/2) U(G' ^ (1/2) (T' s T⁻¹) G ^ (-1/2)) G ^ (1/2)`

(`ContinuousLinearEquiv.comp_polarFactor_comp_symm`): the operator inside is `s` read in the
orthonormal frames `G ^ (1/2) T` and `G' ^ (1/2) T'`. The polar factor is smooth on the injective
operators (`ContinuousLinearMap.contDiffOn_polarFactor`) and every other factor depends smoothly
on `(x, ξ)`, so the matrix of `U` is smooth, and `U` is a smooth symbol
(`TauCeti.mem_sectionHomogeneousCotangentSymbols_of_contDiffOn_frameMatrix`).

## Main definitions

* `TauCeti.sectionSymbolPolarFactor V W s`: the fibrewise polar factor of `s(x, ξ)` at nonzero
  covectors, and `0` at the zero covector.

## Main results

* `TauCeti.sectionSymbolPolarFactor_comp_operatorAbs`: the polar decomposition `s = U |s|`.
* `TauCeti.adjoint_sectionSymbolPolarFactor_comp_sectionSymbolPolarFactor`,
  `TauCeti.sectionSymbolPolarFactor_comp_adjoint_sectionSymbolPolarFactor`: `U† U = 1` where `s`
  is injective and `U U† = 1` where `s` is surjective.
* `TauCeti.sectionSymbolPolarFactor_bijective`: `U` is bijective where `s` is.
*
  `TauCeti.comp_sectionSymbolRpow_sectionSymbolAdjoint_comp_self_neg_half_eq_sectionSymbolPolarFactor`:
  `U = s (s† s) ^ (-1/2)` at nonzero covectors where `s` is injective, with the real powers of the
  Gram symbol.
* `TauCeti.sectionSymbolPolarFactor_mem_sectionHomogeneousCotangentSymbols`: the polar factor of a
  smooth homogeneous symbol that is injective at nonzero covectors is a smooth homogeneous symbol of
  degree `0`.
* `TauCeti.adjoint_smul_sectionSymbolPolarFactor_comp_smul_sectionSymbolPolarFactor`,
  `TauCeti.smul_sectionSymbolPolarFactor_comp_adjoint_smul_sectionSymbolPolarFactor`: the
  normalization `n = w U` satisfies `n† n = n n† = |w| ^ 2`.
* `TauCeti.bijective_smul_smul_add_smul_smul_sectionSymbolPolarFactor`: the straight line from a
  positive multiple of a bijective symbol to its normalization by a positive weight consists of
  bijective symbols.
* `TauCeti.IsSectionClassicalElliptic.exists_principalSymbol_eq_smul_polarFactor_and_index_eq`:
  on a compact manifold, an elliptic operator `P` has the index of an operator whose principal
  symbol is the normalization `w U` of that of `P`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9.
* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  ed., Academic Press (1980), Theorem VI.10.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ComplexOrder ContDiff Distributions Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F] {m : ℝ}
  {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}

/-! ### The fibrewise polar factor -/

variable (V W s) in
/-- The **polar factor of a `Hom(E, F)`-valued symbol** `s`: at a nonzero covector `ξ ∈ T*ₓM`, the
polar factor `U` of the linear map `s(x, ξ) : E_x → F_x` between the finite-dimensional Hilbert
spaces `E_x` and `F_x`, the partial isometry with `s(x, ξ) = U |s(x, ξ)|` that vanishes on the
kernel of `s(x, ξ)` (`LinearMap.polarFactor`), and `0` at the zero covector, the value of every
homogeneous symbol there. Where `s(x, ξ)` is injective, `U = s(x, ξ) |s(x, ξ)|⁻¹`. -/
def sectionSymbolPolarFactor (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    E x →ₗ[ℂ] F x :=
  haveI := VectorBundle.finiteDimensional ℂ V E x
  haveI := VectorBundle.finiteDimensional ℂ W F x
  open Classical in
  if ξ = 0 then 0 else (s x ξ).polarFactor

/-- The polar factor vanishes at the zero covector. -/
@[simp]
theorem sectionSymbolPolarFactor_zero_covector (x : M) :
    sectionSymbolPolarFactor V W s x 0 = 0 := by
  simp [sectionSymbolPolarFactor]

/-- At a nonzero covector, the polar factor is that of the linear map `s(x, ξ)` between the
fibres. -/
theorem sectionSymbolPolarFactor_of_ne_zero {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    [FiniteDimensional ℂ (E x)] [FiniteDimensional ℂ (F x)] :
    sectionSymbolPolarFactor V W s x ξ = (s x ξ).polarFactor := by
  simp [sectionSymbolPolarFactor, hξ]

/-- At a nonzero covector, the polar factor as a continuous linear map is the polar factor of the
bounded operator `s(x, ξ)`: both are the factor of `s(x, ξ)` through its modulus
(`LinearMap.toContinuousLinearMap_operatorAbs_eq_modulus`). -/
private theorem toContinuousLinearMap_sectionSymbolPolarFactor {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    [FiniteDimensional ℂ (E x)] [FiniteDimensional ℂ (F x)] :
    LinearMap.toContinuousLinearMap (sectionSymbolPolarFactor V W s x ξ) =
      (LinearMap.toContinuousLinearMap (s x ξ)).polarFactor := by
  rw [sectionSymbolPolarFactor_of_ne_zero hξ, LinearMap.toContinuousLinearMap_polarFactor,
    LinearMap.toContinuousLinearMap_operatorAbs_eq_modulus,
    ContinuousLinearMap.polarFactor_eq_factorThru]

/-- **Polar decomposition of a symbol.** At a nonzero covector, `s(x, ξ) = U(x, ξ) |s(x, ξ)|`,
where `|s(x, ξ)| = (s(x, ξ)† s(x, ξ)) ^ (1/2)` is the modulus. -/
theorem sectionSymbolPolarFactor_comp_operatorAbs {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    [FiniteDimensional ℂ (E x)] [FiniteDimensional ℂ (F x)] :
    sectionSymbolPolarFactor V W s x ξ ∘ₗ (s x ξ).operatorAbs = s x ξ := by
  simp [sectionSymbolPolarFactor_of_ne_zero hξ]

/-- Where `s(x, ξ)` is injective, the polar factor is an isometry: `U† U = 1`. -/
theorem adjoint_sectionSymbolPolarFactor_comp_sectionSymbolPolarFactor {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    [FiniteDimensional ℂ (E x)] [FiniteDimensional ℂ (F x)]
    (hs : Function.Injective (s x ξ)) :
    LinearMap.adjoint (sectionSymbolPolarFactor V W s x ξ) ∘ₗ sectionSymbolPolarFactor V W s x ξ =
      LinearMap.id := by
  refine LinearMap.toContinuousLinearMap.injective ?_
  rw [LinearMap.toContinuousLinearMap_comp, LinearMap.adjoint_toContinuousLinearMap,
    toContinuousLinearMap_sectionSymbolPolarFactor hξ,
    ContinuousLinearMap.adjoint_polarFactor_comp_polarFactor_of_injective hs]
  ext v
  simp

/-- Where `s(x, ξ)` is surjective, the polar factor is a coisometry: `U U† = 1`. -/
theorem sectionSymbolPolarFactor_comp_adjoint_sectionSymbolPolarFactor {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    [FiniteDimensional ℂ (E x)] [FiniteDimensional ℂ (F x)]
    (hs : Function.Surjective (s x ξ)) :
    sectionSymbolPolarFactor V W s x ξ ∘ₗ LinearMap.adjoint (sectionSymbolPolarFactor V W s x ξ) =
      LinearMap.id := by
  refine LinearMap.toContinuousLinearMap.injective ?_
  rw [LinearMap.toContinuousLinearMap_comp, LinearMap.adjoint_toContinuousLinearMap,
    toContinuousLinearMap_sectionSymbolPolarFactor hξ,
    ContinuousLinearMap.polarFactor_comp_adjoint_polarFactor_of_denseRange hs.denseRange]
  ext v
  simp

/-- Where `s(x, ξ)` is bijective, so is its polar factor: it is unitary, with inverse its
adjoint. -/
theorem sectionSymbolPolarFactor_bijective {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hs : Function.Bijective (s x ξ)) :
    Function.Bijective (sectionSymbolPolarFactor V W s x ξ) := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  exact Function.bijective_iff_has_inverse.2 ⟨_, LinearMap.congr_fun
    (adjoint_sectionSymbolPolarFactor_comp_sectionSymbolPolarFactor hξ hs.1), LinearMap.congr_fun
    (sectionSymbolPolarFactor_comp_adjoint_sectionSymbolPolarFactor hξ hs.2)⟩

/-- **The polar factor through the Gram symbol.** At a nonzero covector `ξ` where `s(x, ξ)` is
injective, the polar factor is `U = s (s† s) ^ (-1/2)`, with the real power `(s† s) ^ (-1/2)` of
the Gram symbol (`TauCeti.sectionSymbolRpow`): the modulus `|s| = (s† s) ^ (1/2)` is inverted by
`(s† s) ^ (-1/2)`. This is how the polar factor arises as the principal symbol of the
normalization `P (1 + P' P) ^ (-1/2)` of an elliptic operator `P`. -/
theorem comp_sectionSymbolRpow_sectionSymbolAdjoint_comp_self_neg_half_eq_sectionSymbolPolarFactor
    {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hs : Function.Injective (s x ξ)) :
    s x ξ ∘ₗ sectionSymbolRpow V (fun x ξ ↦ sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) (-(1 / 2))
      x ξ = sectionSymbolPolarFactor V W s x ξ := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  -- The Gram operator `s† s` is positive and injective, so its powers `1/2` and `-1/2` are
  -- inverse.
  have hG := isPositive_and_injective_sectionSymbolAdjoint_comp_self (V := V) (W := W) hs
  have hid : sectionSymbolRpow V (fun x ξ ↦ sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) (1 / 2) x ξ ∘ₗ
      sectionSymbolRpow V (fun x ξ ↦ sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) (-(1 / 2)) x ξ =
        LinearMap.id := by
    rw [sectionSymbolRpow_comp_sectionSymbolRpow_of_ne_zero _ _ hξ hG, add_neg_cancel,
      sectionSymbolRpow_zero hξ hG.1]
  rw [← sectionSymbolPolarFactor_comp_operatorAbs (V := V) (W := W) (s := s) hξ,
    LinearMap.comp_assoc,
    ← sectionSymbolRpow_sectionSymbolAdjoint_comp_self_half_eq_operatorAbs (V := V) (W := W) hξ,
    hid, LinearMap.comp_id]

/-- **Homogeneity of the polar factor.** The polar factor of a smooth homogeneous symbol `s`
satisfies `U(x, c ξ) = U(x, ξ)` for every `c > 0`, since `s(x, c ξ) = c ^ m s(x, ξ)` and positive
multiples of an operator have the same polar factor. -/
theorem sectionSymbolPolarFactor_smul_covector [T2Space M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    sectionSymbolPolarFactor V W s x (c • ξ) = sectionSymbolPolarFactor V W s x ξ := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  by_cases hξ : ξ = 0
  · simp [hξ]
  rw [sectionSymbolPolarFactor_of_ne_zero (smul_ne_zero hc.ne' hξ),
    sectionSymbolPolarFactor_of_ne_zero hξ,
    apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs x ξ hc]
  exact LinearMap.polarFactor_ofReal_smul (Real.rpow_pos_of_pos hc m) _

/-! ### Smoothness of the polar factor -/

section Smooth

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **The polar factor in a pair of frames at a point.** At a point `x` of the base sets of
trivializations `t` of `E` and `t'` of `F`, let `L`, `L'` identify the model fibres with `ℂʳ` and
`ℂʳ'`, let `K`, `K'` be operators whose matrix entries are the inner products of the frame vectors
`tₓ⁻¹ (L⁻¹ a)` and `t'ₓ⁻¹ (L'⁻¹ a)`, and let `A` be the matrix of a linear map `a : E_x → F_x` in
these trivializations. Then `K` and `K'` are strictly positive (the Gram operators of the frames),
`H = K' ^ (1/2) (L' A L⁻¹) K ^ (-1/2)` is injective when `a` is (it is `a` read in orthonormal
frames), and the polar factor of `a` has the matrix `L'⁻¹ K' ^ (-1/2) U(H) K ^ (1/2) L`
(`ContinuousLinearEquiv.comp_polarFactor_comp_symm`). -/
private theorem frameMatrix_polarFactor {t : Trivialization V (π V E)} [MemTrivializationAtlas t]
    {t' : Trivialization W (π W F)} [MemTrivializationAtlas t'] {x : M} (hx : x ∈ t.baseSet)
    (hx' : x ∈ t'.baseSet) {r r' : ℕ} (L : V ≃L[ℂ] EuclideanSpace ℂ (Fin r))
    (L' : W ≃L[ℂ] EuclideanSpace ℂ (Fin r')) [FiniteDimensional ℂ (E x)]
    [FiniteDimensional ℂ (F x)] {K : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)}
    (hK : ∀ a b, inner ℂ a (K b) = inner ℂ (t.symm x (L.symm a)) (t.symm x (L.symm b)))
    {K' : EuclideanSpace ℂ (Fin r') →L[ℂ] EuclideanSpace ℂ (Fin r')}
    (hK' : ∀ a b, inner ℂ a (K' b) = inner ℂ (t'.symm x (L'.symm a)) (t'.symm x (L'.symm b)))
    {A : V →L[ℂ] W} {a : E x →ₗ[ℂ] F x}
    (hA : ∀ v, A v = t'.continuousLinearMapAt ℂ x (a (t.symm x v))) :
    IsStrictlyPositive K ∧ IsStrictlyPositive K' ∧
      (Function.Injective a → Function.Injective
        ((K' ^ (1 / 2 : ℝ)) ∘L L.arrowCongr L' A ∘L (K ^ (-(1 / 2) : ℝ)))) ∧
      ∀ v, (L.arrowCongr L').symm ((K' ^ (-(1 / 2) : ℝ)) ∘L
        ((K' ^ (1 / 2 : ℝ)) ∘L L.arrowCongr L' A ∘L (K ^ (-(1 / 2) : ℝ))).polarFactor ∘L
          (K ^ (1 / 2 : ℝ))) v =
        t'.continuousLinearMapAt ℂ x ((LinearMap.toContinuousLinearMap a).polarFactor
          (t.symm x v)) := by
  set T := (t.continuousLinearEquivAt ℂ x hx).trans L
  set T' := (t'.continuousLinearEquivAt ℂ x hx').trans L'
  have hKT : T.symm.gram = K := t.gram_symm_continuousLinearEquivAt_trans hx L hK
  have hKT' : T'.symm.gram = K' := t'.gram_symm_continuousLinearEquivAt_trans hx' L' hK'
  -- The matrix of `a` read through `L` and `L'` is `T' a T⁻¹`.
  have hB : L.arrowCongr L' A =
      (T' : F x →L[ℂ] _) ∘L LinearMap.toContinuousLinearMap a ∘L (T.symm : _ →L[ℂ] E x) :=
    t.arrowCongr_eq_comp_continuousLinearEquivAt_trans t' hx hx' L L' fun v ↦ by simpa using hA v
  subst hKT hKT'
  refine ⟨T.symm.isStrictlyPositive_gram, T'.symm.isStrictlyPositive_gram, fun ha ↦ ?_,
    fun v ↦ ?_⟩
  · have hK₁ := (IsStrictlyPositive.rpow _ (1 / 2 : ℝ) T'.symm.isStrictlyPositive_gram).isUnit
    have hK₂ := (IsStrictlyPositive.rpow _ (-(1 / 2) : ℝ) T.symm.isStrictlyPositive_gram).isUnit
    rw [hB]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      LinearMap.coe_toContinuousLinearMap']
    exact (ContinuousLinearMap.isUnit_iff_bijective.mp hK₁).1.comp
      ((T'.injective.comp (ha.comp T.symm.injective)).comp
        (ContinuousLinearMap.isUnit_iff_bijective.mp hK₂).1)
  · rw [hB, ← T.comp_polarFactor_comp_symm T']
    simp [ContinuousLinearEquiv.arrowCongr_apply, T, T',
      Trivialization.coe_linearMapAt_of_mem t' hx']

/-- **The matrix of the polar factor near a point.** Let `s` be a smooth homogeneous symbol that
is injective at nonzero covectors. Near every point `x₀` and in every chart `e` of the maximal
atlas, the polar factor of `s` has a smooth matrix in the preferred trivializations of `E` and `F`
at `x₀`. It is `L'⁻¹ G' ^ (-1/2) U(G' ^ (1/2) B G ^ (-1/2)) G ^ (1/2) L` for the matrix `B` of `s`
read through identifications `L`, `L'` of the model fibres with `ℂʳ` and `ℂʳ'`, and the Gram
operators `G`, `G'` of the frames (`frameMatrix_polarFactor`), all smooth
(`ContinuousLinearMap.contDiffOn_rpow_comp_polarFactor_comp_rpow`). -/
private theorem exists_contDiffOn_polarFactor_frameMatrix
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hinj : ∀ x ξ, ξ ≠ 0 → Function.Injective (s x ξ))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (x₀ : M) {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) :
    ∃ U ∈ 𝓝 x₀, ∃ C : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W,
      ContDiffOn ℝ ∞ C ((e.target ∩ e.symm ⁻¹' U) ×ˢ {η | η ≠ 0}) ∧
      ∀ q ∈ (e.target ∩ e.symm ⁻¹' U) ×ˢ {η | η ≠ 0}, ∀ v,
        C q v = (trivializationAt W F x₀).continuousLinearMapAt ℂ (e.symm q.1)
          (sectionSymbolPolarFactor V W s (e.symm q.1) ((innerSL ℝ q.2).comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1)))
            ((trivializationAt V E x₀).symm (e.symm q.1) v)) := by
  have hfinE : ∀ x, FiniteDimensional ℂ (E x) := fun x ↦ VectorBundle.finiteDimensional ℂ V E x
  have hfinF : ∀ x, FiniteDimensional ℂ (F x) := fun x ↦ VectorBundle.finiteDimensional ℂ W F x
  -- A cutoff `φ` equal to `1` near `x₀` and supported in the base sets of the preferred
  -- trivializations `t`, `t'` at `x₀`, and the matrix `A` of `s` where `φ = 1`.
  obtain ⟨φ, hφt, hφ1⟩ :=
    ContMDiffMap.exists_tsupport_subset_baseSet_trivializationAt_eventually_eq_one
      (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) V E W F x₀
  obtain ⟨A, hA, hAs⟩ := exists_contDiffOn_frameMatrix hs he hφt
  set O := (e.target ∩ e.symm ⁻¹' {x | φ x = 1}) ×ˢ {η : CoordinateSpace n | η ≠ 0}
  have hUt : ∀ x, φ x = 1 → x ∈ (trivializationAt V E x₀).baseSet ∩
      (trivializationAt W F x₀).baseSet := fun x hx ↦ hφt (subset_tsupport _ (by simp [hx]))
  -- Identifications `L`, `L'` of the model fibres with `ℂʳ`, `ℂʳ'`, and the Gram operators `K`,
  -- `K'` of the frames `L ∘ t`, `L' ∘ t'`.
  set L : V ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
    .ofFinrankEq finrank_euclideanSpace_fin.symm
  set L' : W ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ W)) :=
    .ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨K, hK, hKs⟩ := (trivializationAt V E x₀).exists_contMDiffOn_gram hE L
  obtain ⟨K', hK', hK's⟩ := (trivializationAt W F x₀).exists_contMDiffOn_gram hF L'
  have hsymm := (contMDiffOn_symm_of_mem_maximalAtlas he).mono
    (inter_subset_left : e.target ∩ e.symm ⁻¹' {x | φ x = 1} ⊆ e.target)
  have hξ : ∀ q ∈ O, (innerSL ℝ (q : CoordinateSpace n × CoordinateSpace n).2).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1)) ≠ 0 :=
    fun q hq ↦ (innerSL_comp_mvfderiv_eq_zero_iff
      (IsManifold.maximalAtlas_subset_of_le (by simp) he) (e.map_target hq.1.1)).not.2 hq.2
  -- At every point of `O`, the frame data read the polar factor (`frameMatrix_polarFactor`).
  have hframe := fun q (hq : q ∈ O) ↦ frameMatrix_polarFactor (hUt _ hq.1.2).1 (hUt _ hq.1.2).2
    L L' (hKs _ (hUt _ hq.1.2).1) (hK's _ (hUt _ hq.1.2).2) (hAs q hq.1.2)
  refine ⟨{x | φ x = 1}, hφ1, fun q ↦ (L.arrowCongr L').symm ((K' (e.symm q.1) ^ (-(1 / 2) : ℝ)) ∘L
    ((K' (e.symm q.1) ^ (1 / 2 : ℝ)) ∘L L.arrowCongr L' (A q) ∘L
      (K (e.symm q.1) ^ (-(1 / 2) : ℝ))).polarFactor ∘L (K (e.symm q.1) ^ (1 / 2 : ℝ))),
    ((L.arrowCongr L').symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
      (ContinuousLinearMap.contDiffOn_rpow_comp_polarFactor_comp_rpow
        ((contMDiffOn_iff_contDiffOn.1 (hK.comp hsymm fun y hy ↦ (hUt _ hy.2).1)).comp
          contDiffOn_fst fun q hq ↦ hq.1)
        ((contMDiffOn_iff_contDiffOn.1 (hK'.comp hsymm fun y hy ↦ (hUt _ hy.2).2)).comp
          contDiffOn_fst fun q hq ↦ hq.1)
        (((L.arrowCongr L').toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
          (hA.mono (prod_mono inter_subset_left subset_rfl)))
        (fun q hq ↦ (hframe q hq).1) (fun q hq ↦ (hframe q hq).2.1)
        fun q hq ↦ (hframe q hq).2.2.1 (hinj _ _ (hξ q hq))), fun q hq v ↦ ?_⟩
  rw [(hframe q hq).2.2.2 v,
    ← toContinuousLinearMap_sectionSymbolPolarFactor (V := V) (W := W) (hξ q hq),
    LinearMap.coe_toContinuousLinearMap']

/-- **The polar factor of a symbol is a smooth homogeneous symbol.** Let `E` and `F` be smooth
complex vector bundles whose fibres carry Hermitian inner products depending smoothly on the base
point. If a smooth positively homogeneous `Hom(E, F)`-valued symbol `s` of degree `m` is injective
at every nonzero covector, for instance the principal symbol of an elliptic operator, then its
fibrewise polar factor is a smooth positively homogeneous `Hom(E, F)`-valued symbol of degree `0`.
This is the bundle counterpart of `TauCeti.HomogeneousSymbol.polarFactor`. -/
theorem sectionSymbolPolarFactor_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hinj : ∀ x ξ, ξ ≠ 0 → Function.Injective (s x ξ))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F) :
    sectionSymbolPolarFactor V W s ∈ sectionHomogeneousCotangentSymbols n V E W F 0 :=
  mem_sectionHomogeneousCotangentSymbols_of_contDiffOn_frameMatrix (fun x ↦ by simp)
    (fun x ξ _ hc ↦ by simp [sectionSymbolPolarFactor_smul_covector hs x ξ hc])
    fun x₀ _ he ↦ exists_contDiffOn_polarFactor_frameMatrix hs hinj hE hF x₀ he

end Smooth

/-! ### Normalization by a positive weight -/

/-- **The normalized symbol is an isometry up to scale.** Where `s(x, ξ)` is injective, the
multiple `n = a U` of the polar factor by a scalar `a` satisfies `n† n = |a| ^ 2`. For a weight
`a = w(x, ξ)` of degree `m`, `n` is the normalization of `s` with `n† n = |w| ^ 2`. -/
theorem adjoint_smul_sectionSymbolPolarFactor_comp_smul_sectionSymbolPolarFactor {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    [FiniteDimensional ℂ (E x)] [FiniteDimensional ℂ (F x)]
    (hs : Function.Injective (s x ξ)) (a : ℂ) :
    LinearMap.adjoint (a • sectionSymbolPolarFactor V W s x ξ) ∘ₗ
        (a • sectionSymbolPolarFactor V W s x ξ) = ((‖a‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  rw [map_smulₛₗ LinearMap.adjoint, LinearMap.smul_comp, LinearMap.comp_smul,
    adjoint_sectionSymbolPolarFactor_comp_sectionSymbolPolarFactor hξ hs, smul_smul,
    Complex.conj_mul', Complex.ofReal_pow]

/-- **The normalized symbol is a coisometry up to scale.** Where `s(x, ξ)` is surjective, the
multiple `n = a U` of the polar factor by a scalar `a` satisfies `n n† = |a| ^ 2`. -/
theorem smul_sectionSymbolPolarFactor_comp_adjoint_smul_sectionSymbolPolarFactor {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    [FiniteDimensional ℂ (E x)] [FiniteDimensional ℂ (F x)]
    (hs : Function.Surjective (s x ξ)) (a : ℂ) :
    (a • sectionSymbolPolarFactor V W s x ξ) ∘ₗ
        LinearMap.adjoint (a • sectionSymbolPolarFactor V W s x ξ) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  rw [map_smulₛₗ LinearMap.adjoint, LinearMap.smul_comp, LinearMap.comp_smul,
    sectionSymbolPolarFactor_comp_adjoint_sectionSymbolPolarFactor hξ hs, smul_smul,
    Complex.mul_conj', Complex.ofReal_pow]

/-- **The straight line to the normalization is elliptic.** Where `s(x, ξ)` is bijective, for all
`r, c > 0` and `0 ≤ τ ≤ 1` the linear map `(1 - τ) r s(x, ξ) + τ c U(x, ξ)` is bijective. For
`r = 1` it is `U ((1 - τ) |s| + τ c)`, with `U` unitary and the second factor strictly positive,
and in general it is a positive multiple of a point of the segment between `s` and `U`. For
positive weights `r = r(x, ξ)` and `c = w(x, ξ)` this is the straight-line homotopy of elliptic
symbols from `s`, with its order changed by `r`, to its normalization `w U`. -/
theorem bijective_smul_smul_add_smul_smul_sectionSymbolPolarFactor {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hs : Function.Bijective (s x ξ)) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Function.Bijective ((1 - τ : ℂ) • ((r : ℂ) • s x ξ) +
      (τ : ℂ) • ((c : ℂ) • sectionSymbolPolarFactor V W s x ξ)) := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  set T := LinearMap.toContinuousLinearMap (s x ξ)
  have hT : T.IsInvertible := ContinuousLinearMap.isInvertible_iff_bijective.2 hs
  -- The segment from `s` to `U` is `U ((1 - σ) |s| + σ)`, so it is bijective.
  have h : ∀ σ ∈ Icc (0 : ℝ) 1, Function.Bijective ((1 - σ : ℂ) • s x ξ +
      (σ : ℂ) • sectionSymbolPolarFactor V W s x ξ) := fun σ hσ ↦ by
    convert (hT.isInvertible_smul_add_smul_polarFactor one_pos hσ).bijective using 1
    ext v
    simp [T, ← toContinuousLinearMap_sectionSymbolPolarFactor (V := V) (W := W) hξ,
      -Complex.coe_smul]
  refine LinearMap.bijective_smul_smul_add_smul_smul_of_forall_mem_Icc h hτ hr.le hc.le ?_
  rcases hτ.2.eq_or_lt with rfl | hτ₁
  · simpa using hc
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hτ₁) hr) (mul_nonneg hτ.1 hc.le)


/-! ### Normalizing an elliptic operator keeps its index -/

section Index

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {κ ι ν μ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W}

/-- **Normalizing an elliptic operator keeps its index.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m` between
Hermitian bundles with smooth metrics, and `w` a smooth positively homogeneous function of degree
`m` on the cotangent bundle that is positive at nonzero covectors, such as `|ξ| ^ m` for a
Riemannian metric. There is a classical pseudodifferential operator `R : Γ(E) → Γ(F)` of order `m`
whose principal symbol is the normalization `w U` of the principal symbol `σ_m(P) = U |σ_m(P)|`,
and whose extensions `H^s(M; E) → H^{s - m}(M; F)` have the index of those of `P`: the straight
line from `σ_m(P)` to `w U` consists of elliptic symbols. -/
theorem IsSectionClassicalElliptic.exists_principalSymbol_eq_smul_polarFactor_and_index_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    {w : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
    (hw : w ∈ homogeneousCotangentSymbols n M m) (hwpos : ∀ x ξ, ξ ≠ 0 → 0 < w x ξ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) :
    ∃ R ∈ sectionClassicalPseudodifferentialOperators m,
      sectionClassicalPrincipalSymbol m R = (fun x ξ ↦ w x ξ •
        sectionSymbolPolarFactor V W (sectionClassicalPrincipalSymbol m P) x ξ) ∧
      ∀ s, (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s (s - m)).index =
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  have hσ :=
    sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (P := P) (m := m)
  have hb : ∀ x ξ, ξ ≠ 0 → Function.Bijective (sectionClassicalPrincipalSymbol m P x ξ) :=
    fun x ↦ isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe x)
  -- The normalization `w U` is a smooth homogeneous symbol of degree `m`, the principal symbol of
  -- an operator `R`.
  have hn := smul_mem_sectionHomogeneousCotangentSymbols hw
    (sectionSymbolPolarFactor_mem_sectionHomogeneousCotangentSymbols hσ
      (fun x ξ hξ ↦ (hb x ξ hξ).injective) hE hF)
  rw [add_zero] at hn
  obtain ⟨R, hR, hRσ⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq hn
      isCompact_univ fun x hx ↦ (hx (Set.mem_univ x)).elim
  refine ⟨R, hR, hRσ, fun s ↦ (index_sectionChartSobolevExtension_eq_of_segment hP hR
    (fun τ hτ x ξ hξ ↦ ?_) hψ hρψ hφ hχφ s).symm⟩
  -- The weight is a positive real number at `ξ`, so the straight line is elliptic there.
  obtain ⟨hre, him⟩ := Complex.pos_iff.1 (hwpos x ξ hξ)
  have hwre : w x ξ = ((w x ξ).re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hRσ]
  dsimp only
  rw [hwre]
  simpa only [Complex.ofReal_one, one_smul] using
    bijective_smul_smul_add_smul_smul_sectionSymbolPolarFactor hξ (hb x ξ hξ) one_pos hre hτ

end Index

end TauCeti
