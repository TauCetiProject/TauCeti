/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Index
public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Fredholm operators on a scale of spaces and regularity

Let `T : E → F` be a Fredholm operator and `T' : E' → F'` a continuous linear map, related by
injective linear maps `i : E' → E` and `j : F' → F` with `T (i x) = j (T' x)`. The model is an
elliptic operator `P` of order `m` on a compact manifold, with `T = P : H^(s+m) → H^s`,
`T' = P : H^(t+m) → H^t` for `t > s`, and `i`, `j` the inclusions of Sobolev spaces. Assume
* the *regularity property*: if `T x = j y`, then `x = i x'` for some `x'`
  (elliptic regularity: `u ∈ H^(s+m)` and `Pu ∈ H^t` give `u ∈ H^(t+m)`).

Then `i` identifies the kernels of `T'` and `T` (`LinearMap.kerEquivOfRegularity`), `j` embeds the
cokernel of `T'` into that of `T`, and `T'` is Fredholm too when it acts between real or complex
Banach spaces. If moreover `j` has dense range, then `j` identifies the cokernels
(`LinearMap.cokerEquivOfRegularity`) and the two indices agree: the range of `T` is closed of
finite codimension, so together with the dense range of `j` it spans `F`
(`ContinuousLinearMap.IsFredholm.range_sup_range_eq_top`), and the algebraic comparison
`LinearMap.cokerEquivOfRegularity` applies. Applied to an elliptic operator, once elliptic
regularity and the Fredholm property of `P : H^(s+m) → H^s` are available, this shows that its
kernel, cokernel and index do not depend on `s`.

Conversely, the Fredholm property passes from `T'` to `T`. If `T'` is a linear map with
finite-dimensional kernel and cokernel, between spaces without topologies, `j` has dense range and
the range of `T` is closed, then `j` maps a complement of the range of `T'` onto a complement of the
range of `T` (`ContinuousLinearMap.isCompl_range_map_of_regularity`), so `T` is Fredholm when it
acts between real or complex Banach spaces. In the model, `T'` is `P` on smooth sections, and the
range of `P : H^(s+m) → H^s` is closed by the elliptic estimate and Rellich's theorem.

## Main declarations

* `ContinuousLinearMap.IsFredholm.range_sup_range_eq_top`: the range of a Fredholm operator and a
  dense subspace together span the target, so the cokernel is represented by elements of any
  dense subspace.
* `ContinuousLinearMap.IsFredholm.finiteDimensional_coker_of_regularity`: the cokernel of `T'` is
  finite-dimensional.
* `ContinuousLinearMap.IsFredholm.index_eq_of_regularity`: the indices of `T'` and `T` agree.
* `ContinuousLinearMap.IsFredholm.of_regularity`: between real or complex Banach spaces, `T'` is
  Fredholm.
* `ContinuousLinearMap.range_sup_range_eq_top_of_isClosed_range`: if an operator with closed range
  restricts to a map with finite-dimensional cokernel whose codomain is included densely, its range
  and that dense subspace span the target.
* `ContinuousLinearMap.isCompl_range_map_of_regularity`: if `T` has closed range and `T'` has
  finite-dimensional cokernel, `j` maps a complement of the range of `T'` onto one of the range of
  `T`.
* `ContinuousLinearMap.IsFredholm.of_regularity_of_isClosed_range`: between real or complex Banach
  spaces, an operator `T` with closed range is Fredholm if `T'` has finite-dimensional kernel and
  cokernel.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §6, pp. 517–519 (independence of the index from the Sobolev order).
-/

public section

namespace ContinuousLinearMap

open Module

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E E' F F' : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F]
variable {T : E →L[𝕜] F}

section Module

variable [AddCommGroup E'] [Module 𝕜 E'] [AddCommGroup F'] [Module 𝕜 F']
variable {i : E' →ₗ[𝕜] E} {j : F' →ₗ[𝕜] F}

/-- The range of a Fredholm operator `T : E → F` and the range of a linear map with dense range
together span `F`. -/
theorem IsFredholm.range_sup_range_eq_top (hT : IsFredholm T) (hj : DenseRange j) :
    LinearMap.range (T : E →ₗ[𝕜] F) ⊔ LinearMap.range j = ⊤ :=
  have := hT.finite_coker
  Submodule.sup_eq_top_of_dense hT.isClosed_range (by rwa [LinearMap.coe_range])

omit [CompleteSpace 𝕜] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] in
/-- **The cokernel at another regularity level is finite-dimensional.** Let `T` be Fredholm and
`T (i x) = j (T' x)` with `j` injective, and `T x = j y` only when `x` is in the range of `i`. Then
the range of the linear map `T'` has finite codimension, as `j` embeds the cokernel of `T'` into
that of `T`. No topology on the spaces of `T'` is involved. -/
theorem IsFredholm.finiteDimensional_coker_of_regularity {T' : E' →ₗ[𝕜] F'} (hT : IsFredholm T)
    (hcomm : ∀ x, T (i x) = j (T' x)) (hj : Function.Injective j)
    (hreg : ∀ x y, T x = j y → ∃ x', i x' = x) :
    FiniteDimensional 𝕜 (F' ⧸ LinearMap.range T') :=
  have : FiniteDimensional 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) := hT.finite_coker
  .of_injective (T'.range.mapQ T.range j (LinearMap.range_le_comap_range_of_apply_eq hcomm))
    ((Submodule.mapQ_injective_iff _ _ _ _).2
      (LinearMap.comap_range_eq_range_of_regularity hcomm hj hreg).le)

/-- **Independence of the index from the regularity level.** Let `T` be Fredholm and
`T (i x) = j (T' x)` with `i` and `j` injective, `j` of dense range, and `T x = j y` only when `x`
is in the range of `i`. Then `T'` has the same index as `T`. -/
theorem IsFredholm.index_eq_of_regularity [TopologicalSpace E'] [TopologicalSpace F']
    {T' : E' →L[𝕜] F'} (hT : IsFredholm T)
    (hcomm : ∀ x, T (i x) = j (T' x)) (hi : Function.Injective i) (hj : Function.Injective j)
    (hjd : DenseRange j) (hreg : ∀ x y, T x = j y → ∃ x', i x' = x) :
    T'.index = T.index := by
  rw [index_def, index_def]
  exact LinearMap.index_eq_of_regularity hcomm hi hj hreg (hT.range_sup_range_eq_top hjd)

/-- **The range of an operator with closed range and a dense subspace span the target**, when the
operator restricts to a map with finite-dimensional cokernel. Let `T` have closed range and
`T (i x) = j (T' x)`, where `j` has dense range and the range of `T'` has finite codimension. Then
the ranges of `T` and of `j` span `F`. This is the closed-range counterpart of
`ContinuousLinearMap.IsFredholm.range_sup_range_eq_top`. -/
theorem range_sup_range_eq_top_of_isClosed_range {T' : E' →ₗ[𝕜] F'}
    [FiniteDimensional 𝕜 (F' ⧸ LinearMap.range T')] (hcomm : ∀ x, T (i x) = j (T' x))
    (hjd : DenseRange j) (hcl : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    LinearMap.range (T : E →ₗ[𝕜] F) ⊔ LinearMap.range j = ⊤ := by
  set R := LinearMap.range (T : E →ₗ[𝕜] F)
  have : IsClosed (R : Set F) := hcl
  let φ : F' →ₗ[𝕜] F ⧸ R := R.mkQ ∘ₗ j
  have hφ : LinearMap.range T' ≤ LinearMap.ker φ := by
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero R).2 ⟨i x, hcomm x⟩
  have hfin : FiniteDimensional 𝕜 (LinearMap.range φ) := by
    rw [← Submodule.range_liftQ _ φ hφ]
    infer_instance
  have hdense : DenseRange φ :=
    (Submodule.mkQ_surjective R).denseRange.comp hjd R.mkQL.continuous
  have htop : LinearMap.range φ = ⊤ := by
    refine SetLike.coe_injective ?_
    rw [← (LinearMap.range φ).isClosed_of_finiteDimensional.closure_eq, LinearMap.coe_range]
    simpa using hdense.closure_range
  rw [LinearMap.range_comp, Submodule.map_mkQ_eq_top] at htop
  exact htop

/-- **A complement of the range from another regularity level.** Let `T` have closed range and
`T (i x) = j (T' x)` with `j` injective of dense range, and `T x = j y` only when `x` is in the
range of `i`. If the range of `T'` has finite codimension, then `j` maps every complement `K` of it
onto a complement of the range of `T`. No topology on the spaces of `T'` is involved. -/
theorem isCompl_range_map_of_regularity {T' : E' →ₗ[𝕜] F'}
    [FiniteDimensional 𝕜 (F' ⧸ LinearMap.range T')]
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) (hcomm : ∀ x, T (i x) = j (T' x))
    (hj : Function.Injective j) (hjd : DenseRange j) (hreg : ∀ x y, T x = j y → ∃ x', i x' = x)
    {K : Submodule 𝕜 F'} (hK : IsCompl (LinearMap.range T') K) :
    IsCompl (LinearMap.range (T : E →ₗ[𝕜] F)) (K.map j) := by
  refine ⟨?_, ?_⟩
  · -- An element `j y` of the range of `T` has `y` in the range of `T'`.
    rw [Submodule.disjoint_def]
    rintro _ hy ⟨y, hyK, rfl⟩
    have hyT' : y ∈ LinearMap.range T' :=
      LinearMap.comap_range_eq_range_of_regularity (f := (T : E →ₗ[𝕜] F)) hcomm hj hreg ▸ hy
    rw [Submodule.disjoint_def.1 hK.disjoint y hyT' hyK, map_zero]
  · -- The range of `j` is the sum of `j (range T')`, inside the range of `T`, and `j K`.
    rw [codisjoint_iff, eq_top_iff, ← range_sup_range_eq_top_of_isClosed_range hcomm hjd hT,
      LinearMap.range_eq_map j, ← hK.sup_eq_top, Submodule.map_sup]
    exact sup_le le_sup_left (sup_le_sup_right
      (Submodule.map_le_iff_le_comap.2 (LinearMap.range_le_comap_range_of_apply_eq hcomm)) _)

end Module

section Banach

variable [IsRCLikeNormedField 𝕜]
variable [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
variable [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [CompleteSpace F']
variable {T' : E' →L[𝕜] F'} {i : E' →ₗ[𝕜] E} {j : F' →ₗ[𝕜] F}

omit [CompleteSpace 𝕜] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] in
/-- **Fredholm property at a higher regularity level.** Let `T` be Fredholm and
`T (i x) = j (T' x)` with `i` and `j` injective, and `T x = j y` only when `x` is in the range of
`i`. If `T'` acts between real or complex Banach spaces, then it is Fredholm. -/
theorem IsFredholm.of_regularity (hT : IsFredholm T)
    (hcomm : ∀ x, T (i x) = j (T' x)) (hi : Function.Injective i) (hj : Function.Injective j)
    (hreg : ∀ x y, T x = j y → ∃ x', i x' = x) :
    IsFredholm T' :=
  have := hT.finite_ker
  .of_finite_ker_coker T' (LinearMap.kerEquivOfRegularity hcomm hi hj hreg).symm.finiteDimensional
    (hT.finiteDimensional_coker_of_regularity hcomm hj hreg)

/-- **Fredholm property from another regularity level.** Let `T` be an operator with closed range
between real or complex Banach spaces and `T (i x) = j (T' x)` for a linear map `T'` with
finite-dimensional kernel and cokernel, with `i` and `j` injective, `j` of dense range, and
`T x = j y` only when `x` is in the range of `i`. Then `T` is Fredholm. No topology on the spaces of
`T'` is involved: for an elliptic operator `T'` may be its action on smooth sections. -/
theorem IsFredholm.of_regularity_of_isClosed_range {E F E' F' : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [AddCommGroup E'] [Module 𝕜 E'] [AddCommGroup F'] [Module 𝕜 F'] {T : E →L[𝕜] F}
    {T' : E' →ₗ[𝕜] F'} {i : E' →ₗ[𝕜] E} {j : F' →ₗ[𝕜] F} [FiniteDimensional 𝕜 (LinearMap.ker T')]
    [FiniteDimensional 𝕜 (F' ⧸ LinearMap.range T')]
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) (hcomm : ∀ x, T (i x) = j (T' x))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, T x = j y → ∃ x', i x' = x) : IsFredholm T := by
  exact .of_finite_ker_coker T
    (LinearMap.kerEquivOfRegularity (f := (T : E →ₗ[𝕜] F)) hcomm hi hj hreg).finiteDimensional
    (LinearMap.cokerEquivOfRegularity (f := (T : E →ₗ[𝕜] F)) hcomm hj hreg
      (range_sup_range_eq_top_of_isClosed_range hcomm hjd hT)).finiteDimensional

end Banach

end ContinuousLinearMap
