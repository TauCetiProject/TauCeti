/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Analysis.InnerProductSpace.PairingSpace
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Hilbert space completion of a hermitian positive definite form

A bounded hermitian positive definite form `B : X →L⋆[𝕜] X →L[𝕜] 𝕜` on a normed space `X` over
`𝕜 = ℝ` or `ℂ` is positive definite as a sesquilinear form (`LinearMap.IsPosDef`, by
`ContinuousLinearMap.isPosDef_toLinearMap₁₂`), so it is the inner product of the pairing space
`LinearMap.PairingSpace (toLinearMap₁₂ B)` of `X`. Its completion is the Hilbert space `ℋ_B`, the
completion of `X` for the norm `B(x, x)^{1/2}`. The embedding
`j : X → ℋ_B` is injective with dense range, bounded because `B` is, and carries `B` to the inner
product. A linear map from `X` to a Hilbert space that carries `B` to the inner product extends to
a linear isometry of `ℋ_B` into that space; in particular a linear operator of `X` that preserves
`B` extends to a linear isometry of `ℋ_B`, and a representation of a monoid on `X` by such
operators extends to a representation on `ℋ_B`.

## Main definitions

* `ContinuousLinearMap.HilbertCompletion`: the completion `ℋ_B` of the pairing space of `B`.
* `ContinuousLinearMap.toHilbertCompletion`: the embedding `j : X → ℋ_B`, a bounded operator.
* `ContinuousLinearMap.fromHilbertCompletionIsometry`: the extension to `ℋ_B` of a linear map `T`
  from `X` to a Hilbert space with `⟪T x, T y⟫ = B x y`, a linear isometry out of `ℋ_B`.
* `ContinuousLinearMap.hilbertCompletionIsometry`: the extension to `ℋ_B` of a linear operator `T`
  of `X` with `B (T x) (T y) = B x y`, a linear isometry of `ℋ_B`.
* `ContinuousLinearMap.hilbertCompletionHom`: the extension to `ℋ_B` of a representation `π` of a
  monoid on `X` by operators preserving `B`.
* `ContinuousLinearMap.toHilbertCompletionIntertwiningMap`: the embedding `j` as a continuous
  intertwiner from such a representation `π` to its extension to `ℋ_B`.

## Main results

* `ContinuousLinearMap.inner_toHilbertCompletion`: `⟪j x, j y⟫ = B x y`.
* `ContinuousLinearMap.starProjection_topologicalClosure_range_toHilbertCompletion_comp`: if
  `P` is idempotent and symmetric for `B`, projection to the closure of `j (P X)` maps `j x`
  to `j (P x)`.
* `ContinuousLinearMap.denseRange_toHilbertCompletion`,
  `ContinuousLinearMap.toHilbertCompletion_injective`: `j` is injective with dense range.
* `ContinuousLinearMap.ext_toHilbertCompletion`: bounded operators out of `ℋ_B` that agree on the
  image of `X` are equal.
* `ContinuousLinearMap.fromHilbertCompletionIsometry_toHilbertCompletion`,
  `ContinuousLinearMap.hilbertCompletionIsometry_toHilbertCompletion`,
  `ContinuousLinearMap.hilbertCompletionHom_toHilbertCompletion`: the extensions send `j x` to
  `T x`, to `j (T x)` and to `j (π g x)`.
* `ContinuousLinearMap.commute_hilbertCompletionIsometry_iff`: two linear operators preserving
  `B` commute on the completion exactly when they commute on `X`.
* `ContinuousLinearMap.commute_hilbertCompletionHom_iff`: operators from two monoid
  representations preserving `B` commute on the completion exactly when they commute on `X`.

## References

* The inner product is that of `LinearMap.PairingSpace` in
  `TauCeti.Analysis.InnerProductSpace.PairingSpace`, and the extension of a map carrying `B` to the
  inner product is `LinearMap.extendOfIsometry` along `j`. The completion of the reproducing model,
  `TauCeti.ReproducingModel.HilbertCompletion` in
  `TauCeti.Analysis.HeisenbergModel.HilbertCompletion`, is this completion for its form
  `TauCeti.ReproducingModel.innerSL`.
-/

public noncomputable section

open UniformSpace
open LinearMap (PairingSpace)
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (B : X →L⋆[𝕜] X →L[𝕜] 𝕜)

variable (hB : ∀ x y, starRingEnd 𝕜 (B x y) = B y x) (hpos : ∀ x, x ≠ 0 → 0 < RCLike.re (B x x))

/-- The *Hilbert space completion* `ℋ_B` of `X` for a hermitian positive definite form `B`: the
completion of the pairing space `LinearMap.PairingSpace (toLinearMap₁₂ B)` of `X`, whose norm is
`B(x, x)^{1/2}`. -/
def HilbertCompletion : Type _ :=
  letI := B.isPosDef_toLinearMap₁₂ hB hpos
  Completion (PairingSpace (toLinearMap₁₂ B))

/-- The norm of `ℋ_B`, that of the completion of the pairing space of `B`. -/
instance : NormedAddCommGroup (B.HilbertCompletion hB hpos) :=
  letI := B.isPosDef_toLinearMap₁₂ hB hpos
  inferInstanceAs (NormedAddCommGroup (Completion (PairingSpace (toLinearMap₁₂ B))))

/-- The inner product of `ℋ_B`, extending `B` (`ContinuousLinearMap.inner_toHilbertCompletion`). -/
instance : InnerProductSpace 𝕜 (B.HilbertCompletion hB hpos) :=
  letI := B.isPosDef_toLinearMap₁₂ hB hpos
  inferInstanceAs (InnerProductSpace 𝕜 (Completion (PairingSpace (toLinearMap₁₂ B))))

/-- `ℋ_B` is complete, a Hilbert space. -/
instance : CompleteSpace (B.HilbertCompletion hB hpos) :=
  letI := B.isPosDef_toLinearMap₁₂ hB hpos
  inferInstanceAs (CompleteSpace (Completion (PairingSpace (toLinearMap₁₂ B))))

/-- The embedding `j : X → ℋ_B`, a bounded operator: `x` as a vector of the pairing space of `B`,
in its completion. -/
def toHilbertCompletion : X →L[𝕜] B.HilbertCompletion hB hpos :=
  letI := B.isPosDef_toLinearMap₁₂ hB hpos
  (Completion.toComplₗᵢ.toLinearMap ∘ₗ
    (PairingSpace.equiv (toLinearMap₁₂ B)).toLinearMap).mkContinuous √‖B‖ fun x ↦ by
      -- `‖j x‖ ^ 2 = re (B x x) ≤ ‖B‖ ‖x‖ ^ 2`
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearIsometry.coe_toLinearMap, Completion.coe_toComplₗᵢ, Completion.norm_coe]
      rw [@norm_eq_sqrt_re_inner 𝕜, PairingSpace.inner_def, toLinearMap₁₂_apply_apply_apply,
        ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (norm_nonneg B)]
      refine Real.sqrt_le_sqrt ((RCLike.re_le_norm _).trans ?_)
      simpa only [sq, mul_assoc] using B.le_opNorm₂ x x

variable {B hB hpos}

/-- `j x` is `x` as a vector of the pairing space of `B` (`LinearMap.PairingSpace.equiv`), in its
completion. -/
private theorem toHilbertCompletion_apply (x : X) :
    letI := B.isPosDef_toLinearMap₁₂ hB hpos
    B.toHilbertCompletion hB hpos x =
      ((PairingSpace.equiv (toLinearMap₁₂ B) x : Completion (PairingSpace (toLinearMap₁₂ B))) :
        B.HilbertCompletion hB hpos) :=
  (rfl)

/-- The embedding `j : X → ℋ_B` carries `B` to the inner product: `⟪j x, j y⟫ = B x y`. -/
@[simp]
theorem inner_toHilbertCompletion (x y : X) :
    ⟪B.toHilbertCompletion hB hpos x, B.toHilbertCompletion hB hpos y⟫_𝕜 = B x y := by
  let := B.isPosDef_toLinearMap₁₂ hB hpos
  rw [toHilbertCompletion_apply, toHilbertCompletion_apply]
  exact (Completion.inner_coe _ _).trans (PairingSpace.inner_def _ x y)

/-- If `P` is a linear idempotent symmetric for the positive definite Hermitian form `B`,
orthogonal projection onto the closure of `j (P X)` in `ℋ_B` sends `j x` to `j (P x)`. -/
theorem starProjection_topologicalClosure_range_toHilbertCompletion_comp (P : X →ₗ[𝕜] X)
    (hP_idempotent : ∀ x, P (P x) = P x) (hP_symmetric : ∀ x y, B (P x) y = B x (P y))
    (x : X) :
    ((B.toHilbertCompletion hB hpos).toLinearMap.comp P).range.topologicalClosure.starProjection
        (B.toHilbertCompletion hB hpos x) = B.toHilbertCompletion hB hpos (P x) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · exact Submodule.le_topologicalClosure _ ⟨x, by simp only [LinearMap.comp_apply, coe_coe]⟩
  · rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal']
    rintro y ⟨z, rfl⟩
    simp only [LinearMap.comp_apply, coe_coe, inner_sub_left, inner_toHilbertCompletion,
      hP_symmetric x, hP_idempotent, sub_self]

/-- The norm of `ℋ_B` on `X` is `‖j x‖ = (re (B x x)) ^ (1 / 2)`. -/
theorem norm_toHilbertCompletion (x : X) :
    ‖B.toHilbertCompletion hB hpos x‖ = √(RCLike.re (B x x)) := by
  rw [@norm_eq_sqrt_re_inner 𝕜, inner_toHilbertCompletion]

/-- The embedding `j : X → ℋ_B` has norm at most `‖B‖ ^ (1 / 2)`. -/
theorem opNorm_toHilbertCompletion_le : ‖B.toHilbertCompletion hB hpos‖ ≤ √‖B‖ :=
  -- `j` is defined by `LinearMap.mkContinuous` with the bound `√‖B‖`
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- `X` is dense in its Hilbert space completion `ℋ_B`. -/
theorem denseRange_toHilbertCompletion : DenseRange (B.toHilbertCompletion hB hpos) := by
  let := B.isPosDef_toLinearMap₁₂ hB hpos
  rw [funext toHilbertCompletion_apply]
  exact Completion.denseRange_coe.comp (PairingSpace.equiv (toLinearMap₁₂ B)).surjective.denseRange
    (Completion.continuous_coe _)

/-- The embedding `j : X → ℋ_B` is injective, as the norm `B(x, x)^{1/2}` is definite. -/
theorem toHilbertCompletion_injective : Function.Injective (B.toHilbertCompletion hB hpos) := by
  let := B.isPosDef_toLinearMap₁₂ hB hpos
  rw [funext toHilbertCompletion_apply]
  exact (Completion.coe_injective _).comp (PairingSpace.equiv (toLinearMap₁₂ B)).injective

/-- Two bounded operators out of `ℋ_B` that agree on the image of `X` are equal. -/
theorem ext_toHilbertCompletion {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]
    [T2Space E] {S T : B.HilbertCompletion hB hpos →L[𝕜] E}
    (h : ∀ x, S (B.toHilbertCompletion hB hpos x) = T (B.toHilbertCompletion hB hpos x)) :
    S = T :=
  DFunLike.coe_injective <|
    denseRange_toHilbertCompletion.equalizer S.continuous T.continuous (funext h)

section Extension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

variable (B hB hpos) in
/-- A linear map `T` from `X` to a Hilbert space `E` that carries `B` to the inner product,
`⟪T x, T y⟫ = B x y`, extends to a linear isometry `ℋ_B → E`
(`ContinuousLinearMap.fromHilbertCompletionIsometry_toHilbertCompletion`): the extension
`LinearMap.extendOfIsometry` of `T` along `j`, as `‖T x‖ = ‖j x‖`. -/
def fromHilbertCompletionIsometry (T : X →ₗ[𝕜] E) (hT : ∀ x y, ⟪T x, T y⟫_𝕜 = B x y) :
    B.HilbertCompletion hB hpos →ₗᵢ[𝕜] E :=
  T.extendOfIsometry (e := (B.toHilbertCompletion hB hpos).toLinearMap)
    denseRange_toHilbertCompletion fun x ↦ by
      rw [coe_coe, norm_toHilbertCompletion, @norm_eq_sqrt_re_inner 𝕜, hT]

/-- The extension of `T` to `ℋ_B` sends `j x` to `T x`. -/
@[simp]
theorem fromHilbertCompletionIsometry_toHilbertCompletion (T : X →ₗ[𝕜] E)
    (hT : ∀ x y, ⟪T x, T y⟫_𝕜 = B x y) (x : X) :
    B.fromHilbertCompletionIsometry hB hpos T hT (B.toHilbertCompletion hB hpos x) = T x :=
  LinearMap.extendOfIsometry_eq _ _ _ x

end Extension

variable (B hB hpos) in
/-- A linear operator `T` of `X` that preserves `B`, `B (T x) (T y) = B x y`, extends to a linear
isometry of `ℋ_B` (`ContinuousLinearMap.hilbertCompletionIsometry_toHilbertCompletion`). -/
def hilbertCompletionIsometry (T : X →ₗ[𝕜] X) (hT : ∀ x y, B (T x) (T y) = B x y) :
    B.HilbertCompletion hB hpos →ₗᵢ[𝕜] B.HilbertCompletion hB hpos :=
  B.fromHilbertCompletionIsometry hB hpos ((B.toHilbertCompletion hB hpos).toLinearMap ∘ₗ T)
    fun x y ↦ by simp [hT]

/-- The extension of `T` to `ℋ_B` sends `j x` to `j (T x)`. -/
@[simp]
theorem hilbertCompletionIsometry_toHilbertCompletion (T : X →ₗ[𝕜] X)
    (hT : ∀ x y, B (T x) (T y) = B x y) (x : X) :
    B.hilbertCompletionIsometry hB hpos T hT (B.toHilbertCompletion hB hpos x) =
      B.toHilbertCompletion hB hpos (T x) :=
  -- `hilbertCompletionIsometry T` is `fromHilbertCompletionIsometry (j ∘ T)`
  fromHilbertCompletionIsometry_toHilbertCompletion _ _ x

/-- Two linear operators preserving a bounded positive definite Hermitian form commute if and
only if their extensions, viewed as bounded operators on the Hilbert completion, commute. -/
theorem commute_hilbertCompletionIsometry_iff (S T : X →ₗ[𝕜] X)
    (hS : ∀ x y, B (S x) (S y) = B x y) (hT : ∀ x y, B (T x) (T y) = B x y) :
    Commute (B.hilbertCompletionIsometry hB hpos S hS).toContinuousLinearMap
      (B.hilbertCompletionIsometry hB hpos T hT).toContinuousLinearMap ↔ Commute S T := by
  simp only [commute_iff_eq]
  constructor
  · intro h
    ext x
    apply toHilbertCompletion_injective (B := B) (hB := hB) (hpos := hpos)
    simpa only [mul_apply_eq_comp, LinearIsometry.coe_toContinuousLinearMap,
      hilbertCompletionIsometry_toHilbertCompletion] using
      DFunLike.congr_fun h (B.toHilbertCompletion hB hpos x)
  · intro h
    refine ext_toHilbertCompletion fun x ↦ ?_
    simpa only [mul_apply_eq_comp, LinearIsometry.coe_toContinuousLinearMap,
      hilbertCompletionIsometry_toHilbertCompletion] using
      congrArg (B.toHilbertCompletion hB hpos) (DFunLike.congr_fun h x)

section Hom

variable {G : Type*} [Monoid G]

variable (B hB hpos) in
/-- A representation `π` of a monoid `G` on `X` by operators preserving `B` extends to a
representation of `G` on `ℋ_B`: `π_ℋ g` is the linear isometry `hilbertCompletionIsometry (π g)`,
so that `π_ℋ g (j x) = j (π g x)` (`ContinuousLinearMap.hilbertCompletionHom_toHilbertCompletion`).
-/
def hilbertCompletionHom (π : G →* X →L[𝕜] X) (hπ : ∀ g x y, B (π g x) (π g y) = B x y) :
    G →* B.HilbertCompletion hB hpos →L[𝕜] B.HilbertCompletion hB hpos where
  toFun g := (B.hilbertCompletionIsometry hB hpos (π g) (hπ g)).toContinuousLinearMap
  map_one' := ext_toHilbertCompletion fun x ↦ by simp
  map_mul' g h := ext_toHilbertCompletion fun x ↦ by simp

/-- The extension of `π` to `ℋ_B` extends `π g`: `π_ℋ g (j x) = j (π g x)`. -/
@[simp]
theorem hilbertCompletionHom_toHilbertCompletion (π : G →* X →L[𝕜] X)
    (hπ : ∀ g x y, B (π g x) (π g y) = B x y) (g : G) (x : X) :
    B.hilbertCompletionHom hB hpos π hπ g (B.toHilbertCompletion hB hpos x) =
      B.toHilbertCompletion hB hpos (π g x) := by
  simp [hilbertCompletionHom]

/-- Operators from two monoid representations preserving the same bounded positive definite
Hermitian form `B` commute on the Hilbert completion if and only if they commute on `X`. -/
theorem commute_hilbertCompletionHom_iff {G' : Type*} [Monoid G']
    (π : G →* X →L[𝕜] X) (π' : G' →* X →L[𝕜] X)
    (hπ : ∀ g x y, B (π g x) (π g y) = B x y)
    (hπ' : ∀ g x y, B (π' g x) (π' g y) = B x y) (g : G) (g' : G') :
    Commute (B.hilbertCompletionHom hB hpos π hπ g)
      (B.hilbertCompletionHom hB hpos π' hπ' g') ↔ Commute (π g) (π' g') := by
  -- The value of `hilbertCompletionHom` is the bounded operator from the isometric extension.
  change Commute (B.hilbertCompletionIsometry hB hpos (π g) (hπ g)).toContinuousLinearMap
    (B.hilbertCompletionIsometry hB hpos (π' g') (hπ' g')).toContinuousLinearMap ↔ _
  rw [commute_hilbertCompletionIsometry_iff]
  simp only [commute_iff_eq, ← toLinearMap_mul, coe_inj]

variable (B hB hpos) in
/-- The embedding `j : X → ℋ_B` as a continuous intertwiner from a representation `π` of a monoid
`G` on `X` by operators preserving `B` to its extension `ContinuousLinearMap.hilbertCompletionHom`
to `ℋ_B` (`ContinuousLinearMap.hilbertCompletionHom_toHilbertCompletion`). -/
def toHilbertCompletionIntertwiningMap (π : G →* X →L[𝕜] X)
    (hπ : ∀ g x y, B (π g x) (π g y) = B x y) :
    ContIntertwiningMap (ContRepresentation.ofMonoidHom π)
      (ContRepresentation.ofMonoidHom (B.hilbertCompletionHom hB hpos π hπ)) where
  toContinuousLinearMap := B.toHilbertCompletion hB hpos
  -- the operators of `ContRepresentation.ofMonoidHom f` are those of `f` by definition
  isIntertwining' g := ext fun x ↦ (hilbertCompletionHom_toHilbertCompletion π hπ g x).symm

/-- The intertwiner `toHilbertCompletionIntertwiningMap` is `j` on vectors. -/
@[simp]
theorem toHilbertCompletionIntertwiningMap_apply (π : G →* X →L[𝕜] X)
    (hπ : ∀ g x y, B (π g x) (π g y) = B x y) (x : X) :
    B.toHilbertCompletionIntertwiningMap hB hpos π hπ x = B.toHilbertCompletion hB hpos x :=
  (rfl)

/-- Each operator `π_ℋ g` of the extension of `π` to `ℋ_B` is an isometry: `‖π_ℋ g f‖ = ‖f‖`. -/
@[simp]
theorem norm_hilbertCompletionHom_apply (π : G →* X →L[𝕜] X)
    (hπ : ∀ g x y, B (π g x) (π g y) = B x y) (g : G) (f : B.HilbertCompletion hB hpos) :
    ‖B.hilbertCompletionHom hB hpos π hπ g f‖ = ‖f‖ :=
  -- `hilbertCompletionHom π g` is the linear isometry `hilbertCompletionIsometry (π g)`
  (B.hilbertCompletionIsometry hB hpos (π g) (hπ g)).norm_map f

end Hom

end ContinuousLinearMap
