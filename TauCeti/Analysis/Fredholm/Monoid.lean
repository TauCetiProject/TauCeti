/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.ContinuousFamily
public import TauCeti.Topology.Algebra.Monoid.ZerothHomotopy
import TauCeti.Analysis.Fredholm.Basic

/-!
# The monoid of Fredholm operators and the index on its path components

Composition preserves Fredholmness (Mathlib's `ContinuousLinearMap.IsFredholm.comp`), so the
Fredholm operators on a topological vector space `E` form the submonoid
`ContinuousLinearMap.fredholmSubmonoid 𝕜 E` of `E →L[𝕜] E`, and the Fredholm locus
`{T : E →L[𝕜] E // T.IsFredholm}` is a monoid. On a normed space composition is jointly
norm-continuous, so the locus is a topological monoid, and its path components form a monoid
(`ZerothHomotopy.instMonoid`). Since the index of a composition is the sum of the indices
(`ContinuousLinearMap.index_comp`), the Fredholm index on path components is a monoid homomorphism
`ZerothHomotopy.fredholmIndexMonoidHom` to `Multiplicative ℤ`, the lift of the index along
`ZerothHomotopy.liftMonoidHom`.

## Main definitions

* `ContinuousLinearMap.fredholmSubmonoid 𝕜 E`: the Fredholm operators as a submonoid of
  `E →L[𝕜] E`, with the induced monoid structure on `{T : E →L[𝕜] E // T.IsFredholm}` and, over a
  normed space, its continuous multiplication.
* `ZerothHomotopy.fredholmIndexMonoidHom 𝕜 E`: the Fredholm index on the path components of the
  Fredholm operators, as a monoid homomorphism to `Multiplicative ℤ`.

## Main results

* `ZerothHomotopy.fredholmIndex_mul`, `ZerothHomotopy.fredholmIndex_one`: the index on path
  components is additive and vanishes at the identity component.
-/

public section

namespace ContinuousLinearMap

section TopologicalVectorSpace

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [T2Space E]

variable (𝕜 E) in
/-- The Fredholm operators on `E`, as a submonoid of the bounded operators under composition. -/
def fredholmSubmonoid : Submonoid (E →L[𝕜] E) where
  carrier := {T | T.IsFredholm}
  one_mem' := IsFredholm.id
  mul_mem' hS hT := hS.comp hT

@[simp]
theorem mem_fredholmSubmonoid {T : E →L[𝕜] E} : T ∈ fredholmSubmonoid 𝕜 E ↔ T.IsFredholm :=
  Iff.rfl

/-- The Fredholm operators on `E` form a monoid under composition. -/
instance instMonoidIsFredholm : Monoid {T : E →L[𝕜] E // T.IsFredholm} :=
  inferInstanceAs (Monoid (fredholmSubmonoid 𝕜 E))

@[simp]
theorem IsFredholm.coe_mul (S T : {T : E →L[𝕜] E // T.IsFredholm}) :
    ((S * T : {T : E →L[𝕜] E // T.IsFredholm}) : E →L[𝕜] E) = S * T :=
  (rfl)

@[simp]
theorem IsFredholm.coe_one : ((1 : {T : E →L[𝕜] E // T.IsFredholm}) : E →L[𝕜] E) = 1 :=
  (rfl)

end TopologicalVectorSpace

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Composition of Fredholm operators is jointly continuous for the operator norm. -/
instance instContinuousMulIsFredholm : ContinuousMul {T : E →L[𝕜] E // T.IsFredholm} :=
  inferInstanceAs (ContinuousMul (fredholmSubmonoid 𝕜 E))

end ContinuousLinearMap

namespace ZerothHomotopy

open ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

variable (𝕜 E) in
/-- The Fredholm index on the monoid of path components of the Fredholm operators, as a monoid
homomorphism to `Multiplicative ℤ`: the index of a composition is the sum of the indices. It is
the lift along `ZerothHomotopy.liftMonoidHom` of the index on Fredholm operators. -/
noncomputable def fredholmIndexMonoidHom :
    ZerothHomotopy {T : E →L[𝕜] E // T.IsFredholm} →* Multiplicative ℤ :=
  liftMonoidHom
    { toFun := fun T => Multiplicative.ofAdd T.val.index
      map_one' := by rw [IsFredholm.coe_one, one_def, index_id, ofAdd_zero]
      map_mul' := fun S T => by
        rw [IsFredholm.coe_mul, mul_def, index_comp S.property T.property, ofAdd_add] }
    -- The index is constant along a path of Fredholm operators.
    fun _ _ γ => congrArg Multiplicative.ofAdd
      ((γ.map continuous_subtypeVal).index_eq fun t ↦ (γ t).property)

@[simp]
theorem fredholmIndexMonoidHom_apply (x : ZerothHomotopy {T : E →L[𝕜] E // T.IsFredholm}) :
    fredholmIndexMonoidHom 𝕜 E x = Multiplicative.ofAdd x.fredholmIndex := by
  induction x
  simp [fredholmIndexMonoidHom]

@[simp]
theorem coe_fredholmIndexMonoidHom :
    ⇑(fredholmIndexMonoidHom 𝕜 E) = Multiplicative.ofAdd ∘ fredholmIndex :=
  funext fredholmIndexMonoidHom_apply

/-- The index of a product of path components of Fredholm operators is the sum of the indices. -/
@[simp]
theorem fredholmIndex_mul (x y : ZerothHomotopy {T : E →L[𝕜] E // T.IsFredholm}) :
    (x * y).fredholmIndex = x.fredholmIndex + y.fredholmIndex := by
  simpa using congrArg Multiplicative.toAdd (map_mul (fredholmIndexMonoidHom 𝕜 E) x y)

/-- The path component of the identity has index `0`. -/
@[simp]
theorem fredholmIndex_one :
    (1 : ZerothHomotopy {T : E →L[𝕜] E // T.IsFredholm}).fredholmIndex = 0 := by
  simpa using congrArg Multiplicative.toAdd (map_one (fredholmIndexMonoidHom 𝕜 E))

end ZerothHomotopy
