/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.EndOperation

/-!
# Fibrewise operations of endomorphisms and endomorphism-valued one-forms

Let `V` be a vector bundle of finite rank over a manifold `M` of finite dimension, over a complete
field. This file collects the `C^n` fibrewise bilinear maps which pair one-forms on `M` with
endomorphisms and vectors of `V`:

* an `End V`-valued one-form `a` and a vector `v` of `V` give the `V`-valued one-form `X ↦ a X v`,
  the zeroth-order term by which the connection `∇ + a` differs from `∇`;
* an endomorphism `φ` of `V` operates on the `End V`-valued one-forms by composition on either side,
  `X ↦ φ ∘ a X` and `X ↦ a X ∘ φ`, and on the `V`-valued one-forms by evaluation, `X ↦ φ (α X)`.

The operations of the endomorphisms are the extensions `TauCeti.EndOperation.hom` of
`TauCeti.EndOperation.leftMul`, `TauCeti.EndOperation.rightMul` and `TauCeti.EndOperation.eval` to
homomorphisms from the tangent bundle.

## Main definitions

* `TauCeti.endOneFormApply`: the map `(a, v) ↦ (X ↦ a X v)`.
* `TauCeti.EndOperation.leftMulOneForm`, `TauCeti.EndOperation.rightMulOneForm`: composition of an
  `End V`-valued one-form with an endomorphism on either side.
* `TauCeti.EndOperation.evalOneForm`: evaluation of an endomorphism on a `V`-valued one-form.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

-- Instance search exceeds its limits on the nested spaces of continuous linear maps below.
attribute [local instance 10000] ContMDiffSection.instNormedAddCommGroupCLM
  ContMDiffSection.instNormedSpaceCLM

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (n : ℕ∞ω) (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- Evaluation of an `End V`-valued one-form on `V`, `(a, v) ↦ (X ↦ a X v)`, as a `C^n` fibrewise
bilinear map. -/
def endOneFormApply :
    Cₛ^n⟮I; (E →L[𝕜] F →L[𝕜] F) →L[𝕜] F →L[𝕜] E →L[𝕜] F,
      fun x : M ↦ (TangentSpace I x →L[𝕜] V x →L[𝕜] V x) →L[𝕜]
        V x →L[𝕜] TangentSpace I x →L[𝕜] V x⟯ :=
  (ContMDiffSection.clmId I (F →L[𝕜] F) n fun x : M ↦ V x →L[𝕜] V x).homExtension E
    fun x : M ↦ TangentSpace I x

/-- Composition of an `End V`-valued one-form with an endomorphism on the left,
`(φ, a) ↦ (X ↦ φ ∘ a X)`. -/
abbrev EndOperation.leftMulOneForm : EndOperation I n F V (E →L[𝕜] F →L[𝕜] F)
    fun x : M ↦ TangentSpace I x →L[𝕜] V x →L[𝕜] V x :=
  (EndOperation.leftMul I n F V).hom E fun x : M ↦ TangentSpace I x

/-- Composition of an `End V`-valued one-form with an endomorphism on the right,
`(φ, a) ↦ (X ↦ a X ∘ φ)`. -/
abbrev EndOperation.rightMulOneForm : EndOperation I n F V (E →L[𝕜] F →L[𝕜] F)
    fun x : M ↦ TangentSpace I x →L[𝕜] V x →L[𝕜] V x :=
  (EndOperation.rightMul I n F V).hom E fun x : M ↦ TangentSpace I x

/-- The operation of the endomorphisms of `V` on the `V`-valued one-forms,
`(φ, α) ↦ (X ↦ φ (α X))`. -/
abbrev EndOperation.evalOneForm : EndOperation I n F V (E →L[𝕜] F)
    fun x : M ↦ TangentSpace I x →L[𝕜] V x :=
  (EndOperation.eval I n F V).hom E fun x : M ↦ TangentSpace I x

variable {I n F V}

@[simp]
theorem endOneFormApply_apply (x : M) (a : TangentSpace I x →L[𝕜] V x →L[𝕜] V x) (v : V x)
    (X : TangentSpace I x) : endOneFormApply I n F V x a v X = a X v := by
  rw [endOneFormApply, ContMDiffSection.homExtension_apply, ContMDiffSection.clmId_apply,
    ContinuousLinearMap.id_apply]

end TauCeti
