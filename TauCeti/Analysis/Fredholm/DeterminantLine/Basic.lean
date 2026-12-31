/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.Fredholm.Parametric
public import TauCeti.LinearAlgebra.Determinant.Dual
public import TauCeti.LinearAlgebra.Determinant.Exact
import TauCeti.LinearAlgebra.Exact

/-!
# The determinant line of a Fredholm operator

A Fredholm operator `T : E →L[𝕜] F` has finite-dimensional kernel and cokernel, so its
determinant line `det (ker T) ⊗ (det (F ⧸ range T))^*` (`LinearMap.detLine`) is a line over `𝕜`.
Orientations of moduli spaces in Morse and Floer theory are orientations of these lines for
the linearized operators.

Kernel and cokernel jump as the operator varies, so the determinant lines of a family are
compared through a **stabilization**. Adjoin finitely many directions `D₂ : Λ →L[𝕜] F`, with `Λ`
finite-dimensional, so that `D₁.coprod D₂ : E × Λ →L[𝕜] F` is onto. The stabilized operator has
no cokernel, and it stays onto, with kernel of the same dimension, under small perturbations of
`D₁`. The exact sequence
`0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁ → 0` of
`TauCeti.Analysis.Fredholm.Parametric` then identifies the determinant line of `D₁` with
`det (ker (D₁.coprod D₂)) ⊗ (det Λ)^*` (`ContinuousLinearMap.detLineCoprodEquiv`). This is the
fibrewise comparison through which the determinant lines of a continuous family of Fredholm
operators form a line bundle.

Different stabilizations must give compatible identifications, since nearby operators may need
different ones. If `ι : Λ → Λ'` is injective with `D₂' ∘ ι = D₂`, the stabilized kernels and the
stabilizing spaces both grow by `Λ' ⧸ range ι`, and cancelling this common quotient gives an
isomorphism `det (ker (D₁.coprod D₂')) ⊗ (det Λ')^* ≃ det (ker (D₁.coprod D₂)) ⊗ (det Λ)^*`
(`ContinuousLinearMap.detLineCoprodMapEquiv`) built from the stabilized operators alone. Through
the identifications with the determinant line of `D₁` it is multiplication by
`(-1) ^ (dim (F ⧸ range D₁) * (dim Λ' - dim Λ))`
(`ContinuousLinearMap.detLineCoprodEquiv_detLineCoprodMapEquiv`). The map `ι` covers enlarging
a stabilizer, including a stabilizer `Λ` to `Λ × Λ''`, and changing it by an isomorphism, so any
two stabilizations are compared through their product.

The sign depends on the dimension of the cokernel of `D₁`, which jumps along a family of
operators. Multiplying the identification by `(-1) ^ (dim (F ⧸ range D₁) * dim Λ)` removes it: the
normalized identifications (`ContinuousLinearMap.detLineStabilizationEquiv`) are compatible with
every change of stabilizer on the nose. Consequently the changes of stabilizer satisfy the
identity and cocycle laws (`ContinuousLinearMap.detLineCoprodMapEquiv_id`,
`ContinuousLinearMap.detLineCoprodMapEquiv_comp`), which the transition functions of the
determinant line bundle require.

The normalized identifications are natural: a commuting square `Ψ`, `e₂` between stabilized
operators `D₁.coprod D₂` and `D₁'.coprod D₂'`, which is `e₁` on `E × 0` and induces `eΛ` on the
stabilizing spaces, intertwines them with the transport `LinearMap.detLineCongr` of determinant
lines along the square formed by `e₁` and `e₂`
(`ContinuousLinearMap.detLineStabilizationEquiv_congr`). More generally they are natural with
respect to isomorphisms of the exact sequences of stabilization which need not come from the
operators themselves (`ContinuousLinearMap.detLineStabilizationEquiv_congrKerCoker`).

For a Fredholm operator `T` between Hilbert spaces the kernel of the adjoint `T†` is the
orthogonal complement of the range of `T`, and the cokernel of `T†` is a copy of the kernel of
`T`. So the determinant line of `T†` is the dual of that of `T`
(`ContinuousLinearMap.detLineAdjointEquivDual`), so over `ℝ` an orientation of either line
orients the other. On exterior products of kernel vectors the pairing reads each kernel vector in
the other operator's cokernel through its class
(`ContinuousLinearMap.detLineAdjointEquivDual_ιMulti_tmul_ιMulti_tmul`).

## Main definitions

* `ContinuousLinearMap.DetLineOrientation T`: the orientations of the determinant line of a bounded
  operator `T`.

## Main results

* `ContinuousLinearMap.detLineCoprodEquiv`: for a surjective stabilization `D₁.coprod D₂` by a
  finite-dimensional space `Λ`, the isomorphism
  `det (ker (D₁.coprod D₂)) ⊗ (det Λ)^* ≃ det (ker D₁) ⊗ (det (F ⧸ range D₁))^*`.
* `ContinuousLinearMap.detLineCoprodEquiv_tmul`: its value on exterior products.
* `ContinuousLinearMap.detLineCoprodMapEquiv`: the change-of-stabilizer isomorphism for an
  injective map `ι : Λ → Λ'` of stabilizers.
* `ContinuousLinearMap.detLineCoprodEquiv_detLineCoprodMapEquiv`: through
  `ContinuousLinearMap.detLineCoprodEquiv`, the change of stabilizer is a sign.
* `ContinuousLinearMap.detLineCoprodMapEquiv_detLineShortExactEquiv_tmul`: the value of the change
  of stabilizer on the image of a tensor under the short exact sequence of kernels.
* `ContinuousLinearMap.detLineStabilizationEquiv`: the sign-normalized stabilization isomorphism.
* `ContinuousLinearMap.detLineStabilizationEquiv_detLineCoprodMapEquiv`: the normalized
  identifications are compatible with every change of stabilizer.
* `ContinuousLinearMap.detLineCoprodMapEquiv_id`, `ContinuousLinearMap.detLineCoprodMapEquiv_comp`:
  the identity and cocycle laws for changes of stabilizer.
* `ContinuousLinearMap.detLineStabilizationEquiv_congr`: the normalized identifications are
  natural with respect to commuting squares of stabilized operators.
* `ContinuousLinearMap.detLineStabilizationEquiv_congrKerCoker`: the normalized identifications are
  natural with respect to isomorphisms of the exact sequences of stabilization.
* `ContinuousLinearMap.detLineAdjointEquivDual`: the determinant line of the adjoint of a Fredholm
  operator between Hilbert spaces is the dual of its determinant line, with value
  `ContinuousLinearMap.detLineAdjointEquivDual_ιMulti_tmul_ιMulti_tmul`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, Math. Scand. 118 (2016), 203–268, arXiv:1304.6368 (sign-normalized
  stabilization isomorphisms).
-/

public section

open Module TensorProduct

/-- The orientations of the determinant line of a bounded operator `T` between real normed spaces.
The determinant line is formed with the module structures that come from the norms. On a space which
carries a second, definitionally equal, real module structure, such as a real subspace of a complex
Hilbert space, this fixes which of the two is meant. -/
abbrev ContinuousLinearMap.DetLineOrientation {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) : Type _ :=
  Module.Ray ℝ (T : E →ₗ[ℝ] F).detLine

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

section Stabilization

variable {𝕜 E Λ F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace F] [ContinuousAdd F] {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F}
  [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 Λ]

variable (D₁ D₂) in
/-- **The determinant line of a stabilized operator.** If adjoining the finite-dimensional
directions `D₂ : Λ →L[𝕜] F` makes `D₁.coprod D₂ : E × Λ →L[𝕜] F` surjective and `D₁` has
finite-dimensional kernel, the exact sequence
`0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁ → 0` identifies
`det (ker (D₁.coprod D₂)) ⊗ (det Λ)^*` with the determinant line
`det (ker D₁) ⊗ (det (F ⧸ range D₁))^*` of `D₁`. This is `TauCeti.detLineFourTermEquiv` for that
sequence; its value is `ContinuousLinearMap.detLineCoprodEquiv_tmul`. -/
noncomputable def detLineCoprodEquiv (h : Function.Surjective (D₁.coprod D₂)) :
    TauCeti.detLine 𝕜 (D₁.coprod D₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ) ≃ₗ[𝕜]
      (D₁ : E →ₗ[𝕜] F).detLine :=
  TauCeti.detLineFourTermEquiv (kerCoprodHom_injective D₁ D₂)
    (exact_kerCoprodHom_parameterProj D₁ D₂) (exact_parameterProj_parameterToCoker D₁ D₂)
    ((parameterToCoker_surjective_iff_coprod_surjective D₁ D₂).2 h)

/-- `ContinuousLinearMap.detLineCoprodEquiv` is the four-term isomorphism
`TauCeti.detLineFourTermEquiv` of the exact sequence
`0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁ → 0`. -/
theorem detLineCoprodEquiv_def (h : Function.Surjective (D₁.coprod D₂)) :
    detLineCoprodEquiv D₁ D₂ h = TauCeti.detLineFourTermEquiv (kerCoprodHom_injective D₁ D₂)
      (exact_kerCoprodHom_parameterProj D₁ D₂) (exact_parameterProj_parameterToCoker D₁ D₂)
      ((parameterToCoker_surjective_iff_coprod_surjective D₁ D₂).2 h) :=
  (rfl)

/-- **The value of `ContinuousLinearMap.detLineCoprodEquiv` on exterior products.** Let `u` be a
family of `dim (ker D₁)` vectors of `ker D₁`, let `v` be a family of `dim (range p)` vectors of
the kernel of `D₁.coprod D₂`, where `p` is the parameter projection
`ContinuousLinearMap.parameterProj`, and let `z` be a family of `dim (F ⧸ range D₁)` parameters.
Let `β` be the exterior product of the vectors `(u i, 0)` followed by `v`, and `γ` the exterior
product of the parameter components `p ∘ v` followed by `z`. Then `β ⊗ φ` goes to `α ⊗ ψ`, with
`α` the exterior product of `u` and `ψ` the functional taking the value `φ γ` at the exterior
product of the classes of `D₂ ∘ z` in the cokernel. -/
theorem detLineCoprodEquiv_tmul (h : Function.Surjective (D₁.coprod D₂))
    (u : Fin (finrank 𝕜 D₁.ker) → D₁.ker)
    (v : Fin (finrank 𝕜 (parameterProj D₁ D₂).range) → (D₁.coprod D₂).ker)
    (z : Fin (finrank 𝕜 (F ⧸ D₁.range)) → Λ) {β : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker}
    (hβ : (β : ExteriorAlgebra 𝕜 (D₁.coprod D₂).ker) =
      ExteriorAlgebra.ιMulti 𝕜 _ (Fin.append (kerCoprodHom D₁ D₂ ∘ u) v))
    {γ : TauCeti.detLine 𝕜 Λ} (hγ : (γ : ExteriorAlgebra 𝕜 Λ) =
      ExteriorAlgebra.ιMulti 𝕜 _ (Fin.append (parameterProj D₁ D₂ ∘ v) z))
    (φ : Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) :
    TensorProduct.rid 𝕜 _
        ((Dual.eval 𝕜 _ (exteriorPower.ιMulti 𝕜 _ (parameterToCoker D₁ D₂ ∘ z))).lTensor _
          (detLineCoprodEquiv D₁ D₂ h (β ⊗ₜ φ))) =
      φ γ • exteriorPower.ιMulti 𝕜 _ u :=
  TauCeti.detLineFourTermEquiv_tmul _ _ _ _ u v z hβ hγ φ

end Stabilization

section ChangeOfStabilizer

/-! ### Changing the stabilizer -/

variable {𝕜 E Λ Λ' F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [AddCommGroup Λ'] [Module 𝕜 Λ']
  [TopologicalSpace Λ'] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
  {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} {D₂' : Λ' →L[𝕜] F} {ι : Λ →ₗ[𝕜] Λ'}
  [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 Λ] [FiniteDimensional 𝕜 Λ']

variable (D₁) in
/-- **Changing the stabilizer.** Let `ι : Λ → Λ'` be an injective linear map with
`D₂' ∘ ι = D₂`, and let `D₁.coprod D₂` be onto. Then the kernel of `D₁.coprod D₂'` contains that
of `D₁.coprod D₂` through `(x, l) ↦ (x, ι l)` (`ContinuousLinearMap.kerCoprodMap`), both `Λ'`
and that kernel have quotient `Λ' ⧸ range ι`, and cancelling this common quotient
(`TauCeti.detLineShortExactCancelEquiv`) gives the isomorphism
`det (ker (D₁.coprod D₂')) ⊗ (det Λ')^* ≃ det (ker (D₁.coprod D₂)) ⊗ (det Λ)^*`. It is built
from the two stabilized operators and `ι` alone, without reference to `ker D₁` or
`F ⧸ range D₁`. Through `ContinuousLinearMap.detLineCoprodEquiv` it is the identity of the
determinant line of `D₁` up to sign
(`ContinuousLinearMap.detLineCoprodEquiv_detLineCoprodMapEquiv`). -/
noncomputable def detLineCoprodMapEquiv (hι : ∀ l, D₂' (ι l) = D₂ l)
    (hι' : Function.Injective ι) (h : Function.Surjective (D₁.coprod D₂)) :
    TauCeti.detLine 𝕜 (D₁.coprod D₂').ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ') ≃ₗ[𝕜]
      TauCeti.detLine 𝕜 (D₁.coprod D₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ) :=
  have := finiteDimensional_ker_coprod D₁ D₂
  TauCeti.detLineShortExactCancelEquiv (kerCoprodMap_injective hι hι') (exact_kerCoprodMap hι)
    (surjective_mkQ_comp_parameterProj hι h) hι' (LinearMap.exact_map_mkQ_range ι)
    (Submodule.mkQ_surjective _)

/-- `ContinuousLinearMap.detLineCoprodMapEquiv` is the cancellation
(`TauCeti.detLineShortExactCancelEquiv`) of the common quotient `Λ' ⧸ range ι` of the short exact
sequences `0 → ker (D₁.coprod D₂) → ker (D₁.coprod D₂') → Λ' ⧸ range ι → 0` and
`0 → Λ → Λ' → Λ' ⧸ range ι → 0`. -/
theorem detLineCoprodMapEquiv_def (hι : ∀ l, D₂' (ι l) = D₂ l) (hι' : Function.Injective ι)
    (h : Function.Surjective (D₁.coprod D₂)) [FiniteDimensional 𝕜 (D₁.coprod D₂).ker] :
    detLineCoprodMapEquiv D₁ hι hι' h =
      TauCeti.detLineShortExactCancelEquiv (kerCoprodMap_injective hι hι') (exact_kerCoprodMap hι)
        (surjective_mkQ_comp_parameterProj hι h) hι' (LinearMap.exact_map_mkQ_range ι)
        (Submodule.mkQ_surjective _) :=
  (rfl)

/-- **The value of `ContinuousLinearMap.detLineCoprodMapEquiv`.** It sends the image of `a ⊗ w`
under the short exact sequence `0 → ker (D₁.coprod D₂) → ker (D₁.coprod D₂') → Λ' ⧸ range ι → 0`,
tensored with `φ`, to `a ⊗ ψ`, where `ψ` takes the value of `φ` on the image of `a' ⊗ w` under
`0 → Λ → Λ' → Λ' ⧸ range ι → 0` at every `a' ∈ det Λ`. -/
theorem detLineCoprodMapEquiv_detLineShortExactEquiv_tmul (hι : ∀ l, D₂' (ι l) = D₂ l)
    (hι' : Function.Injective ι) (h : Function.Surjective (D₁.coprod D₂))
    [FiniteDimensional 𝕜 (D₁.coprod D₂).ker] (a : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker)
    (w : TauCeti.detLine 𝕜 (Λ' ⧸ LinearMap.range ι)) (φ : Dual 𝕜 (TauCeti.detLine 𝕜 Λ')) :
    detLineCoprodMapEquiv D₁ hι hι' h
        (TauCeti.detLineShortExactEquiv (kerCoprodMap_injective hι hι') (exact_kerCoprodMap hι)
          (surjective_mkQ_comp_parameterProj hι h) (a ⊗ₜ w) ⊗ₜ φ) =
      a ⊗ₜ (φ ∘ₗ (TauCeti.detLineShortExactEquiv hι' (LinearMap.exact_map_mkQ_range ι)
        (Submodule.mkQ_surjective _)).toLinearMap ∘ₗ (TensorProduct.mk 𝕜 _ _).flip w) :=
  TauCeti.detLineShortExactCancelEquiv_tmul _ _ _ _ _ _ a w φ

/-- **Independence of the stabilizer.** Under `ContinuousLinearMap.detLineCoprodEquiv`, the
change-of-stabilizer isomorphism `ContinuousLinearMap.detLineCoprodMapEquiv` for an injective
`ι : Λ → Λ'` with `D₂' ∘ ι = D₂` becomes multiplication by
`(-1) ^ (dim (F ⧸ range D₁) * (dim Λ' - dim Λ))` on the determinant line of `D₁`. This is
`TauCeti.detLineFourTermEquiv_detLineShortExactCancelEquiv` for the two exact sequences
`0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁ → 0` and
`0 → ker D₁ → ker (D₁.coprod D₂') → Λ' → F ⧸ range D₁ → 0`. -/
theorem detLineCoprodEquiv_detLineCoprodMapEquiv (hι : ∀ l, D₂' (ι l) = D₂ l)
    (hι' : Function.Injective ι) (h : Function.Surjective (D₁.coprod D₂))
    (x : TauCeti.detLine 𝕜 (D₁.coprod D₂').ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ')) :
    detLineCoprodEquiv D₁ D₂ h (detLineCoprodMapEquiv D₁ hι hι' h x) =
      (-1 : 𝕜) ^ (finrank 𝕜 (F ⧸ D₁.range) * (finrank 𝕜 Λ' - finrank 𝕜 Λ)) •
        detLineCoprodEquiv D₁ D₂' (surjective_coprod_of_comp hι h) x := by
  have := finiteDimensional_ker_coprod D₁ D₂
  have hm : finrank 𝕜 Λ' - finrank 𝕜 Λ = finrank 𝕜 (Λ' ⧸ LinearMap.range ι) := by
    have := (LinearMap.exact_map_mkQ_range ι).finrank_eq_add hι' (Submodule.mkQ_surjective _)
    omega
  rw [hm]
  -- Both `detLineCoprodEquiv`s are `TauCeti.detLineFourTermEquiv`s of parametric exact sequences,
  -- whose exactness data the eight placeholders recover by unfolding.
  refine TauCeti.detLineFourTermEquiv_detLineShortExactCancelEquiv _ _ _ _ _ _ _ _
    (kerCoprodMap_injective hι hι') (exact_kerCoprodMap hι)
    (surjective_mkQ_comp_parameterProj hι h) hι' (LinearMap.exact_map_mkQ_range ι)
    (Submodule.mkQ_surjective _) ?_ ?_ ?_ x
  · exact LinearMap.ext fun x ↦ Subtype.ext (by simp [coe_kerCoprodMap])
  · exact LinearMap.ext fun v ↦ by simp [coe_kerCoprodMap]
  · exact LinearMap.ext fun l ↦ by simp [hι]

end ChangeOfStabilizer

section Normalized

/-! ### The sign-normalized stabilization isomorphism -/

variable {𝕜 E Λ Λ' Λ'' F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [AddCommGroup Λ'] [Module 𝕜 Λ']
  [TopologicalSpace Λ'] [AddCommGroup Λ''] [Module 𝕜 Λ''] [TopologicalSpace Λ'']
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
  {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} {D₂' : Λ' →L[𝕜] F} {D₂'' : Λ'' →L[𝕜] F}
  {ι : Λ →ₗ[𝕜] Λ'} {κ : Λ' →ₗ[𝕜] Λ''}
  [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 Λ] [FiniteDimensional 𝕜 Λ']
  [FiniteDimensional 𝕜 Λ'']

variable (D₁ D₂) in
/-- **The normalized stabilization isomorphism.** The isomorphism
`ContinuousLinearMap.detLineCoprodEquiv` of `det (ker (D₁.coprod D₂)) ⊗ (det Λ)^*` with the
determinant line of `D₁`, multiplied by the Koszul sign `(-1) ^ (dim (F ⧸ range D₁) * dim Λ)`.

With this sign the change of stabilizer `ContinuousLinearMap.detLineCoprodMapEquiv` is compatible
with the identifications on the nose
(`ContinuousLinearMap.detLineStabilizationEquiv_detLineCoprodMapEquiv`), rather than up to the
sign `(-1) ^ (dim (F ⧸ range D₁) * (dim Λ' - dim Λ))`, which depends on the dimension of the
cokernel of `D₁` and so jumps along a family of operators. The changes of stabilizer therefore
satisfy the identity and cocycle laws (`ContinuousLinearMap.detLineCoprodMapEquiv_id`,
`ContinuousLinearMap.detLineCoprodMapEquiv_comp`). This normalization follows A. Zinger,
*The determinant line bundle for Fredholm operators: construction, properties, and
classification*, arXiv:1304.6368. -/
noncomputable def detLineStabilizationEquiv (h : Function.Surjective (D₁.coprod D₂)) :
    TauCeti.detLine 𝕜 (D₁.coprod D₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ) ≃ₗ[𝕜]
      (D₁ : E →ₗ[𝕜] F).detLine :=
  (detLineCoprodEquiv D₁ D₂ h).trans
    (LinearEquiv.smulOfUnit ((-1) ^ (finrank 𝕜 (F ⧸ D₁.range) * finrank 𝕜 Λ)))

/-- The normalized stabilization isomorphism is `ContinuousLinearMap.detLineCoprodEquiv` times the
sign `(-1) ^ (dim (F ⧸ range D₁) * dim Λ)`. -/
theorem detLineStabilizationEquiv_apply (h : Function.Surjective (D₁.coprod D₂))
    (x : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) :
    detLineStabilizationEquiv D₁ D₂ h x =
      (-1 : 𝕜) ^ (finrank 𝕜 (F ⧸ D₁.range) * finrank 𝕜 Λ) • detLineCoprodEquiv D₁ D₂ h x := by
  simp [detLineStabilizationEquiv, LinearEquiv.smulOfUnit, Units.smul_def]

/-- **Stabilizer independence, normalized.** Through the normalized stabilization isomorphisms
`ContinuousLinearMap.detLineStabilizationEquiv`, the change-of-stabilizer isomorphism
`ContinuousLinearMap.detLineCoprodMapEquiv` for an injective `ι : Λ → Λ'` with `D₂' ∘ ι = D₂`
is the identity of the determinant line of `D₁`. -/
theorem detLineStabilizationEquiv_detLineCoprodMapEquiv (hι : ∀ l, D₂' (ι l) = D₂ l)
    (hι' : Function.Injective ι) (h : Function.Surjective (D₁.coprod D₂))
    (x : TauCeti.detLine 𝕜 (D₁.coprod D₂').ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ')) :
    detLineStabilizationEquiv D₁ D₂ h (detLineCoprodMapEquiv D₁ hι hι' h x) =
      detLineStabilizationEquiv D₁ D₂' (surjective_coprod_of_comp hι h) x := by
  rw [detLineStabilizationEquiv_apply, detLineStabilizationEquiv_apply,
    detLineCoprodEquiv_detLineCoprodMapEquiv, smul_smul, ← pow_add, ← mul_add,
    Nat.add_sub_cancel' (LinearMap.finrank_le_finrank_of_injective hι')]

/-- The change-of-stabilizer isomorphism is the normalized stabilization isomorphism of the
larger stabilizer followed by the inverse of that of the smaller one. -/
theorem detLineCoprodMapEquiv_eq_trans_symm (hι : ∀ l, D₂' (ι l) = D₂ l)
    (hι' : Function.Injective ι) (h : Function.Surjective (D₁.coprod D₂)) :
    detLineCoprodMapEquiv D₁ hι hι' h =
      (detLineStabilizationEquiv D₁ D₂' (surjective_coprod_of_comp hι h)).trans
        (detLineStabilizationEquiv D₁ D₂ h).symm :=
  LinearEquiv.ext fun x ↦
    (LinearEquiv.eq_symm_apply _).2 (detLineStabilizationEquiv_detLineCoprodMapEquiv hι hι' h x)

/-- **The identity law.** Changing a stabilizer along the identity is the identity. -/
@[simp]
theorem detLineCoprodMapEquiv_id (h : Function.Surjective (D₁.coprod D₂)) :
    detLineCoprodMapEquiv D₁ (D₂' := D₂) (ι := LinearMap.id) (fun _ ↦ rfl)
      Function.injective_id h = LinearEquiv.refl 𝕜 _ := by
  rw [detLineCoprodMapEquiv_eq_trans_symm]
  exact LinearEquiv.self_trans_symm _

/-- **The cocycle law.** For injective maps `ι : Λ → Λ'` and `κ : Λ' → Λ''` of stabilizers with
`D₂' ∘ ι = D₂` and `D₂'' ∘ κ = D₂'`, changing the stabilizer along `κ ∘ ι` is changing it along
`κ` and then along `ι`. -/
theorem detLineCoprodMapEquiv_comp (hι : ∀ l, D₂' (ι l) = D₂ l) (hκ : ∀ l, D₂'' (κ l) = D₂' l)
    (hι' : Function.Injective ι) (hκ' : Function.Injective κ)
    (h : Function.Surjective (D₁.coprod D₂)) :
    detLineCoprodMapEquiv D₁ (ι := κ ∘ₗ ι) (fun l ↦ (hκ (ι l)).trans (hι l)) (hκ'.comp hι') h =
      (detLineCoprodMapEquiv D₁ hκ hκ' (surjective_coprod_of_comp hι h)).trans
        (detLineCoprodMapEquiv D₁ hι hι' h) := by
  ext x
  simp [detLineCoprodMapEquiv_eq_trans_symm]

end Normalized

section Congr

variable {𝕜 E Λ F E' Λ' F' : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace F] [ContinuousAdd F]
  [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E']
  [AddCommGroup Λ'] [Module 𝕜 Λ'] [TopologicalSpace Λ'] [AddCommGroup F'] [Module 𝕜 F']
  [TopologicalSpace F'] [ContinuousAdd F']
  {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} {D₁' : E' →L[𝕜] F'} {D₂' : Λ' →L[𝕜] F'}
  {e₁ : E ≃ₗ[𝕜] E'} {e₂ : F ≃ₗ[𝕜] F'} {eΛ : Λ ≃ₗ[𝕜] Λ'} {Ψ : (E × Λ) ≃ₗ[𝕜] (E' × Λ')}

/-- A commuting square of stabilized operators which is `e₁` on `E × 0` restricts to a commuting
square of the original operators. -/
theorem comp_eq_of_coprod_comp_eq
    (hΨ : (D₁'.coprod D₂' : E' × Λ' →ₗ[𝕜] F') ∘ₗ Ψ.toLinearMap =
      e₂.toLinearMap ∘ₗ (D₁.coprod D₂ : E × Λ →ₗ[𝕜] F))
    (hΨ₁ : ∀ x, Ψ (x, 0) = (e₁ x, 0)) :
    (D₁' : E' →ₗ[𝕜] F') ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ (D₁ : E →ₗ[𝕜] F) := by
  refine LinearMap.ext fun x ↦ ?_
  simpa [hΨ₁] using LinearMap.congr_fun hΨ (x, 0)

/-- In a commuting square of stabilized operators, the target stabilization is onto when the
source stabilization is. -/
theorem surjective_coprod_of_coprod_comp_eq
    (hΨ : (D₁'.coprod D₂' : E' × Λ' →ₗ[𝕜] F') ∘ₗ Ψ.toLinearMap =
      e₂.toLinearMap ∘ₗ (D₁.coprod D₂ : E × Λ →ₗ[𝕜] F))
    (h : Function.Surjective (D₁.coprod D₂)) : Function.Surjective (D₁'.coprod D₂') := by
  intro y
  obtain ⟨x, hx⟩ := h (e₂.symm y)
  refine ⟨Ψ x, ?_⟩
  have := LinearMap.congr_fun hΨ x
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, coe_coe] at this
  rw [this, hx, LinearEquiv.apply_symm_apply]

/-- In a commuting square of stabilized operators with parameter component `eΛ`, the isomorphism
of cokernels induced by `e₂` sends the class of `D₂ l` to that of `D₂' (eΛ l)`: the two differ by
`D₁' (Ψ (0, l)).1`. -/
theorem quotientEquiv_mkQ_of_coprod_comp_eq
    (hΨ : (D₁'.coprod D₂' : E' × Λ' →ₗ[𝕜] F') ∘ₗ Ψ.toLinearMap =
      e₂.toLinearMap ∘ₗ (D₁.coprod D₂ : E × Λ →ₗ[𝕜] F))
    (hΨ₂ : ∀ y, (Ψ y).2 = eΛ y.2)
    (hr : (D₁ : E →ₗ[𝕜] F).range.map (e₂ : F →ₗ[𝕜] F') = (D₁' : E' →ₗ[𝕜] F').range) (l : Λ) :
    Submodule.Quotient.equiv _ _ e₂ hr ((D₁ : E →ₗ[𝕜] F).range.mkQ (D₂ l)) =
      (D₁' : E' →ₗ[𝕜] F').range.mkQ (D₂' (eΛ l)) := by
  have hl := LinearMap.congr_fun hΨ (0, l)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, coe_coe,
    coprod_apply, map_zero, zero_add, hΨ₂] at hl
  rw [Submodule.Quotient.equiv_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap, ← hl, Submodule.Quotient.eq]
  exact ⟨(Ψ (0, l)).1, by simp⟩

variable [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 Λ] [FiniteDimensional 𝕜 D₁'.ker]
  [FiniteDimensional 𝕜 Λ']

/-- **Naturality of the normalized stabilization isomorphism along exact sequences.** Let `eK`,
`eS`, `eΛ` and `eC` be isomorphisms of the kernels, of the stabilized kernels, of the stabilizing
spaces and of the cokernels of `D₁` and `D₁'`, commuting with the maps of the exact sequences
`0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁ → 0`. Then the normalized stabilization
isomorphisms intertwine the isomorphism induced by `eS` and `eΛ` with the isomorphism
`LinearMap.detLineCongrKerCoker eK eC` of determinant lines. Unlike
`ContinuousLinearMap.detLineStabilizationEquiv_congr`, the isomorphisms need not come from a
commuting square of the operators themselves: `D₁` may act between infinite-dimensional spaces
and `D₁'` be an endomorphism of a finite-dimensional space with the same kernel and cokernel. -/
theorem detLineStabilizationEquiv_congrKerCoker (eK : D₁.ker ≃ₗ[𝕜] D₁'.ker)
    (eS : (D₁.coprod D₂).ker ≃ₗ[𝕜] (D₁'.coprod D₂').ker)
    (eC : (F ⧸ D₁.range) ≃ₗ[𝕜] (F' ⧸ D₁'.range))
    (hK : ∀ u, eS (kerCoprodHom D₁ D₂ u) = kerCoprodHom D₁' D₂' (eK u))
    (hS : ∀ y, parameterProj D₁' D₂' (eS y) = eΛ (parameterProj D₁ D₂ y))
    (hC : ∀ l, parameterToCoker D₁' D₂' (eΛ l) = eC (parameterToCoker D₁ D₂ l))
    (h : Function.Surjective (D₁.coprod D₂)) (h' : Function.Surjective (D₁'.coprod D₂'))
    (t : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) :
    detLineStabilizationEquiv D₁' D₂' h'
        (TensorProduct.congr eS.detLineCongr eΛ.detLineCongr.symm.dualMap t) =
      LinearMap.detLineCongrKerCoker eK eC (detLineStabilizationEquiv D₁ D₂ h t) := by
  have hsign : (-1 : 𝕜) ^ (finrank 𝕜 (F' ⧸ D₁'.range) * finrank 𝕜 Λ') =
      (-1) ^ (finrank 𝕜 (F ⧸ D₁.range) * finrank 𝕜 Λ) := by
    rw [eC.finrank_eq, eΛ.finrank_eq]
  rw [detLineStabilizationEquiv_apply, detLineStabilizationEquiv_apply, map_smul, hsign]
  congr 1
  rw [detLineCoprodEquiv_def, detLineCoprodEquiv_def, LinearMap.detLineCongrKerCoker_def]
  exact TauCeti.detLineFourTermEquiv_congr (kerCoprodHom_injective D₁ D₂)
    (exact_kerCoprodHom_parameterProj D₁ D₂) (exact_parameterProj_parameterToCoker D₁ D₂)
    ((parameterToCoker_surjective_iff_coprod_surjective D₁ D₂).2 h)
    (kerCoprodHom_injective D₁' D₂') (exact_kerCoprodHom_parameterProj D₁' D₂')
    (exact_parameterProj_parameterToCoker D₁' D₂')
    ((parameterToCoker_surjective_iff_coprod_surjective D₁' D₂').2 h') eK eS eΛ eC
    (LinearMap.ext fun u ↦ (hK u).symm) (LinearMap.ext hS) (LinearMap.ext hC) t

/-- **Naturality of the normalized stabilization isomorphism.** Let `Ψ : E × Λ ≃ E' × Λ'` and
`e₂ : F ≃ F'` form a commuting square of the stabilized operators `D₁.coprod D₂` and
`D₁'.coprod D₂'`, with `Ψ (x, 0) = (e₁ x, 0)` and with parameter component `eΛ`. Then the
normalized stabilization isomorphisms intertwine the isomorphism induced by the restriction of
`Ψ` to the stabilized kernels and by `eΛ` with the transport `LinearMap.detLineCongr` of the
determinant lines along the square formed by `e₁` and `e₂`. -/
theorem detLineStabilizationEquiv_congr
    (hΨ : (D₁'.coprod D₂' : E' × Λ' →ₗ[𝕜] F') ∘ₗ Ψ.toLinearMap =
      e₂.toLinearMap ∘ₗ (D₁.coprod D₂ : E × Λ →ₗ[𝕜] F))
    (hΨ₁ : ∀ x, Ψ (x, 0) = (e₁ x, 0)) (hΨ₂ : ∀ y, (Ψ y).2 = eΛ y.2)
    (h : Function.Surjective (D₁.coprod D₂))
    (t : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) :
    detLineStabilizationEquiv D₁' D₂' (surjective_coprod_of_coprod_comp_eq hΨ h)
        (TensorProduct.congr (Ψ.ofSubmodules _ _
          ((D₁.coprod D₂ : E × Λ →ₗ[𝕜] F).map_ker_eq_ker_of_comp_eq Ψ.surjective e₂.injective
            hΨ)).detLineCongr eΛ.detLineCongr.symm.dualMap t) =
      (D₁ : E →ₗ[𝕜] F).detLineCongr e₁ e₂ (comp_eq_of_coprod_comp_eq hΨ hΨ₁)
        (detLineStabilizationEquiv D₁ D₂ h t) := by
  rw [LinearMap.detLineCongr_eq_detLineCongrKerCoker]
  refine detLineStabilizationEquiv_congrKerCoker _ _ _ (fun x ↦ Subtype.ext (by simp [hΨ₁]))
    (fun y ↦ by simp [hΨ₂])
    (fun l ↦ by
      rw [parameterToCoker_apply, parameterToCoker_apply]
      exact (quotientEquiv_mkQ_of_coprod_comp_eq hΨ hΨ₂ _ l).symm) h _ t

end Congr

section Adjoint

/-! ### The adjoint operator -/

open scoped InnerProduct

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {T : E →L[𝕜] F}

/-- **The determinant line of the adjoint.** For a Fredholm operator `T` between Hilbert spaces,
the kernel of the adjoint `T†` is the orthogonal complement of the range of `T`, a copy of the
cokernel of `T` (`ContinuousLinearMap.cokerEquivKerAdjoint`), and the cokernel of `T†` is a copy
of the kernel of `T` (`ContinuousLinearMap.cokerAdjointEquivKer`). The determinant line of `T†`
is therefore the dual of that of `T`: `x ⊗ ψ` pairs with `u ⊗ φ` to `φ (x) * ψ (u)`, where a vector
of `ker T†` is read in `F ⧸ range T` and a vector of `ker T` in `E ⧸ range T†` through their
classes (`ContinuousLinearMap.detLineAdjointEquivDual_tmul_tmul`). This is
`LinearMap.detLineEquivDualOfKerCoker` for these two identifications. -/
noncomputable def detLineAdjointEquivDual (hT : IsFredholm T) :
    (T† : F →ₗ[𝕜] E).detLine ≃ₗ[𝕜] Dual 𝕜 (T : E →ₗ[𝕜] F).detLine :=
  have := hT.finite_ker
  have := hT.finite_coker
  LinearMap.detLineEquivDualOfKerCoker (T.cokerEquivKerAdjoint hT.isClosed_range).symm.toLinearEquiv
    (T.cokerAdjointEquivKer hT.isClosed_range).toLinearEquiv

/-- The pairing `ContinuousLinearMap.detLineAdjointEquivDual` of the determinant lines of `T†` and
`T`. The kernel vectors of `T†` and of `T` enter through their classes in the cokernels of `T` and
of `T†` (`ContinuousLinearMap.detLineAdjointEquivDual_ιMulti_tmul_ιMulti_tmul`). -/
@[simp]
theorem detLineAdjointEquivDual_tmul_tmul (hT : IsFredholm T)
    (x : TauCeti.detLine 𝕜 (T† : F →ₗ[𝕜] E).ker)
    (ψ : Dual 𝕜 (TauCeti.detLine 𝕜 (E ⧸ (T† : F →ₗ[𝕜] E).range)))
    (u : TauCeti.detLine 𝕜 (T : E →ₗ[𝕜] F).ker)
    (φ : Dual 𝕜 (TauCeti.detLine 𝕜 (F ⧸ (T : E →ₗ[𝕜] F).range))) :
    detLineAdjointEquivDual hT (x ⊗ₜ ψ) (u ⊗ₜ φ) =
      φ (LinearEquiv.detLineCongr (T.cokerEquivKerAdjoint hT.isClosed_range).symm.toLinearEquiv x) *
        ψ (LinearEquiv.detLineCongr
          (T.cokerAdjointEquivKer hT.isClosed_range).symm.toLinearEquiv u) := by
  have := hT.finite_ker
  have := hT.finite_coker
  exact LinearMap.detLineEquivDualOfKerCoker_tmul_tmul _ _ x ψ u φ

/-- **The pairing on exterior products.** For families `y` of `dim (ker T†)` vectors of `ker T†`
and `u` of `dim (ker T)` vectors of `ker T`, `(y₁ ∧ ⋯) ⊗ ψ` pairs with `(u₁ ∧ ⋯) ⊗ φ` to the
product of the value of `φ` at the exterior product of the classes of the `yᵢ` in `F ⧸ range T`
and the value of `ψ` at the exterior product of the classes of the `uᵢ` in `E ⧸ range T†`. -/
theorem detLineAdjointEquivDual_ιMulti_tmul_ιMulti_tmul (hT : IsFredholm T)
    (y : Fin (finrank 𝕜 (T† : F →ₗ[𝕜] E).ker) → (T† : F →ₗ[𝕜] E).ker)
    (ψ : Dual 𝕜 (TauCeti.detLine 𝕜 (E ⧸ (T† : F →ₗ[𝕜] E).range)))
    (u : Fin (finrank 𝕜 (T : E →ₗ[𝕜] F).ker) → (T : E →ₗ[𝕜] F).ker)
    (φ : Dual 𝕜 (TauCeti.detLine 𝕜 (F ⧸ (T : E →ₗ[𝕜] F).range))) :
    detLineAdjointEquivDual hT (exteriorPower.ιMulti 𝕜 _ y ⊗ₜ ψ) (exteriorPower.ιMulti 𝕜 _ u ⊗ₜ φ) =
      φ (exteriorPower.ιMulti 𝕜 _ fun i ↦ Submodule.Quotient.mk (y (Fin.cast
          (T.cokerEquivKerAdjoint hT.isClosed_range).toLinearEquiv.finrank_eq i) : F)) *
        ψ (exteriorPower.ιMulti 𝕜 _ fun i ↦ Submodule.Quotient.mk (u (Fin.cast
          (T.cokerAdjointEquivKer hT.isClosed_range).toLinearEquiv.finrank_eq i) : E)) := by
  simp only [detLineAdjointEquivDual_tmul_tmul, LinearEquiv.detLineCongr_ιMulti]
  simp [Function.comp_def]

end Adjoint

end ContinuousLinearMap
