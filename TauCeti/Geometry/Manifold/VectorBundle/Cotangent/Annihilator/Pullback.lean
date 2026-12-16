/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Annihilator
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Pulling annihilating covectors back along local diffeomorphisms

Let `f : M → N` be a local diffeomorphism at `x`, and let `D` and `D'` be distributions on `M`
and `N` with `D x = (df_x)⁻¹ (D' (f x))`. Composing with `df_x` identifies the annihilator
`D'⁰_(f x)` with `D⁰_x` (`IsLocalDiffeomorphAt.annihilatorPullback`): a covector vanishing on
`D' (f x)` pulls back to one vanishing on `D x`, and as `df_x` is invertible every covector
vanishing on `D x` arises this way.

For an open subset `U ⊆ M` this applies to the inclusion of `U`; its inverse is the
identification of the annihilators of the restriction of `D` to `U` with those of `D`
(`TauCeti.CotangentBundle.annihilatorOpensEquiv`). Pulling coorientations back along local
diffeomorphisms transports fibre orientations along these identifications
(`IsLocalDiffeomorph.pullbackCoorientation`).

## Main definitions

* `IsLocalDiffeomorphAt.annihilatorPullback`: the identification `D'⁰_(f x) ≃ D⁰_x`,
  `p ↦ p ∘ df_x`, for `f` a local diffeomorphism at `x`.
-/

public section

noncomputable section

open Bundle TauCeti TauCeti.CotangentBundle
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {D : Π x : M, Submodule 𝕜 (TangentSpace I x)} {D' : Π y : N, Submodule 𝕜 (TangentSpace J y)}
  {f : M → N}

namespace IsLocalDiffeomorphAt

/-- **Pulling annihilating covectors back along a local diffeomorphism.** If `f` is a local
diffeomorphism at `x` and `D x` is the preimage of `D' (f x)` under its differential, composing
with `df_x` identifies the annihilator of `D'` at `f x` with the annihilator of `D` at `x`. -/
def annihilatorPullback {n : WithTop ℕ∞} {x : M} (hf : IsLocalDiffeomorphAt I J n f x)
    (hn : n ≠ 0) (hD : (D' (f x)).comap (mfderiv I J f x).toLinearMap = D x) :
    annihilatorSpace J D' (f x) ≃ₗ[𝕜] annihilatorSpace I D x where
  toFun p := ⟨(p : TangentSpace J (f x) →L[𝕜] 𝕜) ∘L mfderiv I J f x, by
    rw [mem_annihilatorSpace_iff, ← hD]
    exact fun v hv ↦ mem_annihilatorSpace_iff.1 p.property _ hv⟩
  invFun q := ⟨(q : TangentSpace I x →L[𝕜] 𝕜) ∘L
      (hf.mfderivToContinuousLinearEquiv hn).symm.toContinuousLinearMap, by
    rw [mem_annihilatorSpace_iff]
    refine fun w hw ↦ mem_annihilatorSpace_iff.1 q.property _ ?_
    rw [← hD, Submodule.mem_comap]
    convert hw using 1
    exact hf.mfderiv_mfderivToContinuousLinearEquiv_symm_apply hn w⟩
  map_add' p q := Subtype.ext (ContinuousLinearMap.add_comp _ _ _)
  map_smul' c p := Subtype.ext (ContinuousLinearMap.smul_comp _ _ _)
  left_inv p := Subtype.ext <| ContinuousLinearMap.ext fun w ↦ by simp
  right_inv q := Subtype.ext <| ContinuousLinearMap.ext fun v ↦ by simp

/-- The pulled-back covector is the original covector composed with the differential. -/
@[simp]
theorem coe_annihilatorPullback_apply {n : WithTop ℕ∞} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) (hn : n ≠ 0)
    (hD : (D' (f x)).comap (mfderiv I J f x).toLinearMap = D x)
    (p : annihilatorSpace J D' (f x)) :
    (hf.annihilatorPullback hn hD p : TangentSpace I x →L[𝕜] 𝕜) =
      (p : TangentSpace J (f x) →L[𝕜] 𝕜) ∘L mfderiv I J f x :=
  (rfl)

/-- The inverse identification composes a covector with the inverse of the differential. -/
@[simp]
theorem coe_annihilatorPullback_symm_apply {n : WithTop ℕ∞} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) (hn : n ≠ 0)
    (hD : (D' (f x)).comap (mfderiv I J f x).toLinearMap = D x)
    (q : annihilatorSpace I D x) :
    ((hf.annihilatorPullback hn hD).symm q : TangentSpace J (f x) →L[𝕜] 𝕜) =
      (q : TangentSpace I x →L[𝕜] 𝕜) ∘L
        (hf.mfderivToContinuousLinearEquiv hn).symm.toContinuousLinearMap :=
  (rfl)

end IsLocalDiffeomorphAt
