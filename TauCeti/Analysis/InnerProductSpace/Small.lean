/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.Shrink
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry

/-!
# Small Hilbert spaces

Every `w`-small Hilbert space has a linearly isometric copy in `Type w`, even when the scalar
field lives in a larger universe (`TauCeti.exists_linearIsometryEquiv_of_small`). This applies
to `ℓ²(ι, 𝕜)` for any `w`-small index type `ι` and `RCLike` field `𝕜`
(`TauCeti.exists_linearIsometryEquiv_lp_of_small`).

Composing the equivalence onto a complete `w`-small subspace with the inclusion realizes
the subspace as the range of a linear isometry from a Hilbert space in `Type w`
(`Submodule.exists_linearIsometry_range_eq`). This applies, for example, to cyclic subspaces
of representations.
-/

public section

universe w v

namespace TauCeti

/-- A `w`-small Hilbert space over an `RCLike` field has a linearly isometric copy in `Type w`. -/
theorem exists_linearIsometryEquiv_of_small (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Small.{w} E] :
    ∃ (F : Type w) (_ : NormedAddCommGroup F) (_ : InnerProductSpace 𝕜 F) (_ : CompleteSpace F),
      Nonempty (F ≃ₗᵢ[𝕜] E) := by
  -- Both the norm on Shrink and Shrink.linearEquiv use (equivShrink E).symm,
  -- so the equivalence preserves the norm by definition.
  let e : Shrink.{w} E ≃ₗᵢ[𝕜] E := ⟨Shrink.linearEquiv 𝕜 E, fun _ ↦ rfl⟩
  exact ⟨_, inferInstance, InnerProductSpace.ofLinearIsometry e.toLinearIsometry,
    e.toIsometryEquiv.completeSpace, ⟨e⟩⟩

open scoped lp

/-- For any `RCLike` field `𝕜` and `w`-small index type `ι`, there is a Hilbert space over `𝕜`
in `Type w` linearly isometric to `ℓ²(ι, 𝕜)`. -/
theorem exists_linearIsometryEquiv_lp_of_small (𝕜 ι : Type*) [RCLike 𝕜] [Small.{w} ι] :
    ∃ (E : Type w) (_ : NormedAddCommGroup E) (_ : InnerProductSpace 𝕜 E) (_ : CompleteSpace E),
      Nonempty (E ≃ₗᵢ[𝕜] ℓ²(ι, 𝕜)) := by
  have : Small.{w} 𝕜 := Module.Finite.small.{w} ℝ 𝕜
  have : Small.{w} (ℓ²(ι, 𝕜)) := small_of_injective DFunLike.coe_injective
  exact exists_linearIsometryEquiv_of_small 𝕜 ℓ²(ι, 𝕜)

end TauCeti

/-- A complete subspace `W` with `w`-small underlying set is the range of a linear isometry
from a Hilbert space in `Type w`, even when the scalar field lives in a larger universe. -/
theorem Submodule.exists_linearIsometry_range_eq {𝕜 : Type v} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (W : Submodule 𝕜 E) [CompleteSpace W]
    [Small.{w} (W : Set E)] :
    ∃ (K : Type w) (_ : NormedAddCommGroup K) (_ : InnerProductSpace 𝕜 K) (_ : CompleteSpace K)
      (V : K →ₗᵢ[𝕜] E), Set.range V = W := by
  -- The subtypes of `W` as a submodule and of `W` as a set are the same type.
  have : Small.{w} W := ‹Small.{w} (W : Set E)›
  obtain ⟨K, _, _, _, ⟨e⟩⟩ := TauCeti.exists_linearIsometryEquiv_of_small.{w} 𝕜 W
  exact ⟨K, inferInstance, inferInstance, inferInstance, W.subtypeₗᵢ.comp e.toLinearIsometry,
    by simp [Set.range_comp, e.surjective.range_eq]⟩
