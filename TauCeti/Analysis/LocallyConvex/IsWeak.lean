/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Seminorms and continuous functionals of a weak topology

Let `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` be a pairing and let `E` carry the weak topology `σ(E, F)` of `B`, in
the sense of Mathlib's class `LinearMap.IsWeak`. This file shows that this topology is given by the
seminorms `x ↦ ‖B x y‖` for `y : F` (`LinearMap.IsWeak.withSeminorms`), so that it is locally
convex, and that its continuous linear functionals are exactly the `x ↦ B x y`
(`LinearMap.IsWeak.eval_surjective`, the weak representation theorem). By the seminorm
description, a set is bounded for `σ(E, F)` exactly when each `x ↦ ‖B x y‖` is bounded above on
it (`LinearMap.IsWeak.isVonNBounded_iff`).

Mathlib proves the first two facts for the type synonym `WeakBilin B`
(`LinearMap.weakBilin_withSeminorms` and `LinearMap.dualEmbedding_surjective`), and the proofs here
follow theirs; the boundedness criterion has no Mathlib counterpart. Stating them under
`LinearMap.IsWeak` makes them apply to every space whose topology is a weak topology, such as
`WeakBilin B` with `WeakBilin.pairing B`, `WeakSpace 𝕜 E` and `WeakDual 𝕜 E`, without passing
through the definitional equality between such a synonym and its underlying type.
-/

public section

open Topology

namespace LinearMap.IsWeak

section NormedField

variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F]
  [Module 𝕜 F] [TopologicalSpace E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [hB : B.IsWeak]

include hB in
/-- A weak topology is given by the seminorms `x ↦ ‖B x y‖`, `y : F`. -/
theorem withSeminorms : WithSeminorms B.toSeminormFamily := by
  let e : F ≃ (Σ _ : F, Unit) := .symm <| .sigmaUnique _ _
  -- Replace the topology of `E` by the topology induced by `B`, which it equals.
  obtain ⟨rfl⟩ := hB
  let : TopologicalSpace E := .induced (B · ·) Pi.topologicalSpace
  exact withSeminorms_induced (withSeminorms_pi (fun _ ↦ norm_withSeminorms 𝕜 𝕜))
    (LinearMap.ltoFun 𝕜 F 𝕜 𝕜 ∘ₗ B) |>.congr_equiv e

end NormedField

section NontriviallyNormedField

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [hB : B.IsWeak]

@[simp]
theorem eval_apply (y : F) (x : E) : IsWeak.eval B y x = B x y := (rfl)

include hB in
/-- A set is bounded for a weak topology `σ(E, F)` if and only if each functional `x ↦ B x y`
is bounded on it. -/
theorem isVonNBounded_iff {s : Set E} :
    Bornology.IsVonNBounded 𝕜 s ↔ ∀ y : F, BddAbove ((fun x ↦ ‖B x y‖) '' s) :=
  (withSeminorms B).isVonNBounded_iff_seminorm_bddAbove

/-- **The weak representation theorem.** Every continuous linear functional for a weak topology
`σ(E, F)` is `x ↦ B x y` for some `y : F`. -/
theorem eval_surjective : Function.Surjective (IsWeak.eval B) := by
  intro f
  -- Forget the continuity of `f` into the linear map `g`, so that the topology of `E` can be
  -- rewritten to the topology induced by `B` in the continuity statement alone.
  obtain ⟨g, hgf, hg⟩ : ∃ g : E →ₗ[𝕜] 𝕜, g = f ∧ Continuous g := ⟨f, rfl, f.continuous⟩
  rw [hB.eq_induced] at hg
  have : g ∈ Submodule.span 𝕜 (ContinuousLinearMap.coeLM 𝕜 ∘ₗ IsWeak.eval B).range := by
    simpa [coe_range, mem_span_iff_continuous, continuous_iff_le_induced, ← induced_to_pi] using!
      hg.le_induced
  obtain ⟨y, hy⟩ := by simpa using this
  exact ⟨y, ContinuousLinearMap.coe_injective (hy.trans hgf)⟩

end NontriviallyNormedField

end LinearMap.IsWeak
