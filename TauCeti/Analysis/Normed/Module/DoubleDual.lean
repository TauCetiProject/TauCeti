/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The weak topology and the canonical bidual map

The canonical map from a seminormed space with its weak topology to its weak-star bidual is
inducing: the weak topology is the topology pulled back from the weak-star bidual. This holds
without assuming that the seminorm separates points.

When the scalar field is proper, a norm-bounded set has weakly compact closure if the
weak-star closure of its bidual image lies in the range of the canonical map. This extends Mathlib's
`NormedSpace.isCompact_closure_of_isBounded` to seminormed spaces, using the inducing property
to transfer Banach–Alaoglu compactness back to the weak topology.
In particular, in a reflexive seminormed space over a proper field, where the canonical map is
surjective, every norm-bounded set has weakly compact closure
(`TauCeti.isCompact_closure_toWeakSpace_of_isBounded`).

The canonical image of a Banach space is closed in its bidual
(`NormedSpace.isClosed_range_inclusionInDoubleDual`). Over `RCLike` scalars the canonical map of
a normed space is injective, so its continuous dual is finite-dimensional exactly when the space
is (`NormedSpace.finiteDimensional_strongDual_iff`). Finally, a continuous linear map into the
bidual with all its values in the canonical image lifts to a continuous linear map into the space
(`ContinuousLinearMap.liftDoubleDual`).
-/

public section

open Bornology Set Topology

namespace NormedSpace

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The canonical bidual map induces the weak topology from the weak-star topology,
including when the seminorm on the source does not separate points. -/
theorem isInducing_inclusionInDoubleDualWeak :
    IsInducing (inclusionInDoubleDualWeak 𝕜 E) where
  -- Both topologies are induced by evaluation against the continuous dual.
  eq_induced := Eq.symm induced_compose

/-- An element of the bidual lies in the canonical image of `E` iff it does when viewed in the
weak-star bidual. -/
theorem toWeakDual_mem_range_inclusionInDoubleDualWeak_iff
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    StrongDual.toWeakDual Φ ∈ range (inclusionInDoubleDualWeak 𝕜 E) ↔
      Φ ∈ range (inclusionInDoubleDual 𝕜 E) := by
  simp only [mem_range, inclusionInDoubleDualWeak_apply, EmbeddingLike.apply_eq_iff_eq,
    (toWeakSpace 𝕜 E).symm.surjective.exists]

variable [ProperSpace 𝕜]

/-- A norm-bounded set in a seminormed space has weakly compact closure if the weak-star
closure of its canonical bidual image lies in the range of the canonical map. -/
theorem isCompact_closure_weakSpace_of_isBounded (s : Set (WeakSpace 𝕜 E))
    (hs : IsBounded ((toWeakSpace 𝕜 E) ⁻¹' s))
    (hrange : closure (inclusionInDoubleDualWeak 𝕜 E '' s) ⊆
      range (inclusionInDoubleDualWeak 𝕜 E)) :
    IsCompact (closure s) := by
  rw [(isInducing_inclusionInDoubleDualWeak 𝕜 E).closure_eq_preimage_closure_image]
  apply (isInducing_inclusionInDoubleDualWeak 𝕜 E).isCompact_preimage' _ hrange
  -- The bundled Lipschitz bound on the bidual map exceeds the default elaboration budget
  -- for these seminormed hypotheses. A direct ball bound avoids that instance comparison.
  apply WeakDual.isCompact_of_bounded_of_closed _ isClosed_closure
  apply WeakDual.isBounded_closure
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hs
  refine (WeakDual.isBounded_closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) r).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_preimage, inclusionInDoubleDualWeak_apply, StrongDual.toStrongDual_toWeakDual,
    mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 E))]
  exact (double_dual_bound 𝕜 E _).trans (hr _ (by simpa using hx))

end NormedSpace

namespace TauCeti

open NormedSpace

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- In a reflexive seminormed space over a proper nontrivially normed field, every norm-bounded
set has weakly compact closure. -/
theorem isCompact_closure_toWeakSpace_of_isBounded
    (hE : Function.Surjective (inclusionInDoubleDual 𝕜 E)) {s : Set E} (hs : IsBounded s) :
    IsCompact (closure (toWeakSpace 𝕜 E '' s)) := by
  apply NormedSpace.isCompact_closure_weakSpace_of_isBounded 𝕜 E
  · simpa only [preimage_image_eq _ (toWeakSpace 𝕜 E).injective] using hs
  · intro φ _
    obtain ⟨x, hx⟩ := hE (WeakDual.toStrongDual φ)
    refine ⟨toWeakSpace 𝕜 E x, ?_⟩
    apply WeakDual.toStrongDual.injective
    simpa only [inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
      StrongDual.toStrongDual_toWeakDual] using hx

end TauCeti

namespace NormedSpace

variable (𝕜 E : Type*) [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- The canonical image of a complete seminormed space in its bidual is closed: it is complete,
since the canonical embedding is isometric. -/
theorem isClosed_range_inclusionInDoubleDual : IsClosed (range (inclusionInDoubleDual 𝕜 E)) :=
  -- `inclusionInDoubleDualLi` is `inclusionInDoubleDual` bundled as a linear isometry
  (inclusionInDoubleDualLi 𝕜 (E := E)).isometry.isUniformInducing.isComplete_range.isClosed

end NormedSpace

namespace NormedSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Over `RCLike` scalars, the continuous dual of a normed space is finite-dimensional exactly
when the space is: a normed space embeds injectively in its bidual. -/
theorem finiteDimensional_strongDual_iff :
    FiniteDimensional 𝕜 (StrongDual 𝕜 E) ↔ FiniteDimensional 𝕜 E :=
  ⟨fun _ ↦
    have : FiniteDimensional 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) := inferInstance
    -- `inclusionInDoubleDualLi` is `inclusionInDoubleDual` bundled as a linear isometry
    .of_injective (inclusionInDoubleDualLi 𝕜 (E := E)).toLinearMap
      (inclusionInDoubleDualLi 𝕜 (E := E)).injective, fun _ ↦ inferInstance⟩

end NormedSpace

namespace ContinuousLinearMap

open NormedSpace

variable {𝕜 E V : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace V] [AddCommGroup V] [Module 𝕜 V]
  (L : V →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
  (hL : ∀ v, L v ∈ Set.range (inclusionInDoubleDual 𝕜 E))

/-- A continuous linear map `L : V → E**` with all its values in the canonical image of `E` lifts
to the continuous linear map `L.liftDoubleDual hL : V →L[𝕜] E` with
`inclusionInDoubleDual 𝕜 E (L.liftDoubleDual hL v) = L v`. It is continuous because the canonical
embedding is isometric. -/
noncomputable def liftDoubleDual : V →L[𝕜] E where
  toLinearMap := LinearMap.codRestrictOfInjective (L : V →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
    (inclusionInDoubleDual 𝕜 E : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
    -- `inclusionInDoubleDualLi` is `inclusionInDoubleDual` bundled as a linear isometry
    (inclusionInDoubleDualLi 𝕜 (E := E)).injective hL
  cont := (inclusionInDoubleDualLi 𝕜 (E := E)).isometry.isEmbedding.isInducing.continuous_iff.2 <|
    L.continuous.congr fun v ↦ (LinearMap.codRestrictOfInjective_comp_apply
      (L : V →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
      (inclusionInDoubleDual 𝕜 E : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) _ hL v).symm

/-- The canonical image of the lift `L.liftDoubleDual hL v` is `L v`. -/
@[simp]
theorem inclusionInDoubleDual_liftDoubleDual (v : V) :
    inclusionInDoubleDual 𝕜 E (L.liftDoubleDual hL v) = L v :=
  LinearMap.codRestrictOfInjective_comp_apply (L : V →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
    (inclusionInDoubleDual 𝕜 E : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) _ hL v

/-- The lift `L.liftDoubleDual hL v` is the unique `x` with canonical image `L v`. -/
theorem liftDoubleDual_apply_eq_iff (v : V) (x : E) :
    L.liftDoubleDual hL v = x ↔ inclusionInDoubleDual 𝕜 E x = L v := by
  rw [← inclusionInDoubleDual_liftDoubleDual L hL v]
  -- `inclusionInDoubleDualLi` is `inclusionInDoubleDual` bundled as a linear isometry
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ ((inclusionInDoubleDualLi 𝕜 (E := E)).injective h).symm⟩

/-- The lift `L.liftDoubleDual hL v` has the norm of `L v`, since the canonical embedding into the
bidual is isometric. -/
@[simp]
theorem norm_liftDoubleDual_apply (v : V) : ‖L.liftDoubleDual hL v‖ = ‖L v‖ := by
  rw [← inclusionInDoubleDual_liftDoubleDual L hL v]
  -- `inclusionInDoubleDualLi` is `inclusionInDoubleDual` bundled as a linear isometry
  exact ((inclusionInDoubleDualLi 𝕜).norm_map _).symm

end ContinuousLinearMap
