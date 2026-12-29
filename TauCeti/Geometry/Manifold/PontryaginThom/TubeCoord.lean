/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.PontryaginThom.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Smoothness of the normal coordinate of a tube

Let `τ : S × V → M` be an injective map, for instance a tube around a submanifold `S` of `M`. Its
normal coordinate `TauCeti.tubeCoord τ` sends `τ (x, v)` to `v`. Where `τ` is a `C^n` local
diffeomorphism, the normal coordinate is `C^n`, and its derivative along the tube is the projection
of `T_x S × V` to `V`.

## Main results

* `TauCeti.contMDiffAt_tubeCoord`, `TauCeti.contMDiffOn_tubeCoord`: the normal coordinate is `C^n`.
* `TauCeti.mvfderiv_tubeCoord_mfderiv_apply`: its derivative along the tube.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H S : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace S] [ChartedSpace H S]
  {F G M : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} [TopologicalSpace M] [ChartedSpace G M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {n : ℕ∞ω} {τ : S × V → M} {q : S × V}

/-- The normal coordinate of an injective tube `τ` is `C^n` at `τ q` if `τ` is a `C^n` local
diffeomorphism at `q`. -/
theorem contMDiffAt_tubeCoord (hτ : IsLocalDiffeomorphAt (I.prod 𝓘(𝕜, V)) J n τ q)
    (hinj : Injective τ) : ContMDiffAt J 𝓘(𝕜, V) n (tubeCoord τ) (τ q) :=
  (hτ.contMDiffAt_comp_iff le_rfl).1 <| contMDiffAt_snd.congr_of_eventuallyEq <|
    .of_forall fun p ↦ tubeCoord_apply hinj p.1 p.2

/-- The normal coordinate of a tube that is a `C^n` local diffeomorphism is `C^n` on the tube. -/
theorem contMDiffOn_tubeCoord (hτ : IsLocalDiffeomorph (I.prod 𝓘(𝕜, V)) J n τ)
    (hinj : Injective τ) : ContMDiffOn J 𝓘(𝕜, V) n (tubeCoord τ) (range τ) := by
  rintro _ ⟨q, rfl⟩
  exact (contMDiffAt_tubeCoord (hτ q) hinj).contMDiffWithinAt

/-- The derivative of the normal coordinate along the tube is the projection to the fibre. -/
theorem mvfderiv_tubeCoord_mfderiv_apply (hτ : IsLocalDiffeomorphAt (I.prod 𝓘(𝕜, V)) J n τ q)
    (hinj : Injective τ) (hn : n ≠ 0) (w : TangentSpace (I.prod 𝓘(𝕜, V)) q) :
    mvfderiv J (tubeCoord τ) (τ q) (mfderiv (I.prod 𝓘(𝕜, V)) J τ q w) = w.2 := by
  have hcomp : tubeCoord τ ∘ τ = Prod.snd := funext fun p ↦ tubeCoord_apply hinj p.1 p.2
  rw [← ContinuousLinearMap.comp_apply, ← hτ.mvfderiv_comp hn, hcomp,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mfderiv_snd_apply]
  exact NormedSpace.fromTangentSpace_apply _ _

end TauCeti
