/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Marking
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.Topology.Instances.Shrink
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Changing the target universe of a marked Riemann surface

When the reference surface is small in the requested universe, the marking gives smallness of the
target. A Lindelöf reference surface, in particular a compact one, is small in every universe by
its countable chart cover. Pulling back the target's holomorphic atlas along the inverse shrink
homeomorphism gives a biholomorphism to a target in the specified universe. Composing the marking
with this biholomorphism preserves orientation and transports witnesses of marked equivalence.

## Main declarations

* `TauCeti.MarkedRiemannSurface.small_reference_of_lindelof` supplies local smallness for
  retargeting with a Lindelöf reference surface.
* `TauCeti.MarkedRiemannSurface.retargetUniverse`: the same marked surface in a specified target
  universe.
* `TauCeti.MarkedRiemannSurface.retargetUniverseDiffeomorph`: the biholomorphism carrying the
  original marking to the transported one.
* `TauCeti.MarkedRiemannSurface.retargetUniverse_equivalent_iff`: retargeting preserves and
  reflects marked equivalence.
* `TauCeti.MarkedRiemannSurface.retargetUniverseQuotientEquiv` gives the equivalence of the marked
  quotients in two target universes, with formulas on representatives in both directions.

## References

* The retargeting construction follows `retargetUniverse` in
  [`MarkedTargetUniverse.lean`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/MarkedTargetUniverse.lean#L62)
  from lean-low-dimensional-topology, distributed under the
  [Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.MarkedRiemannSurface

universe v w uE uH uS

variable {E : Type uE} {H : Type uH}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]

/-- A Lindelöf reference surface modeled on a finite-dimensional real vector space is small
in any universe. This supplies the local smallness instances for retargeting compact surfaces. -/
theorem small_reference_of_lindelof (I : ModelWithCorners ℝ E H) (S : Type uS)
    [TopologicalSpace S] [ChartedSpace H S] [LindelofSpace S] : Small.{w} S := by
  have : Small.{w} E := Module.Finite.small.{w} ℝ E
  have : Small.{w} H := small_of_injective I.injective
  exact ChartedSpace.small_of_lindelof H S

variable {I : ModelWithCorners ℝ E H} {S : Type uS}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Manifold.Orientation I S (Fin 2)}

section Retarget

variable [Small.{w} S]

/-- Construct the transported marking and its comparison map using the same pullback atlas. -/
private def retargetUniverseWithDiffeomorph (X : MarkedRiemannSurface.{v} o) :
    Σ Y : MarkedRiemannSurface.{w} o,
      X.carrier ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Y.carrier := by
  letI : Small.{w} X.carrier := small_of_injective X.marking.symm.injective
  let p : Shrink.{w} X.carrier ≃ₜ X.carrier := (Shrink.homeomorph X.carrier).symm
  letI : ChartedSpace ℂ (Shrink.{w} X.carrier) := p.pullbackChartedSpace
  letI : IsManifold 𝓘(ℂ, ℂ) 1 (Shrink.{w} X.carrier) :=
    p.pullback_isManifold 𝓘(ℂ, ℂ) 1
  let f := (p.pullbackDiffeomorph 𝓘(ℂ, ℂ) ∞).symm
  refine ⟨{ carrier := Shrink.{w} X.carrier
            marking := X.marking.trans (f.restrictScalars ℝ)
            orientation_preserving := fun x ↦ ?_ }, f⟩
  have hf : Manifold.Orientation.IsOrientationPreservingAt
      (𝓘(ℂ, ℂ).complexManifoldOrientation X.carrier)
      (𝓘(ℂ, ℂ).complexManifoldOrientation (Shrink.{w} X.carrier)) f (X.marking x) := by
    -- Read the complex orientations in the real self-model used by the biholomorphism lemma.
    rw [← Manifold.Orientation.isOrientationPreservingAt_congrModel_left
        (modelWithCornersSelf_restrictScalars ℝ),
      ← Manifold.Orientation.isOrientationPreservingAt_congrModel_right
        (modelWithCornersSelf_restrictScalars ℝ),
      modelWithCornersSelf_complexManifoldOrientation,
      modelWithCornersSelf_complexManifoldOrientation]
    exact f.isOrientationPreservingAt_complexManifoldOrientation ∞ _
  simpa only [Diffeomorph.coe_trans, Diffeomorph.coe_restrictScalars] using
    (hf.reindex (finCongr (by simp))).comp (X.orientation_preserving x)

/-- Transport the holomorphic atlas and marking to a target in the specified universe. -/
def retargetUniverse (X : MarkedRiemannSurface.{v} o) : MarkedRiemannSurface.{w} o :=
  (retargetUniverseWithDiffeomorph X).1

/-- The shrink homeomorphism from the original target to the transported target, as a
biholomorphism of the two holomorphic atlases. -/
def retargetUniverseDiffeomorph (X : MarkedRiemannSurface.{v} o) :
    X.carrier ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (X.retargetUniverse.{v, w}).carrier :=
  (retargetUniverseWithDiffeomorph X).2

/-- The target biholomorphism carries the original marking to the transported marking pointwise. -/
@[simp]
theorem retargetUniverseDiffeomorph_marking (X : MarkedRiemannSurface.{v} o) (x : S) :
    X.retargetUniverseDiffeomorph.{v, w} (X.marking x) = (X.retargetUniverse.{v, w}).marking x := by
  -- Expose the marking projection of the shared construction as a composite.
  change _ = (X.marking.trans (X.retargetUniverseDiffeomorph.{v, w}.restrictScalars ℝ)) x
  simp only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_restrictScalars]

/-- Changing both target universes preserves and reflects smooth marked equivalence. -/
@[simp]
theorem retargetUniverse_equivalent_iff (X Y : MarkedRiemannSurface.{v} o) :
    (X.retargetUniverse.{v, w}).Equivalent (Y.retargetUniverse.{v, w}) ↔ X.Equivalent Y := by
  constructor
  · intro h
    exact h.of_marking_intertwining X.retargetUniverseDiffeomorph
      Y.retargetUniverseDiffeomorph.symm X.retargetUniverseDiffeomorph_marking
      (fun x ↦ by
        simp only [← retargetUniverseDiffeomorph_marking, Diffeomorph.symm_apply_apply])
  · intro h
    exact h.of_marking_intertwining X.retargetUniverseDiffeomorph.symm
      Y.retargetUniverseDiffeomorph
      (fun x ↦ by
        simp only [← retargetUniverseDiffeomorph_marking, Diffeomorph.symm_apply_apply])
      Y.retargetUniverseDiffeomorph_marking

end Retarget

variable [Small.{v} S] [Small.{w} S]

/-- Retargeting back to the original universe recovers the original marked quotient class. -/
@[simp]
theorem mk_retargetUniverse_retargetUniverse (X : MarkedRiemannSurface.{v} o) :
    Quotient.mk (setoid.{v} o) ((X.retargetUniverse.{v, w}).retargetUniverse.{w, v}) =
      Quotient.mk (setoid.{v} o) X := by
  let Y := X.retargetUniverse.{v, w}
  have h : X.Equivalent (Y.retargetUniverse.{w, v}) :=
    (equivalent_refl Y).of_marking_intertwining X.retargetUniverseDiffeomorph
      Y.retargetUniverseDiffeomorph.{w, v} X.retargetUniverseDiffeomorph_marking
      Y.retargetUniverseDiffeomorph_marking.{w, v}
  exact Quotient.sound (setoid_r_iff.mpr h.symm)

/-- Retargeting in opposite directions gives mutually inverse maps on the marked quotients. -/
def retargetUniverseQuotientEquiv (o : Manifold.Orientation I S (Fin 2)) :
    Quotient (setoid.{v} o) ≃ Quotient (setoid.{w} o) where
  toFun := Quotient.map (retargetUniverse.{v, w}) fun {_ _} h ↦
    setoid_r_iff.mpr ((retargetUniverse_equivalent_iff.{v, w} _ _).mpr (setoid_r_iff.mp h))
  invFun := Quotient.map (retargetUniverse.{w, v}) fun {_ _} h ↦
    setoid_r_iff.mpr ((retargetUniverse_equivalent_iff.{w, v} _ _).mpr (setoid_r_iff.mp h))
  left_inv q := Quotient.inductionOn q mk_retargetUniverse_retargetUniverse.{v, w}
  right_inv q := Quotient.inductionOn q mk_retargetUniverse_retargetUniverse.{w, v}

/-- The quotient equivalence acts on representatives by retargeting their marking. -/
@[simp]
theorem retargetUniverseQuotientEquiv_mk (X : MarkedRiemannSurface.{v} o) :
    retargetUniverseQuotientEquiv.{v, w} o (Quotient.mk (setoid.{v} o) X) =
      Quotient.mk (setoid.{w} o) (X.retargetUniverse.{v, w}) := by
  simp only [retargetUniverseQuotientEquiv, Equiv.coe_fn_mk, Quotient.map_mk]

/-- The inverse quotient equivalence retargets in the opposite direction. -/
theorem retargetUniverseQuotientEquiv_symm (o : Manifold.Orientation I S (Fin 2)) :
    (retargetUniverseQuotientEquiv.{v, w} o).symm = retargetUniverseQuotientEquiv.{w, v} o := by
  unfold retargetUniverseQuotientEquiv
  rfl

/-- On representatives, the inverse quotient equivalence retargets to the original universe. -/
@[simp]
theorem retargetUniverseQuotientEquiv_symm_mk (Y : MarkedRiemannSurface.{w} o) :
    (retargetUniverseQuotientEquiv.{v, w} o).symm (Quotient.mk (setoid.{w} o) Y) =
      Quotient.mk (setoid.{v} o) (Y.retargetUniverse.{w, v}) := by
  rw [retargetUniverseQuotientEquiv_symm, retargetUniverseQuotientEquiv_mk]

end TauCeti.MarkedRiemannSurface
