/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Marking
public import TauCeti.Geometry.Manifold.ModelWithCorners.Small
import Mathlib.Topology.Instances.Shrink
import TauCeti.Geometry.Manifold.Complex.Diffeomorph
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Changing the target universe of a marked Riemann surface

When the reference surface is small in the requested universe, the marking gives smallness of the
target. A Lindelöf reference surface, in particular a compact one, is small in every universe by
`ModelWithCorners.small_of_lindelof`. Pulling back the target's holomorphic atlas along the inverse
shrink homeomorphism gives a biholomorphism to a target in the specified universe. Composing the
marking with this biholomorphism preserves orientation and transports marked equivalence.
It also preserves the smooth almost complex structure pulled back to the reference surface.

## Main declarations

* `TauCeti.MarkedRiemannSurface.retargetUniverse`: the same marked surface in a specified target
  universe.
* `TauCeti.MarkedRiemannSurface.retargetUniverseDiffeomorph`: the biholomorphism carrying the
  original marking to the transported one.
* `TauCeti.MarkedRiemannSurface.retargetUniverseDiffeomorph_symm_marking` says that the inverse
  biholomorphism recovers the original marking pointwise.
* `TauCeti.MarkedRiemannSurface.retargetUniverse_equivalent_iff`: retargeting preserves and
  reflects marked equivalence.
* `TauCeti.MarkedRiemannSurface.retargetUniverseQuotientEquiv` gives the equivalence of the marked
  quotients in two target universes, with formulas on representatives in both directions.
* `TauCeti.MarkedRiemannSurface.pullbackComplexStructure_retargetUniverse`: retargeting preserves
  the almost complex structure realized by the marking.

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

variable {I : ModelWithCorners ℝ E H} {S : Type uS}
  [TopologicalSpace S] [ChartedSpace H S]

section

variable [IsManifold I 1 S] {o : Manifold.Orientation I S (Fin 2)}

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

/-- The inverse target biholomorphism recovers the original marking pointwise. -/
@[simp]
theorem retargetUniverseDiffeomorph_symm_marking (X : MarkedRiemannSurface.{v} o) (x : S) :
    X.retargetUniverseDiffeomorph.{v, w}.symm ((X.retargetUniverse.{v, w}).marking x) =
      X.marking x := by
  rw [← retargetUniverseDiffeomorph_marking, Diffeomorph.symm_apply_apply]

/-- Changing both target universes preserves and reflects smooth marked equivalence. -/
@[simp]
theorem retargetUniverse_equivalent_iff (X Y : MarkedRiemannSurface.{v} o) :
    (X.retargetUniverse.{v, w}).Equivalent (Y.retargetUniverse.{v, w}) ↔ X.Equivalent Y := by
  constructor
  · intro h
    exact h.of_marking_intertwining X.retargetUniverseDiffeomorph
      Y.retargetUniverseDiffeomorph.symm X.retargetUniverseDiffeomorph_marking
      Y.retargetUniverseDiffeomorph_symm_marking
  · intro h
    exact h.of_marking_intertwining X.retargetUniverseDiffeomorph.symm
      Y.retargetUniverseDiffeomorph X.retargetUniverseDiffeomorph_symm_marking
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

end

variable [IsManifold I ∞ S] {o : Manifold.Orientation I S (Fin 2)} [Small.{w} S] in
/-- Retargeting preserves the smooth almost complex structure realized by the marking. -/
@[simp]
theorem pullbackComplexStructure_retargetUniverse (X : MarkedRiemannSurface.{v} o) :
    (X.retargetUniverse.{v, w}).pullbackComplexStructure = X.pullbackComplexStructure := by
  let f := X.retargetUniverseDiffeomorph.{v, w}
  have hmarking : (X.retargetUniverse.{v, w}).marking.toRestrictScalarsSelfModel =
      X.marking.toRestrictScalarsSelfModel.trans (f.restrictScalarsSelf ℝ) := by
    refine Diffeomorph.ext fun x ↦ ?_
    simpa only [Diffeomorph.coe_toRestrictScalarsSelfModel, Diffeomorph.coe_trans,
      Function.comp_apply, Diffeomorph.coe_restrictScalarsSelf] using
      (X.retargetUniverseDiffeomorph_marking.{v, w} x).symm
  rw [pullbackComplexStructure_def, pullbackComplexStructure_def, hmarking,
    SmoothAlmostComplexStructure.pullback_trans, f.pullback_ofComplexManifold_restrictScalarsSelf]

end TauCeti.MarkedRiemannSurface
