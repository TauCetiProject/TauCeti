/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Marking
import Mathlib.Topology.Instances.Shrink
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothAmbientIsotopic.Composition

/-!
# Changing the target universe of a marked Riemann surface

The marking makes the target homeomorphic to the reference surface. When the reference surface is
Lindelöf, in particular when it is compact, a countable holomorphic chart cover makes the target
small in any universe. Pulling back its holomorphic atlas along the inverse shrink homeomorphism
gives a biholomorphism to a target in the specified universe. Composing the marking with this
biholomorphism preserves orientation and transports witnesses of marked equivalence.

## Main declarations

* `TauCeti.MarkedRiemannSurface.retargetUniverse`: the same marked surface in a specified target
  universe.
* `TauCeti.MarkedRiemannSurface.retargetUniverseDiffeomorph`: the biholomorphism carrying the
  original marking to the transported one.
* `TauCeti.MarkedRiemannSurface.retargetUniverse_equivalent_iff`: retargeting preserves and
  reflects marked equivalence.
* `TauCeti.MarkedRiemannSurface.retargetUniverseQuotientEquiv`: the equivalence of the marked
  quotients in two target universes.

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

variable {E : Type uE} {H : Type uH} {S : Type uS}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Manifold.Orientation I S (Fin 2)}

variable [LindelofSpace S]

/-- Construct the transported marking and its comparison map using the same pullback atlas. -/
private def retargetUniverseWithDiffeomorph (X : MarkedRiemannSurface.{v} o) :
    Σ Y : MarkedRiemannSurface.{w} o,
      X.carrier ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Y.carrier := by
  let m := X.marking.toHomeomorph
  letI : LindelofSpace X.carrier := LindelofSpace.of_continuous_surjective
    m.continuous m.surjective
  letI : Small.{w} X.carrier := ChartedSpace.small_of_lindelof.{w} ℂ X.carrier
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

omit [LindelofSpace S] in
/-- Exact transport of the markings lets a witnessing biholomorphism and isotopy be transported
to new targets. -/
private theorem equivalent_of_marking_intertwining
    {X Y : MarkedRiemannSurface.{v} o} {X' Y' : MarkedRiemannSurface.{w} o}
    (e : X'.carrier ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ X.carrier)
    (d : Y.carrier ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Y'.carrier)
    (he : ∀ x, e (X'.marking x) = X.marking x) (hd : ∀ x, d (Y.marking x) = Y'.marking x)
    (h : X.Equivalent Y) : X'.Equivalent Y' := by
  obtain ⟨f, hf⟩ := equivalent_iff.mp h
  refine equivalent_iff.mpr ⟨(e.trans f).trans d, ?_⟩
  have hX : X'.marking.trans (e.restrictScalars ℝ) = X.marking := by
    apply Diffeomorph.ext
    simpa only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_restrictScalars]
      using he
  have hY : Y.marking.trans (d.restrictScalars ℝ) = Y'.marking := by
    apply Diffeomorph.ext
    simpa only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_restrictScalars]
      using hd
  rw [Diffeomorph.restrictScalars_trans, Diffeomorph.restrictScalars_trans,
    ← Diffeomorph.trans_assoc, ← Diffeomorph.trans_assoc, hX, ← hY,
    Diffeomorph.toContMDiffMap_trans, Diffeomorph.toContMDiffMap_trans]
  exact hf.postcomp (d.restrictScalars ℝ)

/-- Changing both target universes preserves and reflects smooth marked equivalence. -/
@[simp]
theorem retargetUniverse_equivalent_iff (X Y : MarkedRiemannSurface.{v} o) :
    (X.retargetUniverse.{v, w}).Equivalent (Y.retargetUniverse.{v, w}) ↔ X.Equivalent Y := by
  constructor
  · exact equivalent_of_marking_intertwining (X.retargetUniverseDiffeomorph.{v, w})
      (Y.retargetUniverseDiffeomorph.{v, w}).symm (X.retargetUniverseDiffeomorph_marking.{v, w})
      (fun x ↦ by
        simp only [← retargetUniverseDiffeomorph_marking, Diffeomorph.symm_apply_apply])
  · exact equivalent_of_marking_intertwining (X.retargetUniverseDiffeomorph.{v, w}).symm
      (Y.retargetUniverseDiffeomorph.{v, w})
      (fun x ↦ by
        simp only [← retargetUniverseDiffeomorph_marking, Diffeomorph.symm_apply_apply])
      (Y.retargetUniverseDiffeomorph_marking.{v, w})

/-- Returning to the original universe gives an equivalent marking by composing the two target
biholomorphisms. -/
private theorem equivalent_retargetUniverse_retargetUniverse (X : MarkedRiemannSurface.{v} o) :
    X.Equivalent ((X.retargetUniverse.{v, w}).retargetUniverse.{w, v}) := by
  let e := (X.retargetUniverseDiffeomorph.{v, w}).trans
    (X.retargetUniverse.{v, w}).retargetUniverseDiffeomorph.{w, v}
  have he : X.marking.trans (e.restrictScalars ℝ) =
      ((X.retargetUniverse.{v, w}).retargetUniverse.{w, v}).marking := by
    apply Diffeomorph.ext
    intro x
    simp only [e, Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_restrictScalars,
      retargetUniverseDiffeomorph_marking]
  refine equivalent_iff.mpr ⟨e, ?_⟩
  rw [he]

/-- Retargeting in opposite directions gives mutually inverse maps on the marked quotients. -/
def retargetUniverseQuotientEquiv (o : Manifold.Orientation I S (Fin 2)) :
    Quotient (setoid.{v} o) ≃ Quotient (setoid.{w} o) where
  toFun := Quotient.map (retargetUniverse.{v, w}) fun {_ _} h ↦
    setoid_r_iff.mpr ((retargetUniverse_equivalent_iff.{v, w} _ _).mpr (setoid_r_iff.mp h))
  invFun := Quotient.map (retargetUniverse.{w, v}) fun {_ _} h ↦
    setoid_r_iff.mpr ((retargetUniverse_equivalent_iff.{w, v} _ _).mpr (setoid_r_iff.mp h))
  left_inv q := Quotient.inductionOn q fun X ↦ Quotient.sound <|
    setoid_r_iff.mpr (equivalent_retargetUniverse_retargetUniverse.{v, w} X).symm
  right_inv q := Quotient.inductionOn q fun X ↦ Quotient.sound <|
    setoid_r_iff.mpr (equivalent_retargetUniverse_retargetUniverse.{w, v} X).symm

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

end TauCeti.MarkedRiemannSurface
