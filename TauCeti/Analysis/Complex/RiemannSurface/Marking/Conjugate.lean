/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Conjugate
public import TauCeti.Analysis.Complex.RiemannSurface.Marking
public import TauCeti.Geometry.Manifold.Orientation.Reversing
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Manifold.Complex.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothAmbientIsotopic.Composition
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback.Negation
import Mathlib.Tactic.TypeStar

/-!
# Orientation-reversing change of reference for marked Riemann surfaces

If `φ : S' → S` is an orientation-reversing diffeomorphism, the marking `m : S → X` gives a
marking of the conjugate surface from `S'` by `c_X ∘ m ∘ φ`, where `c_X` is the real
diffeomorphism to the conjugate surface. The two orientation reversals make the composite
orientation-preserving.
Conjugating a biholomorphism between the original targets gives a biholomorphism between the
conjugate targets, and common precomposition and postcomposition transport the smooth
ambient isotopy of markings.

## Main declarations

* `TauCeti.MarkedRiemannSurface.precompReversing` is the change of reference on representatives.
* `TauCeti.MarkedRiemannSurface.pullbackComplexStructure_precompReversing` computes the structure
  realized by the new marking as the negative of the pullback.
* `TauCeti.MarkedRiemannSurface.Equivalent.precompReversing` transports marked equivalence.
* `TauCeti.MarkedRiemannSurface.precompReversing_precompReversing_equivalent` composes two
  reversing changes on representatives up to smooth marked equivalence.
* `TauCeti.MarkedRiemannSurface.precomp_precompReversing` composes a reversing change followed by a
  preserving change on representatives.
* `TauCeti.MarkedRiemannSurface.precompReversing_precomp` composes a preserving change followed by a
  reversing change on representatives.
* `Diffeomorph.changeReferenceReversing` is the induced equivalence of marked classes.
* `Diffeomorph.changeReferenceReversing_symm` identifies its inverse with the change along `φ.symm`.
* `TauCeti.MarkedRiemannSurface.precompReversing_equivalent_precompReversing_iff` characterizes
  equivalence after a common reversing change of reference.
* `Diffeomorph.changeReferenceReversing_eq_of_smoothAmbientIsotopic` shows that smoothly ambient
  isotopic reversing diffeomorphisms induce the same equivalence of marked classes.
* `Diffeomorph.changeReferenceReversing_changeReferenceReversing` composes two reversing changes.
* `Diffeomorph.changeReference_changeReferenceReversing` and
  `Diffeomorph.changeReferenceReversing_changeReference` compose changes of opposite orientations.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §1.3.
* The representative and quotient constructions follow the mirror construction in
  `OriginalMirroredMarked.lean` by the gpt-lean-low-dimensional-topology authors, released under
  the Apache License, Version 2.0.
  [Public source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalMirroredMarked.lean)
  [License](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.MarkedRiemannSurface

open Manifold.Orientation SmoothAlmostComplexStructure

universe v

variable {E H S E' H' S' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace S] [ChartedSpace H S]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S'] [ChartedSpace H' S']
  {o : Manifold.Orientation I S (Fin 2)} {o' : Manifold.Orientation I' S' (Fin 2)}

section

variable [IsManifold I 1 S] [IsManifold I' 1 S']

/-- Precompose the marking by an orientation-reversing diffeomorphism and conjugate the target. -/
@[expose]
def precompReversing (X : MarkedRiemannSurface.{v} o) (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x) : MarkedRiemannSurface.{v} o' where
  carrier := Conjugate X.carrier
  marking := ((φ.trans X.marking.toRestrictScalarsSelfModel).trans
    (Conjugate.toConjDiffeomorph X.carrier)).ofRestrictScalarsSelfModel ℂ
  orientation_preserving x := by
    have hc := Conjugate.isOrientationReversingAt_toConjDiffeomorph (X.marking (φ x))
    -- The marking uses reindexed orientations on the scalar-restricted complex model.
    rw [← modelWithCornersSelf_complexManifoldOrientation (X := X.carrier),
      ← modelWithCornersSelf_complexManifoldOrientation (X := Conjugate X.carrier),
      isOrientationReversingAt_congrModel_left, isOrientationReversingAt_congrModel_right] at hc
    simpa only [Diffeomorph.coe_ofRestrictScalarsSelfModel, Diffeomorph.coe_trans,
      Diffeomorph.coe_toRestrictScalarsSelfModel] using
      (hc.reindex (ι' := Fin 2) (finCongr (by simp))).comp (f := ⇑X.marking ∘ ⇑φ) (x := x)
        ((X.orientation_preserving (φ x)).comp_reversing (hφ x))

/-- The new marking first applies the reference diffeomorphism, then the original marking and
then the real diffeomorphism to the conjugate target. -/
@[simp]
theorem precompReversing_marking_apply (X : MarkedRiemannSurface.{v} o) (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x) (x : S') :
    (X.precompReversing φ hφ).marking x =
      Conjugate.toConjDiffeomorph X.carrier (X.marking (φ x)) := by
  -- Reduce the topology and atlas projections together with the carrier.
  dsimp (config := { instances := true }) only [precompReversing]
  simp only [Diffeomorph.coe_ofRestrictScalarsSelfModel, Diffeomorph.coe_trans,
    Diffeomorph.coe_toRestrictScalarsSelfModel, Function.comp_apply]

end

/-- Reversing change of reference pulls back the realized structure and negates it. -/
@[simp]
theorem pullbackComplexStructure_precompReversing [IsManifold I ∞ S] [IsManifold I' ∞ S']
    (X : MarkedRiemannSurface.{v} o) (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x) :
    (X.precompReversing φ hφ).pullbackComplexStructure =
      -pullback φ X.pullbackComplexStructure := by
  simp only [pullbackComplexStructure_def]
  -- Unfold the carrier even inside the proof of smoothness for the conjugate atlas.
  delta precompReversing
  rw [Diffeomorph.toRestrictScalarsSelfModel_ofRestrictScalarsSelfModel,
    pullback_trans, pullback_trans, Conjugate.pullback_toConjDiffeomorph_ofComplexManifold,
    Diffeomorph.pullback_neg, φ.pullback_neg _]

variable [IsManifold I 1 S] [IsManifold I' 1 S']

/-- A common orientation-reversing change of reference preserves smooth marked equivalence. -/
theorem Equivalent.precompReversing {X Y : MarkedRiemannSurface.{v} o} (h : X.Equivalent Y)
    (φ : S' ≃ₘ⟮I', I⟯ S) (hφ : ∀ x, o'.IsOrientationReversingAt o φ x) :
    (X.precompReversing φ hφ).Equivalent (Y.precompReversing φ hφ) := by
  obtain ⟨f, hf⟩ := equivalent_iff.mp h
  let cX := Conjugate.toConjDiffeomorph X.carrier
  let cY := Conjugate.toConjDiffeomorph Y.carrier
  let e := cX.symm.trans ((f.restrictScalarsSelf ℝ).trans cY)
  have he : pullback e (ofComplexManifold ℂ (Conjugate Y.carrier)) =
      ofComplexManifold ℂ (Conjugate X.carrier) := by
    dsimp only [e, cY]
    rw [pullback_trans, pullback_trans, Conjugate.pullback_toConjDiffeomorph_ofComplexManifold,
      Diffeomorph.pullback_neg,
      Diffeomorph.pullback_ofComplexManifold_restrictScalarsSelf]
    exact pullback_symm_eq_of_pullback_eq Conjugate.pullback_toConjDiffeomorph_ofComplexManifold
  rw [equivalent_iff]
  -- Unfold `precompReversing` in the dependent biholomorphism type so `dsimp` can reduce
  -- the carriers and atlases together.
  delta precompReversing
  dsimp (config := { instances := true }) only
  refine ⟨e.ofComplexStructurePullback he, ?_⟩
  -- Postcompose in the scalar-restricted models used by the marked setoid.
  let c := (cY.symm.ofRestrictScalarsSelfModel ℂ).symm.ofRestrictScalarsSelfModel ℂ
  convert (hf.precomp φ.toContMDiffMap).postcomp c using 1 <;>
    ext x <;>
    simp only [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, Diffeomorph.coe_trans,
      Function.comp_apply, Diffeomorph.coe_restrictScalars, Diffeomorph.coe_restrictScalarsSelf,
      Diffeomorph.coe_ofComplexStructurePullback, e, c, cX, cY,
      Diffeomorph.symm_apply_apply, Diffeomorph.coe_toRestrictScalarsSelfModel,
      Diffeomorph.coe_ofRestrictScalarsSelfModel, Diffeomorph.coe_ofRestrictScalarsSelfModel_symm,
      Diffeomorph.symm_symm]

private def changeReferenceReversingMap (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x) :
    Quotient (setoid.{v} o) → Quotient (setoid.{v} o') :=
  Quotient.map (fun X ↦ X.precompReversing φ hφ) (by
    intro X Y h
    exact setoid_r_iff.mpr ((setoid_r_iff.mp h).precompReversing φ hφ))

variable {E'' H'' S'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace S''] [ChartedSpace H'' S''] [IsManifold I'' 1 S'']
  {o'' : Manifold.Orientation I'' S'' (Fin 2)}

/-- Two reversing changes of reference produce a marked surface equivalent to the preserving
change along the composite. -/
theorem precompReversing_precompReversing_equivalent (X : MarkedRiemannSurface.{v} o)
    (φ : S' ≃ₘ⟮I', I⟯ S) (ψ : S'' ≃ₘ⟮I'', I'⟯ S')
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x)
    (hψ : ∀ x, o''.IsOrientationReversingAt o' ψ x) :
    ((X.precompReversing φ hφ).precompReversing ψ hψ).Equivalent
      (X.precomp (ψ.trans φ) (by
        simpa only [Diffeomorph.coe_trans] using fun x ↦ (hφ (ψ x)).comp (hψ x))) := by
  -- The composite of the two conjugations is a biholomorphism from the original target.
  let c := Conjugate.toConjDiffeomorph X.carrier
  let c' := Conjugate.toConjDiffeomorph (Conjugate X.carrier)
  have hcc : pullback (c.trans c') (ofComplexManifold ℂ (Conjugate (Conjugate X.carrier))) =
      ofComplexManifold ℂ X.carrier := by
    simp only [c, c', pullback_trans, Conjugate.pullback_toConjDiffeomorph_ofComplexManifold,
      Diffeomorph.pullback_neg, SmoothAlmostComplexStructure.neg_neg]
  apply Equivalent.symm
  refine equivalent_iff.mpr ⟨(c.trans c').ofComplexStructurePullback hcc, ?_⟩
  convert SmoothAmbientIsotopic.refl
    ((X.precompReversing φ hφ).precompReversing ψ hψ).marking.toContMDiffMap using 1
  exact ContMDiffMap.ext fun x ↦ by
    simp only [Diffeomorph.coe_coe, precomp_marking, precompReversing_marking_apply]
    -- Reduce the carrier, topology and atlas projections so the twice-conjugated markings
    -- can be compared pointwise in the same target.
    dsimp (config := { instances := true }) only [precomp, precompReversing]
    simp only [Diffeomorph.coe_trans, Function.comp_apply,
      Diffeomorph.coe_restrictScalars, Diffeomorph.coe_ofComplexStructurePullback,
      c, c']

/-- The class of two reversing precompositions equals the class of the preserving
precomposition along their composite. -/
@[simp]
theorem mk_precompReversing_precompReversing (X : MarkedRiemannSurface.{v} o)
    (φ : S' ≃ₘ⟮I', I⟯ S) (ψ : S'' ≃ₘ⟮I'', I'⟯ S')
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x)
    (hψ : ∀ x, o''.IsOrientationReversingAt o' ψ x) :
    Quotient.mk (setoid o'') ((X.precompReversing φ hφ).precompReversing ψ hψ) =
      Quotient.mk (setoid o'') (X.precomp (ψ.trans φ) (by
        simpa only [Diffeomorph.coe_trans] using fun x ↦ (hφ (ψ x)).comp (hψ x))) :=
  Quotient.sound (setoid_r_iff.mpr (X.precompReversing_precompReversing_equivalent φ ψ hφ hψ))

private theorem changeReferenceReversingMap_comp
    (φ : S' ≃ₘ⟮I', I⟯ S) (ψ : S'' ≃ₘ⟮I'', I'⟯ S')
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x)
    (hψ : ∀ x, o''.IsOrientationReversingAt o' ψ x)
    (q : Quotient (setoid.{v} o)) :
    changeReferenceReversingMap ψ hψ (changeReferenceReversingMap φ hφ q) =
      (ψ.trans φ).changeReference (by
        simpa only [Diffeomorph.coe_trans] using fun x ↦ (hφ (ψ x)).comp (hψ x)) q :=
  Quotient.inductionOn q fun X ↦ by
    simp only [changeReferenceReversingMap, Quotient.map_mk, Diffeomorph.changeReference_mk,
      mk_precompReversing_precompReversing]

/-- An orientation-reversing reference diffeomorphism gives an equivalence of marked classes by
precomposing markings and conjugating their targets. -/
def _root_.Diffeomorph.changeReferenceReversing (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x) :
    Quotient (setoid.{v} o) ≃ Quotient (setoid.{v} o') :=
  let hφ_symm : ∀ x, o.IsOrientationReversingAt o' φ.symm x :=
    fun x ↦ (hφ (φ.symm x)).diffeomorph_symm (by simp)
  { toFun := changeReferenceReversingMap φ hφ
    invFun := changeReferenceReversingMap φ.symm hφ_symm
    left_inv := fun q ↦ by
      simp only [changeReferenceReversingMap_comp, Diffeomorph.symm_trans_self,
        Diffeomorph.changeReference_refl, Equiv.refl_apply]
    right_inv := fun q ↦ by
      simp only [changeReferenceReversingMap_comp, Diffeomorph.self_trans_symm,
        Diffeomorph.changeReference_refl, Equiv.refl_apply] }

/-- On representatives, reversing change of reference takes the class of the marking obtained
by precomposition and conjugation. -/
@[simp]
theorem _root_.Diffeomorph.changeReferenceReversing_mk (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x) (X : MarkedRiemannSurface.{v} o) :
    φ.changeReferenceReversing hφ (Quotient.mk (setoid o) X) =
      Quotient.mk (setoid o') (X.precompReversing φ hφ) := by
  -- Reduce the forward map of the equivalence so the quotient constructor rule applies.
  change changeReferenceReversingMap φ hφ (Quotient.mk (setoid o) X) = _
  rw [changeReferenceReversingMap, Quotient.map_mk]

/-- The inverse equivalence changes reference along the inverse diffeomorphism. -/
@[simp]
theorem _root_.Diffeomorph.changeReferenceReversing_symm (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x) :
    (Diffeomorph.changeReferenceReversing.{v} φ hφ).symm =
      φ.symm.changeReferenceReversing (fun x ↦ (hφ (φ.symm x)).diffeomorph_symm (by simp)) :=
  Equiv.ext fun _ ↦ rfl

/-- A common reversing change of reference preserves and reflects smooth marked equivalence. -/
@[simp]
theorem precompReversing_equivalent_precompReversing_iff (X Y : MarkedRiemannSurface.{v} o)
    (φ : S' ≃ₘ⟮I', I⟯ S) (hφ : ∀ x, o'.IsOrientationReversingAt o φ x) :
    (X.precompReversing φ hφ).Equivalent (Y.precompReversing φ hφ) ↔ X.Equivalent Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.precompReversing φ hφ⟩
  apply setoid_r_iff.mp (Quotient.exact _)
  apply (φ.changeReferenceReversing hφ).injective
  simpa only [Diffeomorph.changeReferenceReversing_mk] using Quotient.sound (setoid_r_iff.mpr h)

/-- Smoothly ambient isotopic reversing reference diffeomorphisms induce the same equivalence
of marked classes. -/
theorem _root_.Diffeomorph.changeReferenceReversing_eq_of_smoothAmbientIsotopic
    (φ ψ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x) (hψ : ∀ x, o'.IsOrientationReversingAt o ψ x)
    (h : SmoothAmbientIsotopic φ.toContMDiffMap ψ.toContMDiffMap) :
    Diffeomorph.changeReferenceReversing.{v} φ hφ = ψ.changeReferenceReversing hψ :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun X ↦ by
    rw [Diffeomorph.changeReferenceReversing_mk, Diffeomorph.changeReferenceReversing_mk]
    apply Quotient.sound
    refine setoid_r_iff.mpr (equivalent_iff.mpr
      ⟨Diffeomorph.refl 𝓘(ℂ, ℂ) (Conjugate X.carrier) ∞, ?_⟩)
    -- Reduce the carrier, topology and atlas projections to express both markings in the
    -- conjugate target before simplifying the identity biholomorphism.
    dsimp (config := { instances := true }) only [precompReversing]
    simpa only [Diffeomorph.restrictScalars_refl, Diffeomorph.trans_refl,
      Diffeomorph.ofRestrictScalarsSelfModel_trans, Diffeomorph.trans_assoc,
      ← Diffeomorph.toContMDiffMap_trans] using
      h.postcomp (X.marking.toRestrictScalarsSelfModel.trans
        ((Conjugate.toConjDiffeomorph X.carrier).ofRestrictScalarsSelfModel ℂ))

/-- Two reversing changes of reference give the preserving change along the composite. -/
@[simp]
theorem _root_.Diffeomorph.changeReferenceReversing_changeReferenceReversing
    (φ : S' ≃ₘ⟮I', I⟯ S) (ψ : S'' ≃ₘ⟮I'', I'⟯ S')
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x)
    (hψ : ∀ x, o''.IsOrientationReversingAt o' ψ x)
    (q : Quotient (setoid.{v} o)) :
    ψ.changeReferenceReversing hψ (φ.changeReferenceReversing hφ q) =
      (ψ.trans φ).changeReference (by
        simpa only [Diffeomorph.coe_trans] using fun x ↦ (hφ (ψ x)).comp (hψ x)) q :=
  changeReferenceReversingMap_comp φ ψ hφ hψ q

/-- A preserving change after a reversing change gives the reversing precomposition along
the composite on representatives. -/
@[simp]
theorem precomp_precompReversing (X : MarkedRiemannSurface.{v} o)
    (φ : S' ≃ₘ⟮I', I⟯ S) (ψ : S'' ≃ₘ⟮I'', I'⟯ S')
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x)
    (hψ : ∀ x, o''.IsOrientationPreservingAt o' ψ x) :
    (X.precompReversing φ hφ).precomp ψ hψ =
      X.precompReversing (ψ.trans φ) (by
        simpa only [Diffeomorph.coe_trans] using fun x ↦ (hφ (ψ x)).comp_preserving (hψ x)) := by
  -- Expose the topology and atlas of the common conjugate carrier before reassociating markings.
  delta precomp precompReversing
  simp (config := { instances := true }) only [Diffeomorph.ofRestrictScalarsSelfModel_trans,
    Diffeomorph.trans_assoc]

/-- A reversing change after a preserving change gives the reversing precomposition along
the composite on representatives. -/
@[simp]
theorem precompReversing_precomp (X : MarkedRiemannSurface.{v} o)
    (φ : S' ≃ₘ⟮I', I⟯ S) (ψ : S'' ≃ₘ⟮I'', I'⟯ S')
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x)
    (hψ : ∀ x, o''.IsOrientationReversingAt o' ψ x) :
    (X.precomp φ hφ).precompReversing ψ hψ =
      X.precompReversing (ψ.trans φ) (by
        simpa only [Diffeomorph.coe_trans] using fun x ↦ (hφ (ψ x)).comp_reversing (hψ x)) := by
  -- Expose the projections of `X.precomp φ hφ` so that conjugation uses the carrier, topology
  -- and atlas of `X` on both sides.
  delta precomp precompReversing
  simp (config := { instances := true }) only [Diffeomorph.toRestrictScalarsSelfModel_trans,
    Diffeomorph.trans_assoc]

/-- A preserving change after a reversing change gives the reversing change along the composite. -/
@[simp]
theorem _root_.Diffeomorph.changeReference_changeReferenceReversing
    (φ : S' ≃ₘ⟮I', I⟯ S) (ψ : S'' ≃ₘ⟮I'', I'⟯ S')
    (hφ : ∀ x, o'.IsOrientationReversingAt o φ x)
    (hψ : ∀ x, o''.IsOrientationPreservingAt o' ψ x)
    (q : Quotient (setoid.{v} o)) :
    ψ.changeReference hψ (φ.changeReferenceReversing hφ q) =
      (ψ.trans φ).changeReferenceReversing (by
        simpa only [Diffeomorph.coe_trans] using fun x ↦ (hφ (ψ x)).comp_preserving (hψ x)) q :=
  Quotient.inductionOn q fun X ↦ by
    simp only [Diffeomorph.changeReferenceReversing_mk, Diffeomorph.changeReference_mk,
      precomp_precompReversing]

/-- A reversing change after a preserving change gives the reversing change along the composite. -/
@[simp]
theorem _root_.Diffeomorph.changeReferenceReversing_changeReference
    (φ : S' ≃ₘ⟮I', I⟯ S) (ψ : S'' ≃ₘ⟮I'', I'⟯ S')
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x)
    (hψ : ∀ x, o''.IsOrientationReversingAt o' ψ x)
    (q : Quotient (setoid.{v} o)) :
    ψ.changeReferenceReversing hψ (φ.changeReference hφ q) =
      (ψ.trans φ).changeReferenceReversing (by
        simpa only [Diffeomorph.coe_trans] using fun x ↦ (hφ (ψ x)).comp_reversing (hψ x)) q :=
  Quotient.inductionOn q fun X ↦ by
    simp only [Diffeomorph.changeReference_mk, Diffeomorph.changeReferenceReversing_mk,
      precompReversing_precomp]

end TauCeti.MarkedRiemannSurface
