/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Family
public import TauCeti.Geometry.Manifold.Morse.Bott.NormalSubbundle
public import TauCeti.Topology.VectorBundle.Orientation.TwistedHomology.Basic
import TauCeti.Topology.VectorBundle.Orientation.BettiNumber

/-!
# Orientation coefficients for Morse–Bott families

For a critical piece with negative normal frames indexed by a finite type `κ`,
`TauCeti.IsMorseBottFamily.negativeNormalOrientationSystem` uses the orientation labels
`Fin (Fintype.card κ)`. The universe of the coefficient system thus does not depend on
the universe of the frame labels. For `κ = Fin r` we identify the orientation labels with
`Fin r` and show that lifting the frame labels preserves the rank of twisted homology.
-/

public section

noncomputable section

open Bundle Module
open TauCeti.LocalCoefficientSystem TauCeti.VectorBundleOrientationCover
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.IsMorseBottFamily

variable {E : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

variable (h : IsMorseBottFamily i f)
  (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)

/-- The orientation local system of the negative normal bundle of a critical piece.
The frames indexed by `κ j` give the bundle its model fibre `κ j → ℝ`. Its orientations are
indexed by `Fin (Fintype.card (κ j))`, independently of the universe of the frame labels. -/
abbrev negativeNormalOrientationSystem
    {κ : ι → Type*} [∀ j, Fintype (κ j)]
    (hV : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, HasLocalSubbundleFrames (P j) (κ j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric))
    (K : Type v) [Ring K] (j : ι) :
    LocalCoefficientSystem.{v, u, max u v} K (TopCat.of (S j)) :=
  letI := (i j).normalSpaceFiberBundle hn (hdim j)
  letI := (i j).normalSpaceVectorBundle hn (hdim j)
  letI := subbundleTopology (P j) (F' := κ j → ℝ)
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  letI := (hV j).fiberBundle
  haveI := (hV j).vectorBundle
  signLocalSystem (κ j → ℝ)
    (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
      (g j).toRiemannianMetric s) K
    ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm)

variable {r : ι → ℕ}
  (hV : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, HasLocalSubbundleFrames (P j) (Fin (r j))
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric))

/-- For frames labelled by `Fin (r j)`, the orientation system uses the same labels for
orientations, since `Fin (Fintype.card (Fin (r j)))` has length `r j`. -/
theorem negativeNormalOrientationSystem_fin (R : Type v) [Ring R] (j : ι) :
    let _ := (i j).normalSpaceFiberBundle hn (hdim j)
    let _ := (i j).normalSpaceVectorBundle hn (hdim j)
    let _ := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
    let _ := (hV j).fiberBundle
    let _ := (hV j).vectorBundle
    h.negativeNormalOrientationSystem hn hdim g hV R j =
      signLocalSystem (Fin (r j) → ℝ)
        (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) R (finrank_fintype_fun_eq_card ℝ).symm := by
  intro _ _ _ _ _
  exact signLocalSystem_fin_congr _ _

/-- Lifting the frame labels to another universe preserves the rank of the twisted homology
of each piece. The identity on the negative normal spaces is continuous in both models. -/
theorem finrank_twistedHomology_negativeNormalOrientationSystem_uLift
    (R : Type v) [Ring R] (j : ι) (k : ℕ) :
    finrank R (twistedHomology.{v, u, max u v} (h.negativeNormalOrientationSystem hn hdim g
      (fun j ↦ (hV j).of_equiv (Equiv.ulift.{w}.symm : Fin (r j) ≃ ULift (Fin (r j)))) R j) k) =
      finrank R (twistedHomology.{v, u, max u v}
        (h.negativeNormalOrientationSystem hn hdim g hV R j) k) := by
  let _ := (i j).normalSpaceFiberBundle hn (hdim j)
  let _ := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ := (hV j).fiberBundle
  have := (hV j).vectorBundle
  have hV' := (hV j).of_equiv (Equiv.ulift.{w}.symm : Fin (r j) ≃ ULift (Fin (r j)))
  let _ := subbundleTopology (P j) (F' := ULift.{w} (Fin (r j)) → ℝ)
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ := hV'.fiberBundle
  have := hV'.vectorBundle
  rw [h.negativeNormalOrientationSystem_fin hn hdim g hV R j]
  exact finrank_twistedHomology_signLocalSystem_uLift (K := R)
    ((subbundleTotalSpaceModelHomeomorph (P j) (ULift.{w} (Fin (r j)) → ℝ) (Fin (r j) → ℝ)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
        (g j).toRiemannianMetric)).continuous.congr
      fun v ↦ subbundleTotalSpaceModelHomeomorph_apply _ _ _ _ v) k

end TauCeti.IsMorseBottFamily
