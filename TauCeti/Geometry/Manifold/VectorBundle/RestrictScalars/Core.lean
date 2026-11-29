/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars

/-!
# Real smooth vector bundles from complex transition maps

A complex vector-bundle core on a real manifold with real-smooth transition functions induces
a real smooth vector bundle on the same fibres and atlas. The transition maps of the real
bundle are obtained by restricting scalars of the given complex-linear operators.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace VectorBundleCore

variable {E H M F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  (Z : VectorBundleCore ℂ M F ι)

/-- The real scalar action on a fibre of a complex core is the action on the model fibre. -/
abbrev moduleFiberReal (x : M) : Module ℝ (Z.Fiber x) :=
  inferInstanceAs (Module ℝ F)

attribute [local instance] moduleFiberReal

local instance scalarTowerFiberReal (x : M) : IsScalarTower ℝ ℂ (Z.Fiber x) :=
  inferInstanceAs (IsScalarTower ℝ ℂ F)

/-- The underlying real vector bundle of a complex core on its original fibres and atlas. -/
theorem vectorBundleReal : VectorBundle ℝ F Z.Fiber :=
  VectorBundle.restrictScalars ℝ ℂ F Z.Fiber

attribute [local instance] vectorBundleReal

/-- If the complex transition maps of a bundle core are real `C^n`, its native vector bundle
with scalars restricted to `ℝ` is a `C^n` vector bundle. -/
theorem contMDiffVectorBundle_real_of_contMDiffOn_coordChange {n : ℕ∞ω}
    (hZ : ∀ i j, ContMDiffOn I 𝓘(ℝ, F →L[ℂ] F) n (Z.coordChange i j)
      (Z.baseSet i ∩ Z.baseSet j)) :
    ContMDiffVectorBundle n F Z.Fiber I := by
  constructor
  rintro - - ⟨i, rfl⟩ ⟨j, rfl⟩
  let L := ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ
  refine (L.contMDiff.comp_contMDiffOn (hZ i j)).congr fun x hx ↦ ?_
  let : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  let : MemTrivializationAtlas (Z.localTriv j) := ⟨⟨j, rfl⟩⟩
  change ((Z.localTriv i).coordChangeL ℝ (Z.localTriv j) x : F →L[ℝ] F) = _
  have hreal := (Trivialization.restrictScalars_coordChangeL ℝ ℂ
    (Z.localTriv i) (Z.localTriv j) (b := x)).symm
  rw [hreal]
  ext v
  exact Z.localTriv_coordChange_eq i j hx v

end VectorBundleCore
