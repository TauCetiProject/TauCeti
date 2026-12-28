/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SpecialLinear.Parabolic

/-!
# Normalizers of standard parabolic subalgebras in `SL₂(ℝ)` and `SL₃(ℝ)`

* In `SL₂(ℝ)`, the normalizer of `𝔮_∅` is the group of upper triangular matrices.
* In `SL₃(ℝ)`, the normalizer of `𝔮_∅` is the group of upper triangular matrices, and those of
  `𝔮_{α₁}` and `𝔮_{α₂}` are the block upper triangular matrices of type `(2, 1)` and `(1, 2)`.
-/

public section

open LieAlgebra.SpecialLinear TauCeti.Lie Matrix
open Matrix.SpecialLinearGroup (Model realLieAlgebraLieEquiv)
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **`N(𝔮_∅)` in `SL₂(ℝ)`** is the upper triangular group. -/
example {g : SpecialLinearGroup (Fin 2) ℝ} :
    g ∈ adjointNormalizer (I := 𝓘(ℝ, Model (Fin 2) ℝ)) ((specialLinearStandardParabolic 1 ∅).comap
      (realLieAlgebraLieEquiv (Fin 2)).toLieHom).toSubmodule ↔ g 1 0 = 0 := by
  rw [mem_adjointNormalizer_specialLinearStandardParabolic_iff]
  simp [Fin.forall_fin_succ, Fin.le_def]

/-- **`N(𝔮_∅)` in `SL₃(ℝ)`** is the upper triangular group. -/
example {g : SpecialLinearGroup (Fin 3) ℝ} :
    g ∈ adjointNormalizer (I := 𝓘(ℝ, Model (Fin 3) ℝ)) ((specialLinearStandardParabolic 2 ∅).comap
      (realLieAlgebraLieEquiv (Fin 3)).toLieHom).toSubmodule ↔
        g 1 0 = 0 ∧ g 2 0 = 0 ∧ g 2 1 = 0 := by
  rw [mem_adjointNormalizer_specialLinearStandardParabolic_iff]
  simp [Fin.forall_fin_succ, Fin.le_def]

/-- **`N(𝔮_{α₁})` in `SL₃(ℝ)`** is block upper triangular of type `(2, 1)`. -/
example {g : SpecialLinearGroup (Fin 3) ℝ} :
    g ∈ adjointNormalizer (I := 𝓘(ℝ, Model (Fin 3) ℝ)) ((specialLinearStandardParabolic 2 {0}).comap
      (realLieAlgebraLieEquiv (Fin 3)).toLieHom).toSubmodule ↔ g 2 0 = 0 ∧ g 2 1 = 0 := by
  rw [mem_adjointNormalizer_specialLinearStandardParabolic_iff]
  simp [Fin.forall_fin_succ, Fin.le_def]

/-- **`N(𝔮_{α₂})` in `SL₃(ℝ)`** is block upper triangular of type `(1, 2)`. -/
example {g : SpecialLinearGroup (Fin 3) ℝ} :
    g ∈ adjointNormalizer (I := 𝓘(ℝ, Model (Fin 3) ℝ)) ((specialLinearStandardParabolic 2 {1}).comap
      (realLieAlgebraLieEquiv (Fin 3)).toLieHom).toSubmodule ↔ g 1 0 = 0 ∧ g 2 0 = 0 := by
  rw [mem_adjointNormalizer_specialLinearStandardParabolic_iff]
  simp [Fin.forall_fin_succ, Fin.le_def]

end TauCeti
