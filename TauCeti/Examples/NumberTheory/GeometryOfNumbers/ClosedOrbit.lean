/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Matrix.GeneralLinearGroup.RealOrbit
import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.ClosedOrbit

/-!
# Examples: lattice points of an orbit in a Siegel domain

* For a representation of `GLₙ` over `ℚ` and a real vector `w` whose orbit under `GLₙ(ℂ)` is closed
  and whose stabilizer in `GLₙ(ℝ)` is stable under transposition, the lattice points in `Σ • w` lie
  in `Q • w` for a compact `Q`, and are finite in number.
* The zero vector satisfies the hypotheses in every representation.
* The orbit has to be closed. For `GL₁` acting on `ℚ` by multiplication the orbit of `1` is the set
  of nonzero numbers, the stabilizer is trivial, and the Siegel domain is the whole group: all
  nonzero integers lie in the orbit.
-/

open Matrix Matrix.GeneralLinearGroup Set
open TauCeti TauCeti.RealSiegel TauCeti.GeneralLinear

variable {m n : ℕ}

section Complex

variable {φ : coordinateHopfAlgebra ℚ m →ₐc[ℚ] coordinateHopfAlgebra ℚ n} {w : Fin m → ℝ}
  {Γ : Submodule ℤ (Fin m → ℚ)} {t : ℝ}

/-- The weight bound for a vector with closed complex orbit. -/
example (u : ℝ) (ht : 0 < t)
    (hw : IsClosed (range fun g ↦
      (matrixHom φ ℂ g : Matrix (Fin m) (Fin m) ℂ) *ᵥ (Complex.ofReal ∘ w)))
    (hstab : ∀ g, (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w = w →
      (matrixHom φ ℝ (transposeMulEquiv _ g).unop : Matrix (Fin m) (Fin m) ℝ) *ᵥ w = w)
    (hΓ : Γ.FG) :
    ∃ Q : Set (GL (Fin n) ℝ), IsCompact Q ∧
      (fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w) '' standardDomain n u t ∩
        (fun q i ↦ (q i : ℝ)) '' (Γ : Set (Fin m → ℚ)) ⊆
          (fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w) '' Q :=
  exists_isCompact_image_standardDomain_inter_subset u ht (isClosed_range_matrixHom_mulVec φ hw)
    hstab hΓ

end Complex

/-- In every representation the zero vector has a closed orbit and a stabilizer stable under
transposition. -/
example (φ : coordinateHopfAlgebra ℚ m →ₐc[ℚ] coordinateHopfAlgebra ℚ n) (u : ℝ)
    {Γ : Submodule ℤ (Fin m → ℚ)} (hΓ : Γ.FG) :
    ((fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ 0) '' standardDomain n u 1 ∩
      (fun q i ↦ (q i : ℝ)) '' (Γ : Set (Fin m → ℚ))).Finite :=
  finite_image_standardDomain_inter u one_pos (by simp) (by simp) hΓ

/-- The orbit of `1` under `GL₁(ℝ)` is not closed, and contains infinitely many integers. -/
example (u t : ℝ) :
    ((fun g ↦ (matrixHom (.id ℚ (coordinateHopfAlgebra ℚ 1)) ℝ g : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
      1) '' standardDomain 1 u t ∩ (fun q i ↦ (q i : ℝ)) ''
        ((Submodule.span ℤ {1} : Submodule ℤ (Fin 1 → ℚ)) : Set (Fin 1 → ℚ))).Infinite := by
  refine infinite_of_injective_forall_mem (f := fun (k : ℕ) (_ : Fin 1) ↦ (k + 1 : ℝ))
    (fun k l h ↦ by simpa using congrFun h 0) fun k ↦ ⟨?_, fun _ ↦ k + 1, ?_, ?_⟩
  · rw [standardDomain_eq_univ, image_univ]
    refine ⟨GeneralLinearGroup.diagonal fun _ ↦ Units.mk0 (k + 1 : ℝ) (by positivity), ?_⟩
    ext i
    simp [mulVec_diagonal]
  · exact Submodule.mem_span_singleton.2 ⟨k + 1, by ext; simp⟩
  · ext; simp
