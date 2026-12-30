/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.RealOrbit
import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.ClosedOrbit

/-!
# Examples: lattice points of an orbit in a Siegel domain

* For a representation of `GLₙ` over `ℚ` and a real vector `w` whose orbit under `GLₙ(ℂ)` is closed
  and whose stabilizer in `GLₙ(ℝ)` is stable under transposition, the lattice points in
  `Σₙ(u, t) • w` with `t > 0` lie in `Q • w` for a compact `Q`, and are finite in number.
* The zero vector satisfies the hypotheses in every representation.
* The orbit has to be closed. For `GL₁` acting on `ℚ` by multiplication the orbit of `1` is the set
  of nonzero numbers, which is not closed, the stabilizer is trivial, and the Siegel domain is the
  whole group. So `Σ • 1` contains infinitely many integers.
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
  exists_isCompact_image_standardDomain_inter_subset u ht
    (isClosed_range_matrixHom_mulVec_of_isClosed_range_complex φ hw) hstab hΓ

/-- For `t > 0` the lattice points in `Σₙ(u, t) • w` are finite in number, for a vector `w` with
closed complex orbit. -/
example (u : ℝ) (ht : 0 < t)
    (hw : IsClosed (range fun g ↦
      (matrixHom φ ℂ g : Matrix (Fin m) (Fin m) ℂ) *ᵥ (Complex.ofReal ∘ w)))
    (hstab : ∀ g, (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w = w →
      (matrixHom φ ℝ (transposeMulEquiv _ g).unop : Matrix (Fin m) (Fin m) ℝ) *ᵥ w = w)
    (hΓ : Γ.FG) :
    ((fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w) '' standardDomain n u t ∩
      (fun q i ↦ (q i : ℝ)) '' (Γ : Set (Fin m → ℚ))).Finite :=
  finite_image_standardDomain_inter u ht
    (isClosed_range_matrixHom_mulVec_of_isClosed_range_complex φ hw) hstab hΓ

end Complex

/-- The finiteness theorem applies to the zero vector in every representation: its orbit is closed
and its stabilizer is stable under transposition. -/
example (φ : coordinateHopfAlgebra ℚ m →ₐc[ℚ] coordinateHopfAlgebra ℚ n) (u : ℝ)
    {Γ : Submodule ℤ (Fin m → ℚ)} (hΓ : Γ.FG) :
    ((fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ 0) '' standardDomain n u 1 ∩
      (fun q i ↦ (q i : ℝ)) '' (Γ : Set (Fin m → ℚ))).Finite :=
  finite_image_standardDomain_inter u one_pos (by simp) (by simp) hΓ

/-- For `GL₁` acting on `ℚ` by multiplication, the orbit of `1` under `GL₁(ℝ)` is not closed. -/
example : ¬ IsClosed (range fun g ↦
    (matrixHom (.id ℚ (coordinateHopfAlgebra ℚ 1)) ℝ g : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ 1) := by
  intro h
  -- The vectors `1 / (k + 1)` of the orbit converge to `0`, which is not in the orbit.
  obtain ⟨g, hg⟩ := h.mem_of_tendsto (f := fun (k : ℕ) (_ : Fin 1) ↦ 1 / ((k : ℝ) + 1))
    (tendsto_pi_nhds.2 fun _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat) <| .of_forall fun k ↦
      ⟨GeneralLinearGroup.diagonal fun _ ↦ Units.mk0 (1 / ((k : ℝ) + 1)) (by positivity), by
        ext i; simp [mulVec_diagonal]⟩
  exact one_ne_zero <| mulVec_injective_of_isUnit (Units.isUnit _) <|
    hg.trans (mulVec_zero _).symm

/-- For `GL₁` acting on `ℚ` by multiplication, the set `Σ₁(u, t) • 1` contains infinitely many
integers. So the orbit has to be closed in the finiteness theorem. -/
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
