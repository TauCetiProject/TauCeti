/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.FirstIntegral.Rational
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Rational first integrals of a pencil of lines and of concentric circles

Checks for `TauCeti.IsRationalFirstIntegral` in the real projective plane.

* The lines through `[1 : 0 : 0]`, with that point removed, are the leaves `{[x : c : 1]}`, for
  `c ∈ ℝ`, and `{[x : 1 : 0]}`. The function `y / z` is a rational first integral. The function
  `x / z` is not, because it is not constant on the leaf `{[x : 0 : 1]}`. The function `z / z` is
  constant on every leaf, but it is excluded since it is constant.
* The annulus `{[x : y : 1] : 1 ≤ x² + y² < 4}`, which contains one of its two boundary circles, is
  partitioned into the circles `x² + y² = c`. The function `(x² + y²) / z²` is a rational first
  integral.
-/

public section

open MvPolynomial Set TauCeti
open scoped LinearAlgebra.Projectivization

namespace TauCeti.Examples.RationalFirstIntegral

noncomputable section

/-- The point `[x : y : 1]` of the real projective plane. -/
def affinePoint (x y : ℝ) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ ![x, y, 1] fun h ↦ one_ne_zero (congrFun h 2)

/-- The point `[x : 1 : 0]` of the real projective plane. -/
def pointAtInfinity (x : ℝ) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ ![x, 1, 0] fun h ↦ one_ne_zero (congrFun h 1)

/-- The lines through `[1 : 0 : 0]` with that point removed. -/
def pencil : Set (Set (ℙ ℝ (Fin 3 → ℝ))) :=
  insert (range pointAtInfinity) (range fun c ↦ range fun x ↦ affinePoint x c)

/-- The complement of the point `[1 : 0 : 0]`. -/
def puncturedPlane : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {Projectivization.mk ℝ ![1, 0, 0] fun h ↦ one_ne_zero (congrFun h 0)}ᶜ

theorem affinePoint_mem_puncturedPlane (x y : ℝ) : affinePoint x y ∈ puncturedPlane := by
  simp only [puncturedPlane, affinePoint, mem_compl_iff, mem_singleton_iff,
    Projectivization.mk_eq_mk_iff', not_exists]
  exact fun a h ↦ by simpa using congrFun h 2

theorem affinePoint_mem_nonvanishing_X (x y : ℝ) :
    affinePoint x y ∈ (X 2 : MvPolynomial (Fin 3) ℝ).projectiveNonvanishing :=
  (mk_mem_projectiveNonvanishing_iff (isHomogeneous_X ℝ 2) _).2 (by simp)

/-- The lines of the pencil cover the punctured plane. -/
theorem sUnion_pencil : ⋃₀ pencil = puncturedPlane := by
  refine Subset.antisymm (sUnion_subset ?_) fun p hp ↦ ?_
  · rintro _ (rfl | ⟨c, rfl⟩)
    · rintro _ ⟨x, rfl⟩
      simp only [puncturedPlane, pointAtInfinity, mem_compl_iff, mem_singleton_iff,
        Projectivization.mk_eq_mk_iff', not_exists]
      exact fun a h ↦ by simpa using congrFun h 1
    · rintro _ ⟨x, rfl⟩
      exact affinePoint_mem_puncturedPlane x c
  · induction p using Projectivization.ind with | h v hv =>
    by_cases h2 : v 2 = 0
    · by_cases h1 : v 1 = 0
      · refine absurd ((Projectivization.mk_eq_mk_iff' ℝ _ _ hv _).2 ⟨v 0, ?_⟩) hp
        ext i
        fin_cases i <;> simp [h1, h2]
      · refine ⟨_, .inl rfl, v 0 / v 1, (Projectivization.mk_eq_mk_iff' ℝ _ _ _ hv).2
          ⟨(v 1)⁻¹, ?_⟩⟩
        ext i
        fin_cases i <;> simp [h1, h2, div_eq_inv_mul]
    · refine ⟨_, .inr ⟨v 1 / v 2, rfl⟩, v 0 / v 2, (Projectivization.mk_eq_mk_iff' ℝ _ _ _ hv).2
        ⟨(v 2)⁻¹, ?_⟩⟩
      ext i
      fin_cases i <;> simp [h2, div_eq_inv_mul]

/-- The ratio of two coordinates at `[x : y : 1]`. -/
theorem projectiveRatio_X_affinePoint (i : Fin 3) (x y : ℝ) :
    projectiveRatio (X i) (X 2) (affinePoint x y) = ![x, y, 1] i := by
  rw [affinePoint, projectiveRatio_mk (isHomogeneous_X ℝ i) (isHomogeneous_X ℝ 2)]
  simp

/-- `y / z` is a rational first integral of the pencil of lines through `[1 : 0 : 0]`. -/
example : IsRationalFirstIntegral pencil puncturedPlane (X 1) (X 2) where
  exists_isHomogeneous := ⟨1, isHomogeneous_X ℝ 1, isHomogeneous_X ℝ 2⟩
  ne_zero := X_ne_zero 2
  isFirstIntegral := by
    rw [isFirstIntegral_leafRel_iff]
    rintro L (rfl | ⟨c, rfl⟩)
    · rintro _ ⟨⟨-, h⟩, x, rfl⟩
      exact absurd h (by simp [pointAtInfinity, mk_mem_projectiveNonvanishing_iff
        (isHomogeneous_X ℝ (2 : Fin 3))])
    · rintro _ ⟨-, x, rfl⟩ _ ⟨-, y, rfl⟩
      simp [projectiveRatio_X_affinePoint]
  not_exists_forall_eq := by
    rintro ⟨c, hc⟩
    have h (y : ℝ) : y = c := by
      simpa [projectiveRatio_X_affinePoint] using
        hc _ ⟨affinePoint_mem_puncturedPlane 0 y, affinePoint_mem_nonvanishing_X 0 y⟩
    exact zero_ne_one ((h 0).trans (h 1).symm)

/-- `x / z` is not a first integral of the pencil: it takes the values `0` and `1` on the leaf
`{[x : 0 : 1]}`. -/
example : ¬ IsFirstIntegral (leafRel pencil)
    (puncturedPlane ∩ (X 2 : MvPolynomial (Fin 3) ℝ).projectiveNonvanishing)
    (projectiveRatio (X 0) (X 2)) := fun h ↦ by
  have h1 := isFirstIntegral_leafRel_iff.1 h (range fun x ↦ affinePoint x 0)
    (.inr ⟨0, rfl⟩)
    _ ⟨⟨affinePoint_mem_puncturedPlane 0 0, affinePoint_mem_nonvanishing_X 0 0⟩, 0, rfl⟩
    _ ⟨⟨affinePoint_mem_puncturedPlane 1 0, affinePoint_mem_nonvanishing_X 1 0⟩, 1, rfl⟩
  simp [projectiveRatio_X_affinePoint] at h1

/-- The constant `z / z` is not a rational first integral. -/
example : ¬ IsRationalFirstIntegral pencil puncturedPlane (X 2) (X 2) := fun h ↦
  h.not_exists_forall_eq ⟨1, fun x hx ↦ by
    rw [projectiveRatio_def,
      div_self ((mem_projectiveNonvanishing_iff (isHomogeneous_X ℝ 2)).1 hx.2)]⟩

/-- The circle `x² + y² = c` in the affine plane `z = 1`. -/
def circleLeaf (c : ℝ) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ∃ x y, x ^ 2 + y ^ 2 = c ∧ affinePoint x y = p}

/-- `(x² + y²) / z²` is a rational first integral of the partition of the half-open annulus
`{1 ≤ x² + y² < 4}` into circles. -/
example : IsRationalFirstIntegral (circleLeaf '' Ico 1 4) (⋃₀ (circleLeaf '' Ico 1 4))
    (X 0 ^ 2 + X 1 ^ 2) (X 2 ^ 2) := by
  have hP : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 :=
    (isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)
  have hQ : (X 2 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := isHomogeneous_X_pow 2 2
  have hval (x y : ℝ) :
      projectiveRatio (X 0 ^ 2 + X 1 ^ 2) (X 2 ^ 2) (affinePoint x y) = x ^ 2 + y ^ 2 := by
    rw [affinePoint, projectiveRatio_mk hP hQ]
    simp
  refine ⟨⟨2, hP, hQ⟩, pow_ne_zero 2 (X_ne_zero 2), ?_, ?_⟩
  · rw [isFirstIntegral_leafRel_iff]
    rintro _ ⟨c, -, rfl⟩ _ ⟨-, x, y, hxy, rfl⟩ _ ⟨-, x', y', hxy', rfl⟩
    rw [hval, hval, hxy, hxy']
  · rintro ⟨c, hc⟩
    have h (x : ℝ) (hx : x ^ 2 ∈ Ico (1 : ℝ) 4) : x ^ 2 = c := by
      have h1 := hc (affinePoint x 0) ⟨⟨_, ⟨x ^ 2, hx, rfl⟩, x, 0, by simp, rfl⟩,
        (mk_mem_projectiveNonvanishing_iff hQ _).2 (by simp)⟩
      simpa [hval] using h1
    have h1 := h 1 (by norm_num)
    have h2 := h (3 / 2) (by norm_num)
    norm_num [← h1] at h2

end

end TauCeti.Examples.RationalFirstIntegral
