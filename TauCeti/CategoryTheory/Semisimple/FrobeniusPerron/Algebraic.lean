/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Algebraic conjugates of Frobenius–Perron dimensions

The rational minimal polynomial of a Frobenius–Perron character value divides the
characteristic polynomial of left multiplication on the split Grothendieck ring.
For a class with nonnegative simple coordinates, the Perron radius bounds the
norm of every complex root of that minimal polynomial. This applies to the class
of each object and to the sum of the simple classes times their duals.
The nonnegative-coordinate hypothesis matters: the negative of the unit class
has character value `-1`, and its root `-1` has norm `1`.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §3.3.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial

namespace TauCeti

universe w w' v u

variable (k : Type w') [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C]

namespace SplitK0

open scoped Classical in
/-- The rational minimal polynomial of a Frobenius–Perron character value divides the
characteristic polynomial of left multiplication by the class. -/
theorem minpoly_frobeniusPerronChar_dvd_charpoly [Fintype (SimpleClasses C)] (x : SplitK0 C) :
    minpoly ℚ (frobeniusPerronChar k C x) ∣
      (Algebra.leftMulMatrix (simpleBasis C) x).charpoly.map (Int.castRingHom ℚ) := by
  classical
  apply minpoly.dvd
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  let χ := (frobeniusPerronChar k C).toIntAlgHom
  have h := congrArg χ (Algebra.aeval_charpoly_leftMulMatrix (simpleBasis C) x)
  rw [← aeval_algHom_apply, map_zero] at h
  exact h

variable [Finite (SimpleClasses C)]

/-- Every complex root of the rational minimal polynomial of a Frobenius–Perron character value
has norm bounded by that value, provided the class has nonnegative simple coordinates. -/
theorem norm_root_minpoly_frobeniusPerronChar_le {x : SplitK0 C}
    (hx : ∀ S, 0 ≤ (simpleBasis C).repr x S) {z : ℂ}
    (hz : IsRoot ((minpoly ℚ (frobeniusPerronChar k C x)).map (Rat.castHom ℂ)) z) :
    ‖z‖ ≤ frobeniusPerronChar k C x := by
  classical
  let := Fintype.ofFinite (SimpleClasses C)
  let N := Algebra.leftMulMatrix (simpleBasis C) x
  let χ := frobeniusPerronChar k C
  have hb (S : SimpleClasses C) : 0 ≤ χ (simpleBasis C S) :=
    (frobeniusPerronChar_simpleBasis_pos k S).le
  have hd := Polynomial.map_dvd (Rat.castHom ℂ)
    (minpoly_frobeniusPerronChar_dvd_charpoly k x)
  change _ ∣ (N.charpoly.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ) at hd
  rw [Polynomial.map_map, show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) =
    Int.castRingHom ℂ from Subsingleton.elim _ _, ← Matrix.charpoly_map] at hd
  have hm : z ∈ spectrum ℂ (N.map (Int.cast : ℤ → ℂ)) :=
    Matrix.mem_spectrum_of_isRoot_charpoly (eval_eq_zero_of_dvd_of_eval_eq_zero hd hz.eq_zero)
  have hle : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ (N.map (Int.cast : ℤ → ℂ)) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup_of_le z (le_iSup_of_le hm le_rfl)
  have hχ : 0 ≤ χ x := by
    rw [(simpleBasis C).apply_eq_sum_repr_zsmul χ x]
    exact Finset.sum_nonneg fun S _ ↦ by
      rw [zsmul_eq_mul]
      exact mul_nonneg (Int.cast_nonneg_iff.mpr (hx S)) (hb S)
  rw [(simpleBasis C).spectralRadius_leftMulMatrix
    simpleBasis_repr_simpleBasis_mul_simpleBasis_nonneg
    (sum_simpleBasis_repr_simpleBasis_mul_simpleBasis_pos k) hb hx,
    ← ENNReal.ofReal_coe_nnreal] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hχ).mp hle

private theorem frobeniusPerronChar_mem_range_natCast_of_mem_range_ratCast (x : SplitK0 C)
    (hn : 0 ≤ frobeniusPerronChar k C x)
    (hq : frobeniusPerronChar k C x ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    frobeniusPerronChar k C x ∈ Set.range (Nat.cast : ℕ → ℝ) := by
  have hd := isIntegral_ringHom_apply (frobeniusPerronChar k C) x
  obtain ⟨a, ha⟩ := hd.mem_range_ratCast_iff.mp hq
  change (a : ℝ) = frobeniusPerronChar k C x at ha
  have hcast : (0 : ℝ) ≤ (a : ℝ) := by rwa [ha]
  have ha₀ : 0 ≤ a := Int.cast_nonneg_iff.mp hcast
  exact ⟨a.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg ha₀, ha]⟩

end SplitK0

omit [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [Simple (𝟙_ C)] in
private theorem simpleBasis_repr_of_nonneg (X : C) (S : SimpleClasses C) :
    0 ≤ (SplitK0.simpleBasis C).repr (SplitK0.of X) S := by
  rw [SplitK0.simpleBasis_repr_of, Finsupp.mapRange_apply]
  exact Int.natCast_nonneg _

section Object

variable [Finite (SimpleClasses C)]

/-- Every complex algebraic conjugate of the Frobenius–Perron dimension of an object is bounded
in norm by the dimension of the object. -/
theorem norm_root_minpoly_frobeniusPerronDim_le (X : C) {z : ℂ}
    (hz : IsRoot ((minpoly ℚ (frobeniusPerronDim k X)).map (Rat.castHom ℂ)) z) :
    ‖z‖ ≤ frobeniusPerronDim k X := by
  rw [← SplitK0.frobeniusPerronChar_of] at hz ⊢
  exact SplitK0.norm_root_minpoly_frobeniusPerronChar_le k (simpleBasis_repr_of_nonneg X) hz

/-- A rational Frobenius–Perron dimension of an object has a natural-number witness. -/
theorem frobeniusPerronDim_mem_range_ratCast_iff_mem_range_natCast (X : C) :
    frobeniusPerronDim k X ∈ Set.range (Rat.cast : ℚ → ℝ) ↔
      frobeniusPerronDim k X ∈ Set.range (Nat.cast : ℕ → ℝ) := by
  constructor
  · rw [← SplitK0.frobeniusPerronChar_of]
    exact SplitK0.frobeniusPerronChar_mem_range_natCast_of_mem_range_ratCast k (SplitK0.of X)
      (by simpa only [SplitK0.frobeniusPerronChar_of] using frobeniusPerronDim_nonneg k X)
  · rintro ⟨n, hn⟩
    exact ⟨(n : ℚ), by simpa using hn⟩

end Object

section Global

variable [Fintype (SimpleClasses C)]

/-- The existing global Frobenius–Perron dimension is the character value of the sum of
products of simple classes with their right-dual classes. -/
theorem frobeniusPerronChar_sum_mul_dual_eq_globalDim :
    SplitK0.frobeniusPerronChar k C
        (∑ S : SimpleClasses C, SplitK0.of S.repr * SplitK0.of S.reprᘁ) =
      frobeniusPerronGlobalDim k C := by
  rw [map_sum, frobeniusPerronGlobalDim_def]
  simp [pow_two]

/-- Every complex algebraic conjugate of the global Frobenius–Perron dimension is bounded
in norm by the global dimension. -/
theorem norm_root_minpoly_frobeniusPerronGlobalDim_le {z : ℂ}
    (hz : IsRoot ((minpoly ℚ (frobeniusPerronGlobalDim k C)).map (Rat.castHom ℂ)) z) :
    ‖z‖ ≤ frobeniusPerronGlobalDim k C := by
  classical
  rw [← frobeniusPerronChar_sum_mul_dual_eq_globalDim k] at hz ⊢
  refine SplitK0.norm_root_minpoly_frobeniusPerronChar_le k (fun S ↦ ?_) hz
  rw [map_sum, sum_apply]
  exact Finset.sum_nonneg fun T _ ↦ by
    rw [SplitK0.of_mul_of]
    exact simpleBasis_repr_of_nonneg (T.repr ⊗ T.reprᘁ) S

/-- The global Frobenius–Perron dimension is rational exactly when it is a natural number. -/
theorem frobeniusPerronGlobalDim_mem_range_ratCast_iff_mem_range_natCast :
    frobeniusPerronGlobalDim k C ∈ Set.range (Rat.cast : ℚ → ℝ) ↔
      frobeniusPerronGlobalDim k C ∈ Set.range (Nat.cast : ℕ → ℝ) := by
  constructor
  · rw [← frobeniusPerronChar_sum_mul_dual_eq_globalDim k]
    refine SplitK0.frobeniusPerronChar_mem_range_natCast_of_mem_range_ratCast k _ ?_
    rw [frobeniusPerronChar_sum_mul_dual_eq_globalDim k]
    exact zero_le_one.trans (one_le_frobeniusPerronGlobalDim k)
  · rintro ⟨n, hn⟩
    exact ⟨(n : ℚ), by simpa using hn⟩

end Global

end TauCeti
