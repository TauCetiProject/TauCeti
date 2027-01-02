/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.OrderZero.Bracket
public import Mathlib.LinearAlgebra.BilinearMap
import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# Lie identities on order-zero functionals

The Euler map gives bilinearity directly. To prove Jacobi, choose density
representatives, compute the iterated brackets on each fibre and use linearity
of the integral map. There is no appeal to injectivity of the integral map.

## References

* G. Barnich, R. Fulp, T. Lada and J. Stasheff,
  [The sh Lie structure of Poisson brackets in field theory](https://arxiv.org/abs/hep-th/9702176),
  §3.2, equation (27). Here the density has order zero and the Hamiltonian
  operator is the inverse of a fixed symplectic form on the fibre.
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.OrderZero

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b s : S → E}
variable [FiniteDimensional ℝ S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {μ : Measure S} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable [FiniteDimensional ℝ E] {hne : (sections b).Nonempty}
  (σ : SymplecticForm E) (F G : admissible μ hne)
variable (H : admissible μ hne)

private theorem bracketDensity_add_left (A B : LinearMap.range (integralMap μ b)) :
    bracketDensity σ (A + B) H = bracketDensity σ A H + bracketDensity σ B H := by
  apply Subtype.ext
  funext x y
  simp only [Submodule.coe_add, Pi.add_apply, bracketDensity_apply, map_add,
    _root_.add_apply]

private theorem bracketDensity_smul_left (A : LinearMap.range (integralMap μ b)) (r : ℝ) :
    bracketDensity σ (r • A) G = r • bracketDensity σ A G := by
  apply Subtype.ext
  funext x y
  simp only [Submodule.coe_smul, Pi.smul_apply, bracketDensity_apply, map_smul,
    _root_.smul_apply]

private theorem bracketDensity_self : bracketDensity σ F.val F = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_realize F
  apply Subtype.ext
  funext x y
  rw [Submodule.coe_zero, Pi.zero_apply, Pi.zero_apply,
    bracketDensity_eq_poissonBracket σ _ _ (realize_val f hf) (realize_val f hf),
    SymplecticForm.poissonBracket_self]

private theorem neg_bracketDensity :
    -bracketDensity σ G.val F = bracketDensity σ F.val G := by
  obtain ⟨f, hf, rfl⟩ := exists_realize F
  obtain ⟨g, hg, rfl⟩ := exists_realize G
  apply Subtype.ext
  funext x y
  rw [Submodule.coe_neg, Pi.neg_apply, Pi.neg_apply,
    bracketDensity_eq_poissonBracket σ _ _ (realize_val g hg) (realize_val f hf),
    bracketDensity_eq_poissonBracket σ _ _ (realize_val f hf) (realize_val g hg),
    SymplecticForm.neg_poissonBracket]

@[simp] theorem bracket_add_left :
    bracket σ (F + G) H = bracket σ F H + bracket σ G H := by
  apply Subtype.ext
  rw [Submodule.coe_add, bracket_val, Submodule.coe_add, bracketDensity_add_left, map_add,
    bracket_val, bracket_val]

@[simp] theorem bracket_smul_left (r : ℝ) :
    bracket σ (r • F) G = r • bracket σ F G := by
  apply Subtype.ext
  rw [Submodule.coe_smul, bracket_val, Submodule.coe_smul, bracketDensity_smul_left,
    map_smul, bracket_val]

/-- The bracket of an admissible functional with itself vanishes. -/
@[simp] theorem bracket_self : bracket σ F F = 0 := by
  apply Subtype.ext
  rw [bracket_val, bracketDensity_self, map_zero, Submodule.coe_zero]

/-- Swapping the arguments negates the bracket. -/
theorem neg_bracket :
    -bracket σ G F = bracket σ F G := by
  apply Subtype.ext
  rw [Submodule.coe_neg, bracket_val, ← map_neg, neg_bracketDensity, bracket_val]

@[simp] theorem bracket_add_right :
    bracket σ F (G + H) = bracket σ F G + bracket σ F H := by
  rw [← neg_bracket σ F (G + H), bracket_add_left]
  have h : -(bracket σ G F + bracket σ H F) = -bracket σ G F + -bracket σ H F :=
    neg_add (bracket σ G F) (bracket σ H F)
  rw [h, neg_bracket, neg_bracket]

@[simp] theorem bracket_smul_right (r : ℝ) :
    bracket σ F (r • G) = r • bracket σ F G := by
  rw [← neg_bracket σ F (r • G), bracket_smul_left]
  have h : -(r • bracket σ G F) = r • -bracket σ G F :=
    (smul_neg r (bracket σ G F)).symm
  rw [h, neg_bracket]

/-- The bracket on admissible integral functionals as a bilinear map. -/
def bracketBilin :
    admissible μ hne →ₗ[ℝ] admissible μ hne →ₗ[ℝ] admissible μ hne :=
  LinearMap.mk₂ ℝ (bracket σ) (bracket_add_left σ)
    (fun r F G ↦ bracket_smul_left σ F G r) (bracket_add_right σ)
    (fun r F G ↦ bracket_smul_right σ F G r)

@[simp] theorem bracketBilin_apply : bracketBilin σ F G = bracket σ F G := by
  rw [bracketBilin, LinearMap.mk₂_apply]

private theorem nested_apply {f g h : densities b}
    (hf : F.val = (integralMap μ b).rangeRestrict f)
    (hg : G.val = (integralMap μ b).rangeRestrict g)
    (hh : H.val = (integralMap μ b).rangeRestrict h) (x : S) :
    (bracketDensity σ F.val (bracket σ G H)).val x =
      σ.poissonBracket (f.val x) (σ.poissonBracket (g.val x) (h.val x)) := by
  rw [bracketDensity_eq_poissonBracket σ _ _ hf (bracket_val σ G H),
    bracketDensity_eq_poissonBracket σ _ _ hg hh]

private theorem bracketDensity_jacobi :
    bracketDensity σ F.val (bracket σ G H) + bracketDensity σ G.val (bracket σ H F) +
      bracketDensity σ H.val (bracket σ F G) = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_realize F
  obtain ⟨g, hg, rfl⟩ := exists_realize G
  obtain ⟨h, hh, rfl⟩ := exists_realize H
  apply Subtype.ext
  funext x y
  simp only [Submodule.coe_add, Submodule.coe_zero, Pi.add_apply, Pi.zero_apply]
  rw [nested_apply σ _ _ _ (realize_val f hf) (realize_val g hg) (realize_val h hh),
    nested_apply σ _ _ _ (realize_val g hg) (realize_val h hh) (realize_val f hf),
    nested_apply σ _ _ _ (realize_val h hh) (realize_val f hf) (realize_val g hg)]
  have hd (a : densities b) : ContDiff ℝ 2 (a.val x) :=
    (contDiff_fiber a x).of_le (by simp)
  simpa only [SymplecticForm.poissonBracket_constSmooth] using
    σ.isNondegenerate_constSmooth.poissonBracket_jacobi σ.isClosed_constSmooth
      (hd f).contMDiff (hd g).contMDiff (hd h).contMDiff y

/-- Jacobi holds in the image, even when distinct densities give the same functional. -/
theorem bracket_jacobi :
    bracket σ F (bracket σ G H) + bracket σ G (bracket σ H F) +
      bracket σ H (bracket σ F G) = 0 := by
  apply Subtype.ext
  rw [Submodule.coe_add, Submodule.coe_add, Submodule.coe_zero, bracket_val, bracket_val,
    bracket_val, ← map_add, ← map_add, bracketDensity_jacobi, map_zero]

end TauCeti.OrderZero
