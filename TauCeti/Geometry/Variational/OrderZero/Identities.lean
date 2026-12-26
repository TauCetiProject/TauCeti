/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.OrderZero.Bracket
import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# Lie identities on order-zero functionals

The Euler map gives bilinearity directly. To prove Jacobi, choose density
representatives, compute the iterated brackets on each fibre and use linearity
of the integral map. There is no appeal to injectivity of the integral map.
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

theorem bracket_add_left :
    bracket σ (F + G) H = bracket σ F H + bracket σ G H := by
  apply Subtype.ext
  rw [Submodule.coe_add, bracket_val, bracket_val, bracket_val, ← map_add]
  apply congrArg (integralMap μ b).rangeRestrict
  apply Subtype.ext
  funext x y
  simp only [Submodule.coe_add, Pi.add_apply, bracketDensity_apply, map_add]
  rfl

theorem bracket_smul_left (r : ℝ) :
    bracket σ (r • F) G = r • bracket σ F G := by
  apply Subtype.ext
  rw [Submodule.coe_smul, bracket_val, bracket_val, ← map_smul]
  apply congrArg (integralMap μ b).rangeRestrict
  apply Subtype.ext
  funext x y
  simp only [Submodule.coe_smul, Pi.smul_apply, bracketDensity_apply, map_smul]
  rfl

theorem bracket_self :
    bracket σ F F = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_realize F
  apply Subtype.ext
  rw [Submodule.coe_zero, bracket_val, ← map_zero (integralMap μ b).rangeRestrict]
  apply congrArg (integralMap μ b).rangeRestrict
  apply Subtype.ext
  funext x y
  rw [bracketDensity_eq_poissonBracket σ _ _ (realize_val f hf) (realize_val f hf),
    SymplecticForm.poissonBracket_self]
  rfl

theorem neg_bracket :
    -bracket σ G F = bracket σ F G := by
  obtain ⟨f, hf, rfl⟩ := exists_realize F
  obtain ⟨g, hg, rfl⟩ := exists_realize G
  apply Subtype.ext
  rw [Submodule.coe_neg, bracket_val, bracket_val, ← map_neg]
  apply congrArg (integralMap μ b).rangeRestrict
  apply Subtype.ext
  funext x y
  rw [Submodule.coe_neg, Pi.neg_apply, Pi.neg_apply,
    bracketDensity_eq_poissonBracket σ _ _ (realize_val g hg) (realize_val f hf),
    bracketDensity_eq_poissonBracket σ _ _ (realize_val f hf) (realize_val g hg),
    SymplecticForm.neg_poissonBracket]

theorem bracket_add_right :
    bracket σ F (G + H) = bracket σ F G + bracket σ F H := by
  rw [← neg_bracket σ F (G + H), bracket_add_left]
  have h : -(bracket σ G F + bracket σ H F) = -bracket σ G F + -bracket σ H F :=
    neg_add (bracket σ G F) (bracket σ H F)
  rw [h, neg_bracket, neg_bracket]

theorem bracket_smul_right (r : ℝ) :
    bracket σ F (r • G) = r • bracket σ F G := by
  rw [← neg_bracket σ F (r • G), bracket_smul_left]
  have h : -(r • bracket σ G F) = r • -bracket σ G F :=
    (smul_neg r (bracket σ G F)).symm
  rw [h, neg_bracket]

private theorem nested_apply {f g h : densities b}
    (hf : F.val = (integralMap μ b).rangeRestrict f)
    (hg : G.val = (integralMap μ b).rangeRestrict g)
    (hh : H.val = (integralMap μ b).rangeRestrict h) (x : S) :
    (bracketDensity σ F (bracket σ G H)).val x =
      σ.poissonBracket (f.val x) (σ.poissonBracket (g.val x) (h.val x)) := by
  rw [bracketDensity_eq_poissonBracket σ _ _ hf (bracket_val σ G H),
    bracketDensity_eq_poissonBracket σ _ _ hg hh]

/-- Jacobi holds in the image, even when distinct densities give the same functional. -/
theorem bracket_jacobi :
    bracket σ F (bracket σ G H) + bracket σ G (bracket σ H F) +
      bracket σ H (bracket σ F G) = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_realize F
  obtain ⟨g, hg, rfl⟩ := exists_realize G
  obtain ⟨h, hh, rfl⟩ := exists_realize H
  apply Subtype.ext
  rw [Submodule.coe_add, Submodule.coe_add, Submodule.coe_zero, bracket_val, bracket_val,
    bracket_val, ← map_add, ← map_add, ← map_zero (integralMap μ b).rangeRestrict]
  apply congrArg (integralMap μ b).rangeRestrict
  apply Subtype.ext
  funext x y
  simp only [Submodule.coe_add, Submodule.coe_zero, Pi.add_apply, Pi.zero_apply]
  rw [nested_apply σ _ _ _ (realize_val f hf) (realize_val g hg) (realize_val h hh),
    nested_apply σ _ _ _ (realize_val g hg) (realize_val h hh) (realize_val f hf),
    nested_apply σ _ _ _ (realize_val h hh) (realize_val f hf) (realize_val g hg)]
  have hd (a : densities b) : ContDiff ℝ 2 (a.val x) :=
    (contDiff_fibre a x).of_le (by simp)
  simpa only [SymplecticForm.poissonBracket_constSmooth] using
    σ.isNondegenerate_constSmooth.poissonBracket_jacobi σ.isClosed_constSmooth
      (hd f).contMDiff (hd g).contMDiff (hd h).contMDiff y

end TauCeti.OrderZero
