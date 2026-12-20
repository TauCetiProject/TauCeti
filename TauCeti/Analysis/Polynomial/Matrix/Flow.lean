/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Matrix.Basic
public import TauCeti.Analysis.Polynomial.UnipotentFlow
public import TauCeti.RingTheory.MvPolynomial.Matrix.Coordinates

/-!
# Matrix coordinates on real unipotent flows

In a real representation of dimension `d`, the entries of a continuous unipotent
flow have degree at most `d - 1`.
Left and right multiplication by fixed matrices preserve the bound.
Conjugation uses two copies of the flow and has degree at most `2 * (d - 1)`.

In the minimal algebraic support argument, the translation bound is uniform in
both translating elements. One can therefore test all translates of a fixed
polynomial equation with the same number of return times.

## References

* G. Margulis and G. Tomanov, *Invariant measures for actions of unipotent
  groups over local fields on homogeneous spaces* (1994), §3, pp. 356–358.
-/

public section

namespace TauCeti

open TauCeti.Polynomial

variable {G ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Polynomial

/-- A multiplicative path from the real line to a group maps zero to one
and negation to inversion. -/
theorem map_zero_and_neg_of_map_add [Group G] {u : ℝ → G}
    (hm : ∀ s t, u (s + t) = u s * u t) : u 0 = 1 ∧ ∀ t, u (-t) = (u t)⁻¹ := by
  let ψ := MonoidHom.mk' (fun t : Multiplicative ℝ ↦ u t.toAdd) (fun a b ↦ hm a.toAdd b.toAdd)
  refine ⟨map_zero_of_map_add_of_isUnit hm (Group.isUnit _), fun t ↦ ?_⟩
  simpa [ψ] using map_inv ψ (Multiplicative.ofAdd t)

section Representation

variable [MulOne G] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} {u : ℝ → G}
  (hc : Continuous (ρ ∘ u)) (hm : ∀ s t, u (s + t) = u s * u t)
  (hn : ∀ s, IsNilpotent ((ρ (u s)).val - 1))

include hc hm hn

/-- The matrix coordinates of a unipotent flow `u` in a representation `ρ` have degree
at most `Fintype.card ι - 1` if `ρ ∘ u` is continuous. -/
theorem isPolynomialPath_matrixCoordinates_of_unipotent_flow :
    IsPolynomialPath (Fintype.card ι - 1) (fun t ↦ matrixCoordinates ρ (u t)) := by
  simp only [matrixCoordinates_def]
  apply Continuous.isPolynomialPath_uncurry_of_unipotent_flow
    (u := fun t ↦ (ρ (u t)).val) _ _ hn
  · exact Units.continuous_val.comp hc
  · intro s t
    rw [hm, map_mul, Units.val_mul]

/-- The degree bound doubles for the conjugates of a fixed matrix. -/
theorem isPolynomialPath_uncurry_conj_of_unipotent_flow (B : Matrix ι ι ℝ) :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t ↦ Function.uncurry ((ρ (u t)).val * B * (ρ (u (-t))).val)) := by
  have hp := isPolynomialPath_matrixCoordinates_of_unipotent_flow hc hm hn
  have hq : IsPolynomialPath (Fintype.card ι - 1)
      (fun t ↦ matrixCoordinates ρ (u (-t))) := by
    simpa only [neg_one_mul] using hp.rescale (-1)
  simp only [matrixCoordinates_def] at hp hq
  have hB := IsPolynomialPath.const (Function.uncurry B)
  rw [two_mul]
  exact (hp.matrix_mul (M := fun t ↦ (ρ (u t)).val) (N := fun _ ↦ B) hB).matrix_mul
    (N := fun t ↦ (ρ (u (-t))).val) hq

end Representation

/-- The degree bound on conjugates is uniform in the group element. -/
theorem isPolynomialPath_matrixCoordinates_conj_of_unipotent_flow [Group G]
    {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
    {u : ℝ → G} (hc : Continuous (ρ ∘ u)) (hm : ∀ s t, u (s + t) = u s * u t)
    (hn : ∀ s, IsNilpotent ((ρ (u s)).val - 1)) (g : G) :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t ↦ matrixCoordinates ρ (u t * g * (u t)⁻¹)) := by
  have hinv (t : ℝ) := ((map_zero_and_neg_of_map_add hm).2 t).symm
  simp only [matrixCoordinates_def, hinv, map_mul, Units.val_mul]
  exact isPolynomialPath_uncurry_conj_of_unipotent_flow hc hm hn (ρ g).val

end Polynomial

/-- All two-sided translates of a unipotent flow satisfy one degree bound. -/
theorem hasPolynomialTranslates_of_unipotent_flow [MulOne G]
    {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} {u : ℝ → G}
    (hc : Continuous (ρ ∘ u)) (hm : ∀ s t, u (s + t) = u s * u t)
    (hn : ∀ t, IsNilpotent ((ρ (u t)).val - 1)) :
    HasPolynomialTranslates (matrixCoordinates ρ) u := by
  have hp := isPolynomialPath_matrixCoordinates_of_unipotent_flow hc hm hn
  apply hasPolynomialTranslates_iff.mpr
  refine ⟨Fintype.card ι - 1, fun a b ↦ ?_⟩
  have ha := IsPolynomialPath.const (matrixCoordinates ρ a)
  have hb := IsPolynomialPath.const (matrixCoordinates ρ b)
  simp only [matrixCoordinates_def] at ha hp hb
  simp only [matrixCoordinates_def, map_mul, Units.val_mul]
  simpa only [Nat.zero_add, Nat.add_zero] using
    (ha.matrix_mul (M := fun _ ↦ (ρ a).val) (N := fun t ↦ (ρ (u t)).val) hp).matrix_mul
      (N := fun _ ↦ (ρ b).val) hb

end TauCeti
