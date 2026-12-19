/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.MatrixPath
public import TauCeti.Analysis.Polynomial.UnipotentFlow
public import TauCeti.Topology.Algebra.MvPolynomial.MatrixCoordinates

/-!
# Matrix coordinates on real unipotent flows

In a real representation of dimension `d`, the entries of a continuous unipotent
flow and the coordinates of each vector orbit have degree at most `d - 1`.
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

variable {G ι : Type*}

/-- One degree bound applies to the coordinates of every two-sided translate of a path. -/
@[expose] def PolynomialTranslates [Mul G] (c : G → ι → ℝ) (u : ℝ → G) : Prop :=
  ∃ d, ∀ a b : G, IsPolynomialPath d (fun t ↦ c (a * u t * b))

variable [Fintype ι] [DecidableEq ι]

namespace Polynomial

/-- The dimension of the representation bounds the degree of every entry. -/
theorem isPolynomialPath_unipotent_matrix {u : ℝ → Matrix ι ι ℝ} (hc : Continuous u)
    (hm : ∀ s t, u (s + t) = u s * u t)
    (hn : ∀ s, IsNilpotent (u s - 1)) :
    IsPolynomialPath (Fintype.card ι - 1) (fun t ↦ Function.uncurry (u t)) :=
  ⟨fun ⟨i, j⟩ ↦ hc.exists_polynomial_entry_of_unipotent_flow hm hn i j⟩

section Representation

variable [MulOne G] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} {u : ℝ → G}
  (hc : Continuous (ρ ∘ u)) (hm : ∀ s t, u (s + t) = u s * u t)
  (hn : ∀ s, IsNilpotent ((ρ (u s)).val - 1))

include hc hm hn

/-- Polynomial coordinates require continuity only after applying the representation. -/
theorem isPolynomialPath_unipotent :
    IsPolynomialPath (Fintype.card ι - 1) (fun t ↦ matrixCoordinates ρ (u t)) := by
  apply isPolynomialPath_unipotent_matrix (u := fun t ↦ (ρ (u t)).val) _ _ hn
  · exact Units.continuous_val.comp hc
  · intro s t
    rw [hm, map_mul]
    rfl

/-- Every vector orbit has the same degree bound as the matrix entries. -/
theorem isPolynomialPath_unipotent_mulVec (v : ι → ℝ) :
    IsPolynomialPath (Fintype.card ι - 1) (fun t ↦ (ρ (u t)).val.mulVec v) :=
  (isPolynomialPath_unipotent hc hm hn).mulVec (M := fun t ↦ (ρ (u t)).val) v

/-- The degree bound doubles for the conjugates of a fixed matrix. -/
theorem isPolynomialPath_unipotent_conj_matrix (B : Matrix ι ι ℝ) :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t ↦ Function.uncurry ((ρ (u t)).val * B * (ρ (u (-t))).val)) := by
  have hp := isPolynomialPath_unipotent hc hm hn
  have hq : IsPolynomialPath (Fintype.card ι - 1)
      (fun t ↦ matrixCoordinates ρ (u (-t))) := by
    simpa only [neg_one_mul] using hp.rescale (-1)
  have hB := IsPolynomialPath.const (Function.uncurry B)
  rw [two_mul]
  exact (hp.matrix_mul (M := fun t ↦ (ρ (u t)).val) (N := fun _ ↦ B) hB).matrix_mul
    (N := fun t ↦ (ρ (u (-t))).val) hq

end Representation

/-- The degree bound on conjugates is uniform in the group element. -/
theorem isPolynomialPath_unipotent_conj [Group G] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
    {u : ℝ → G} (hc : Continuous (ρ ∘ u)) (hm : ∀ s t, u (s + t) = u s * u t)
    (hn : ∀ s, IsNilpotent ((ρ (u s)).val - 1)) (g : G) :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t ↦ matrixCoordinates ρ (u t * g * (u t)⁻¹)) := by
  have h0 : u 0 = 1 := mul_left_cancel (a := u 0) (by rw [← hm, add_zero, mul_one])
  have hinv (t : ℝ) : (u t)⁻¹ = u (-t) :=
    (eq_inv_of_mul_eq_one_left (by rw [← hm, neg_add_cancel, h0])).symm
  simp only [matrixCoordinates, hinv, map_mul, Units.val_mul]
  exact isPolynomialPath_unipotent_conj_matrix hc hm hn (ρ g).val

end Polynomial

/-- All two-sided translates of a unipotent flow satisfy one degree bound. -/
theorem polynomialTranslates_of_unipotent [MulOne G]
    {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} {u : ℝ → G}
    (hc : Continuous (ρ ∘ u)) (hm : ∀ s t, u (s + t) = u s * u t)
    (hn : ∀ t, IsNilpotent ((ρ (u t)).val - 1)) :
    PolynomialTranslates (matrixCoordinates ρ) u := by
  have hp := isPolynomialPath_unipotent hc hm hn
  refine ⟨Fintype.card ι - 1, fun a b ↦ ?_⟩
  have ha := IsPolynomialPath.const (matrixCoordinates ρ a)
  have hb := IsPolynomialPath.const (matrixCoordinates ρ b)
  simp only [matrixCoordinates, map_mul, Units.val_mul]
  simpa only [Nat.zero_add, Nat.add_zero] using
    (ha.matrix_mul (M := fun _ ↦ (ρ a).val) (N := fun t ↦ (ρ (u t)).val) hp).matrix_mul
      (N := fun _ ↦ (ρ b).val) hb

end TauCeti
