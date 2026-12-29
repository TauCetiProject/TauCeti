/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.JonesWenzl
import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.ClosedFormula
import all TauCeti.Combinatorics.Enumerative.PerfectMatching
import all TauCeti.Combinatorics.PlanarMatching.Basic
import all TauCeti.Combinatorics.PlanarMatching.TLDiagram
import all TauCeti.Combinatorics.PlanarMatching.Glue
import all TauCeti.Combinatorics.PlanarMatching.Compose
import all TauCeti.Combinatorics.PlanarMatching.Tensor
import all TauCeti.Combinatorics.PlanarMatching.Category
import all TauCeti.Combinatorics.PlanarMatching.Monoidal
import all TauCeti.Combinatorics.PlanarMatching.Generator
import all TauCeti.Combinatorics.PlanarMatching.InsertArc
import all TauCeti.Combinatorics.PlanarMatching.ArcPositions

/-!
# Regression examples: the coefficients of the Jones–Wenzl projections

The closed formula `TauCeti.TLCat.coeff_jonesWenzlHom` is a sum over the sequences of positions
that build a diagram, not a single product. These examples evaluate it on two and three strands:

* `f_2 = 1 - [2]⁻¹ e₁` when `[2]` is a unit;
* on three strands the generator `e₁` is built from two sequences, and the identity and `e₂` from
  one each;
* `f_3 = 1 - ([2] / [3]) (e₁ + e₂) + [3]⁻¹ (e₁ e₂ + e₂ e₁)` when `[2]` and `[3]` are units
  (`TauCeti.JonesWenzlCoefficientsExamples.jonesWenzl_three_eq`).

The expansions are stated in the presented algebra and proved by evaluating the closed formula on
diagrams, without the recursion that defines the projections.
-/

public section

namespace TauCeti.JonesWenzlCoefficientsExamples

open CategoryTheory TLCat PlanarMatching

universe u

variable {R : Type u} [CommRing R] {δ : R}

-- The number of sequences that build each diagram on three strands. The formula sums over them, so
-- a formula with one product for each diagram would be wrong for `e₁`.
example :
    (Finset.univ.filter fun s => ofArcPositions 3 s = nested 3).card = 1 ∧
    (Finset.univ.filter fun s =>
      ofArcPositions 3 s = (TLDiagCat.e 3 0).diagram.matching).card = 2 ∧
    (Finset.univ.filter fun s =>
      ofArcPositions 3 s = (TLDiagCat.e 3 1).diagram.matching).card = 1 := by
  decide +kernel

/-- The sequence of positions `0, a, b`. -/
private def positions (a : Fin 2) (b : Fin 3) : (k : Fin 3) → Fin (k + 1)
  | 0 => 0
  | 1 => a
  | 2 => b

/-- The closed formula on three strands, as a sum over the six sequences `0, a, b`, when `[2]` and
`[3]` are units. -/
private theorem jonesWenzlHom_three (h₂ : IsUnit (qInt R δ 2)) (h₃ : IsUnit (qInt R δ 3)) :
    jonesWenzlHom δ 3 = Ring.inverse (qInt R δ 2 * qInt R δ 3) •
      ∑ a : Fin 2, ∑ b : Fin 3,
        ((-1) ^ (1 - a : ℕ) * qInt R δ (a + 1) * ((-1) ^ (2 - b : ℕ) * qInt R δ (b + 1))) •
          diagBasis (.of 3) (.of 3) (ofArcPositions 3 (positions a b)) := by
  have h : ∀ k ∈ Finset.Icc 1 3, IsUnit (qInt R δ k) := by
    simpa [show Finset.Icc 1 3 = {1, 2, 3} by decide] using And.intro (qInt_two δ ▸ h₂) h₃
  have hb : Function.Bijective fun p : Fin 2 × Fin 3 => positions p.1 p.2 := by decide +kernel
  rw [jonesWenzlHom_eq_smul_sum h, ← hb.sum_comp, Fintype.sum_prod_type]
  simp [Fin.prod_univ_three, positions]

/-- The diagram built from the positions `0, i, j` with `i ≠ j` in `{0, 1}` is the composite of the
generators `j` and `i`. -/
private theorem diagBasis_positions_of_ne {i j : Fin 2} (h : i ≠ j) :
    diagBasis (.of 3) (.of 3) (ofArcPositions 3 (positions i j.castSucc)) =
      (TLAlg.e R δ (n := 3) j).asHom ≫ (TLAlg.e R δ (n := 3) i).asHom := by
  have key : ∀ i j : Fin 2, i ≠ j →
      glueMiddleCircles 3 ((TLDiagCat.e 3 j).diagram.matching.append
        (TLDiagCat.e 3 i).diagram.matching) = 0 ∧
      ofArcPositions 3 (positions i j.castSucc) = glueMiddle 3
        ((TLDiagCat.e 3 j).diagram.matching.append (TLDiagCat.e 3 i).diagram.matching) := by
    decide +kernel
  obtain ⟨hc, hx⟩ := key i j h
  rw [hx, TLAlg.asHom_e_eq_diagBasis, TLAlg.asHom_e_eq_diagBasis]
  exact (diagBasis_comp_diagBasis_of_glueMiddleCircles_eq_zero hc).symm

open TemperleyLieb

/-- When `[2]` and `[3]` are units, `f_3 = 1 - ([2] / [3]) (e₁ + e₂) + [3]⁻¹ (e₁ e₂ + e₂ e₁)`. The
proof evaluates the closed formula. -/
theorem jonesWenzl_three_eq (h₂ : IsUnit (qInt R δ 2)) (h₃ : IsUnit (qInt R δ 3)) :
    jonesWenzl δ 3 =
      1 - (qInt R δ 2 * Ring.inverse (qInt R δ 3)) • (e δ 0 + e δ 1) +
        Ring.inverse (qInt R δ 3) • (e δ 0 * e δ 1 + e δ 1 * e δ 0) := by
  have h₀₁ := diagBasis_positions_of_ne (R := R) (δ := δ) (i := 0) (j := 1) zero_ne_one
  have h₁₀ := diagBasis_positions_of_ne (R := R) (δ := δ) (i := 1) (j := 0) one_ne_zero
  rw [Fin.castSucc_one] at h₀₁
  rw [Fin.castSucc_zero] at h₁₀
  apply (presentedTLEquiv R δ 3).injective
  apply End.ext
  rw [presentedTLEquiv_apply, asHom_toTLAlg_jonesWenzl, jonesWenzlHom_three h₂ h₃]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  rw [show ofArcPositions 3 (positions 0 0) = (TLDiagCat.e 3 0).diagram.matching by decide +kernel,
    show ofArcPositions 3 (positions 0 2) = (TLDiagCat.e 3 0).diagram.matching by decide +kernel,
    show ofArcPositions 3 (positions 1 1) = (TLDiagCat.e 3 1).diagram.matching by decide +kernel,
    show ofArcPositions 3 (positions 1 2) = nested 3 by decide +kernel,
    h₀₁, h₁₀, ← TLAlg.asHom_e_eq_diagBasis, ← TLAlg.asHom_e_eq_diagBasis]
  refine (congrArg (fun f ↦ _ • (_ + (_ + _ + _ • f))) (id_eq_diagBasis (.of 3)).symm).trans ?_
  simp only [map_add, map_sub, map_smul, map_mul, map_one, presentedTLEquiv_apply, toTLAlg_e,
    End.add_asHom, End.sub_asHom, End.smul_asHom, End.mul_asHom, End.one_asHom]
  have h₂' := Ring.mul_inverse_cancel _ h₂
  have h₃' := Ring.mul_inverse_cancel _ h₃
  have h₃₂ : qInt R δ 3 = qInt R δ 2 * qInt R δ 2 - 1 := by simp [qInt_add_two δ 1]
  rw [Ring.mul_inverse_rev]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, one_add_one_eq_two,
    Nat.reduceAdd, qInt_one, Nat.sub_zero, Nat.sub_self]
  generalize qInt R δ 2 = d at *
  generalize qInt R δ 3 = w at *
  generalize Ring.inverse d = u at *
  generalize Ring.inverse w = v at *
  set x := (TLAlg.e R δ (n := 3) 0).asHom
  set y := (TLAlg.e R δ (n := 3) 1).asHom
  linear_combination (norm := module) (w * v) • h₂' • 𝟙 (TLCat.of 3 : TLCat R δ) +
    h₃' • 𝟙 (TLCat.of 3 : TLCat R δ) - (d * v) • h₂' • (x + y) - (u * v) • h₃₂ • x +
    v • h₂' • (x ≫ y + y ≫ x)

-- `f_2 = 1 - [2]⁻¹ e₁` when `[2]` is a unit, from the closed formula. The library theorem
-- `TauCeti.TemperleyLieb.jonesWenzl_two` is proved from the definition and needs no unit.
example (h₂ : IsUnit (qInt R δ 2)) :
    jonesWenzl δ 2 = 1 - Ring.inverse (qInt R δ 2) • e δ 0 := by
  have h : ∀ k ∈ Finset.Icc 1 2, IsUnit (qInt R δ k) := by
    simpa [show Finset.Icc 1 2 = {1, 2} by decide] using qInt_two δ ▸ h₂
  have hu : (Finset.univ : Finset ((k : Fin 2) → Fin (k + 1))) =
      {Fin.cons 0 fun _ => 0, Fin.cons 0 fun _ => 1} := by decide +kernel
  apply (presentedTLEquiv R δ 2).injective
  apply End.ext
  rw [presentedTLEquiv_apply, asHom_toTLAlg_jonesWenzl, jonesWenzlHom_eq_smul_sum h, hu]
  rw [Finset.sum_pair (by decide),
    show ofArcPositions 2 (Fin.cons 0 fun _ => 0) = (TLDiagCat.e 2 0).diagram.matching by
      decide +kernel,
    show ofArcPositions 2 (Fin.cons 0 fun _ => 1) = nested 2 by decide +kernel,
    ← TLAlg.asHom_e_eq_diagBasis]
  refine (congrArg (fun f ↦ _ • (_ + _ • f)) (id_eq_diagBasis (.of 2)).symm).trans ?_
  simp only [map_sub, map_smul, map_one,
    presentedTLEquiv_apply, toTLAlg_e, End.sub_asHom, End.smul_asHom, End.one_asHom,
    Fin.prod_univ_two]
  rw [qInt_two] at h₂ ⊢
  simp only [Fin.val_zero, Fin.val_one, Fin.cons_zero, Fin.cons_one, zero_add, qInt_one, mul_one,
    one_mul, Nat.sub_self, pow_zero, one_add_one_eq_two, qInt_two, Nat.sub_zero, pow_one]
  rw [smul_add, smul_smul, smul_smul, Ring.inverse_mul_cancel _ h₂, one_smul, mul_neg_one,
    neg_smul, neg_add_eq_sub]

end TauCeti.JonesWenzlCoefficientsExamples
