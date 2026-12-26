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
import all TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.ClosedFormula

/-!
# Regression examples: the coefficients of the Jones–Wenzl projections

The closed formula `TauCeti.TLCat.coeff_jonesWenzlHom` is a sum over the sequences of positions
that build a diagram, not a single product. These examples evaluate it on two and three strands:

* `f_2 = 1 - [2]⁻¹ e₁`;
* on three strands the generator `e₁` is built from two sequences, and the identity and `e₂` from
  one each;
* `f_3 = 1 - ([2] / [3]) (e₁ + e₂) + [3]⁻¹ (e₁ e₂ + e₂ e₁)`.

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

/-- A diagram without circles is the image of its basis matching. -/
private theorem diagBasis_eq_map {n : ℕ} {x : PlanarMatching (n + n)}
    {f : TLDiagCat.of n ⟶ TLDiagCat.of n} (h : x = f.diagram.matching)
    (hf : f.diagram.circles = 0) :
    diagBasis (.of n) (.of n) x = (linearize R δ).map f := by
  rw [linearize_map, hf, pow_zero, one_smul, h]

/-- The basis morphism of the identity diagram is the identity. -/
private theorem diagBasis_eq_id {n : ℕ} {x : PlanarMatching (n + n)} (h : x = nested n) :
    diagBasis (R := R) (δ := δ) (.of n) (.of n) x = 𝟙 (TLCat.of n) :=
  h ▸ (id_eq_diagBasis (.of n)).symm

/-- The sequence of positions `0, a, b`. -/
private def positions (a : Fin 2) (b : Fin 3) : (k : Fin 3) → Fin (k + 1)
  | 0 => 0
  | 1 => a
  | 2 => b

/-- The closed formula on three strands, as a sum over the six sequences `0, a, b`. -/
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

open TemperleyLieb

/-- `f_3 = 1 - ([2] / [3]) (e₁ + e₂) + [3]⁻¹ (e₁ e₂ + e₂ e₁)`, from the closed formula. -/
theorem jonesWenzl_three_eq (h₂ : IsUnit (qInt R δ 2)) (h₃ : IsUnit (qInt R δ 3)) :
    jonesWenzl δ 3 =
      1 - (qInt R δ 2 * Ring.inverse (qInt R δ 3)) • (e δ 0 + e δ 1) +
        Ring.inverse (qInt R δ 3) • (e δ 0 * e δ 1 + e δ 1 * e δ 0) := by
  apply (presentedTLEquiv R δ 3).injective
  apply End.ext
  rw [presentedTLEquiv_apply, asHom_toTLAlg_jonesWenzl, jonesWenzlHom_three h₂ h₃]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  rw [diagBasis_eq_map (x := ofArcPositions 3 (positions 0 0)) (f := TLDiagCat.e 3 0)
      (by decide +kernel) (by decide +kernel),
    diagBasis_eq_map (x := ofArcPositions 3 (positions 0 1))
      (f := TLDiagCat.e 3 1 ≫ TLDiagCat.e 3 0) (by decide +kernel) (by decide +kernel),
    diagBasis_eq_map (x := ofArcPositions 3 (positions 0 2)) (f := TLDiagCat.e 3 0)
      (by decide +kernel) (by decide +kernel),
    diagBasis_eq_map (x := ofArcPositions 3 (positions 1 0))
      (f := TLDiagCat.e 3 0 ≫ TLDiagCat.e 3 1) (by decide +kernel) (by decide +kernel),
    diagBasis_eq_map (x := ofArcPositions 3 (positions 1 1)) (f := TLDiagCat.e 3 1)
      (by decide +kernel) (by decide +kernel),
    diagBasis_eq_id (x := ofArcPositions 3 (positions 1 2)) (by decide +kernel)]
  simp only [Functor.map_comp, ← TLAlg.asHom_e]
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
  generalize (TLAlg.e R δ (n := 3) 0).asHom ≫ (TLAlg.e R δ (n := 3) 1).asHom = p
  generalize (TLAlg.e R δ (n := 3) 1).asHom ≫ (TLAlg.e R δ (n := 3) 0).asHom = q
  generalize (TLAlg.e R δ (n := 3) 0).asHom = x
  generalize (TLAlg.e R δ (n := 3) 1).asHom = y
  linear_combination (norm := module) (w * v) • h₂' • 𝟙 (TLCat.of 3 : TLCat R δ) +
    h₃' • 𝟙 (TLCat.of 3 : TLCat R δ) - (d * v) • h₂' • (x + y) - (u * v) • h₃₂ • x +
    v • h₂' • (p + q)

/-- `f_2 = 1 - [2]⁻¹ e₁`, from the closed formula. -/
theorem jonesWenzl_two_eq (h₂ : IsUnit (qInt R δ 2)) :
    jonesWenzl δ 2 = 1 - Ring.inverse (qInt R δ 2) • e δ 0 := by
  have h : ∀ k ∈ Finset.Icc 1 2, IsUnit (qInt R δ k) := by
    simpa [show Finset.Icc 1 2 = {1, 2} by decide] using qInt_two δ ▸ h₂
  have hu : (Finset.univ : Finset ((k : Fin 2) → Fin (k + 1))) =
      {Fin.cons 0 fun _ => 0, Fin.cons 0 fun _ => 1} := by decide +kernel
  apply (presentedTLEquiv R δ 2).injective
  apply End.ext
  rw [presentedTLEquiv_apply, asHom_toTLAlg_jonesWenzl, jonesWenzlHom_eq_smul_sum h, hu]
  rw [Finset.sum_pair (by decide),
    diagBasis_eq_map (x := ofArcPositions 2 (Fin.cons 0 fun _ => 0)) (f := TLDiagCat.e 2 0)
      (by decide +kernel) (by decide +kernel),
    diagBasis_eq_id (x := ofArcPositions 2 (Fin.cons 0 fun _ => 1)) (by decide +kernel)]
  simp only [← TLAlg.asHom_e, map_sub, map_smul, map_one,
    presentedTLEquiv_apply, toTLAlg_e, End.sub_asHom, End.smul_asHom, End.one_asHom,
    Fin.prod_univ_two]
  rw [qInt_two] at h₂ ⊢
  simp only [Fin.val_zero, Fin.val_one, Fin.cons_zero, Fin.cons_one, zero_add, qInt_one, mul_one,
    one_mul, Nat.sub_self, pow_zero, one_add_one_eq_two, qInt_two, Nat.sub_zero, pow_one]
  rw [smul_add, smul_smul, smul_smul, Ring.inverse_mul_cancel _ h₂, one_smul, mul_neg_one,
    neg_smul, neg_add_eq_sub]

end TauCeti.JonesWenzlCoefficientsExamples
