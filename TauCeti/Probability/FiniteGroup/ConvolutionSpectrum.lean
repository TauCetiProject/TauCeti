/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FiniteGroup.UpperBoundLemma
public import TauCeti.MeasureTheory.Group.Convolution.MonoidAlgebra
import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter
import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis

/-!
# The spectrum of convolution by a central measure

For a measure `μ` on a finite group, `μ.characterRatio i` is the sum of the normalized irreducible
character `χᵢ(g) / χᵢ(1)` weighted by the singleton masses of `μ`. If these masses are constant on
conjugacy classes, the associated group-algebra element acts on the irreducible representation
affording `χᵢ` by this scalar.

For a probability measure, the squared `ℓ²` distance of the `t`-fold convolution from uniformity,
multiplied by the group order, is the sum of `χᵢ(1)² ‖μ.characterRatio i‖^(2t)` over the nontrivial
characters. This sum also bounds the square of the total variation norm. The complex modulus
allows central measures that assign different masses to inverse elements.

This follows the scalar Fourier transform calculation in L. Saloff-Coste,
*Random walks on finite groups*, in H. Kesten (ed.), *Probability on discrete structures*,
Springer, 2004, §9.1 and Theorem 9.1. The scalar-action step uses
`TauCeti.Representation.asAlgebraHom_center`.
-/

public section

noncomputable section

open Finset MeasureTheory TauCeti
open scoped ComplexConjugate MonoidAlgebra

namespace Representation

variable {G V : Type*} [Monoid G] [Fintype G] [MeasurableSpace G]
  [AddCommGroup V] [Module ℂ V]

/-- The trace of the action of a measure multiplied on the right by a monoid element is the
sum of the translated character weighted by the real singleton masses. -/
theorem trace_asAlgebraHom_toMonoidAlgebra_mul (ρ : Representation ℂ G V) (ν : Measure G) (x : G) :
    LinearMap.trace ℂ V (ρ.asAlgebraHom ν.toMonoidAlgebra * ρ x) =
      ∑ g, (ν.real {g} : ℂ) * ρ.character (g * x) := by
  rw [ν.toMonoidAlgebra_eq_sum, map_sum, sum_mul, map_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [asAlgebraHom_single, smul_mul_assoc, map_smul, smul_eq_mul, ← map_mul ρ, character]

end Representation

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G]

/-- The group-algebra element of a measure is central exactly when its real singleton masses
are constant on conjugacy classes. -/
theorem toMonoidAlgebra_mem_center_iff (μ : Measure G) :
    μ.toMonoidAlgebra ∈ Subalgebra.center ℂ ℂ[G] ↔
      ∀ g h : G, μ.real {h * g * h⁻¹} = μ.real {g} := by
  classical
  constructor
  · intro hμ g h
    have hc := center_coeff_eq_of_isConj (k := ℂ) (G := G) ⟨μ.toMonoidAlgebra, hμ⟩
      (isConj_iff.mpr ⟨h, rfl⟩ : IsConj g (h * g * h⁻¹))
    exact Complex.ofReal_injective (by simpa only [coeff_toMonoidAlgebra] using hc.symm)
  · intro hμ
    let f : ClassFunction ℂ G :=
      ⟨fun g => (μ.real {g} : ℂ), ClassFunction.mem_iff.mpr fun g h =>
        congrArg Complex.ofReal (hμ g h)⟩
    let z := ofConjClassesCenter (ClassFunction.toConjClasses f)
    have hz : (z : ℂ[G]) = μ.toMonoidAlgebra := by
      ext g
      simp [z, f]
    exact hz ▸ z.property

/-- The sum of the normalized irreducible character of index `i` weighted by the singleton
masses of `μ`. This is the scalar Fourier coefficient when those masses are conjugacy invariant. -/
def characterRatio (μ : Measure G) (i : Fin (Nat.card (ConjClasses G))) : ℂ :=
  (∑ g, (μ.real {g} : ℂ) * irreducibleCharacter ℂ i g) / characterDegree ℂ i

/-- The scalar coefficient as a weighted sum of character values divided by the degree. -/
theorem characterRatio_def (μ : Measure G) (i : Fin (Nat.card (ConjClasses G))) :
    μ.characterRatio i =
      (∑ g, (μ.real {g} : ℂ) * irreducibleCharacter ℂ i g) / characterDegree ℂ i := (rfl)

/-- A central measure acts on the `i`-th irreducible representation by its character ratio. -/
theorem asAlgebraHom_toMonoidAlgebra_eq_smul (μ : Measure G)
    (hμ : ∀ g h : G, μ.real {h * g * h⁻¹} = μ.real {g})
    (i : Fin (Nat.card (ConjClasses G))) :
    (irreducibleRepresentation ℂ i).asAlgebraHom μ.toMonoidAlgebra =
      μ.characterRatio i • LinearMap.id := by
  let ρ := irreducibleRepresentation ℂ i
  let z : Subalgebra.center ℂ ℂ[G] := ⟨μ.toMonoidAlgebra, (μ.toMonoidAlgebra_mem_center_iff).2 hμ⟩
  have htrace :=
    _root_.Representation.trace_asAlgebraHom_toMonoidAlgebra_mul (irreducibleRepresentation ℂ i) μ 1
  simp only [map_one, mul_one, character_irreducibleRepresentation] at htrace
  have hscalar := TauCeti.Representation.trace_asAlgebraHom_center ρ z
  rw [← ρ.char_one, character_irreducibleRepresentation, irreducibleCharacter_one] at hscalar
  have hd : (characterDegree ℂ i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (characterDegree_pos ℂ i).ne'
  have hr : TauCeti.Representation.centralCharacter ρ z = μ.characterRatio i := by
    rw [characterRatio_def, eq_div_iff hd, ← htrace]
    exact hscalar.symm
  exact (TauCeti.Representation.asAlgebraHom_center ρ z).trans (congrArg (· • LinearMap.id) hr)

variable [MeasurableSingletonClass G]

/-- Convolving a central measure `t` times raises its scalar action to the `t`-th power. -/
theorem asAlgebraHom_toMonoidAlgebra_mconvolutionPower_eq_smul (μ : Measure G) [IsFiniteMeasure μ]
    (hμ : ∀ g h : G, μ.real {h * g * h⁻¹} = μ.real {g})
    (i : Fin (Nat.card (ConjClasses G))) (t : ℕ) :
    (irreducibleRepresentation ℂ i).asAlgebraHom (μ.mconvolutionPower t).toMonoidAlgebra =
      μ.characterRatio i ^ t • LinearMap.id := by
  rw [toMonoidAlgebra_mconvolutionPower, map_pow, asAlgebraHom_toMonoidAlgebra_eq_smul μ hμ i]
  rw [← Module.End.one_eq_id, smul_pow, one_pow]

/-- A single term of the Plancherel sum for a central convolution power is the degree squared
times the corresponding power of the modulus of the scalar coefficient. -/
private theorem plancherelSummand_mconvolutionPower (μ : Measure G) [IsFiniteMeasure μ]
    (hμ : ∀ g h : G, μ.real {h * g * h⁻¹} = μ.real {g})
    (i : Fin (Nat.card (ConjClasses G))) (t : ℕ) :
    let ν := μ.mconvolutionPower t
    irreducibleCharacter ℂ i 1 *
        (∑ h, ∑ k, ((ν.real {h} * ν.real {k} : ℝ) : ℂ) * irreducibleCharacter ℂ i (h * k⁻¹)) =
      ↑((characterDegree ℂ i : ℝ) ^ 2 * ‖μ.characterRatio i‖ ^ (2 * t)) := by
  let ν := μ.mconvolutionPower t
  let r := μ.characterRatio i ^ t
  have hshift (x : G) :
      ∑ g, (ν.real {g} : ℂ) * irreducibleCharacter ℂ i (g * x) =
        r * irreducibleCharacter ℂ i x := by
    rw [← character_irreducibleRepresentation,
      ← _root_.Representation.trace_asAlgebraHom_toMonoidAlgebra_mul,
      asAlgebraHom_toMonoidAlgebra_mconvolutionPower_eq_smul μ hμ, smul_mul_assoc, map_smul]
    rfl
  have hinv :
      ∑ k, (ν.real {k} : ℂ) * irreducibleCharacter ℂ i k⁻¹ =
        conj r * irreducibleCharacter ℂ i 1 := by
    simpa using congrArg (starRingEnd ℂ) (hshift 1)
  dsimp only
  calc
    _ = irreducibleCharacter ℂ i 1 *
          (∑ k, (ν.real {k} : ℂ) *
            (∑ h, (ν.real {h} : ℂ) * irreducibleCharacter ℂ i (h * k⁻¹))) := by
          apply congrArg (irreducibleCharacter ℂ i 1 * ·)
          rw [Finset.sum_comm]
          simp only [Complex.ofReal_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            dsimp only [ν]
            ring
    _ = irreducibleCharacter ℂ i 1 * (r * (conj r * irreducibleCharacter ℂ i 1)) := by
          apply congrArg (irreducibleCharacter ℂ i 1 * ·)
          rw [← hinv, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by
            rw [hshift]
            ring
    _ = _ := by
          have hfactor : irreducibleCharacter ℂ i 1 * (r * (conj r * irreducibleCharacter ℂ i 1)) =
              irreducibleCharacter ℂ i 1 ^ 2 * (r * conj r) := by ring
          rw [hfactor, Complex.mul_conj',
            irreducibleCharacter_one, ← Complex.ofReal_pow, norm_pow, ← pow_mul, mul_comm t 2]
          push_cast
          rfl

open scoped Classical in
/-- The Plancherel sum of the `t`-fold convolution of a finite central measure, as a sum of
squared degrees times powers of the moduli of its scalar Fourier coefficients. -/
theorem plancherelSum_mconvolutionPower (μ : Measure G) [IsFiniteMeasure μ]
    (hμ : ∀ g h : G, μ.real {h * g * h⁻¹} = μ.real {g}) (t : ℕ) :
    (μ.mconvolutionPower t).plancherelSum =
      ↑(∑ i with irreducibleCharacter ℂ i ≠ 1,
        (characterDegree ℂ i : ℝ) ^ 2 * ‖μ.characterRatio i‖ ^ (2 * t)) := by
  rw [plancherelSum_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => plancherelSummand_mconvolutionPower μ hμ i t

open scoped Classical in
/-- The squared `ℓ²` distance of a central probability convolution power from the uniform law,
multiplied by the group order, is the sum of the nontrivial character contributions. -/
theorem card_mul_sum_sq_mconvolutionPower_eq (μ : Measure G) [IsProbabilityMeasure μ]
    (hμ : ∀ g h : G, μ.real {h * g * h⁻¹} = μ.real {g}) (t : ℕ) :
    (Fintype.card G : ℝ) * ∑ g, ((μ.mconvolutionPower t).real {g} - (Fintype.card G : ℝ)⁻¹) ^ 2 =
      ∑ i with irreducibleCharacter ℂ i ≠ 1,
        (characterDegree ℂ i : ℝ) ^ 2 * ‖μ.characterRatio i‖ ^ (2 * t) := by
  apply Complex.ofReal_injective
  rw [card_mul_sum_sq_sub_inv_card_eq_plancherelSum, plancherelSum_mconvolutionPower μ hμ t]

open scoped Classical in
/-- The upper bound lemma for central increments, in terms of the moduli of the scalar
Fourier coefficients and the degrees of the nontrivial irreducible characters. -/
theorem four_mul_sq_tvDist_mconvolutionPower_div_two_le (μ : Measure G) [IsProbabilityMeasure μ]
    (hμ : ∀ g h : G, μ.real {h * g * h⁻¹} = μ.real {g}) (t : ℕ) :
    4 * (tvDist (μ.mconvolutionPower t) (uniformOfFinset univ) / 2) ^ 2 ≤
      ∑ i with irreducibleCharacter ℂ i ≠ 1,
        (characterDegree ℂ i : ℝ) ^ 2 * ‖μ.characterRatio i‖ ^ (2 * t) := by
  simpa only [plancherelSum_mconvolutionPower μ hμ t, Complex.ofReal_re] using
    four_mul_sq_tvDist_div_two_le_re_plancherelSum (μ.mconvolutionPower t)

end MeasureTheory.Measure
