/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Proper
public import TauCeti.NumberTheory.QuadraticOrder.Ideal
public import Mathlib.RingTheory.ClassGroup.Basic
import TauCeti.Algebra.Order.Group.ZMultiples
import TauCeti.Data.Rat.PrimitiveDenominator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Normalizing quadratic-order ideals to form ideals

A nonzero fractional ideal of a quadratic order has two integral generators, with the
first rational and the second having positive imaginary coordinate. Properness then
identifies the multiplier order of this lattice with the given quadratic order. This
normalization supplies the inverse direction of the binary form/ideal correspondence.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7, Theorem 7.7.
-/

public section
noncomputable section

open QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauCeti.BinaryQuadraticForm

private theorem fractionalIdeal_eq_of_generators (D : ℤ) [Fact (¬ IsSquare D)]
    (hD : D % 4 = 0 ∨ D % 4 = 1)
    (I : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0))
    (f : BinaryQuadraticForm ℤ) (hf : f.discrim = D) (q t : ℚ)
    (β : QuadraticAlgebra ℚ (D : ℚ) 0)
    (hgen : ∀ z, z ∈ I ↔ ∃ m n : ℤ,
      m • (q : QuadraticAlgebra ℚ (D : ℚ) 0) + n • β = z)
    (ht_a : (t : QuadraticAlgebra ℚ (D : ℚ) 0) * (f.a : QuadraticAlgebra ℚ (D : ℚ) 0) =
      (q : QuadraticAlgebra ℚ (D : ℚ) 0))
    (ht_gen : (t : QuadraticAlgebra ℚ (D : ℚ) 0) * f.idealGenerator D = β) :
    I = FractionalIdeal.spanSingleton
      (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
      (t : QuadraticAlgebra ℚ (D : ℚ) 0) * f.fractionalIdeal D hf := by
  ext z
  rw [hgen z, FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨m, n, hz⟩
    refine ⟨m • (f.a : QuadraticAlgebra ℚ (D : ℚ) 0) + n • f.idealGenerator D,
      (mem_fractionalIdeal_iff f D hf _).mpr ⟨m, n, rfl⟩, ?_⟩
    rw [← hz]
    simp only [zsmul_eq_mul]
    linear_combination -(m : QuadraticAlgebra ℚ (D : ℚ) 0) * ht_a -
      (n : QuadraticAlgebra ℚ (D : ℚ) 0) * ht_gen
  · rintro ⟨y, hy, hz⟩
    obtain ⟨m, n, hmn⟩ := (mem_fractionalIdeal_iff f D hf _).mp hy
    refine ⟨m, n, ?_⟩
    rw [hz, ← hmn]
    simp only [zsmul_eq_mul]
    linear_combination -(m : QuadraticAlgebra ℚ (D : ℚ) 0) * ht_a -
      (n : QuadraticAlgebra ℚ (D : ℚ) 0) * ht_gen

/-- A rational axis normalization of a lattice: after rescaling the second generator to `τ`,
the quadratic relation of `τ` has a positive primitive integral denominator `a`. -/
private theorem exists_primitive_relation_of_axis (D : ℤ) [Fact (¬ IsSquare D)] (q : ℚ)
    (β : QuadraticAlgebra ℚ (D : ℚ) 0) (hq : 0 < q) (hβ : 0 < β.im) :
    ∃ (τ : QuadraticAlgebra ℚ (D : ℚ) 0) (a b e : ℤ), 0 < τ.im ∧
      (q : QuadraticAlgebra ℚ (D : ℚ) 0) * τ = β ∧ 0 < a ∧
      (a : ℚ) * (2 * τ.re) = b ∧ (a : ℚ) * ((D : ℚ) * τ.im ^ 2 - τ.re ^ 2) = e ∧
      (a : QuadraticAlgebra ℚ (D : ℚ) 0) * (τ * τ) =
        (b : QuadraticAlgebra ℚ (D : ℚ) 0) * τ + (e : QuadraticAlgebra ℚ (D : ℚ) 0) ∧
      ∃ u v w : ℤ, u * a + v * b + w * e = 1 := by
  let τ : QuadraticAlgebra ℚ (D : ℚ) 0 := q⁻¹ • β
  have hβτ : (q : QuadraticAlgebra ℚ (D : ℚ) 0) * τ = β := by
    rw [← Rat.smul_def]
    simp only [τ, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  have hτim : 0 < τ.im := by
    simpa only [τ, im_smul, smul_eq_mul] using mul_pos (inv_pos.mpr hq) hβ
  -- Clear the quadratic relation with a positive primitive integral denominator.
  let d := 2 * τ.re
  let c := (D : ℚ) * τ.im ^ 2 - τ.re ^ 2
  have hτrel : τ * τ =
      (c : QuadraticAlgebra ℚ (D : ℚ) 0) + (d : QuadraticAlgebra ℚ (D : ℚ) 0) * τ := by
    ext <;> simp [c, d, sq] <;> ring
  obtain ⟨a, b, e, ha, hb, he, u, v, w, huvw⟩ :=
    Rat.exists_primitive_common_denominator d c
  have hbK : (a : QuadraticAlgebra ℚ (D : ℚ) 0) * (d : QuadraticAlgebra ℚ (D : ℚ) 0) =
      (b : QuadraticAlgebra ℚ (D : ℚ) 0) := by
    exact_mod_cast congrArg (Rat.cast : ℚ → (QuadraticAlgebra ℚ (D : ℚ) 0)) hb
  have heK : (a : QuadraticAlgebra ℚ (D : ℚ) 0) * (c : QuadraticAlgebra ℚ (D : ℚ) 0) =
      (e : QuadraticAlgebra ℚ (D : ℚ) 0) := by
    exact_mod_cast congrArg (Rat.cast : ℚ → (QuadraticAlgebra ℚ (D : ℚ) 0)) he
  refine ⟨τ, a, b, e, hτim, hβτ, ha, hb, he, ?_, u, v, w, huvw⟩
  rw [hτrel]
  linear_combination τ * hbK + heK

/-- Properness of the ideal forces the imaginary coordinate of the normalized generator `τ`
to satisfy `a * τ.im = 1 / 2`. -/
private theorem mul_im_eq_half_of_proper (D : ℤ) [Fact (¬ IsSquare D)]
    (hD : D % 4 = 0 ∨ D % 4 = 1)
    (I : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0))
    (hI : (QuadraticOrder.numberFieldOrder D hD).IsProperFractionalIdeal I)
    (q : ℚ) (β τ : QuadraticAlgebra ℚ (D : ℚ) 0)
    (hgen : ∀ z, z ∈ I ↔ ∃ m n : ℤ, m • (q : QuadraticAlgebra ℚ (D : ℚ) 0) + n • β = z)
    (hβτ : (q : QuadraticAlgebra ℚ (D : ℚ) 0) * τ = β) (a b e : ℤ)
    (hθim : 0 < (a : ℚ) * τ.im)
    (hrel : (a : QuadraticAlgebra ℚ (D : ℚ) 0) * (τ * τ) =
      (b : QuadraticAlgebra ℚ (D : ℚ) 0) * τ + (e : QuadraticAlgebra ℚ (D : ℚ) 0))
    (hprim : ∃ u v w : ℤ, u * a + v * b + w * e = 1) :
    (a : ℚ) * τ.im = 1 / 2 := by
  have hq : q ≠ 0 := by
    rintro rfl
    apply hI.ne_zero
    ext z
    simp [hgen, ← hβτ, eq_comm]
  let O := QuadraticOrder.numberFieldOrder D hD
  let θ : QuadraticAlgebra ℚ (D : ℚ) 0 := (a : QuadraticAlgebra ℚ (D : ℚ) 0) * τ
  -- Properness identifies the computed multiplier lattice with the given quadratic order.
  have hmult (x : QuadraticAlgebra ℚ (D : ℚ) 0) :
      (∀ z ∈ I, x * z ∈ I) ↔
        ∃ m n : ℤ, x = m • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + n • θ :=
    QuadraticOrder.forall_mul_mem_iff_exists_int_coefficients D hD I q β τ hq
      (right_ne_zero_of_mul hθim.ne') hgen hβτ a b e hrel hprim x
  have hθ : θ ∈ O.toSubalgebra := by
    apply (O.isProperFractionalIdeal_iff I).mp hI θ
    exact (hmult θ).mpr ⟨0, 1, by simp⟩
  have hgenO : QuadraticOrder.generator D ∈ O.toSubalgebra := by simp [O]
  have hgen_stable : ∀ z ∈ I, QuadraticOrder.generator D * z ∈ I := by
    intro z hz
    have h := (I : Submodule O.toSubalgebra (QuadraticAlgebra ℚ (D : ℚ) 0)).smul_mem
      ⟨QuadraticOrder.generator D, hgenO⟩ (FractionalIdeal.mem_coeToSubmodule.mpr hz)
    apply FractionalIdeal.mem_coeToSubmodule.mp
    simpa only [Algebra.smul_def, Subalgebra.algebraMap_apply] using h
  have hθorder : θ ∈ QuadraticOrder.toSubalgebra D hD := by
    exact (congrArg (fun A ↦ θ ∈ A)
      (QuadraticOrder.numberFieldOrder_toSubalgebra D hD)).mp hθ
  obtain ⟨M, N, hθrep⟩ := (QuadraticOrder.mem_toSubalgebra_iff D hD θ).mp hθorder
  obtain ⟨r, s, hgenrep⟩ :=
    (hmult (QuadraticOrder.generator D)).mp hgen_stable
  -- Compare the integral order generators, with positivity fixing their orientation: mutual
  -- integral coordinates force the positive imaginary coefficient to be one half.
  have hθim' : 0 < θ.im := by simpa [θ] using hθim
  have h1 : θ.im ∈ AddSubgroup.zmultiples (1 / 2 : ℚ) :=
    ⟨N, by simpa [zsmul_eq_mul, div_eq_mul_inv] using (congrArg QuadraticAlgebra.im hθrep).symm⟩
  have h2 : (1 / 2 : ℚ) ∈ AddSubgroup.zmultiples θ.im :=
    ⟨s, by simpa [zsmul_eq_mul] using (congrArg QuadraticAlgebra.im hgenrep).symm⟩
  simpa [θ] using le_antisymm (le_of_mem_zmultiples hθim' h2 (by norm_num))
    (le_of_mem_zmultiples (by norm_num) h1 hθim')

/-- Every proper fractional ideal of the nonsquare quadratic order is a positive rational
multiple of the ideal of a primitive positive-leading form of the given discriminant. -/
theorem exists_pos_primitive_form_fractionalIdeal_eq (D : ℤ) [Fact (¬ IsSquare D)]
    (hD : D % 4 = 0 ∨ D % 4 = 1)
    (I : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0))
    (hI : (QuadraticOrder.numberFieldOrder D hD).IsProperFractionalIdeal I) :
    ∃ (f : BinaryQuadraticForm ℤ) (hf : f.discrim = D), f.IsPrimitive ∧ 0 < f.a ∧
      ∃ r : ℚ, 0 < r ∧ I = FractionalIdeal.spanSingleton
        (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
        (r : QuadraticAlgebra ℚ (D : ℚ) 0) * f.fractionalIdeal D hf := by
  -- Normalize the lattice to q times the span of 1 and a positive-imaginary element τ.
  obtain ⟨q, β, hq, hβ, hgen⟩ := QuadraticOrder.exists_rational_axis_generators D hD I hI.ne_zero
  obtain ⟨τ, a, b, e, hτim, hβτ, ha, hb, he, hrel, hprim⟩ :=
    exists_primitive_relation_of_axis D q β hq hβ
  obtain ⟨u, v, w, huvw⟩ := hprim
  have hhalf := mul_im_eq_half_of_proper D hD I hI q β τ hgen hβτ a b e
    (mul_pos (Int.cast_pos.mpr ha) hτim) hrel ⟨u, v, w, huvw⟩
  -- Recover the discriminant and primitive coefficients from the cleared relation.
  have hdisc : b ^ 2 + 4 * a * e = D := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination -((b : ℚ) + 2 * (a : ℚ) * τ.re) * hb - 4 * (a : ℚ) * he
      + 2 * (D : ℚ) * (2 * (a : ℚ) * τ.im + 1) * hhalf
  let f : BinaryQuadraticForm ℤ := ⟨a, -b, -e⟩
  have hf : f.discrim = D := by
    simpa [f, discrim_def, discrim] using hdisc
  have hp : f.IsPrimitive :=
    isPrimitive_of_linearCombination_eq_one f u (-v) (-w)
      (by simpa only [f, neg_mul_neg] using huvw)
  have hθgen : (a : QuadraticAlgebra ℚ (D : ℚ) 0) * τ = f.idealGenerator D := by
    ext
    · simp [f]
      linear_combination hb / 2
    · simpa using hhalf
  -- Compare the two integral generators to recover the ideal with positive rational scale.
  let t : ℚ := q / a
  have ht : 0 < t := div_pos hq (by exact_mod_cast ha)
  have haK : (a : QuadraticAlgebra ℚ (D : ℚ) 0) ≠ 0 := by exact_mod_cast ha.ne'
  have ht_a : (t : QuadraticAlgebra ℚ (D : ℚ) 0) * (a : QuadraticAlgebra ℚ (D : ℚ) 0) =
      (q : QuadraticAlgebra ℚ (D : ℚ) 0) := by
    dsimp [t]
    push_cast
    field_simp [haK]
  have ht_gen : (t : QuadraticAlgebra ℚ (D : ℚ) 0) * f.idealGenerator D = β := by
    rw [← hθgen, ← mul_assoc, ht_a, hβτ]
  refine ⟨f, hf, hp, ha, t, ht, ?_⟩
  exact fractionalIdeal_eq_of_generators D hD I f hf q t β hgen ht_a ht_gen

/-- Every invertible fractional ideal of the nonsquare quadratic order is the product of the
principal ideal of a positive rational and the invertible ideal of a primitive positive-leading
form of the given discriminant. -/
theorem exists_pos_primitive_form_invertibleFractionalIdeal_eq (D : ℤ) [Fact (¬ IsSquare D)]
    (hD : D % 4 = 0 ∨ D % 4 = 1)
    (I : (QuadraticOrder.numberFieldOrder D hD).invertibleProperFractionalIdeals) :
    ∃ (f : BinaryQuadraticForm ℤ) (hf : f.discrim = D) (hp : f.IsPrimitive), 0 < f.a ∧
      ∃ (r : ℚ) (u : (QuadraticAlgebra ℚ (D : ℚ) 0)ˣ), 0 < r ∧
        (u : QuadraticAlgebra ℚ (D : ℚ) 0) = r ∧
        I = toPrincipalIdeal _ _ u * f.invertibleFractionalIdeal D hf hp := by
  obtain ⟨f, hf, hp, ha, r, hr, hscale⟩ := exists_pos_primitive_form_fractionalIdeal_eq D hD
    I.val ((QuadraticOrder.numberFieldOrder D hD).invertible_isProper I)
  have hrK : (r : QuadraticAlgebra ℚ (D : ℚ) 0) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨f, hf, hp, ha, r, Units.mk0 _ hrK, hr, rfl, Units.ext ?_⟩
  rw [Units.val_mul, coe_toPrincipalIdeal, coe_invertibleFractionalIdeal]
  exact hscale

end TauCeti.BinaryQuadraticForm
