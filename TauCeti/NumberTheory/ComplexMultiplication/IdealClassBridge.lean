/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.NumberTheory.ComplexMultiplication.HomothetyClass
public import TauCeti.NumberTheory.ModularForms.LevelOne.MultiplierModularEquation
public import TauCeti.NumberTheory.ModularForms.LevelOne.SingularModuli
import Mathlib.NumberTheory.NumberField.Norm

/-!
# Quadratic periods of ideal classes

Normalizing an embedded ideal lattice preserves both its elliptic invariant and its
multiplier ring. A nonreal element of the order then gives an integral quadratic
equation for the normalized period.

## Provenance

The ideal-lattice and singular-modulus steps are based on Xiangmiao Yin’s
[ideal-class argument](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Orders.lean#L1308)
and [proof of Cox’s Theorem 11.1](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L40-L77).

## References

* D. A. Cox, *Primes of the Form x² + ny²*, second edition, §11.A.
-/

public section

open NumberField UpperHalfPlane

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}
variable {σ : K →+* ℂ}

/-- A nonreal embedding of a number field takes a nonreal value on each order. -/
theorem exists_im_ne_zero (O : NumberFieldOrder K) (hσ : ¬ ComplexEmbedding.IsReal σ) :
    ∃ a : O.toSubalgebra, (σ a).im ≠ 0 := by
  by_contra! h
  apply hσ
  apply ComplexEmbedding.isReal_iff.mpr
  apply IsLocalization.ringHom_ext (nonZeroDivisors O.toSubalgebra)
  exact RingHom.ext fun a ↦ Complex.conj_eq_iff_im.mpr (h a)

/-- The normalized period of an ideal represents its elliptic invariant and every
element of the order acts on its period lattice. -/
theorem exists_jInvariant_eq_j_and_mem_leftOrder (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (I : O.nonzeroFractionalIdeals) :
    ∃ τ : ℍ, O.jInvariant hK hσ I = TauCeti.ModularForm.j τ ∧
      ∀ a : O.toSubalgebra, σ a ∈ τ.periodPair.lattice.leftOrder := by
  obtain ⟨L, hL⟩ := exists_periodPair_lattice_eq hK hσ (nonZeroDivisors.ne_zero I.property)
  obtain ⟨u, τ, hτ⟩ := L.exists_lattice_eq_smul_periodPair
  refine ⟨τ, ?_, fun a ↦ ?_⟩
  · rw [jInvariant_eq hK hσ I hL, PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul hτ,
      weierstrassCurve_j_periodPair]
  · have h : σ a ∈ L.lattice.leftOrder.toSubring := by
      rw [toSubring_leftOrder_lattice_eq_map hL]
      exact Subring.mem_map.mpr ⟨a, O.order_le_multiplierRing I a.property, rfl⟩
    change σ a ∈ L.lattice.leftOrder at h
    rwa [hτ, PeriodPair.leftOrder_lattice_smul] at h

/-- Every ideal class of an imaginary quadratic order has a quadratic period. -/
theorem exists_quadratic_jInvariant_eq_j (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (I : O.nonzeroFractionalIdeals) :
    ∃ (τ : ℍ) (a b c : ℤ), O.jInvariant hK hσ I = TauCeti.ModularForm.j τ ∧
      a ≠ 0 ∧ (a : ℂ) * τ ^ 2 + b * τ + c = 0 := by
  obtain ⟨τ, hj, hmul⟩ := exists_jInvariant_eq_j_and_mem_leftOrder hK hσ I
  obtain ⟨v, hv⟩ := O.exists_im_ne_zero hσ
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp
    (Submodule.mem_leftOrder_iff.mp (hmul v) _ τ.periodPair.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp
    (Submodule.mem_leftOrder_iff.mp (hmul v) _ τ.periodPair.ω₂_mem_lattice)
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hab hcd
  refine ⟨τ, c, d - a, -b, hj, ?_, ?_⟩
  · rintro rfl
    simp only [Int.cast_zero, zero_mul, zero_add] at hcd
    simp [← hcd] at hv
  · push_cast
    linear_combination τ * hcd - hab

/-- The elliptic invariant of any nonzero fractional ideal of an imaginary quadratic
order is an algebraic integer (Cox, Theorem 11.1(i)). -/
theorem isIntegral_jInvariant (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (I : O.nonzeroFractionalIdeals) :
    IsIntegral ℤ (O.jInvariant hK hσ I) := by
  obtain ⟨τ, a, b, c, hj, ha, hτ⟩ := exists_quadratic_jInvariant_eq_j hK hσ I
  rw [hj]
  exact TauCeti.ModularForm.isIntegral_j_of_quadratic ha hτ

end TauCeti.GlobalNumberFields.NumberFieldOrder

namespace TauCeti.GlobalNumberFields.IdealClassMonoid

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}
variable {σ : K →+* ℂ}

/-- The elliptic invariant of an ideal class is an algebraic integer. -/
theorem isIntegral_jInvariant (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : IdealClassMonoid O) :
    IsIntegral ℤ (c.jInvariant hK hσ) := by
  obtain ⟨I, rfl⟩ := mk_surjective O c
  rw [jInvariant_mk]
  exact NumberFieldOrder.isIntegral_jInvariant hK hσ I

end TauCeti.GlobalNumberFields.IdealClassMonoid

namespace NumberField.ComplexEmbedding

/-- At a nonreal embedding of a quadratic number field the norm is the squared
complex modulus. -/
theorem normSq_eq_norm_of_finrank_eq_two {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {σ : K →+* ℂ} (hσ : ¬ IsReal σ) (a : K) :
    Complex.normSq (σ a) = (Algebra.norm ℚ a : ℝ) := by
  classical
  have hne : σ ≠ conjugate σ := fun h ↦ hσ (isReal_iff.mpr h.symm)
  have huniv : ({σ, conjugate σ} : Finset (K →+* ℂ)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ, NumberField.Embeddings.card, hK, Finset.card_pair hne])
  have h : ((Algebra.norm ℚ a : ℚ) : ℂ) = (Complex.normSq (σ a) : ℂ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ a), Algebra.norm_eq_prod_embeddings ℚ ℂ a,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ : K →+* ℂ => φ a)
        (fun φ : K →ₐ[ℚ] ℂ => φ a) (fun φ => by simp [RingHom.equivRatAlgHom]),
      ← huniv, Finset.prod_pair hne, conjugate_coe_eq, Complex.mul_conj]
  exact_mod_cast h.symm

end NumberField.ComplexEmbedding

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}
variable {σ : K →+* ℂ}

/-- An order element with squarefree field norm gives a cyclic self-isogeny equation
for the period representing each ideal invariant. -/
theorem exists_isRoot_cyclicIsogenyPolynomial_of_norm (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (I : O.nonzeroFractionalIdeals)
    {n : ℕ} (hn : Squarefree n) {a : 𝓞 K} (ha : a ∈ O.toRingOfIntegers)
    (hN : Algebra.norm ℤ a = (n : ℤ)) :
    have : NeZero n := ⟨hn.ne_zero⟩
    ∃ τ : ℍ, O.jInvariant hK hσ I = TauCeti.ModularForm.j τ ∧
      (TauCeti.ModularForm.cyclicIsogenyPolynomial n TauCeti.ModularForm.j τ).IsRoot
        (O.jInvariant hK hσ I) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨τ, hj, hmul⟩ := exists_jInvariant_eq_j_and_mem_leftOrder hK hσ I
  refine ⟨τ, hj, ?_⟩
  rw [hj]
  apply TauCeti.ModularForm.isRoot_cyclicIsogenyPolynomial_j_of_mem_leftOrder hn
    (hmul ⟨a, O.mem_toRingOfIntegers.mp ha⟩)
  rw [ComplexEmbedding.normSq_eq_norm_of_finrank_eq_two hK hσ, ← Algebra.coe_norm_int, hN]
  norm_cast

end TauCeti.GlobalNumberFields.NumberFieldOrder
