/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module
public import TauCeti.NumberTheory.ModularForms.Terry.ResiduePairing
public import TauCeti.RingTheory.LaurentSeries.Multiplication
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
/-!
# Native Laurent convolution and the cusp residue pairing

The constant Laurent coefficient of a bilinear product is a finite sum when both series have
lower cutoffs. The same coefficient is the residue of the corresponding cusp function divided
by the coordinate, even when the cusp function has a pole. These identities identify the
coefficient pairing used with inverse-transposed modular representations.

## References

* Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, Section 3.5.
-/
open scoped Complex.UnitDisc ComplexConjugate Manifold Matrix MatrixGroups Pointwise Real Topology
  UpperHalfPlane
open Complex Filter Matrix MulAction NormedSpace Set Topology UpperHalfPlane
public noncomputable section
namespace TauCeti.Terry
/-- Vector Laurent coefficients give the finite contragredient constant pairing. -/
theorem laurentSeries_coeff_zero_sum_mul_eq_finiteCoefficientPairing
    {ι : Type*} [Fintype ι] (p q : ℤ) (A B : ι → LaurentSeries ℂ)
    (a b : ℤ → ι → ℂ)
    (hA : ∀ i n, (A i).coeff n = a n i) (hB : ∀ i n, (B i).coeff n = b n i)
    (ha : ∀ n < p, a n = 0) (hb : ∀ n < q, b n = 0) :
    (∑ i, A i * B i).coeff 0 = finiteCoefficientPairing p q a b := by
  classical
  rw [finiteCoefficientPairing]
  calc
    (∑ i, A i * B i).coeff 0 = ∑ i, (A i * B i).coeff 0 := by simp
    _ = ∑ i, ∑ n ∈ Finset.Icc p (-q), (A i).coeff n * (B i).coeff (-n) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [zero_sub] using LaurentSeries.coeff_mul_eq_sum
        (HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ by
          rw [hA]; exact congrFun (ha n (by exact_mod_cast hn)) i)
        (HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ by
          rw [hB]; exact congrFun (hb n (by exact_mod_cast hn)) i) 0
    _ = ∑ n ∈ Finset.Icc p (-q), ∑ i, (A i).coeff n * (B i).coeff (-n) := by
      rw [Finset.sum_comm]
    _ = ∑ n ∈ Finset.Icc p (-q), a n ⬝ᵥ b (-n) := by
      simp only [hA, hB, dotProduct]
/-- The paired cusp function has the finite coefficient pairing as its constant term. -/
theorem laurentQExpansion_pairedScalar_coeff_zero_eq_finiteCoefficientPairing
    {ι : Type*} [Fintype ι] (width : ℝ) (F G : ℍ → ι → ℂ) (p q : ℤ)
    (a b : ℤ → ι → ℂ)
    (hF : ∀ i, MeromorphicAt (UpperHalfPlane.cuspFunction width (fun z ↦ F z i)) 0)
    (hG : ∀ i, MeromorphicAt (UpperHalfPlane.cuspFunction width (fun z ↦ G z i)) 0)
    (ha : ∀ n < p, a n = 0) (hb : ∀ n < q, b n = 0)
    (hcoeffF : ∀ i n, (UpperHalfPlane.laurentQExpansion width (fun z ↦ F z i)).coeff n = a n i)
    (hcoeffG : ∀ i n, (UpperHalfPlane.laurentQExpansion width (fun z ↦ G z i)).coeff n = b n i) :
    (UpperHalfPlane.laurentQExpansion width (fun y ↦ F y ⬝ᵥ G y)).coeff 0 =
      finiteCoefficientPairing p q a b := by
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_dotProduct width F G hF hG]
  exact laurentSeries_coeff_zero_sum_mul_eq_finiteCoefficientPairing p q _ _ a b
    hcoeffF hcoeffG ha hb

end TauCeti.Terry
