/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.Fields
import TauCeti.Algebra.Module.Submodule.MultiplierRing
import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Finite
import TauCeti.NumberTheory.ModularForms.Integral.CoefficientModule
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The coefficient field of a newform is a number field

For a normalised full eigenform on `Γ₁(N)`, every Fourier coefficient is an algebraic integer.
This includes weight one and the coefficients at primes dividing the level. The coefficient
field `ℚ(a_n(f) : n ≥ 1)` of a newform is a number field.

The coefficients of a cusp form belong to a finitely generated `ℤ`-module. The Hecke recurrence
at a prime `p` shows that multiplication by `a_p` preserves a nonzero finitely generated
`ℤ`-module, proving integrality. The recurrences then give integrality at all indices. A finite
subset of the coefficients generates their `ℤ`-span and hence the coefficient field over `ℚ`.

## Main results

* `HeckeRing.GL2.Eigenform.isIntegral_qExpansion_coeff`: the Fourier coefficients of a normalised
  full eigenform are algebraic integers.
* `HeckeRing.GL2.Newform.isIntegral_qExpansion_coeff`: the newform specialisation.
* `HeckeRing.GL2.Newform.qExpansion_coeff_mem_algebraicClosure`: the Fourier coefficients of a
  newform lie in the algebraic closure of `ℚ` in `ℂ`.
* `TauCeti.numberField_CoefficientField`: the coefficient field of a newform is a number field.

## Provenance

The eigenvalue homomorphism follows the AINTLIB `LeanModularForms`
project (Chris Birkbeck, Apache-2.0), `Labels/NewformOrbit.lean`. The finite-module argument
proves integrality and the number-field result in every weight. It is adapted from LeanBridge
(Apache-2.0, revision `ac7c63720660`),
`ForMathlib/NumberTheory/ModularForms/Newform/CoefficientIntegrality.lean`. David Kurniadi
Angdinata also formalized the all-weight number-field result in LeanBridge's
[GaloisOrbit.lean, lines 122–132](https://github.com/CBirkbeck/LeanBridge/blob/ac7c63720660d7eb627d0436dbf087afd2a1bf5a/LeanBridge/ForMathlib/NumberTheory/ModularForms/Newform/GaloisOrbit.lean#L122-L132).

## References

* P. Deligne and J.-P. Serre, [*Formes modulaires de poids 1*](https://doi.org/10.24033/asens.1277),
  Proposition 2.7.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  Chapter 3.
* [T. Miyake, *Modular forms*][miyake1989], Section 4.5.
-/

public section

noncomputable section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2

open scoped MatrixGroups NumberField

namespace TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ}

private theorem qExpansion_coeff_one_smul (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (c : ℂ) :
    (qExpansion 1 ⇑(c • f.toCuspForm)).coeff 1 = c := by
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (one_mem_strictPeriods_Gamma1_map N), PowerSeries.coeff_smul, h₁, smul_eq_mul, mul_one]

private theorem apply_eq_qExpansion_coeff_one_smul (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (T : heckeTCuspPrimeAlgebra N k) :
    T.val f.toCuspForm = (qExpansion 1 (T.val f.toCuspForm)).coeff 1 • f.toCuspForm := by
  obtain ⟨T, hT⟩ := T
  rw [heckeTCuspPrimeAlgebra_def] at hT
  obtain ⟨c, hc⟩ := exists_smul_eq_of_mem_adjoin (v := f.toCuspForm) (by
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    exact ⟨_, f.heckeTCuspNat_eq_eigenvalue_smul hp⟩) hT
  rw [hc, qExpansion_coeff_one_smul f h₁]

/-- The eigenvalue homomorphism of a normalised full eigenform on the prime-index Hecke
algebra. -/
def _root_.HeckeRing.GL2.Eigenform.eigenvalueHom (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) : heckeTCuspPrimeAlgebra N k →ₐ[ℤ] ℂ :=
  (heckeTCuspPrimeAlgebra N k).val.eigenvalueHomOfJointEigenvector
    (fun T ↦ (qExpansion 1 (T.val f.toCuspForm)).coeff 1) f.toCuspForm f.ne_zero fun T ↦
      Module.End.mem_eigenspace_iff.mpr (apply_eq_qExpansion_coeff_one_smul f h₁ T)

/-- The eigenvalue of an operator in the prime-index Hecke algebra on a normalised full
eigenform is the first Fourier coefficient of its image. -/
@[simp]
theorem _root_.HeckeRing.GL2.Eigenform.eigenvalueHom_apply (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (T : heckeTCuspPrimeAlgebra N k) :
    f.eigenvalueHom h₁ T = (qExpansion 1 (T.val f.toCuspForm)).coeff 1 := by
  rw [Eigenform.eigenvalueHom, AlgHom.eigenvalueHomOfJointEigenvector_apply]

/-- A normalised full eigenform is an eigenvector of every operator in the prime-index Hecke
algebra, with eigenvalue given by its eigenvalue homomorphism. -/
theorem _root_.HeckeRing.GL2.Eigenform.heckeTCuspPrimeAlgebra_apply_eq_eigenvalueHom_smul
    (f : Eigenform N k) (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1)
    (T : heckeTCuspPrimeAlgebra N k) :
    T.val f.toCuspForm = f.eigenvalueHom h₁ T • f.toCuspForm := by
  rw [Eigenform.eigenvalueHom_apply]
  exact apply_eq_qExpansion_coeff_one_smul f h₁ T

/-- On a prime-index Hecke operator, the eigenvalue homomorphism of a normalised full eigenform
is its corresponding Fourier coefficient. -/
theorem _root_.HeckeRing.GL2.Eigenform.eigenvalueHom_heckeTCuspNat (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) {p : ℕ} (hp : p.Prime) :
    f.eigenvalueHom h₁ ⟨_, heckeTCuspNat_mem_heckeTCuspPrimeAlgebra N k hp⟩ =
      (qExpansion 1 f.toCuspForm).coeff p := by
  rw [Eigenform.eigenvalueHom_apply, f.heckeTCuspNat_eq_eigenvalue_smul hp,
    qExpansion_coeff_one_smul f h₁]
  exact (f.qExpansion_coeff_eq_eigenvalue h₁ ⟨p, hp.pos⟩).symm

/-- The prime Hecke recurrence makes the coefficient span stable under multiplication by the
prime coefficient whenever the recurrence's character factor preserves that span. -/
private theorem prime_coeff_mem_leftOrder (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (R : Subalgebra ℤ ℂ) {p : ℕ} (hp : p.Prime)
    (hc : (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1) ∈
      (Submodule.span R (Set.range fun n : ℕ ↦ (qExpansion 1 f.toCuspForm).coeff n)).leftOrder) :
    (qExpansion 1 f.toCuspForm).coeff p ∈
      (Submodule.span R (Set.range fun n : ℕ ↦ (qExpansion 1 f.toCuspForm).coeff n)).leftOrder := by
  let a (n : ℕ) := (qExpansion 1 f.toCuspForm).coeff n
  let W := Submodule.span R (Set.range a)
  rw [Submodule.mem_leftOrder_iff]
  intro z hz
  have ha (m : ℕ) : a m ∈ W := Submodule.subset_span (Set.mem_range_self m)
  have hT := f.heckeTCuspNat_eq_eigenvalue_smul hp
  rw [← f.qExpansion_coeff_eq_eigenvalue h₁ ⟨p, hp.pos⟩] at hT
  have hrec := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom
    hp f.mem_charSpace (a p)).mp hT
  apply (Submodule.image_span_subset (LinearMap.mulLeft R (a p)) (Set.range a) W).2
    (fun x hx ↦ ?_) ⟨z, hz, rfl⟩
  obtain ⟨m, rfl⟩ := hx
  simp only [LinearMap.mulLeft_apply, a]
  rw [← eq_sub_iff_add_eq.mp (hrec m)]
  refine W.add_mem (ha _) ?_
  split_ifs
  · exact Submodule.mem_leftOrder_iff.mp hc _ (ha _)
  · exact W.zero_mem

/-- The Fourier coefficients of a normalised full eigenform are algebraic integers. -/
theorem _root_.HeckeRing.GL2.Eigenform.isIntegral_qExpansion_coeff (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (n : ℕ) :
    IsIntegral ℤ ((qExpansion 1 f.toCuspForm).coeff n) := by
  by_cases hk : k ≤ 0
  · rw [CuspForm.qExpansion_eq_zero_of_weight_nonpos hk f.toCuspForm, map_zero]
    exact isIntegral_zero
  let a (m : ℕ) := (qExpansion 1 f.toCuspForm).coeff m
  let R := Algebra.adjoin ℤ (Set.range fun u : (ZMod N)ˣ ↦ (f.χ u : ℂ))
  have : Module.Finite ℤ R := by
    refine Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) ?_
    rintro _ ⟨u, rfl⟩
    exact f.χ.isIntegral_coe_apply u
  let W := Submodule.span R (Set.range a)
  have hW : (W.restrictScalars ℤ).FG := by
    apply Submodule.FG.restrictScalars
    simpa [W, Submodule.span_span_of_tower] using
      f.toCuspForm.fg_span_range_qExpansion_coeff.span (A := R)
  have hc (p : ℕ) :
      (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1) ∈ R := by
    refine mul_mem (MulChar.apply_mem_of_forall_unit _ R (fun u ↦ ?_) _) ?_
    · rw [MulChar.ofUnitHom_coe]
      exact Algebra.subset_adjoin ⟨u, rfl⟩
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k - 1 = m := ⟨(k - 1).toNat, by omega⟩
      rw [hm, zpow_natCast]
      exact pow_mem (natCast_mem R p) m
  have hmul (p : ℕ) :
      (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1) ∈ W.leftOrder := by
    simpa only [Subalgebra.algebraMap_apply] using W.leftOrder.algebraMap_mem (⟨_, hc p⟩ : R)
  have hone : (1 : ℂ) ∈ W := h₁ ▸ Submodule.subset_span (Set.mem_range_self 1)
  apply hW.isIntegral_of_mem_multiplierRing ((W.restrictScalars_mem ℤ 1).mpr hone)
  -- Restricting scalars leaves the underlying additive subgroup unchanged.
  have hgroup : (W.restrictScalars ℤ).toAddSubgroup = W.toAddSubgroup := rfl
  rw [hgroup, ← W.toSubring_leftOrder, Subalgebra.mem_toSubring]
  exact f.qExpansion_coeff_mem_of_forall_prime h₁ W.leftOrder
    (fun p hp ↦ prime_coeff_mem_leftOrder f h₁ R hp (hmul p)) (fun p _ ↦ hmul p) n

/-- The eigenvalues of every element of the prime-index Hecke algebra on a normalised full
eigenform are algebraic integers. -/
theorem _root_.HeckeRing.GL2.Eigenform.isIntegral_eigenvalueHom (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (T : heckeTCuspPrimeAlgebra N k) :
    IsIntegral ℤ (f.eigenvalueHom h₁ T) := by
  let primes := Set.range fun p : {p : ℕ // p.Prime} ↦ @heckeTCuspNat N _ k p ⟨p.property.ne_zero⟩
  let generators := (heckeTCuspPrimeAlgebra N k).val ⁻¹' primes
  have hgen : Algebra.adjoin ℤ generators = ⊤ := by
    dsimp only [generators]
    rw [heckeTCuspPrimeAlgebra_def]
    exact Algebra.adjoin_adjoin_coe_preimage
  refine (f.eigenvalueHom h₁).isIntegral_of_adjoin_eq_top hgen ?_ T
  rintro ⟨_, hx⟩ ⟨⟨p, hp⟩, rfl⟩
  rw [f.eigenvalueHom_heckeTCuspNat h₁ hp]
  exact f.isIntegral_qExpansion_coeff h₁ p

/-- The Fourier coefficients of a newform are algebraic integers, including at bad primes. -/
theorem _root_.HeckeRing.GL2.Newform.isIntegral_qExpansion_coeff (f : Newform N k)
    (n : ℕ) : IsIntegral ℤ ((qExpansion 1 f.toCuspForm).coeff n) := by
  simpa using f.toEigenform.isIntegral_qExpansion_coeff f.toEigenform_qExpansion_coeff_one n

/-- The Fourier coefficients of a newform are algebraic numbers. -/
theorem _root_.HeckeRing.GL2.Newform.qExpansion_coeff_mem_algebraicClosure (f : Newform N k)
    (n : ℕ) : (qExpansion 1 f.toCuspForm).coeff n ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.mpr ((f.isIntegral_qExpansion_coeff n).tower_top (A := ℚ)).isAlgebraic

/-- The field generated by the Fourier coefficients of a newform is a number field. -/
instance numberField_CoefficientField (f : Newform N k) : NumberField (CoefficientField f) := by
  let K := IntermediateField.adjoin ℚ (Set.range fun n : ℕ ↦ (qExpansion 1 f.toCuspForm).coeff n)
  have : FiniteDimensional ℚ K := f.toCuspForm.finiteDimensional_adjoin_range_qExpansion_coeff
    fun n ↦ ((f.isIntegral_qExpansion_coeff n).tower_top (A := ℚ)).isAlgebraic
  have hle : CoefficientField f ≤ K := (CoefficientField_le_iff f K).mpr fun n ↦
    IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self (n : ℕ))
  have := FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)
  exact { }

/-- Every coefficient belongs to the image of the ring of integers of the coefficient field. -/
theorem _root_.HeckeRing.GL2.Newform.qExpansion_coeff_mem_range_ringOfIntegers
    (f : Newform N k) (n : ℕ) :
    (qExpansion 1 f.toCuspForm).coeff n ∈
      (algebraMap (𝓞 (CoefficientField f)) ℂ).range := by
  cases n with
  | zero => simp [f.qExpansion_coeff_zero]
  | succ n =>
    let a : CoefficientField f := ⟨_, coeff_mem_CoefficientField f ⟨n + 1, by omega⟩⟩
    have ha : IsIntegral ℤ a :=
      (isIntegral_algebraMap_iff (B := ℂ)).mp (f.isIntegral_qExpansion_coeff (n + 1))
    refine ⟨⟨a, ha⟩, ?_⟩
    refine (IsScalarTower.algebraMap_apply (𝓞 (CoefficientField f)) (CoefficientField f) ℂ
      ⟨a, ha⟩).trans ?_
    exact (congrArg (algebraMap (CoefficientField f) ℂ)
      (NumberField.RingOfIntegers.map_mk a ha)).trans (IntermediateField.algebraMap_apply _ a)

end TauCeti
