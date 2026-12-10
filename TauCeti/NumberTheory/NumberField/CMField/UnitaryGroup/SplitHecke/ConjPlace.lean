/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Adjoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion

/-!
# Duality of the split Hecke operators at a place and at its conjugate

Let `w` be a split finite place of a CM field `E` (`conj w ≠ w`), `ρ` a representation of the
finite adelic unitary group `G_f` of rank `n`, and `T_{w,j}` its Hecke operators at `w`
(`Representation.splitHeckeOperator`). On vectors spherical at `w`, the operator `T_{conj w, j}` is
the operator of the inverse double coset `K η_j⁻¹ K` at `w`
(`Representation.splitHeckeOperator_conjPlace_apply`), and `K η_j⁻¹ K = η_n⁻¹ K η_{n-j} K` with
`η_n` central. This gives the inversion formula `T_{conj w, j} = T_{w,n}⁻¹ T_{w,n-j}`, in the form
`T_{w,n} T_{conj w, j} = T_{w,n-j}`, which needs no inverse.

For the monic Hecke polynomials `H_w = ∑ (-1)^i q_w^{i(i-1)/2} t_i X^{n-i}` (with `t_i` the
eigenvalue of `T_{w,i}`) of a vector of rank `k + 1` spherical at `w` and `conj w`, it gives
`H_w(0) · [X^k] H_{conj w} = q_w^k · [X] H_w`.

## Main results

* `Representation.splitHeckeOperator_last_apply`: `T_{w,n}` acts as the central element
  `ι_w(η_n)` on vectors spherical at `w`.
* `Representation.splitHeckeOperator_conjPlace_apply_eq_inv`:
  `T_{conj w, j} = ρ(ι_w(η_n))⁻¹ T_{w,n-j}`.
* `Representation.splitHeckeOperator_apply_conjPlace_apply`: `T_{w,n} T_{conj w, j} = T_{w,n-j}`.
* `Representation.HasSplitHeckePolynomialAt.coeff_zero_mul_coeff_conjPlace`:
  `H_w(0) · [X^k] H_{conj w} = q_w^k · [X] H_w` in rank `k + 1`.

## Attribution

Adapted from `New.Selmer.coeff_zero_mul_coeff_star` of grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField HeckeRing.GLn Polynomial
open Matrix NumberField.IsCMField TauCeti TauCeti.finiteAdelicUnitaryGroup
open scoped Pointwise

namespace Representation

section Operators

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {v : W}

/-- **`T_{w,n}` is the central element `ι_w(η_n)`** on vectors spherical at `w`, where
`η_n = diag(π, …, π)` for the image `π` of a uniformizer `ϖ`. -/
theorem splitHeckeOperator_last_apply {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ.splitHeckeOperator w hw n v =
      ρ (ofSplitPlace E (Fin n) w hw (minusculeDiag π n n)) v := by
  set K := integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)
  have hz : ∀ g, g * minusculeDiag π n n = minusculeDiag π n n * g :=
    Subgroup.mem_center_iff.1 (minusculeDiag_self_mem_center π n)
  have hvK := (mem_splitSphericalVectors_iff_mem_weightSpace hw).1 hv
  rw [splitHeckeOperator_eq hw ρ hϖ hπ, doubleCosetOperator_apply_eq_finsum _ hvK]
  -- `η_n` is central, so `K ∩ η_n K η_n⁻¹ = K` and there is a single term
  have hK : (ConjAct.toConjAct (minusculeDiag π n n) • K).subgroupOf K = ⊤ := by
    refine eq_top_iff.2 fun k _ ↦ ?_
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
      ConjAct.toConjAct_smul, inv_inv, mul_assoc, hz, inv_mul_cancel_left]
    exact k.property
  have : Subsingleton (K ⧸ (ConjAct.toConjAct (minusculeDiag π n n) • K).subgroupOf K) := by
    rw [hK]
    exact QuotientGroup.subsingleton_quotient_top
  have : Unique (K ⧸ (ConjAct.toConjAct (minusculeDiag π n n) • K).subgroupOf K) := Unique.mk' _
  rw [finsum_unique, hz, MonoidHom.comp_apply, map_mul, map_mul, mul_apply_eq_comp]
  congr 1
  simpa using mem_weightSpace.1 hvK (Quotient.out _)

/-- **Inversion of the Hecke operators at `conj w`.** On vectors spherical at `w`,
`T_{conj w, j} = ρ(ι_w(η_n))⁻¹ ∘ T_{w, n-j}`, where `η_n = diag(π, …, π)` for the image `π` of a
uniformizer `ϖ` of `E_w`. -/
theorem splitHeckeOperator_conjPlace_apply_eq_inv {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (hv : v ∈ ρ.splitSphericalVectors w hw)
    (j : ℕ) :
    ρ.splitHeckeOperator w.conjPlace (conjPlace_conjPlace_ne hw) j v =
      ρ (ofSplitPlace E (Fin n) w hw (minusculeDiag π n n))⁻¹
        (ρ.splitHeckeOperator w hw (n - j) v) := by
  rw [splitHeckeOperator_conjPlace_apply hw hϖ hπ j hv, splitHeckeOperator_eq hw ρ hϖ hπ,
    ← map_inv]
  exact doubleCosetOperator_inv_minusculeDiag_apply _ π j
    ((mem_splitSphericalVectors_iff_mem_weightSpace hw).1 hv)

/-- **`T_{w,n} ∘ T_{conj w, j} = T_{w, n-j}`** on vectors spherical at `w`. -/
theorem splitHeckeOperator_apply_conjPlace_apply (hv : v ∈ ρ.splitSphericalVectors w hw)
    (j : ℕ) :
    ρ.splitHeckeOperator w hw n
        (ρ.splitHeckeOperator w.conjPlace (conjPlace_conjPlace_ne hw) j v) =
      ρ.splitHeckeOperator w hw (n - j) v := by
  have hw' := conjPlace_conjPlace_ne hw
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers E)
  let π := Units.mk0 (algebraMap _ (w.adicCompletion E) ϖ)
    ((IsFractionRing.injective _ _).ne hϖ.ne_zero)
  have hx : ρ.splitHeckeOperator w.conjPlace hw' j v ∈ ρ.splitSphericalVectors w hw := by
    rw [← splitSphericalVectors_conjPlace hw hw']
    exact splitHeckeOperator_apply_mem_splitSphericalVectors hw'
      (by rwa [splitSphericalVectors_conjPlace hw hw']) j
  rw [splitHeckeOperator_last_apply hw hϖ (π := π) rfl hx,
    splitHeckeOperator_conjPlace_apply_eq_inv hw hϖ (π := π) rfl hv, ← mul_apply_eq_comp,
    ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

end Operators

section Polynomial

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {w : HeightOneSpectrum (𝓞 E)}
  (hw : w.conjPlace ≠ w) {A W : Type*} [CommRing A] [AddCommMonoid W] [Module A W] {v : W}

/-- **The Hecke polynomials at `w` and `conj w`.** If `v` has Hecke polynomials `H_w` at `w` and
`H_{conj w}` at `conj w` in rank `k + 1`, and `a ↦ a • v` is injective, then
`H_w(0) · [X^k] H_{conj w} = q_w^k · [X] H_w`. -/
theorem HasSplitHeckePolynomialAt.coeff_zero_mul_coeff_conjPlace {k : ℕ}
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin (k + 1))) W}
    {P P' : A[X]}
    (hv : Function.Injective (fun a : A ↦ a • v)) (hP : ρ.HasSplitHeckePolynomialAt w hw v P)
    (hP' : ρ.HasSplitHeckePolynomialAt w.conjPlace (conjPlace_conjPlace_ne hw) v P') :
    P.coeff 0 * P'.coeff k = (Nat.card (𝓞 E ⧸ w.asIdeal) : A) ^ k * P.coeff 1 := by
  have hsph := hP.mem_splitSphericalVectors
  obtain ⟨t, rfl, ht⟩ := hP.exists_eigenvalues
  obtain ⟨s, rfl, hs⟩ := hP'.exists_eigenvalues
  have hq : Nat.card (𝓞 E ⧸ w.conjPlace.asIdeal) = Nat.card (𝓞 E ⧸ w.asIdeal) := by
    simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using absNorm_asIdeal_conjPlace w
  have hrel (i : Fin (k + 2)) : s i * t (Fin.last (k + 1)) = t i.rev := by
    have key := splitHeckeOperator_apply_conjPlace_apply hw hsph i
    have h1 := ht (Fin.last (k + 1))
    have h2 := ht i.rev
    rw [Fin.val_last] at h1
    rw [Fin.val_rev, show k + 1 + 1 - (i + 1) = k + 1 - i by omega] at h2
    rw [hs i, map_smul, h1, h2, smul_smul] at key
    exact hv key
  have h := coeff_glnHeckePolynomial_sub_mul_coeff_zero
    (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t hrel 1
  rw [hq]
  simpa [Fin.val_one, mul_comm] using h

end Polynomial

end Representation
