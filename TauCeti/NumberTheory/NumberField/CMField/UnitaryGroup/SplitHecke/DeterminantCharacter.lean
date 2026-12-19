/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.GaussianBinomial
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Hecke polynomials of determinant characters at split places

On a vector transforming by an unramified determinant character, every left coset in a
minuscule double coset acts by the same scalar. Thus the eigenvalue is the degree of the
coset times the value of the character on the appropriate power of the uniformizer.
In particular the polynomial for a fixed vector has the geometric progression of roots
`1, q, …, q^(n-1)` for residue cardinality `q`.

In rank one every invertible matrix is the scalar of its determinant, so a vector on which
`U(1)(𝔸_f)` acts by a character and which is spherical at `w` has a Hecke polynomial at `w`
(`Representation.exists_hasSplitHeckePolynomialAt_of_character`).

This computes the polynomial in `New.SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det`
and `New.SiegelWeil.hasHeckePolynomial_qPochhammer` of [lsernau/grh-lean][hecke-transfer].

[hecke-transfer]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/Weil/Unramified/HeckeTransfer.lean
-/

public section

open IsDedekindDomain NumberField Matrix HeckeRing HeckeRing.GLn
open TauCeti TauCeti.finiteAdelicUnitaryGroup
open scoped Pointwise

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w} {v : W}
  (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)

/-- A vector transforming by an unramified determinant character is spherical at `w`. -/
theorem mem_splitSphericalVectors_of_det_character
    (χ : (w.adicCompletion E)ˣ →* A)
    (hχ : ∀ u : (w.adicCompletionIntegers E)ˣ, χ (Units.map (algebraMap _ _ :
      w.adicCompletionIntegers E →+* w.adicCompletion E).toMonoidHom u) = 1)
    (hv : ∀ g, ρ (ofSplitPlace E (Fin n) w hw g) v = χ (GeneralLinearGroup.det g) • v) :
    v ∈ ρ.splitSphericalVectors w hw := by
  rw [mem_splitSphericalVectors_iff_mem_weightSpace, mem_weightSpace]
  intro k
  obtain ⟨g, hg⟩ := k.property
  have hdet : χ (GeneralLinearGroup.det k.val) = 1 := by
    rw [← hg, GeneralLinearGroup.map_det]
    exact hχ _
  simpa [hdet] using hv k.val

/-- On a vector transforming by an unramified determinant character at `w`, the `j`-th
split Hecke operator acts by the Gaussian binomial degree times `χ(π)^j`. -/
theorem splitHeckeOperator_apply_of_det_character
    (χ : (w.adicCompletion E)ˣ →* A)
    (hχ : ∀ u : (w.adicCompletionIntegers E)ˣ, χ (Units.map (algebraMap _ _ :
      w.adicCompletionIntegers E →+* w.adicCompletion E).toMonoidHom u) = 1)
    (hv : ∀ g, ρ (ofSplitPlace E (Fin n) w hw g) v = χ (GeneralLinearGroup.det g) • v)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n) :
    ρ.splitHeckeOperator w hw j v =
      (χ π ^ j * gaussianBinomial (Nat.card (𝓞 E ⧸ w.asIdeal) : A) n j) • v := by
  let R := w.adicCompletionIntegers E
  let K := integralGL R (w.adicCompletion E) (Fin n)
  have hsph := ρ.mem_splitSphericalVectors_of_det_character χ hχ hv
  have hdet : GeneralLinearGroup.det (minusculeDiag π n j) = π ^ j := by
    rw [minusculeDiag_def, det_diagGL]
    simp [Finset.prod_ite, Fin.card_filter_val_lt, hj]
  have hterm (k : K) : ρ (ofSplitPlace E (Fin n) w hw (k.val * minusculeDiag π n j)) v =
      χ π ^ j • v := by
    have hk := (ofSplitPlace_mem_sphericalSubgroup_iff hw).2 k.property
    rw [map_mul, map_mul, mul_apply_eq_comp, hv, hdet, map_pow, map_smul,
      (mem_splitSphericalVectors_iff hw).mp hsph _ hk]
  rw [splitHeckeOperator_apply_eq_finsum hw hϖ hπ j hsph]
  simp only [hterm, finsum_const]
  rw [natCard_quotient_conjAct_minusculeDiag hϖ hπ hj, ← Nat.cast_smul_eq_nsmul A, smul_smul,
    mul_comm (χ π ^ j)]
  congr 2
  exact map_gaussianBinomial (Nat.castRingHom A) _ _ _

section Polynomial

variable {B : Type*} [CommRing B] [Module B W]
  (τ : Representation B (finiteAdelicUnitaryGroup E (Fin n)) W)

/-- A vector transforming by an unramified determinant character at the split place has
monic Hecke polynomial `∏ i < n, (X - χ(π) q^i)`. In the reciprocal convention this is
the finite `q`-Pochhammer polynomial `(χ(π) X; q)_n`. -/
theorem hasSplitHeckePolynomialAt_of_det_character
    (χ : (w.adicCompletion E)ˣ →* B)
    (hχ : ∀ u : (w.adicCompletionIntegers E)ˣ, χ (Units.map (algebraMap _ _ :
      w.adicCompletionIntegers E →+* w.adicCompletion E).toMonoidHom u) = 1)
    (hv : ∀ g, τ (ofSplitPlace E (Fin n) w hw g) v = χ (GeneralLinearGroup.det g) • v)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) :
    τ.HasSplitHeckePolynomialAt w hw v
      (∏ i ∈ Finset.range n,
        (Polynomial.X - Polynomial.C (χ π * (Nat.card (𝓞 E ⧸ w.asIdeal) : B) ^ i))) := by
  have hsph := τ.mem_splitSphericalVectors_of_det_character χ hχ hv
  rw [← glnHeckePolynomial_gaussianBinomial]
  exact hasSplitHeckePolynomialAt_glnHeckePolynomial hsph fun j ↦
    τ.splitHeckeOperator_apply_of_det_character χ hχ hv hϖ hπ j.is_le

/-- A vector fixed by the local split general linear group has Hecke polynomial with
roots `1, q, …, q^(n-1)`, in the monic convention. No uniformizer need be specified. -/
theorem hasSplitHeckePolynomialAt_of_fixed
    (hv : ∀ g, τ (ofSplitPlace E (Fin n) w hw g) v = v) :
    τ.HasSplitHeckePolynomialAt w hw v
      (∏ i ∈ Finset.range n,
        (Polynomial.X - Polynomial.C ((Nat.card (𝓞 E ⧸ w.asIdeal) : B) ^ i))) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
      (w.adicCompletionIntegers E) (w.adicCompletion E)
  simpa using τ.hasSplitHeckePolynomialAt_of_det_character (1 : (w.adicCompletion E)ˣ →* B)
    (fun _ ↦ by simp) (fun g ↦ by simpa using hv g) hϖ hπ

end Polynomial

section RankOne

variable {B M : Type*} [CommRing B] [IsDomain B] [AddCommGroup M] [Module B M]
  [Module.IsTorsionFree B M] {τ : Representation B (finiteAdelicUnitaryGroup E (Fin 1)) M}
  {χ : finiteAdelicUnitaryGroup E (Fin 1) →* Bˣ} {m : M}

/-- **Rank-one criterion.** A vector on which `U(1)(𝔸_f)` acts by a character `χ` and
which is fixed by `K_w` at a split place `w` has a Hecke polynomial at `w`. -/
theorem exists_hasSplitHeckePolynomialAt_of_character
    (hχ : ∀ g, τ g m = (χ g : B) • m) (hK : ∀ x ∈ sphericalSubgroup E (Fin 1) w hw, τ x m = m) :
    ∃ P, τ.HasSplitHeckePolynomialAt w hw m P := by
  obtain rfl | hm := eq_or_ne m 0
  · exact ⟨_, τ.hasSplitHeckePolynomialAt_of_fixed fun g ↦ by simp⟩
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (w.adicCompletionIntegers E) (w.adicCompletion E)
  let ψ : (w.adicCompletion E)ˣ →* B := (Units.coeHom B).comp
    ((χ.comp (ofSplitPlace E (Fin 1) w hw)).comp (GeneralLinearGroup.scalar (Fin 1)))
  refine ⟨_, τ.hasSplitHeckePolynomialAt_of_det_character ψ (fun a ↦ ?_) (fun g ↦ ?_) hϖ hπ⟩
  · have h := hK _ <| (ofSplitPlace_mem_sphericalSubgroup_iff hw).2
      ⟨GeneralLinearGroup.scalar (Fin 1) a, GeneralLinearGroup.map_scalar _ a⟩
    rw [hχ] at h
    exact smul_left_injective B hm (h.trans (one_smul B m).symm)
  · rw [hχ]
    simp only [ψ, MonoidHom.comp_apply, Units.coeHom_apply, ← GeneralLinearGroup.eq_scalar_det]

end RankOne

end Representation
