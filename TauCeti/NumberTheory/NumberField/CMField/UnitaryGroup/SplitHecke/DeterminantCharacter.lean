/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.GaussianBinomial
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Hecke polynomials of determinant characters at split places

On a vector transforming by an unramified determinant character, every left coset in a
minuscule double coset acts by the same scalar. Thus the eigenvalue is the degree of the
coset times the value of the character on the appropriate power of the uniformizer.
In particular the polynomial for a fixed vector has the geometric progression of roots
`1, q, …, q^(n-1)` for residue cardinality `q`.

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
  have hcard : Nat.card (IsLocalRing.ResidueField R) = Nat.card (𝓞 E ⧸ w.asIdeal) :=
    Nat.card_congr (w.residueFieldEquivAdicCompletionIntegers (K := E)).symm.toEquiv
  have hdeg := degree_minusculeCoset (n := n) hϖ hπ hj
  rw [minusculeCoset_def, HeckeCoset.degree_mk, Subgroup.relIndex, hcard] at hdeg
  rw [← Subgroup.index, hdeg, ← Nat.cast_smul_eq_nsmul A, smul_smul, mul_comm (χ π ^ j)]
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
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers E)
  let π := Units.mk0 (algebraMap _ (w.adicCompletion E) ϖ)
    ((IsFractionRing.injective _ _).ne hϖ.ne_zero)
  simpa using τ.hasSplitHeckePolynomialAt_of_det_character (1 : (w.adicCompletion E)ˣ →* B)
    (fun _ ↦ by simp) (fun g ↦ by simpa using hv g) hϖ (π := π) rfl

end Polynomial

end Representation
