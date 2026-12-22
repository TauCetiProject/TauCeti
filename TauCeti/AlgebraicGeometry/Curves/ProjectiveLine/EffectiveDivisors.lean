/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.ClosedPoints
public import Mathlib.Data.Finsupp.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Factorization
import Mathlib.Data.Finsupp.Option
import TauCeti.RingTheory.Polynomial.Monic.Count

/-!
# Effective divisors on the projective line

Effective divisors of degree `d` on the projective line over `k` are parameterized by the monic
polynomials of degree at most `d`. The multiplicities of the finite points are the exponents of
the monic irreducible factors. The missing degree is the multiplicity at the infinite place.
Over a finite field of size `q` this gives `1 + q + ⋯ + q ^ d` divisors of degree `d`.
-/

public section

open AlgebraicGeometry CategoryTheory Finset _root_.Polynomial UniqueFactorizationMonoid

open TauCeti.Polynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

noncomputable section

variable (k : Type u) [Field k]

open SchemeWeilDivisor

private theorem domCongr_equivMonicIrreducible_apply
    (D : CodimensionOnePoint (projectiveLine k) →₀ ℕ) (q : Option (MonicIrreducible k)) :
    Finsupp.domCongr (equivMonicIrreducible k).symm D q = D (equivMonicIrreducible k q) := by
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_symm_apply]

private def divisorEquivMonicWithInfinity : (CodimensionOnePoint (projectiveLine k) →₀ ℕ) ≃
    ℕ × {p : k[X] // p.Monic} :=
  (Finsupp.domCongr (equivMonicIrreducible k).symm).toEquiv.trans
    (Finsupp.optionEquiv.trans (Equiv.prodCongr (Equiv.refl ℕ) (finsuppMonicFactorization k)))

private theorem divisorEquivMonicWithInfinity_fst
    (D : CodimensionOnePoint (projectiveLine k) →₀ ℕ) :
    (divisorEquivMonicWithInfinity k D).1 = D (equivMonicIrreducible k none) := by
  simp [divisorEquivMonicWithInfinity, Finsupp.domCongr_apply]

private theorem divisorEquivMonicWithInfinity_snd
    (D : CodimensionOnePoint (projectiveLine k) →₀ ℕ) :
    (divisorEquivMonicWithInfinity k D).2 =
      finsuppMonicFactorization k (Finsupp.domCongr (equivMonicIrreducible k).symm D).some := by
  simp [divisorEquivMonicWithInfinity, Finsupp.optionEquiv_apply]

private theorem degree_divisorEquivMonicWithInfinity
    (D : CodimensionOnePoint (projectiveLine k) →₀ ℕ) :
    D.sum (fun x n ↦ (projectiveLine k ↘ Spec (.of k)).residueDegree x * n) =
      (divisorEquivMonicWithInfinity k D).1 +
        (divisorEquivMonicWithInfinity k D).2.val.natDegree := by
  let R := (projectiveLine k ↘ Spec (.of k)).residueDegree
  let e := equivMonicIrreducible k
  let D' := Finsupp.domCongr e.symm D
  have hD' : D' = Finsupp.domCongr e.symm D := rfl
  have hsum : D'.sum (fun x n ↦ R (e x) * n) = D.sum (fun x n ↦ R x * n) := by
    rw [hD', Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.sum_mapDomain_index_inj e.symm.injective]
    simp only [Equiv.apply_symm_apply]
  rw [← hsum, Finsupp.sum_option_index _ _ (fun _ ↦ mul_zero _)
    fun _ _ _ ↦ mul_add _ _ _]
  simp only [R, e, residueDegree_equivMonicIrreducible_none, one_mul,
    residueDegree_equivMonicIrreducible_some]
  rw [divisorEquivMonicWithInfinity_fst, divisorEquivMonicWithInfinity_snd,
    coe_finsuppMonicFactorization_apply, natDegree_finsuppMonicFactorization, hD',
    domCongr_equivMonicIrreducible_apply]

/-- Residue-degree-weighted effective divisors of degree `d` on the projective line correspond
to monic polynomials of degree at most `d`. The multiplicity at the infinite place determines
the difference between `d` and the polynomial degree. -/
def effectiveDivisorEquivMonic (d : ℕ) :
    EffectiveDivisorOfRelativeDegree (projectiveLine k ↘ Spec (.of k)) d ≃
      {p : k[X] // p.Monic ∧ p.natDegree ≤ d} :=
  (EffectiveDivisorOfRelativeDegree.equivFinsupp (projectiveLine k ↘ Spec (.of k)) d).trans
    (((divisorEquivMonicWithInfinity k).subtypeEquiv fun D ↦ by
      rw [degree_divisorEquivMonicWithInfinity]).trans (monicWithDegreeDeficitEquiv k d))

private theorem coe_effectiveDivisorEquivMonic_apply {d : ℕ}
    (D : EffectiveDivisorOfRelativeDegree (projectiveLine k ↘ Spec (.of k)) d) :
    (effectiveDivisorEquivMonic k d D).val =
      (divisorEquivMonicWithInfinity k
        (EffectiveDivisorOfRelativeDegree.equivFinsupp
          (projectiveLine k ↘ Spec (.of k)) d D).val).2.val := by
  simp only [effectiveDivisorEquivMonic, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    coe_monicWithDegreeDeficitEquiv_apply]

/-- The finite-point multiplicities, indexed by monic irreducible polynomials. -/
def finitePointMultiplicities {d : ℕ}
    (D : EffectiveDivisorOfRelativeDegree (projectiveLine k ↘ Spec (.of k)) d) :
    MonicIrreducible k →₀ ℕ :=
  (Finsupp.domCongr (equivMonicIrreducible k).symm
    (EffectiveDivisorOfRelativeDegree.equivFinsupp (projectiveLine k ↘ Spec (.of k)) d D).val).some

/-- The multiplicity indexed by a polynomial is the coefficient of its finite point. -/
@[simp]
theorem finitePointMultiplicities_apply {d : ℕ}
    (D : EffectiveDivisorOfRelativeDegree (projectiveLine k ↘ Spec (.of k)) d)
    (q : MonicIrreducible k) :
    finitePointMultiplicities k D q =
      (WeilDivisor.coeff D.val (equivMonicIrreducible k (some q))).toNat := by
  simp only [finitePointMultiplicities, Finsupp.some_apply, domCongr_equivMonicIrreducible_apply,
    EffectiveDivisorOfRelativeDegree.equivFinsupp_apply]

/-- The polynomial of an effective divisor is the product of its finite factors raised to their
multiplicities. -/
@[simp]
theorem effectiveDivisorEquivMonic_apply_prod {d : ℕ}
    (D : EffectiveDivisorOfRelativeDegree (projectiveLine k ↘ Spec (.of k)) d) :
    (effectiveDivisorEquivMonic k d D).val =
      (finitePointMultiplicities k D).prod (fun q n ↦ q.val ^ n) := by
  rw [coe_effectiveDivisorEquivMonic_apply, divisorEquivMonicWithInfinity_snd,
    finitePointMultiplicities, coe_finsuppMonicFactorization_apply]

/-- The multiplicity at the infinite place is the total degree less the degree of the finite
monic polynomial. -/
theorem effectiveDivisorEquivMonic_natDegree {d : ℕ}
    (D : EffectiveDivisorOfRelativeDegree (projectiveLine k ↘ Spec (.of k)) d) :
    (effectiveDivisorEquivMonic k d D).val.natDegree +
      (WeilDivisor.coeff D.val (equivMonicIrreducible k none)).toNat = d := by
  have hdegree := (EffectiveDivisorOfRelativeDegree.equivFinsupp
    (projectiveLine k ↘ Spec (.of k)) d D).property
  rw [degree_divisorEquivMonicWithInfinity, divisorEquivMonicWithInfinity_fst,
    EffectiveDivisorOfRelativeDegree.equivFinsupp_apply] at hdegree
  rw [coe_effectiveDivisorEquivMonic_apply, add_comm]
  exact hdegree

open Classical in
/-- The finite-point multiplicity is the number of occurrences of its polynomial factor. -/
theorem count_normalizedFactors_effectiveDivisorEquivMonic [DecidableEq k[X]] {d : ℕ}
    (D : EffectiveDivisorOfRelativeDegree (projectiveLine k ↘ Spec (.of k)) d)
    (q : MonicIrreducible k) :
    (normalizedFactors (effectiveDivisorEquivMonic k d D).val).count q.val =
      (WeilDivisor.coeff D.val (equivMonicIrreducible k (some q))).toNat := by
  rw [coe_effectiveDivisorEquivMonic_apply, divisorEquivMonicWithInfinity_snd,
    ← finsuppMonicFactorization_symm_apply, Equiv.symm_apply_apply, Finsupp.some_apply,
    domCongr_equivMonicIrreducible_apply, EffectiveDivisorOfRelativeDegree.equivFinsupp_apply]

open Classical in
/-- Inverse divisor classification assigns the normalized-factor count at each finite point. -/
@[simp]
theorem effectiveDivisorEquivMonic_symm_apply_some [DecidableEq k[X]] {d : ℕ}
    (p : {p : k[X] // p.Monic ∧ p.natDegree ≤ d}) (q : MonicIrreducible k) :
    WeilDivisor.coeff ((effectiveDivisorEquivMonic k d).symm p).val
      (equivMonicIrreducible k (some q)) = (normalizedFactors p.val).count q.val := by
  have hD := ((effectiveDivisorEquivMonic k d).symm p).property.1
  have h := (WeilDivisor.nonneg_iff _).mp hD (equivMonicIrreducible k (some q))
  rw [← Int.toNat_of_nonneg h, ← count_normalizedFactors_effectiveDivisorEquivMonic,
    Equiv.apply_symm_apply]

/-- Inverse divisor classification assigns the degree deficit at the infinite point. -/
@[simp]
theorem effectiveDivisorEquivMonic_symm_apply_none {d : ℕ}
    (p : {p : k[X] // p.Monic ∧ p.natDegree ≤ d}) :
    WeilDivisor.coeff ((effectiveDivisorEquivMonic k d).symm p).val (equivMonicIrreducible k none) =
      d - p.val.natDegree := by
  have h := effectiveDivisorEquivMonic_natDegree k ((effectiveDivisorEquivMonic k d).symm p)
  rw [Equiv.apply_symm_apply] at h
  have hD := ((effectiveDivisorEquivMonic k d).symm p).property.1
  have hnonneg := (WeilDivisor.nonneg_iff _).mp hD (equivMonicIrreducible k none)
  omega

variable [Finite k]

/-- Over a field of cardinality `q`, the number of effective divisors of degree `d`
on the projective line is `1 + q + ⋯ + q ^ d`. -/
theorem card_effectiveDivisorOfDegree (d : ℕ) :
    Nat.card (EffectiveDivisorOfRelativeDegree (projectiveLine k ↘ Spec (.of k)) d) =
      ∑ n ∈ Finset.range (d + 1), Nat.card k ^ n := by
  have (n : Fin (d + 1)) : Finite {p : k[X] // p.Monic ∧ p.natDegree = n.val} := by
    rw [← Set.coe_ofPred, Set.finite_coe_iff]
    exact finite_setOf_monic_natDegree_eq k n.val
  have hc (n : Fin (d + 1)) :
      Nat.card {p : k[X] // p.Monic ∧ p.natDegree = n.val} = Nat.card k ^ n.val := by
    rw [← Set.coe_ofPred, Nat.card_coe_set_eq, ncard_setOf_monic_natDegree_eq]
  rw [Nat.card_congr (effectiveDivisorEquivMonic k d), Nat.card_congr (boundedMonicEquiv k d).symm,
    Nat.card_sigma]
  simp_rw [hc]
  exact Fin.sum_univ_eq_sum_range _ _

/-- Over a field of cardinality `q`, the projective line has `q ^ 2 + q + 1` effective divisors
of degree two. -/
theorem card_effectiveDivisorOfDegree_two :
    Nat.card (EffectiveDivisorOfRelativeDegree (projectiveLine k ↘ Spec (.of k)) 2) =
      Nat.card k ^ 2 + Nat.card k + 1 := by
  rw [card_effectiveDivisorOfDegree]
  simp [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]

end

end TauCeti.AlgebraicGeometry.projectiveLine
