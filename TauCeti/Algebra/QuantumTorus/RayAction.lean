/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.Algebra.QuantumTorus.Completion

import TauCeti.FieldTheory.RatFunc.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.RingTheory.MvPowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Quantum ray automorphisms and the quantum dilogarithm

For a based quantum torus `TauCeti.QuantumTorus R L u β` over a commutative ring `R`, an
alternating form `β`, a ray exponent `n : L`, and a unit power series `G ∈ 1 + T R⟦T⟧`,
conjugation by `G(z^n)` acts on every full-lattice monomial `z^p` (`p : L`) with `r = β n p` via
`Ad_{G(z^n)}(z^p) = z^p G(q^{2r} z^n) G(z^n)⁻¹`.

This file formalizes:
* `TauCeti.QuantumTorus.quantumRayMultiplier` (`G(q^{2r} T) G(T)⁻¹`) and
  `TauCeti.QuantumTorus.quantumRayCoeff`, together with their functoriality under coefficient
  ring maps and inversion `G ↦ G⁻¹`.
* Finite-order evaluations `TauCeti.QuantumTorus.evalTrunc` on the full quantum torus and exact
  coefficientwise ray-conjugation identities for all `p : L`, including off-ray vanishing.
* Continuous power-series evaluations `TauCeti.QuantumTorus.evalCompletion` into the completed
  positive subalgebra and the completed ray-conjugation formula, identified with
  `TauCeti.QuantumTorus.completedConjugationAction` over commutative `ℚ`-algebras.
* The quantum dilogarithm `TauCeti.QuantumTorus.quantumDilog` (`Ψ_q`), its difference equation
  `Ψ_q(q² T) = (1 + q T) Ψ_q(T)`, uniqueness, finite-product formulas for all `r : ℤ`, and
  explicit `RatFunc ℚ` checks for `r = 1, 2`.

## References

* T. Nakanishi, *Cluster algebras and scattering diagrams*, §2.3, equations (2.14) and (2.21).
-/

public section

namespace TauCeti.QuantumTorus

section Multiplier

variable {R S L : Type*} [CommRing R] [CommRing S] [AddCommGroup L]

/-- The power series factor `G(q^{2r} T) * G(T)⁻¹` governing conjugation of a monomial with
pairing `r = β n p`. -/
noncomputable def quantumRayMultiplier (u : Rˣ) (r : ℤ) (G : PowerSeries R) : PowerSeries R :=
  PowerSeries.rescale ((u ^ (2 * r) : Rˣ) : R) G * G.invOfUnit 1

@[simp]
theorem constantCoeff_quantumRayMultiplier (u : Rˣ) (r : ℤ) {G : PowerSeries R}
    (hG : PowerSeries.constantCoeff G = 1) :
    PowerSeries.constantCoeff (quantumRayMultiplier u r G) = 1 := by
  rw [quantumRayMultiplier, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    hG, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one, mul_one]

/-- For `G ∈ 1 + T R⟦T⟧`, the multipliers of `G` and of its inverse `G⁻¹` are mutually inverse. -/
theorem quantumRayMultiplier_mul_invOfUnit (u : Rˣ) (r : ℤ) {G : PowerSeries R}
    (hG : PowerSeries.constantCoeff G = 1) :
    quantumRayMultiplier u r G * quantumRayMultiplier u r (G.invOfUnit 1) = 1 := by
  have hinv : (G.invOfUnit 1).invOfUnit 1 = G := by
    have h := PowerSeries.invOfUnit_invOfUnit (φ := G) (u := 1) (by rwa [Units.val_one])
    rwa [inv_one] at h
  have hres : PowerSeries.rescale ((u ^ (2 * r) : Rˣ) : R) G *
      PowerSeries.rescale ((u ^ (2 * r) : Rˣ) : R) (G.invOfUnit 1) = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit G 1 hG, map_one]
  rw [quantumRayMultiplier, quantumRayMultiplier, hinv]
  calc
    (PowerSeries.rescale ((u ^ (2 * r) : Rˣ) : R) G * G.invOfUnit 1) *
        (PowerSeries.rescale ((u ^ (2 * r) : Rˣ) : R) (G.invOfUnit 1) * G)
      = (PowerSeries.rescale ((u ^ (2 * r) : Rˣ) : R) G *
          PowerSeries.rescale ((u ^ (2 * r) : Rˣ) : R) (G.invOfUnit 1)) *
        (G.invOfUnit 1 * G) := by ring
    _ = 1 := by rw [hres, PowerSeries.invOfUnit_mul G 1 hG, mul_one]

/-- Coefficient ring maps intertwine `quantumRayMultiplier`. -/
theorem map_quantumRayMultiplier (φ : R →+* S) {u : Rˣ} {u' : Sˣ} (hφ : φ (u : R) = u')
    (r : ℤ) (G : PowerSeries R) :
    (quantumRayMultiplier u r G).map φ = quantumRayMultiplier u' r (G.map φ) := by
  have hmap : Units.map φ.toMonoidHom u = u' := Units.ext hφ
  have hu : φ ((u ^ (2 * r) : Rˣ) : R) = ((u' ^ (2 * r) : Sˣ) : S) :=
    (Units.coe_map φ.toMonoidHom (u ^ (2 * r))).symm.trans (by rw [map_zpow, hmap])
  rw [quantumRayMultiplier, map_mul, ← PowerSeries.rescale_map, hu,
    PowerSeries.map_invOfUnit_ringHom, map_one, quantumRayMultiplier]

/-- The scalar coefficient `q^{-j * β n p} * coeff j (G(q^{2 * β n p} T) G(T)⁻¹)` at degree
`p + j • n` in `Ad_{G(z^n)}(z^p)`. -/
noncomputable def quantumRayCoeff (u : Rˣ) (β : LinearMap.BilinForm ℤ L) (n p : L)
    (G : PowerSeries R) (j : ℕ) : R :=
  ((u ^ (-(j : ℤ) * β n p) : Rˣ) : R) * PowerSeries.coeff j (quantumRayMultiplier u (β n p) G)

/-- Coefficient ring maps preserve `quantumRayCoeff`. -/
theorem map_quantumRayCoeff (φ : R →+* S) {u : Rˣ} {u' : Sˣ} (hφ : φ (u : R) = u')
    (β : LinearMap.BilinForm ℤ L) (n p : L) (G : PowerSeries R) (j : ℕ) :
    φ (quantumRayCoeff u β n p G j) = quantumRayCoeff u' β n p (G.map φ) j := by
  have hmap : Units.map φ.toMonoidHom u = u' := Units.ext hφ
  have hu : φ ((u ^ (-(j : ℤ) * β n p) : Rˣ) : R) = ((u' ^ (-(j : ℤ) * β n p) : Sˣ) : S) :=
    (Units.coe_map φ.toMonoidHom (u ^ (-(j : ℤ) * β n p))).symm.trans (by rw [map_zpow, hmap])
  rw [quantumRayCoeff, quantumRayCoeff, map_mul, hu, ← map_quantumRayMultiplier φ hφ (β n p) G,
    PowerSeries.coeff_map]

end Multiplier

section FullLatticeTrunc

variable {R L : Type*} [CommRing R] [AddCommGroup L]

/-- Evaluate the degree-`≤ k` truncation of a power series at the monomial `z^n` in the full
quantum torus `QuantumTorus R L u β`. -/
noncomputable def evalTrunc (u : Rˣ) (β : LinearMap.BilinForm ℤ L) (n : L) (k : ℕ)
    (G : PowerSeries R) : QuantumTorus R L u β :=
  ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff j G • monomial u β (j • n)

/-- For an alternating form, left multiplication by `z^p` twists the degree-`j` term of the
truncated evaluation `H(z^n)` by `q^{-j β(n, p)}`:
`z^p H(z^n) = ∑_{j ≤ k} q^{-j β(n, p)} coeff j H • z^{p + j n}`. -/
theorem monomial_mul_evalTrunc (hβ : β.IsAlt) (n p : L) (k : ℕ) (H : PowerSeries R) :
    monomial u β p * evalTrunc u β n k H =
      ∑ j ∈ Finset.range (k + 1),
        (((u ^ (-(j : ℤ) * β n p) : Rˣ) : R) * PowerSeries.coeff j H) •
          monomial u β (p + j • n) := by
  rw [evalTrunc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.mul_smul_comm, monomial_mul_monomial, smul_smul, mul_comm (PowerSeries.coeff j H)]
  have hexp : β p (j • n) = -(j : ℤ) * β n p := by
    rw [← natCast_zsmul n j, map_smul, smul_eq_mul, ← hβ.neg_eq n p]
    ring
  rw [hexp]

/-- For an alternating form, moving `z^p` from the right to the left of a truncated evaluation
rescales the variable: `G(z^n) z^p = z^p G(q^{2 β(n, p)} z^n)` at every finite order `k`. -/
theorem evalTrunc_mul_monomial (hβ : β.IsAlt) (n p : L) (k : ℕ) (G : PowerSeries R) :
    evalTrunc u β n k G * monomial u β p =
      monomial u β p *
        evalTrunc u β n k (PowerSeries.rescale ((u ^ (2 * β n p) : Rˣ) : R) G) := by
  rw [evalTrunc, Finset.sum_mul, monomial_mul_evalTrunc hβ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_mul_assoc, monomial_mul_monomial, add_comm (j • n) p, smul_smul,
    PowerSeries.coeff_rescale]
  have hexp : (u ^ β (j • n) p : Rˣ) =
      (u ^ (-(j : ℤ) * β n p) : Rˣ) * (u ^ (2 * β n p) : Rˣ) ^ j := by
    rw [← natCast_zsmul n j, LinearMap.map_smul₂, smul_eq_mul, ← zpow_natCast, ← zpow_mul,
      ← zpow_add]
    congr 1
    ring
  rw [hexp, Units.val_mul, Units.val_pow_eq_pow_val]
  congr 1
  ring

private theorem evalTrunc_mul_evalTrunc (hβ : β.IsAlt) (n : L) (k : ℕ) (F H : PowerSeries R) :
    evalTrunc (u := u) β n k F * evalTrunc u β n k H =
      ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
        (PowerSeries.coeff a F * PowerSeries.coeff b H) • monomial u β ((a + b) • n) := by
  rw [evalTrunc, evalTrunc, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, monomial_mul_monomial,
    ← add_nsmul, hβ.nsmul_nsmul n a b, zpow_zero, Units.val_one, one_smul]

private theorem mul_evalTrunc_coeff {p n : L} (hβ : β.IsAlt)
    (hinj : Function.Injective fun j : ℕ ↦ j • n) (k : ℕ) (F H : PowerSeries R)
    {j : ℕ} (hj : j ≤ k) :
    (basis u β).repr (monomial u β p * (evalTrunc u β n k F * evalTrunc u β n k H))
        (p + j • n) =
      ((u ^ (-(j : ℤ) * β n p) : Rˣ) : R) * PowerSeries.coeff j (F * H) := by
  classical
  rw [evalTrunc_mul_evalTrunc hβ n k F H, Finset.mul_sum]
  simp only [Finset.mul_sum, Algebra.mul_smul_comm, monomial_mul_monomial, smul_smul, map_sum,
    map_smul, basis_repr_monomial, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  have hsum : ∀ a ∈ Finset.range (k + 1),
      (∑ b ∈ Finset.range (k + 1),
        (if p + (a + b) • n = p + j • n then 1 else 0) *
          (((u ^ β p ((a + b) • n) : Rˣ) : R) *
            (PowerSeries.coeff a F * PowerSeries.coeff b H))) =
      if a ≤ j then
        ((u ^ (-(j : ℤ) * β n p) : Rˣ) : R) *
          (PowerSeries.coeff a F * PowerSeries.coeff (j - a) H)
      else 0 := by
    intro a _
    split_ifs with haj
    · rw [Finset.sum_eq_single (j - a)]
      · have hexp : β p (j • n) = -(j : ℤ) * β n p := by
          rw [← natCast_zsmul n j, map_smul, smul_eq_mul, ← hβ.neg_eq n p]
          ring
        rw [Nat.add_sub_cancel' haj]
        simp only [ite_true, one_mul, hexp]
      · intro b _ hbne
        have hneq : p + (a + b) • n ≠ p + j • n := fun he ↦ hbne (by
          have : a + b = j := hinj (add_left_cancel he)
          omega)
        simp [hneq]
      · intro hmem
        exfalso
        exact hmem (Finset.mem_range.mpr (by omega))
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hneq : p + (a + b) • n ≠ p + j • n := fun he ↦ haj (by
        have : a + b = j := hinj (add_left_cancel he)
        omega)
      simp [hneq]
  rw [Finset.sum_congr rfl fun a ha ↦ by simpa only [mul_comm, mul_assoc] using hsum a ha]
  have hflt : (Finset.range (k + 1)).filter (fun a ↦ a ≤ j) = Finset.range (j + 1) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hflt, PowerSeries.coeff_mul, Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- For every `p : L` and `j ≤ k`, when `n` has injective natural multiples, the `p + j • n`
coefficient of `Ad_{G(z^n)}(z^p)` truncated at order `k` equals `quantumRayCoeff u β n p G j`.
For a nonzero `n` in a positive monoid, `TauCeti.PositiveDegrees.nsmul_injective` supplies
`hinj`. -/
theorem basis_repr_evalTrunc_conjugation (hβ : β.IsAlt)
    (hinj : Function.Injective fun j : ℕ ↦ j • n) (p : L) (k : ℕ) (G : PowerSeries R)
    {j : ℕ} (hj : j ≤ k) :
    (basis u β).repr
        (evalTrunc u β n k G * monomial u β p * evalTrunc u β n k (G.invOfUnit 1))
        (p + j • n) =
      quantumRayCoeff u β n p G j := by
  rw [evalTrunc_mul_monomial hβ n p k G, mul_assoc]
  exact mul_evalTrunc_coeff hβ hinj k (PowerSeries.rescale ((u ^ (2 * β n p) : Rˣ) : R) G)
    (G.invOfUnit 1) hj

/-- Every coefficient outside `{p + j • n | j ≤ 2 * k}` vanishes in the truncated conjugation
`evalTrunc u β n k G * monomial u β p * evalTrunc u β n k H`. -/
theorem basis_repr_evalTrunc_conjugation_eq_zero_of_forall_ne (hβ : β.IsAlt) (n p q : L) (k : ℕ)
    (G H : PowerSeries R) (hq : ∀ j ≤ k + k, q ≠ p + j • n) :
    (basis u β).repr (evalTrunc u β n k G * monomial u β p * evalTrunc u β n k H) q = 0 := by
  classical
  rw [evalTrunc_mul_monomial hβ n p k G, mul_assoc, evalTrunc, evalTrunc, Finset.sum_mul_sum,
    Finset.mul_sum]
  simp only [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    monomial_mul_monomial, smul_smul, map_sum, map_smul, basis_repr_monomial,
    Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
  have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb' : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hne : p + (a • n + b • n) ≠ q := fun he ↦
    hq (a + b) (Nat.add_le_add ha' hb') (by rw [add_nsmul, he])
  simp [hne]

end FullLatticeTrunc

section CompletionEval

variable {R S L : Type*} [CommRing R] [CommRing S] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (β : LinearMap.BilinForm ℤ L)

/-- Evaluate a truncated power series at `positiveMonomial d u β n hn` in `positiveSubalgebra`. -/
noncomputable def positiveEvalTrunc (n : L) (hn : n ∈ d.monoid) (k : ℕ)
    (G : PowerSeries R) : positiveSubalgebra d u β :=
  ∑ j ∈ Finset.range (k + 1),
    PowerSeries.coeff j G • positiveMonomial d u β (j • n) (d.monoid.nsmul_mem hn j)

@[simp]
theorem coe_positiveEvalTrunc (n : L) (hn : n ∈ d.monoid) (k : ℕ) (G : PowerSeries R) :
    (positiveEvalTrunc d u β n hn k G : QuantumTorus R L u β) = evalTrunc u β n k G := by
  simp only [positiveEvalTrunc, evalTrunc, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul,
    coe_positiveMonomial]

private theorem positiveEvalTrunc_eq_aeval (hβ : β.IsAlt) (n : L) (hn : n ∈ d.monoid)
    (k : ℕ) (G : PowerSeries R) :
    positiveEvalTrunc d u β n hn k G =
      Polynomial.aeval (positiveMonomial d u β n hn) (G.trunc (k + 1)) := by
  rw [positiveEvalTrunc, Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, positiveMonomial_pow hβ]

private noncomputable def evalQuotient (hβ : β.IsAlt) (n : L) (hn : n ∈ d.monoid)
    (hn0 : n ≠ 0) (k : ℕ) :
    PowerSeries R →ₐ[R] (positiveSubalgebra d u β ⧸ (positiveFiltration d u β).ideal (k + 1)) where
  toFun G := Ideal.Quotient.mk _ (positiveEvalTrunc d u β n hn k G)
  map_one' := by
    rw [positiveEvalTrunc_eq_aeval d u β hβ, PowerSeries.trunc_one, map_one, map_one]
  map_mul' G H := by
    simp only [positiveEvalTrunc_eq_aeval d u β hβ, ← Ideal.Quotient.mkₐ_eq_mk R]
    let m := Ideal.Quotient.mkₐ R ((positiveFiltration d u β).ideal (k + 1))
      (positiveMonomial d u β n hn)
    have hm : m ^ (k + 1) = 0 := by
      rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
        positiveMonomial_pow hβ]
      exact (positiveMonomial_mem_positiveFiltration_ideal_iff (k + 1) _).mpr
        (Or.inl (d.le_degree_nsmul hn hn0 (k + 1)))
    -- The two truncations agree below degree `k + 1`, so their difference is a multiple of
    -- `X ^ (k + 1)`, which evaluates to zero at `m`.
    obtain ⟨r, hr⟩ : Polynomial.X ^ (k + 1) ∣
        (G * H).trunc (k + 1) - G.trunc (k + 1) * H.trunc (k + 1) := by
      refine Polynomial.X_pow_dvd_iff.mpr fun j hj ↦ ?_
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc,
        ite_eq_left_iff.mpr fun h ↦ (h hj).elim, PowerSeries.coeff_mul,
        Polynomial.coeff_mul, sub_eq_zero]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
      have hab' : a + b = j := Finset.mem_antidiagonal.mp hab
      rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
        ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
      ← Polynomial.aeval_algHom_apply, ← map_mul, ← sub_eq_zero, ← map_sub, hr, map_mul, map_pow,
      Polynomial.aeval_X, hm, zero_mul]
  map_zero' := by
    rw [positiveEvalTrunc_eq_aeval d u β hβ, map_zero, map_zero, map_zero]
  map_add' G H := by
    let I := (positiveFiltration d u β).ideal (k + 1)
    have hadd (a b : positiveSubalgebra d u β) :
        Ideal.Quotient.mk I (a + b) = Ideal.Quotient.mk I a + Ideal.Quotient.mk I b :=
      (Ideal.Quotient.mk I).map_add a b
    rw [← hadd, positiveEvalTrunc_eq_aeval d u β hβ, positiveEvalTrunc_eq_aeval d u β hβ,
      positiveEvalTrunc_eq_aeval d u β hβ, map_add, map_add]
  commutes' r := by
    rw [positiveEvalTrunc_eq_aeval d u β hβ, ← PowerSeries.C_eq_algebraMap, PowerSeries.trunc_C,
      Polynomial.aeval_C]
    rfl

private theorem evalQuotient_apply (hβ : β.IsAlt) (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    (k : ℕ) (G : PowerSeries R) :
    evalQuotient d u β hβ n hn hn0 k G =
      Ideal.Quotient.mk ((positiveFiltration d u β).ideal (k + 1))
        (positiveEvalTrunc d u β n hn k G) :=
  rfl

private theorem factor_evalQuotient (hβ : β.IsAlt) (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    {k l : ℕ} (hkl : k ≤ l) :
    (Ideal.Quotient.factorₐ R ((positiveFiltration d u β).antitone
        (Nat.add_le_add_right hkl 1))).comp (evalQuotient d u β hβ n hn hn0 l) =
      evalQuotient d u β hβ n hn hn0 k := by
  ext G
  rw [AlgHom.comp_apply, evalQuotient_apply, evalQuotient_apply, Ideal.Quotient.factorₐ_apply_mk,
    Ideal.Quotient.eq, positiveEvalTrunc, positiveEvalTrunc]
  have hsub : ∑ j ∈ Finset.range (l + 1),
        PowerSeries.coeff j G • positiveMonomial d u β (j • n) (d.monoid.nsmul_mem hn j) -
      ∑ j ∈ Finset.range (k + 1),
        PowerSeries.coeff j G • positiveMonomial d u β (j • n) (d.monoid.nsmul_mem hn j) =
      ∑ j ∈ Finset.Ico (k + 1) (l + 1),
        PowerSeries.coeff j G • positiveMonomial d u β (j • n) (d.monoid.nsmul_mem hn j) := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hkl 1), add_sub_cancel_left]
  rw [hsub]
  refine Ideal.sum_mem _ fun j hj ↦ smul_positiveMonomial_mem_positiveFiltration_ideal _ _ ?_
  exact (Int.ofNat_le.mpr (Finset.mem_Ico.mp hj).1).trans (d.le_degree_nsmul hn hn0 j)

/-- Evaluate a power series continuously at `z^n` in the completed positive subalgebra. -/
noncomputable def evalCompletion (hβ : β.IsAlt) (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0) :
    PowerSeries R →ₐ[R] (positiveFiltration d u β).completion :=
  (positiveFiltration d u β).liftₐ (evalQuotient d u β hβ n hn hn0)
    (fun hkl ↦ factor_evalQuotient d u β hβ n hn hn0 hkl)

@[simp]
theorem projection_evalCompletion (hβ : β.IsAlt) (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    (k : ℕ) (G : PowerSeries R) :
    (positiveFiltration d u β).projection k (evalCompletion d u β hβ n hn hn0 G) =
      Ideal.Quotient.mk ((positiveFiltration d u β).ideal (k + 1))
        (positiveEvalTrunc d u β n hn k G) :=
  (positiveFiltration d u β).projection_liftₐ (evalQuotient d u β hβ n hn hn0) _ k G

@[simp]
theorem evalCompletion_X (hβ : β.IsAlt) (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0) :
    evalCompletion d u β hβ n hn hn0 PowerSeries.X =
      (positiveFiltration d u β).toCompletion (positiveMonomial d u β n hn) := by
  apply (positiveFiltration d u β).completion_ext
  intro k
  rw [projection_evalCompletion, AlgFiltration.projection_toCompletion]
  cases k with
  | zero =>
    have h0 : positiveEvalTrunc d u β n hn 0 PowerSeries.X = 0 := by
      simp [positiveEvalTrunc]
    have h1 : Ideal.Quotient.mk ((positiveFiltration d u β).ideal 1)
        (positiveMonomial d u β n hn) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact (positiveMonomial_mem_positiveFiltration_ideal_iff 1 _).mpr
        (Or.inl (d.degree_pos hn hn0))
    rw [h0, map_zero, h1]
  | succ k =>
    rw [positiveEvalTrunc_eq_aeval d u β hβ, PowerSeries.trunc_X, Polynomial.aeval_X]

/-- For `G ∈ 1 + T R⟦T⟧`, `G(z^n) * G(z^n)⁻¹ = 1` in the completed positive subalgebra. -/
theorem evalCompletion_mul_invOfUnit (hβ : β.IsAlt) (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    {G : PowerSeries R} (hG : PowerSeries.constantCoeff G = 1) :
    evalCompletion d u β hβ n hn hn0 G *
        evalCompletion d u β hβ n hn hn0 (G.invOfUnit 1) = 1 := by
  rw [← map_mul, PowerSeries.mul_invOfUnit G 1 hG, map_one]

/-- For `G ∈ 1 + T R⟦T⟧`, `G(z^n)⁻¹ * G(z^n) = 1` in the completed positive subalgebra. -/
theorem invOfUnit_mul_evalCompletion (hβ : β.IsAlt) (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    {G : PowerSeries R} (hG : PowerSeries.constantCoeff G = 1) :
    evalCompletion d u β hβ n hn hn0 (G.invOfUnit 1) *
        evalCompletion d u β hβ n hn hn0 G = 1 := by
  rw [← map_mul, PowerSeries.invOfUnit_mul G 1 hG, map_one]

/-- Coefficient ring homomorphisms intertwine `evalCompletion`. -/
theorem mapCompletionRingHom_evalCompletion (hβ : β.IsAlt) (φ : R →+* S)
    {u' : Sˣ} (hφ : φ (u : R) = u') (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    (G : PowerSeries R) :
    mapCompletionRingHom (d := d) β φ hφ (evalCompletion d u β hβ n hn hn0 G) =
      evalCompletion d u' β hβ n hn hn0 (G.map φ) := by
  apply (positiveFiltration d u' β).completion_ext
  intro k
  rw [projection_mapCompletionRingHom, projection_evalCompletion,
    Ideal.quotientMap_mk, projection_evalCompletion]
  congr 1
  rw [positiveEvalTrunc, positiveEvalTrunc, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mapPositiveRingHom_smul, PowerSeries.coeff_map, mapPositiveRingHom_positiveMonomial]

/-- Completed conjugation by `G(z^n)` on a positive monomial `z^p` equals right multiplication
by `quantumRayMultiplier u (β n p) G` evaluated at `z^n`. -/
theorem evalCompletion_conjugation_monomial (hβ : β.IsAlt) (n p : L) (hn : n ∈ d.monoid)
    (hn0 : n ≠ 0) (hp : p ∈ d.monoid) (G : PowerSeries R) :
    evalCompletion d u β hβ n hn hn0 G *
        (positiveFiltration d u β).toCompletion (positiveMonomial d u β p hp) *
        evalCompletion d u β hβ n hn hn0 (G.invOfUnit 1) =
      (positiveFiltration d u β).toCompletion (positiveMonomial d u β p hp) *
        evalCompletion d u β hβ n hn hn0 (quantumRayMultiplier u (β n p) G) := by
  have hcomm : evalCompletion d u β hβ n hn hn0 G *
        (positiveFiltration d u β).toCompletion (positiveMonomial d u β p hp) =
      (positiveFiltration d u β).toCompletion (positiveMonomial d u β p hp) *
        evalCompletion d u β hβ n hn hn0
          (PowerSeries.rescale ((u ^ (2 * β n p) : Rˣ) : R) G) := by
    apply (positiveFiltration d u β).completion_ext
    intro k
    have hproj := fun x y ↦ ((positiveFiltration d u β).projection k).map_mul x y
    have hmk := fun x y ↦
      (Ideal.Quotient.mk ((positiveFiltration d u β).ideal (k + 1))).map_mul x y
    rw [hproj, hproj, projection_evalCompletion, projection_evalCompletion,
      AlgFiltration.projection_toCompletion, ← hmk, ← hmk]
    congr 1
    apply Subtype.ext
    simpa only [Subalgebra.coe_mul, coe_positiveEvalTrunc, coe_positiveMonomial] using
      evalTrunc_mul_monomial hβ n p k G
  rw [hcomm, mul_assoc, ← map_mul, quantumRayMultiplier]

end CompletionEval

section CompletedBCHComparison

variable {R L : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (β : LinearMap.BilinForm ℤ L)

open scoped TauCeti.QuantumTorus

/-- The degree-`≤ k` truncation `∑_{1 ≤ j ≤ k} coeff j Lseries • z^{j n}` of `Lseries`
evaluated at `z^n`, as an element of the strictly positive Lie algebra. The constant coefficient
of `Lseries` is discarded. -/
noncomputable def rayLieTrunc (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (k : ℕ)
    (Lseries : PowerSeries R) : strictlyPositiveSubmodule d u β :=
  ∑ j ∈ (Finset.Icc 1 k).attach,
    PowerSeries.coeff j.val Lseries •
      positiveLieMonomial d u β (j.val • n) (d.monoid.nsmul_mem hn j.val)
        (d.nsmul_ne_zero hn hn0 (Finset.mem_Icc.mp j.property).1)

omit [Algebra ℚ R] in
/-- When `Lseries` has zero constant coefficient, `rayLieTrunc` is the truncated evaluation
`positiveEvalTrunc` of `Lseries` at `z^n`. -/
theorem val_rayLieTrunc {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (k : ℕ)
    {Lseries : PowerSeries R} (hL : PowerSeries.constantCoeff Lseries = 0) :
    (rayLieTrunc d u β n hn hn0 k Lseries).val = positiveEvalTrunc d u β n hn k Lseries := by
  rw [rayLieTrunc, positiveEvalTrunc, Submodule.coe_sum]
  simp only [Submodule.coe_smul, val_positiveLieMonomial]
  rw [Finset.sum_attach (f := fun j ↦ PowerSeries.coeff j Lseries •
    positiveMonomial d u β (j • n) (d.monoid.nsmul_mem hn j))]
  have hr : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hr, Finset.sum_insert (by simp), PowerSeries.coeff_zero_eq_constantCoeff_apply, hL,
    zero_smul, zero_add]

private theorem rayLieTrunc_sub_mem_degreeIdeal [DecidableEq L] {n : L} (hn : n ∈ d.monoid)
    (hn0 : n ≠ 0) {k l : ℕ} (hkl : k ≤ l) (Lseries : PowerSeries R) :
    rayLieTrunc d u β n hn hn0 l Lseries - rayLieTrunc d u β n hn hn0 k Lseries ∈
      d.degreeIdeal (fun m ↦ (strictlyPositiveGrading d u β m).restrictScalars ℚ) k := by
  have hmem : ∀ j ∈ Finset.Ioc k l, ∀ (hj0 : j • n ≠ 0),
      PowerSeries.coeff j Lseries •
        positiveLieMonomial d u β (j • n) (d.monoid.nsmul_mem hn j) hj0 ∈
      d.degreeSubmodule (fun m ↦ (strictlyPositiveGrading d u β m).restrictScalars ℚ) k := by
    intro j hj hj0
    have hjk : (k : ℤ) < d.degree (j • n) :=
      (Int.ofNat_lt.mpr (Finset.mem_Ioc.mp hj).1).trans_le (d.le_degree_nsmul hn hn0 j)
    refine PositiveDegrees.le_degreeSubmodule _ _ hjk ?_
    rw [Submodule.restrictScalars_mem]
    refine Submodule.smul_mem _ _ (positiveLieMonomial_mem_strictlyPositiveGrading
      (d.monoid.nsmul_mem hn j) hj0)
  have hval : (rayLieTrunc d u β n hn hn0 l Lseries - rayLieTrunc d u β n hn hn0 k Lseries) ∈
      d.degreeSubmodule (fun m ↦ (strictlyPositiveGrading d u β m).restrictScalars ℚ) k := by
    have hinj : ∀ j ∈ Finset.Ioc k l, j • n ≠ 0 := fun j hj ↦
      d.nsmul_ne_zero hn hn0 (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hj).1)
    have hsub : rayLieTrunc d u β n hn hn0 l Lseries - rayLieTrunc d u β n hn hn0 k Lseries =
        ∑ j ∈ (Finset.Ioc k l).attach, PowerSeries.coeff j.val Lseries •
          positiveLieMonomial d u β (j.val • n) (d.monoid.nsmul_mem hn j.val)
            (hinj j.val j.property) := by
      apply Subtype.ext
      let f (j : ℕ) := PowerSeries.coeff j Lseries •
        positiveMonomial d u β (j • n) (d.monoid.nsmul_mem hn j)
      rw [Submodule.coe_sub, rayLieTrunc, rayLieTrunc, Submodule.coe_sum, Submodule.coe_sum,
        Submodule.coe_sum]
      simp only [Submodule.coe_smul, val_positiveLieMonomial]
      rw [Finset.sum_attach (f := f), Finset.sum_attach (f := f), Finset.sum_attach (f := f)]
      have hsplit : Finset.Icc 1 l = Finset.Icc 1 k ∪ Finset.Ioc k l := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hx'; simp_all; omega),
        add_sub_cancel_left]
    rw [hsub]
    exact Submodule.sum_mem _ fun j _ ↦ hmem j.val j.property (hinj j.val j.property)
  rw [← LieSubmodule.mem_toSubmodule, PositiveDegrees.degreeIdeal_toSubmodule]
  exact hval

/-- The coherent completed BCH group element corresponding to a power series `Lseries` evaluated at
`z^n`. -/
noncomputable def rayBCHElement [DecidableEq L] (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    (Lseries : PowerSeries R) :
    d.completedBCHGroup (fun m ↦ (strictlyPositiveGrading d u β m).restrictScalars ℚ) :=
  ⟨fun k ↦ BCHGroup.exp (Submodule.Quotient.mk (rayLieTrunc d u β n hn hn0 k Lseries)),
    (TauCeti.mem_completedGroup_iff _ _).mpr fun k l hkl ↦ by
      -- The tower map of `d.bchTower` is `BCHGroup.truncationMap` by definition.
      change BCHGroup.truncationMap d _ hkl
          (BCHGroup.exp (Submodule.Quotient.mk (rayLieTrunc d u β n hn hn0 l Lseries))) =
        BCHGroup.exp (Submodule.Quotient.mk (rayLieTrunc d u β n hn hn0 k Lseries))
      rw [BCHGroup.truncationMap_exp]
      congr 1
      refine (PositiveDegrees.truncationMap_mk _ _ hkl _).trans ?_
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      exact rayLieTrunc_sub_mem_degreeIdeal d u β hn hn0 hkl Lseries⟩

/-- At order `k`, `rayBCHElement` is the BCH exponential of the class of `rayLieTrunc` at order
`k`. -/
@[simp]
theorem projection_rayBCHElement [DecidableEq L] (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    (Lseries : PowerSeries R) (k : ℕ) :
    CompletedGroup.projection k (rayBCHElement d u β n hn hn0 Lseries) =
      BCHGroup.exp (Submodule.Quotient.mk (rayLieTrunc d u β n hn hn0 k Lseries)) :=
  (CompletedGroup.projection_apply k _).trans rfl

omit [Algebra ℚ R] in
private theorem evalQuotient_subst (hβ : β.IsAlt) {n : L}
    (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (k : ℕ) {f Lseries : PowerSeries R}
    (hL : PowerSeries.constantCoeff Lseries = 0) :
    evalQuotient d u β hβ n hn hn0 k (f.subst Lseries) =
      Polynomial.aeval (evalQuotient d u β hβ n hn hn0 k Lseries) (f.trunc (k + 1)) := by
  have hsub : PowerSeries.HasSubst Lseries := PowerSeries.HasSubst.of_constantCoeff_zero' hL
  have hpow : (evalQuotient d u β hβ n hn hn0 k Lseries) ^ (k + 1) = 0 := by
    rw [evalQuotient_apply, ← val_rayLieTrunc d u β hn hn0 k hL]
    exact (positiveFiltration d u β).mk_pow_eq_zero_of_mem_ideal_one
      (val_mem_positiveFiltration_ideal_one _) (k + 1)
  conv_lhs => rw [PowerSeries.eq_shift_mul_X_pow_add_trunc (k + 1) f]
  rw [PowerSeries.subst_add hsub, PowerSeries.subst_mul hsub, PowerSeries.subst_pow hsub,
    PowerSeries.subst_X hsub, PowerSeries.subst_coe hsub, map_add, map_mul, map_pow, hpow,
    mul_zero, zero_add, Polynomial.aeval_algHom_apply]

private theorem projection_evalCompletion_eq_exp_rayLieTrunc (hβ : β.IsAlt)
    {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (k : ℕ) {G : PowerSeries R}
    (hG : PowerSeries.constantCoeff G = 1) :
    (positiveFiltration d u β).projection k (evalCompletion d u β hβ n hn hn0 G) =
      IsNilpotent.exp (Ideal.Quotient.mk ((positiveFiltration d u β).ideal (k + 1))
        (rayLieTrunc d u β n hn hn0 k (PowerSeries.logOf G)).val) := by
  have hlog : PowerSeries.constantCoeff (PowerSeries.logOf G) = 0 :=
    PowerSeries.constantCoeff_logOf hG
  have hsub : PowerSeries.HasSubst (G - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, map_one, hG, sub_self])
  have hone : PowerSeries.subst (G - 1) (1 : PowerSeries R) = 1 := by
    rw [← map_one PowerSeries.C, PowerSeries.subst_C]
    exact map_one PowerSeries.C
  have hexp : (PowerSeries.exp R).subst (PowerSeries.logOf G) = G := by
    rw [PowerSeries.logOf_eq, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hsub,
      PowerSeries.subst_exp_log, PowerSeries.subst_add hsub, hone, PowerSeries.subst_X hsub,
      add_sub_cancel]
  have hy_pow := (positiveFiltration d u β).mk_pow_eq_zero_of_mem_ideal_one
    (val_mem_positiveFiltration_ideal_one (rayLieTrunc d u β n hn hn0 k (PowerSeries.logOf G)))
    (k + 1)
  conv_lhs => rw [← hexp]
  rw [projection_evalCompletion, ← evalQuotient_apply d u β hβ n hn hn0,
    evalQuotient_subst d u β hβ hn hn0 k hlog, IsNilpotent.exp_eq_sum hy_pow,
    Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt _ k)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [PowerSeries.coeff_trunc, ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_range.mp hj)).elim),
    PowerSeries.coeff_exp, evalQuotient_apply, val_rayLieTrunc d u β hn hn0 k hlog,
    one_div, algebraMap_smul]

/-- On the completed positive subalgebra over a `ℚ`-algebra, the completed BCH action of
`rayBCHElement d u β n hn hn0 (PowerSeries.logOf G)` agrees with conjugation by `evalCompletion G`.
-/
theorem completedConjugationAction_rayBCHElement_eq [DecidableEq L] (hβ : β.IsAlt)
    {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) {G : PowerSeries R}
    (hG : PowerSeries.constantCoeff G = 1) (a : (positiveFiltration d u β).completion) :
    completedConjugationAction d u β
        (rayBCHElement d u β n hn hn0 (PowerSeries.logOf G)) a =
      evalCompletion d u β hβ n hn hn0 G * a *
        evalCompletion d u β hβ n hn hn0 (G.invOfUnit 1) := by
  apply (positiveFiltration d u β).completion_ext
  intro k
  have hproj_g : CompletedGroup.projection k
        (rayBCHElement d u β n hn hn0 (PowerSeries.logOf G)) =
      CompletedGroup.projection k (d.expToCompletion _
        (rayLieTrunc d u β n hn hn0 k (PowerSeries.logOf G))) := by
    rw [projection_rayBCHElement, PositiveDegrees.projection_expToCompletion, LieIdeal.mkQ_apply]
  have hproj := fun x y ↦ ((positiveFiltration d u β).projection k).map_mul x y
  rw [projection_completedConjugationAction, hproj_g,
    ← projection_completedConjugationAction,
    projection_completedConjugationAction_expToCompletion, hproj, hproj,
    projection_evalCompletion_eq_exp_rayLieTrunc d u β hβ hn hn0 k hG]
  let y := Ideal.Quotient.mk ((positiveFiltration d u β).ideal (k + 1))
    (rayLieTrunc d u β n hn hn0 k (PowerSeries.logOf G)).val
  have hmul1 : (positiveFiltration d u β).projection k (evalCompletion d u β hβ n hn hn0 G) *
      (positiveFiltration d u β).projection k
        (evalCompletion d u β hβ n hn hn0 (G.invOfUnit 1)) = 1 := by
    rw [← hproj, evalCompletion_mul_invOfUnit d u β hβ n hn hn0 hG, map_one]
  have hmul2 : IsNilpotent.exp (-y) * IsNilpotent.exp y = 1 :=
    IsNilpotent.exp_neg_mul_exp_self ⟨k + 1,
      (positiveFiltration d u β).mk_pow_eq_zero_of_mem_ideal_one
        (val_mem_positiveFiltration_ideal_one _) (k + 1)⟩
  rw [projection_evalCompletion_eq_exp_rayLieTrunc d u β hβ hn hn0 k hG] at hmul1
  rw [← left_inv_eq_right_inv hmul2 hmul1]

/-- On a positive monomial `z^p`, `completedConjugationAction` of `rayBCHElement` multiplies on the
right by `quantumRayMultiplier u (β n p) G` evaluated at `z^n`. -/
theorem completedConjugationAction_rayBCHElement_monomial [DecidableEq L] (hβ : β.IsAlt)
    {n p : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (hp : p ∈ d.monoid) {G : PowerSeries R}
    (hG : PowerSeries.constantCoeff G = 1) :
    completedConjugationAction d u β
        (rayBCHElement d u β n hn hn0 (PowerSeries.logOf G))
        ((positiveFiltration d u β).toCompletion (positiveMonomial d u β p hp)) =
      (positiveFiltration d u β).toCompletion (positiveMonomial d u β p hp) *
        evalCompletion d u β hβ n hn hn0 (quantumRayMultiplier u (β n p) G) := by
  rw [completedConjugationAction_rayBCHElement_eq d u β hβ hn hn0 hG]
  exact evalCompletion_conjugation_monomial d u β hβ n p hn hn0 hp G

end CompletedBCHComparison

section QuantumDilog

variable {R : Type*} [CommRing R]

private noncomputable def quantumDilogCoeff (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R))) :
    ℕ → R
  | 0 => 1
  | j + 1 =>
      (((hq (j + 1) (Nat.succ_pos j)).unit⁻¹ : Rˣ) : R) *
        ((u ^ (-(j : ℤ)) : Rˣ) : R) * quantumDilogCoeff u hq j

/-- The quantum dilogarithm series `Ψ_q(T) ∈ 1 + T R⟦T⟧`, defined whenever every `q^j - q^{-j}`
(`j > 0`) is a unit in `R`. It satisfies `Ψ_q(q² T) = (1 + q T) Ψ_q(T)`. -/
noncomputable def quantumDilog (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R))) :
    PowerSeries R :=
  PowerSeries.mk (quantumDilogCoeff u hq)

@[simp]
theorem constantCoeff_quantumDilog (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R))) :
    PowerSeries.constantCoeff (quantumDilog u hq) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, quantumDilog, PowerSeries.coeff_mk]
  rfl

private theorem zpow_sq_sub_one_eq (u : Rˣ) (n : ℕ) :
    ((u ^ (2 : ℤ) : Rˣ) : R) ^ (n + 1) - 1 =
      ((u ^ ((n + 1 : ℕ) : ℤ) : Rˣ) : R) *
        (((u ^ ((n + 1 : ℕ) : ℤ) : Rˣ) : R) - ((u ^ (-((n + 1 : ℕ) : ℤ)) : Rˣ) : R)) := by
  have h1 : (u ^ (2 : ℤ)) ^ (n + 1) = (u ^ ((n + 1 : ℕ) : ℤ)) * (u ^ ((n + 1 : ℕ) : ℤ)) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    omega
  have h2 : (u ^ ((n + 1 : ℕ) : ℤ)) * (u ^ (-((n + 1 : ℕ) : ℤ))) = 1 := by
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  rw [mul_sub, ← Units.val_mul, ← Units.val_mul, h2, ← Units.val_pow_eq_pow_val, h1, Units.val_one]

/-- The quantum dilogarithm satisfies the `q²`-difference equation
`Ψ_q(q² T) = (1 + q T) Ψ_q(T)`. -/
theorem rescale_sq_quantumDilog (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R))) :
    PowerSeries.rescale ((u ^ (2 : ℤ) : Rˣ) : R) (quantumDilog u hq) =
      (1 + PowerSeries.C (u : R) * PowerSeries.X) * quantumDilog u hq := by
  ext n
  rw [PowerSeries.coeff_rescale, add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    rw [pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul PowerSeries.constantCoeff,
      PowerSeries.constantCoeff_X, zero_mul, mul_zero, add_zero]
  | succ n =>
    rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul, ← sub_eq_iff_eq_add',
      ← sub_one_mul, zpow_sq_sub_one_eq u n, mul_assoc]
    simp only [quantumDilog, PowerSeries.coeff_mk, quantumDilogCoeff]
    have hunit : (((u ^ ((n + 1 : ℕ) : ℤ) : Rˣ) : R) -
          ((u ^ (-((n + 1 : ℕ) : ℤ)) : Rˣ) : R)) *
        (((hq (n + 1) (Nat.succ_pos n)).unit⁻¹ : Rˣ) : R) = 1 :=
      (hq (n + 1) (Nat.succ_pos n)).mul_val_inv
    have hpow : ((u ^ ((n + 1 : ℕ) : ℤ) : Rˣ) : R) * ((u ^ (-(n : ℤ)) : Rˣ) : R) = (u : R) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 1
      have : ((n + 1 : ℕ) : ℤ) + -(n : ℤ) = 1 := by omega
      rw [this, zpow_one]
    have hstep : (((u ^ ((n + 1 : ℕ) : ℤ) : Rˣ) : R) - ((u ^ (-((n + 1 : ℕ) : ℤ)) : Rˣ) : R)) *
        ((((hq (n + 1) (Nat.succ_pos n)).unit⁻¹ : Rˣ) : R) *
          ((u ^ (-(n : ℤ)) : Rˣ) : R) * quantumDilogCoeff u hq n) =
        ((u ^ (-(n : ℤ)) : Rˣ) : R) * quantumDilogCoeff u hq n := by
      rw [← mul_assoc, ← mul_assoc, hunit, one_mul]
    rw [hstep, ← mul_assoc, hpow]

/-- `Ψ_q(T)` is the unique power series with constant coefficient `1` satisfying
`F(q² T) = (1 + q T) F(T)`. -/
theorem eq_quantumDilog_of_rescale_sq (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R)))
    {F : PowerSeries R} (hF1 : PowerSeries.constantCoeff F = 1)
    (hFq : PowerSeries.rescale ((u ^ (2 : ℤ) : Rˣ) : R) F =
      (1 + PowerSeries.C (u : R) * PowerSeries.X) * F) :
    F = quantumDilog u hq := by
  ext n
  induction n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF1,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_quantumDilog]
  | succ n ih =>
    have hFcoeff := congrArg (PowerSeries.coeff (n + 1)) hFq
    have hQcoeff := congrArg (PowerSeries.coeff (n + 1)) (rescale_sq_quantumDilog u hq)
    rw [PowerSeries.coeff_rescale, add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      ← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul] at hFcoeff hQcoeff
    have hdiff : (((u ^ (2 : ℤ) : Rˣ) : R) ^ (n + 1) - 1) * PowerSeries.coeff (n + 1) F =
        (((u ^ (2 : ℤ) : Rˣ) : R) ^ (n + 1) - 1) *
          PowerSeries.coeff (n + 1) (quantumDilog u hq) := by
      rw [sub_one_mul, sub_one_mul, hFcoeff, hQcoeff, ih]
      ring
    have hu : IsUnit (((u ^ (2 : ℤ) : Rˣ) : R) ^ (n + 1) - 1) := by
      rw [zpow_sq_sub_one_eq]
      exact (Units.isUnit _).mul (hq (n + 1) (Nat.succ_pos n))
    exact hu.mul_left_cancel hdiff

/-- For `r : ℕ`, `Ψ_q(q^{2r} T) Ψ_q(T)⁻¹ = ∏_{j=0}^{r-1} (1 + q^{2j+1} T)`. -/
theorem quantumRayMultiplier_quantumDilog_nat (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R)))
    (r : ℕ) :
    quantumRayMultiplier u r (quantumDilog u hq) =
      ∏ j ∈ Finset.range r, (1 + PowerSeries.C ((u ^ ((2 * j + 1 : ℕ) : ℤ) : Rˣ) : R) *
        PowerSeries.X) := by
  suffices h : PowerSeries.rescale ((u ^ (2 * (r : ℤ)) : Rˣ) : R) (quantumDilog u hq) =
      (∏ j ∈ Finset.range r, (1 + PowerSeries.C ((u ^ ((2 * j + 1 : ℕ) : ℤ) : Rˣ) : R) *
        PowerSeries.X)) * quantumDilog u hq by
    rw [quantumRayMultiplier, h, mul_assoc,
      PowerSeries.mul_invOfUnit _ 1 (constantCoeff_quantumDilog u hq), mul_one]
  induction r with
  | zero => simp
  | succ r ih =>
    have hmul_u : ((u ^ (2 * ((r + 1 : ℕ) : ℤ)) : Rˣ) : R) =
        ((u ^ (2 : ℤ) : Rˣ) : R) * ((u ^ (2 * (r : ℤ)) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
    have hshift : PowerSeries.rescale ((u ^ (2 * (r : ℤ)) : Rˣ) : R)
        (1 + PowerSeries.C (u : R) * PowerSeries.X) =
        1 + PowerSeries.C ((u ^ ((2 * r + 1 : ℕ) : ℤ) : Rˣ) : R) * PowerSeries.X := by
      rw [map_add, map_one, map_mul, PowerSeries.rescale_C, PowerSeries.rescale_X, ← mul_assoc,
        ← map_mul, ← Units.val_mul, ← zpow_one_add]
      congr 5; push_cast; ring
    rw [hmul_u, PowerSeries.rescale_mul, RingHom.comp_apply, rescale_sq_quantumDilog u hq,
      map_mul, hshift, ih, Finset.prod_range_succ, mul_assoc]
    ring

/-- For `-(r : ℤ)`, `Ψ_q(q^{-2r} T) Ψ_q(T)⁻¹ = ∏_{j=0}^{r-1} (1 + q^{-(2j+1)} T)⁻¹`. -/
theorem quantumRayMultiplier_quantumDilog_neg_nat (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R)))
    (r : ℕ) :
    quantumRayMultiplier u (-(r : ℤ)) (quantumDilog u hq) =
      ∏ j ∈ Finset.range r,
        (1 + PowerSeries.C ((u ^ (-((2 * j + 1 : ℕ) : ℤ)) : Rˣ) : R) *
          PowerSeries.X).invOfUnit 1 := by
  suffices h : PowerSeries.rescale ((u ^ (2 * (-(r : ℤ))) : Rˣ) : R) (quantumDilog u hq) =
      (∏ j ∈ Finset.range r,
        (1 + PowerSeries.C ((u ^ (-((2 * j + 1 : ℕ) : ℤ)) : Rˣ) : R) *
          PowerSeries.X).invOfUnit 1) * quantumDilog u hq by
    rw [quantumRayMultiplier, h, mul_assoc,
      PowerSeries.mul_invOfUnit _ 1 (constantCoeff_quantumDilog u hq), mul_one]
  induction r with
  | zero => simp
  | succ r ih =>
    have hmul_u : ((u ^ (2 * (-(r : ℤ))) : Rˣ) : R) =
        ((u ^ (2 : ℤ) : Rˣ) : R) * ((u ^ (2 * (-((r + 1 : ℕ) : ℤ)) : ℤ) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
    have hshift : PowerSeries.rescale ((u ^ (2 * (-((r + 1 : ℕ) : ℤ)) : ℤ) : Rˣ) : R)
        (1 + PowerSeries.C (u : R) * PowerSeries.X) =
        1 + PowerSeries.C ((u ^ (-((2 * r + 1 : ℕ) : ℤ)) : Rˣ) : R) * PowerSeries.X := by
      rw [map_add, map_one, map_mul, PowerSeries.rescale_C, PowerSeries.rescale_X, ← mul_assoc,
        ← map_mul, ← Units.val_mul, ← zpow_one_add]
      congr 5
    let f : PowerSeries R :=
      1 + PowerSeries.C ((u ^ (-((2 * r + 1 : ℕ) : ℤ)) : Rˣ) : R) * PowerSeries.X
    let S' := PowerSeries.rescale ((u ^ (2 * (-((r + 1 : ℕ) : ℤ)) : ℤ) : Rˣ) : R)
      (quantumDilog u hq)
    have hstep : f * S' =
        PowerSeries.rescale ((u ^ (2 * (-(r : ℤ))) : Rˣ) : R) (quantumDilog u hq) := by
      dsimp only [f, S']
      rw [← hshift, ← map_mul, ← rescale_sq_quantumDilog u hq, ← RingHom.comp_apply,
        ← PowerSeries.rescale_mul, ← hmul_u]
    have hinv := PowerSeries.invOfUnit_mul f 1 (by simp [f])
    calc S' = f.invOfUnit 1 * (f * S') := by rw [← mul_assoc, hinv, one_mul]
      _ = _ := by rw [hstep, ih, Finset.prod_range_succ, mul_assoc]; ring

end QuantumDilog

end TauCeti.QuantumTorus

section Checks

open TauCeti TauCeti.QuantumTorus

/-- In `ℚ(q)`, `q^j - q^{-j}` is a unit for every `j > 0`. -/
private theorem isUnit_ratFunc_q_pow_sub_inv (j : ℕ) (hj : 0 < j) :
    IsUnit (((Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (j : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      ((Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (-(j : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) := by
  simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using
    TauCeti.RatFunc.isUnit_X_zpow_sub_X_zpow_neg (K := ℚ) hj

-- Over `ℚ(q)`, with `β n p = 1` and `G = Ψ_q`, conjugation of `z^p` has coefficients
-- `1` at `z^p`, `1` at `z^{p+n}`, and `0` at `z^{p+jn}` for `j ≥ 2`, so `θ(z^p) = z^p + z^{p+n}`;
-- with `β n (2•p) = 2`, `θ(z^{2p}) = z^{2p} + (q + q⁻¹) z^{2p+n} + z^{2p+2n}`.
example (j : ℕ) (hj : 2 ≤ j) :
    let q : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    let G := quantumDilog q isUnit_ratFunc_q_pow_sub_inv
    PowerSeries.coeff 0 (quantumRayMultiplier q 1 G) = 1 ∧
    ((q ^ (-(1 : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        PowerSeries.coeff 1 (quantumRayMultiplier q 1 G) = 1 ∧
    PowerSeries.coeff j (quantumRayMultiplier q 1 G) = 0 := by
  intro q G
  have hmul : quantumRayMultiplier q 1 G = 1 + PowerSeries.C (q : RatFunc ℚ) * PowerSeries.X := by
    simpa [Finset.prod_range_one] using
      quantumRayMultiplier_quantumDilog_nat q isUnit_ratFunc_q_pow_sub_inv 1
  refine ⟨by simp [hmul], by simp [hmul], ?_⟩
  rw [hmul, map_add, PowerSeries.coeff_one (n := j), ite_eq_right_iff.mpr (fun _ ↦ by omega),
    zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun _ ↦ by omega),
    mul_zero]

example (j : ℕ) (hj : 3 ≤ j) :
    let q : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    let G := quantumDilog q isUnit_ratFunc_q_pow_sub_inv
    PowerSeries.coeff 0 (quantumRayMultiplier q 2 G) = 1 ∧
    ((q ^ (-(2 : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        PowerSeries.coeff 1 (quantumRayMultiplier q 2 G) =
      (q : RatFunc ℚ) + ((q⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∧
    ((q ^ (-(4 : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        PowerSeries.coeff 2 (quantumRayMultiplier q 2 G) = 1 ∧
    PowerSeries.coeff j (quantumRayMultiplier q 2 G) = 0 := by
  intro q G
  have hmul : quantumRayMultiplier q 2 G =
      (1 + PowerSeries.C (q : RatFunc ℚ) * PowerSeries.X) *
        (1 + PowerSeries.C ((q ^ (3 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * PowerSeries.X) := by
    simpa [Finset.prod_range_succ, Finset.prod_range_one] using
      quantumRayMultiplier_quantumDilog_nat q isUnit_ratFunc_q_pow_sub_inv 2
  have hc4 : (q : RatFunc ℚ) * ((q ^ (3 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((q ^ (4 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← zpow_one_add₀ q.ne_zero]; norm_num
  have hexp : quantumRayMultiplier q 2 G =
      1 + PowerSeries.C ((q : RatFunc ℚ) + ((q ^ (3 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) *
          PowerSeries.X +
        PowerSeries.C ((q ^ (4 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * PowerSeries.X ^ 2 := by
    rw [hmul, add_mul, mul_add, mul_add, one_mul, mul_one, map_add PowerSeries.C, add_mul,
      show PowerSeries.C (q : RatFunc ℚ) * PowerSeries.X *
          (PowerSeries.C ((q ^ (3 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * PowerSeries.X) =
        PowerSeries.C ((q ^ (4 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * PowerSeries.X ^ 2 by
      rw [mul_mul_mul_comm, ← map_mul PowerSeries.C, hc4, ← sq]]
    ring
  refine ⟨by simp [hexp], ?_, ?_, ?_⟩
  · rw [hexp, (PowerSeries.coeff 1).map_add, (PowerSeries.coeff 1).map_add]
    simp only [PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow, mul_add, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
    norm_num; field_simp [q.ne_zero]; ring
  · rw [hexp, (PowerSeries.coeff 2).map_add, (PowerSeries.coeff 2).map_add]
    simp only [PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow]
    norm_num
  · rw [hexp, (PowerSeries.coeff j).map_add, (PowerSeries.coeff j).map_add]
    simp only [PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
      ite_false, mul_zero, add_zero]

-- Unlike `k[q, q⁻¹]`, no ring homomorphism `k(q) →+* k` sends `q` to `1`.
example {k : Type*} [Field k] : ¬ ∃ f : RatFunc k →+* k, f RatFunc.X = 1 := by
  rintro ⟨f, hf⟩
  have hne : (RatFunc.X - 1 : RatFunc k) ≠ 0 := by
    intro h0
    have hpoly : algebraMap (Polynomial k) (RatFunc k) (Polynomial.X - 1) =
        algebraMap (Polynomial k) (RatFunc k) 0 := by
      rw [map_sub, map_one, map_zero, RatFunc.algebraMap_X, h0]
    have hcoeff :=
      congrArg (fun p : Polynomial k ↦ p.coeff 1) (RatFunc.algebraMap_injective k hpoly)
    simp [Polynomial.coeff_one] at hcoeff
  have hu : IsUnit (RatFunc.X - 1 : RatFunc k) := isUnit_iff_ne_zero.mpr hne
  have hf0 : f (RatFunc.X - 1) = 0 := by rw [map_sub, map_one, hf, sub_self]
  exact (hu.map f).ne_zero hf0

end Checks
