/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.Algebra.QuantumTorus.Completion
public import TauCeti.RingTheory.PowerSeries.QuantumDilog

import TauCeti.Algebra.Group.Units.Basic
import TauCeti.RingTheory.MvPowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Jet
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Quantum ray automorphisms and the quantum dilogarithm

For a based quantum torus `TauCeti.QuantumTorus R L u β` with `β` alternating, a ray exponent `n`,
a power series `G` with constant coefficient one, `q = u` and `r = β(n, p)`, conjugation by `G(z^n)`
is expected to satisfy the formal identity `G(z^n) z^p G(z^n)⁻¹ = z^p G(q^{2r} z^n) G(z^n)⁻¹`.
The full torus has no infinite sums, so this file makes it precise in two ways:

* for every `p : L`, the product `rayTrunc G * z^p * rayTrunc G⁻¹` of truncated factors vanishes
  off the points `p + j • n`, `j ≤ 2 k`, and, when the natural multiples of `n` are pairwise
  distinct, has the predicted coefficients at `p + j • n` for `j ≤ k`;
* for `n ≠ 0` in a positive monoid, `TauCeti.QuantumTorus.evalCompletion` evaluates power series
  at `z^n` in the completed positive subalgebra, the domain of the actual action, where the
  identity holds exactly for positive `p`; over `ℚ`-algebras, conjugation by `G(z^n)` is the
  completed BCH action of `TauCeti.QuantumTorus.rayBCHElement` at `log G`.

The factor `G(q^{2r} T) G(T)⁻¹` is `TauCeti.QuantumTorus.quantumRayMultiplier`. For the quantum
dilogarithm `PowerSeries.quantumDilog` it is `∏_{j < r} (1 + q^{2j+1} T)` for `r ≥ 0`, and the
inverse of `∏_{j < -r} (1 + q^{-(2j+1)} T)` for `r < 0`.

## References

* T. Nakanishi, *Cluster algebras and scattering diagrams*, §2.3, equations (2.14) and (2.21).
-/

public section

namespace TauCeti.QuantumTorus

section Multiplier

variable {R S L : Type*} [CommRing R] [CommRing S] [AddCommGroup L]

/-- The power series `G(q^{2r} T) * G.invOfUnit 1`. When `G` has constant coefficient one,
`G.invOfUnit 1` is the inverse of `G`, and this is the factor `G(q^{2r} T) G(T)⁻¹` describing
conjugation of a monomial `z^p` with pairing `r = β(n, p)` by `G(z^n)`. -/
noncomputable def quantumRayMultiplier (u : Rˣ) (r : ℤ) (G : PowerSeries R) : PowerSeries R :=
  PowerSeries.rescale ((u ^ (2 * r) : Rˣ) : R) G * G.invOfUnit 1

/-- The multiplier of a series with constant coefficient one has constant coefficient one. -/
@[simp]
theorem constantCoeff_quantumRayMultiplier (u : Rˣ) (r : ℤ) {G : PowerSeries R}
    (hG : PowerSeries.constantCoeff G = 1) :
    PowerSeries.constantCoeff (quantumRayMultiplier u r G) = 1 := by
  rw [quantumRayMultiplier, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    hG, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one, mul_one]

/-- With zero pairing, the multiplier of a series with constant coefficient one is `1`. -/
@[simp]
theorem quantumRayMultiplier_zero (u : Rˣ) {G : PowerSeries R}
    (hG : PowerSeries.constantCoeff G = 1) :
    quantumRayMultiplier u 0 G = 1 := by
  rw [quantumRayMultiplier, mul_zero, zpow_zero, Units.val_one, PowerSeries.rescale_one,
    RingHom.id_apply, PowerSeries.mul_invOfUnit G 1 hG]

/-- For `G ∈ 1 + T R⟦T⟧`, the multipliers of `G` and of its inverse `G⁻¹` are mutually inverse. -/
theorem quantumRayMultiplier_mul_quantumRayMultiplier_invOfUnit (u : Rˣ) (r : ℤ)
    {G : PowerSeries R} (hG : PowerSeries.constantCoeff G = 1) :
    quantumRayMultiplier u r G * quantumRayMultiplier u r (G.invOfUnit 1) = 1 := by
  have hinv : (G.invOfUnit 1).invOfUnit 1 = G := by
    simpa using PowerSeries.invOfUnit_invOfUnit (φ := G) (u := 1) (by rwa [Units.val_one])
  rw [quantumRayMultiplier, quantumRayMultiplier, hinv, mul_mul_mul_comm, ← map_mul,
    PowerSeries.mul_invOfUnit G 1 hG, map_one, one_mul, PowerSeries.invOfUnit_mul G 1 hG]

/-- Coefficient ring maps intertwine `quantumRayMultiplier`. -/
theorem map_quantumRayMultiplier (φ : R →+* S) {u : Rˣ} {u' : Sˣ} (hφ : φ (u : R) = u')
    (r : ℤ) (G : PowerSeries R) :
    (quantumRayMultiplier u r G).map φ = quantumRayMultiplier u' r (G.map φ) := by
  rw [quantumRayMultiplier, map_mul, ← PowerSeries.rescale_map, Units.map_val_zpow hφ,
    PowerSeries.map_invOfUnit_ringHom, map_one, quantumRayMultiplier]

/-- The scalar `q^{-j β(n, p)} * coeff j (quantumRayMultiplier u (β n p) G)`. For an alternating
form `β` and a ray exponent `n` with injective natural multiples, it is the coefficient of
`z^{p + j • n}` in the product of the order-`k` ray truncations of `G`, `z^p` and `G.invOfUnit 1`,
for any `k ≥ j` (`TauCeti.QuantumTorus.basis_repr_rayTrunc_mul_monomial_mul_rayTrunc_invOfUnit`).
When `G` has constant coefficient one, this product is the truncated conjugate of `z^p` by
`G(z^n)`. -/
noncomputable def quantumRayCoeff (u : Rˣ) (β : LinearMap.BilinForm ℤ L) (n p : L)
    (G : PowerSeries R) (j : ℕ) : R :=
  ((u ^ (-(j : ℤ) * β n p) : Rˣ) : R) * PowerSeries.coeff j (quantumRayMultiplier u (β n p) G)

/-- Unfolding `quantumRayCoeff` into the twist factor and the multiplier coefficient. -/
theorem quantumRayCoeff_def (u : Rˣ) (β : LinearMap.BilinForm ℤ L) (n p : L)
    (G : PowerSeries R) (j : ℕ) :
    quantumRayCoeff u β n p G j =
      ((u ^ (-(j : ℤ) * β n p) : Rˣ) : R) *
        PowerSeries.coeff j (quantumRayMultiplier u (β n p) G) :=
  (rfl)

/-- The leading ray coefficient of a series with constant coefficient one is `1`. -/
@[simp]
theorem quantumRayCoeff_zero (u : Rˣ) (β : LinearMap.BilinForm ℤ L) (n p : L)
    {G : PowerSeries R} (hG : PowerSeries.constantCoeff G = 1) :
    quantumRayCoeff u β n p G 0 = 1 := by
  rw [quantumRayCoeff, Nat.cast_zero, neg_zero, zero_mul, zpow_zero, Units.val_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_quantumRayMultiplier u _ hG]

/-- Coefficient ring maps preserve `quantumRayCoeff`. -/
theorem map_quantumRayCoeff (φ : R →+* S) {u : Rˣ} {u' : Sˣ} (hφ : φ (u : R) = u')
    (β : LinearMap.BilinForm ℤ L) (n p : L) (G : PowerSeries R) (j : ℕ) :
    φ (quantumRayCoeff u β n p G j) = quantumRayCoeff u' β n p (G.map φ) j := by
  rw [quantumRayCoeff, quantumRayCoeff, map_mul, Units.map_val_zpow hφ,
    ← map_quantumRayMultiplier φ hφ (β n p) G, PowerSeries.coeff_map]

end Multiplier

section FullLatticeTrunc

variable {R S L : Type*} [CommSemiring R] [CommSemiring S] [AddCommGroup L] {u : Rˣ}
  {β : LinearMap.BilinForm ℤ L}

/-- The ray truncation `∑_{j ≤ k} coeff j G • z^{j • n}` of a power series `G` in the full quantum
torus `QuantumTorus R L u β`, using the normalized monomials `z^{j • n}`. For an alternating form
these are the powers `(z^n) ^ j`, and the ray truncation is the value at `z^n` of the truncation
of `G` below degree `k + 1` (`TauCeti.QuantumTorus.rayTrunc_eq_aeval`). -/
noncomputable def rayTrunc (u : Rˣ) (β : LinearMap.BilinForm ℤ L) (n : L) (k : ℕ)
    (G : PowerSeries R) : QuantumTorus R L u β :=
  ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff j G • monomial u β (j • n)

/-- For an alternating form, the ray truncation is polynomial evaluation at `z^n`. -/
theorem rayTrunc_eq_aeval (hβ : β.IsAlt) (n : L) (k : ℕ) (G : PowerSeries R) :
    rayTrunc u β n k G = Polynomial.aeval (monomial u β n) (G.trunc (k + 1)) := by
  rw [rayTrunc, PowerSeries.aeval_trunc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [monomial_pow hβ]

/-- Coefficient ring maps commute with ray truncation. -/
theorem mapRingHom_rayTrunc {u' : Sˣ} (φ : R →+* S) (hφ : φ (u : R) = u') (n : L) (k : ℕ)
    (G : PowerSeries R) :
    mapRingHom β φ hφ (rayTrunc u β n k G) = rayTrunc u' β n k (G.map φ) := by
  simp only [rayTrunc, map_sum, mapRingHom_smul, mapRingHom_monomial, PowerSeries.coeff_map]

/-- For an alternating form, left multiplication by `z^p` twists the degree-`j` term of the
ray truncation `H(z^n)` by `q^{-j β(n, p)}`:
`z^p H(z^n) = ∑_{j ≤ k} q^{-j β(n, p)} coeff j H • z^{p + j n}`. -/
theorem monomial_mul_rayTrunc (hβ : β.IsAlt) (n p : L) (k : ℕ) (H : PowerSeries R) :
    monomial u β p * rayTrunc u β n k H =
      ∑ j ∈ Finset.range (k + 1),
        (((u ^ (-(j : ℤ) * β n p) : Rˣ) : R) * PowerSeries.coeff j H) •
          monomial u β (p + j • n) := by
  rw [rayTrunc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.mul_smul_comm, monomial_mul_monomial, smul_smul, mul_comm (PowerSeries.coeff j H),
    hβ.apply_nsmul_eq_neg_mul_swap]

/-- For an alternating form, moving `z^p` from the right to the left of a ray truncation
rescales the variable: `G(z^n) z^p = z^p G(q^{2 β(n, p)} z^n)` at every finite order `k`. -/
theorem rayTrunc_mul_monomial (hβ : β.IsAlt) (n p : L) (k : ℕ) (G : PowerSeries R) :
    rayTrunc u β n k G * monomial u β p =
      monomial u β p *
        rayTrunc u β n k (PowerSeries.rescale ((u ^ (2 * β n p) : Rˣ) : R) G) := by
  rw [rayTrunc, Finset.sum_mul, monomial_mul_rayTrunc hβ]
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

-- The coefficient of `z^{p + j n}` in `z^p P(z^n)` for a polynomial `P`, when the natural
-- multiples of `n` are pairwise distinct.
private theorem basis_repr_monomial_mul_aeval (hβ : β.IsAlt) {n : L}
    (hinj : Function.Injective fun j : ℕ ↦ j • n) (p : L) (P : Polynomial R) (j : ℕ) :
    (basis u β).repr (monomial u β p * Polynomial.aeval (monomial u β n) P) (p + j • n) =
      ((u ^ (-(j : ℤ) * β n p) : Rˣ) : R) * P.coeff j := by
  classical
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add (Polynomial.aeval (monomial u β n)) P Q, mul_add, (basis u β).repr.map_add,
      Finsupp.add_apply, hP, hQ, Polynomial.coeff_add, mul_add]
  | monomial i c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Algebra.mul_smul_comm, monomial_pow hβ,
      monomial_mul_monomial, smul_smul, map_smul, basis_repr_monomial, Finsupp.smul_apply,
      Finsupp.single_apply, add_right_inj, hinj.eq_iff, smul_eq_mul]
    split_ifs with h
    · subst h
      simp [hβ.apply_nsmul_eq_neg_mul_swap, mul_comm]
    · simp [Polynomial.coeff_monomial, h]

/-- Every coefficient outside `{p + j • n | j ≤ 2 * k}` vanishes in the product
`rayTrunc u β n k G * monomial u β p * rayTrunc u β n k H`. -/
theorem basis_repr_rayTrunc_mul_monomial_mul_rayTrunc_eq_zero_of_forall_ne (n p q : L) (k : ℕ)
    (G H : PowerSeries R) (hq : ∀ j ≤ k + k, q ≠ p + j • n) :
    (basis u β).repr (rayTrunc u β n k G * monomial u β p * rayTrunc u β n k H) q = 0 := by
  classical
  -- A ray truncation is supported on the multiples `i • n` with `i ≤ k`.
  have hsupp (F : PowerSeries R) {a : L}
      (ha : a ∈ ((basis u β).repr (rayTrunc u β n k F)).support) : ∃ i ≤ k, a = i • n := by
    rw [rayTrunc, map_sum] at ha
    obtain ⟨i, hi, ha⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ha)
    rw [map_smul, basis_repr_monomial] at ha
    exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi),
      Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul ha))⟩
  refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
  obtain ⟨x, hx, c, hc, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset _ _ hmem)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset _ _ hx)
  obtain ⟨i, hi, rfl⟩ := hsupp G ha
  obtain ⟨j, hj, rfl⟩ := hsupp H hc
  rw [basis_repr_monomial] at hb
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
  exact hq (i + j) (Nat.add_le_add hi hj) (by rw [add_nsmul]; abel)

end FullLatticeTrunc

section FullLatticeConjugation

variable {R L : Type*} [CommRing R] [AddCommGroup L] {u : Rˣ} {β : LinearMap.BilinForm ℤ L}

/-- For an alternating form, every `p : L` and `j ≤ k`, when `n` has injective natural multiples,
the `p + j • n` coefficient of the product of the order-`k` ray truncations of `G`, `z^p` and
`G.invOfUnit 1` equals `quantumRayCoeff u β n p G j`. When `G` has constant coefficient one, this
is the truncated conjugate `G(z^n) z^p G(z^n)⁻¹`. For a nonzero `n` in a positive monoid,
`TauCeti.PositiveDegrees.nsmul_injective` supplies `hinj`. Only coefficients through order `k`
are determined by this product of separately truncated factors. -/
theorem basis_repr_rayTrunc_mul_monomial_mul_rayTrunc_invOfUnit (hβ : β.IsAlt) {n : L}
    (hinj : Function.Injective fun j : ℕ ↦ j • n) (p : L) (k : ℕ) (G : PowerSeries R)
    {j : ℕ} (hj : j ≤ k) :
    (basis u β).repr
        (rayTrunc u β n k G * monomial u β p * rayTrunc u β n k (G.invOfUnit 1))
        (p + j • n) =
      quantumRayCoeff u β n p G j := by
  rw [rayTrunc_mul_monomial hβ, mul_assoc, rayTrunc_eq_aeval hβ, rayTrunc_eq_aeval hβ, ← map_mul,
    basis_repr_monomial_mul_aeval hβ hinj, quantumRayCoeff, quantumRayMultiplier,
    PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ (Nat.lt_succ_of_le hj), ← Polynomial.coe_mul,
    Polynomial.coeff_coe]

end FullLatticeConjugation

section PositiveRayTrunc

variable {R S L : Type*} [CommSemiring R] [CommSemiring S] [AddCommGroup L]
  (P : AddSubmonoid L) (u : Rˣ) (β : LinearMap.BilinForm ℤ L)

/-- The ray truncation `∑_{j ≤ k} coeff j G • z^{j • n}` as an element of the positive
subalgebra, for `n ∈ P`. -/
noncomputable def positiveRayTrunc (n : L) (hn : n ∈ P) (k : ℕ)
    (G : PowerSeries R) : positiveSubalgebra P u β :=
  ∑ j ∈ Finset.range (k + 1),
    PowerSeries.coeff j G • positiveMonomial P u β (j • n) (P.nsmul_mem hn j)

/-- The positive ray truncation is the ray truncation in the quantum torus. -/
@[simp]
theorem coe_positiveRayTrunc (n : L) (hn : n ∈ P) (k : ℕ) (G : PowerSeries R) :
    (positiveRayTrunc P u β n hn k G : QuantumTorus R L u β) = rayTrunc u β n k G := by
  simp only [positiveRayTrunc, rayTrunc, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul,
    coe_positiveMonomial]

/-- For an alternating form, the positive ray truncation is polynomial evaluation at the
positive monomial `z^n`. -/
theorem positiveRayTrunc_eq_aeval {β : LinearMap.BilinForm ℤ L} (hβ : β.IsAlt) (n : L)
    (hn : n ∈ P) (k : ℕ) (G : PowerSeries R) :
    positiveRayTrunc P u β n hn k G =
      Polynomial.aeval (positiveMonomial P u β n hn) (G.trunc (k + 1)) := by
  rw [positiveRayTrunc, PowerSeries.aeval_trunc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [positiveMonomial_pow hβ]

/-- Coefficient ring maps commute with positive ray truncation. -/
theorem mapPositiveRingHom_positiveRayTrunc {u : Rˣ} {u' : Sˣ} (φ : R →+* S)
    (hφ : φ (u : R) = u') (n : L) (hn : n ∈ P) (k : ℕ) (G : PowerSeries R) :
    mapPositiveRingHom β φ hφ (positiveRayTrunc P u β n hn k G) =
      positiveRayTrunc P u' β n hn k (G.map φ) := by
  simp only [positiveRayTrunc, map_sum, mapPositiveRingHom_smul,
    mapPositiveRingHom_positiveMonomial, PowerSeries.coeff_map]

end PositiveRayTrunc

section CompletionEval

variable {R S L : Type*} [CommRing R] [CommRing S] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (β : LinearMap.BilinForm ℤ L)

private theorem mk_positiveMonomial_pow_eq_zero {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    (k : ℕ) :
    Ideal.Quotient.mk ((positiveFiltration d u β).ideal (k + 1))
        (positiveMonomial d.monoid u β n hn) ^ (k + 1) = 0 :=
  by simpa only [val_positiveLieMonomial] using
    (positiveFiltration d u β).mk_pow_eq_zero_of_mem_ideal_one
      (val_mem_positiveFiltration_ideal_one (positiveLieMonomial d u β n hn hn0)) (k + 1)

-- Evaluation at the nilpotent class of `z^n` in the order-`k` quotient.
private noncomputable def evalQuotient {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (k : ℕ) :
    PowerSeries R →ₐ[R]
      (positiveSubalgebra d.monoid u β ⧸ (positiveFiltration d u β).ideal (k + 1)) :=
  PowerSeries.aevalOfPowEqZero _ (mk_positiveMonomial_pow_eq_zero d u β hn hn0 k)

private theorem factor_evalQuotient {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) {k l : ℕ}
    (hkl : k ≤ l) :
    (Ideal.Quotient.factorₐ R ((positiveFiltration d u β).antitone
        (Nat.add_le_add_right hkl 1))).comp (evalQuotient d u β hn hn0 l) =
      evalQuotient d u β hn hn0 k := by
  refine AlgHom.ext fun G ↦ ?_
  rw [AlgHom.comp_apply, evalQuotient, PowerSeries.map_aevalOfPowEqZero]
  simp only [Ideal.Quotient.factorₐ_apply_mk]
  rw [PowerSeries.aevalOfPowEqZero_congr _ (mk_positiveMonomial_pow_eq_zero d u β hn hn0 k)]
  rfl

/-- Evaluate a power series continuously at `z^n` in the completed positive subalgebra. At each
finite order it is evaluation at the nilpotent class of `z^n`. -/
noncomputable def evalCompletion (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0) :
    PowerSeries R →ₐ[R] (positiveFiltration d u β).completion :=
  (positiveFiltration d u β).liftₐ (evalQuotient d u β hn hn0)
    (fun hkl ↦ factor_evalQuotient d u β hn hn0 hkl)

private theorem projection_evalCompletion_eq_evalQuotient (n : L) (hn : n ∈ d.monoid)
    (hn0 : n ≠ 0) (k : ℕ) (G : PowerSeries R) :
    (positiveFiltration d u β).projection k (evalCompletion d u β n hn hn0 G) =
      evalQuotient d u β hn hn0 k G :=
  (positiveFiltration d u β).projection_liftₐ _ _ k G

/-- For an alternating form, the order-`k` projection of `G(z^n)` is the class of the positive ray
truncation of `G` through power `k`, modulo the order-`(k + 1)` ideal. -/
@[simp]
theorem projection_evalCompletion (hβ : β.IsAlt) (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    (k : ℕ) (G : PowerSeries R) :
    (positiveFiltration d u β).projection k (evalCompletion d u β n hn hn0 G) =
      Ideal.Quotient.mk ((positiveFiltration d u β).ideal (k + 1))
        (positiveRayTrunc d.monoid u β n hn k G) := by
  rw [projection_evalCompletion_eq_evalQuotient, evalQuotient, PowerSeries.aevalOfPowEqZero_apply,
    positiveRayTrunc_eq_aeval _ _ hβ, ← Ideal.Quotient.mkₐ_eq_mk R,
    ← Polynomial.aeval_algHom_apply]

/-- `evalCompletion` sends the variable `X` to the completed positive monomial `z^n`. -/
@[simp]
theorem evalCompletion_X (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0) :
    evalCompletion d u β n hn hn0 PowerSeries.X =
      (positiveFiltration d u β).toCompletion (positiveMonomial d.monoid u β n hn) := by
  refine (positiveFiltration d u β).completion_ext fun k ↦ ?_
  rw [projection_evalCompletion_eq_evalQuotient, evalQuotient, PowerSeries.aevalOfPowEqZero_X,
    AlgFiltration.projection_toCompletion]

/-- An `R`-algebra homomorphism from power series to the completed positive subalgebra is
`evalCompletion` as soon as it sends `X` to the completed positive monomial `z^n`. -/
theorem eq_evalCompletion_of_apply_X {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    {f : PowerSeries R →ₐ[R] (positiveFiltration d u β).completion}
    (hf : f PowerSeries.X =
      (positiveFiltration d u β).toCompletion (positiveMonomial d.monoid u β n hn)) :
    f = evalCompletion d u β n hn hn0 := by
  refine AlgHom.ext fun G ↦ (positiveFiltration d u β).completion_ext fun k ↦ ?_
  have hX : ((positiveFiltration d u β).projectionₐ (R := R) k).comp f PowerSeries.X =
      Ideal.Quotient.mk _ (positiveMonomial d.monoid u β n hn) := by
    simp [hf, AlgFiltration.projection_toCompletion]
  rw [projection_evalCompletion_eq_evalQuotient, evalQuotient,
    ← AlgFiltration.projectionₐ_apply (R := R), ← AlgHom.comp_apply,
    PowerSeries.eq_aevalOfPowEqZero (((positiveFiltration d u β).projectionₐ k).comp f)
      (hX ▸ mk_positiveMonomial_pow_eq_zero d u β hn hn0 k)]
  simp only [hX]

/-- For `G ∈ 1 + T R⟦T⟧`, `G(z^n) * G(z^n)⁻¹ = 1` in the completed positive subalgebra. -/
theorem evalCompletion_mul_evalCompletion_invOfUnit (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    {G : PowerSeries R} (hG : PowerSeries.constantCoeff G = 1) :
    evalCompletion d u β n hn hn0 G * evalCompletion d u β n hn hn0 (G.invOfUnit 1) = 1 := by
  rw [← map_mul, PowerSeries.mul_invOfUnit G 1 hG, map_one]

/-- For `G ∈ 1 + T R⟦T⟧`, `G(z^n)⁻¹ * G(z^n) = 1` in the completed positive subalgebra. -/
theorem evalCompletion_invOfUnit_mul_evalCompletion (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    {G : PowerSeries R} (hG : PowerSeries.constantCoeff G = 1) :
    evalCompletion d u β n hn hn0 (G.invOfUnit 1) * evalCompletion d u β n hn hn0 G = 1 := by
  rw [← map_mul, PowerSeries.invOfUnit_mul G 1 hG, map_one]

/-- Coefficient ring homomorphisms intertwine `evalCompletion`. -/
theorem mapCompletionRingHom_evalCompletion (φ : R →+* S)
    {u' : Sˣ} (hφ : φ (u : R) = u') (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    (G : PowerSeries R) :
    mapCompletionRingHom (d := d) β φ hφ (evalCompletion d u β n hn hn0 G) =
      evalCompletion d u' β n hn hn0 (G.map φ) := by
  refine (positiveFiltration d u' β).completion_ext fun k ↦ ?_
  -- Both sides evaluate the truncation of `G` at the class of `z^n`, with scalars mapped by `φ`.
  rw [projection_mapCompletionRingHom, projection_evalCompletion_eq_evalQuotient,
    projection_evalCompletion_eq_evalQuotient, evalQuotient, evalQuotient,
    PowerSeries.aevalOfPowEqZero_apply, PowerSeries.aevalOfPowEqZero_apply, Polynomial.aeval_def,
    Polynomial.aeval_def, Polynomial.hom_eval₂, PowerSeries.trunc_map, Polynomial.eval₂_map,
    Ideal.quotientMap_mk, mapPositiveRingHom_positiveMonomial]
  congr 1
  ext r
  simp [mapPositiveRingHom_algebraMap]

/-- For a positive monomial `z^p`, `G(z^n) * z^p * G.invOfUnit 1 (z^n)` equals `z^p` times
`quantumRayMultiplier u (β n p) G` evaluated at `z^n` in the completed positive subalgebra. When
`G` has constant coefficient one, the left side is the conjugate of `z^p` by `G(z^n)`. -/
theorem evalCompletion_mul_toCompletion_mul_evalCompletion_invOfUnit (hβ : β.IsAlt)
    (n p : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (hp : p ∈ d.monoid) (G : PowerSeries R) :
    evalCompletion d u β n hn hn0 G *
        (positiveFiltration d u β).toCompletion (positiveMonomial d.monoid u β p hp) *
        evalCompletion d u β n hn hn0 (G.invOfUnit 1) =
      (positiveFiltration d u β).toCompletion (positiveMonomial d.monoid u β p hp) *
        evalCompletion d u β n hn hn0 (quantumRayMultiplier u (β n p) G) := by
  have hcomm : evalCompletion d u β n hn hn0 G *
        (positiveFiltration d u β).toCompletion (positiveMonomial d.monoid u β p hp) =
      (positiveFiltration d u β).toCompletion (positiveMonomial d.monoid u β p hp) *
        evalCompletion d u β n hn hn0
          (PowerSeries.rescale ((u ^ (2 * β n p) : Rˣ) : R) G) := by
    refine (positiveFiltration d u β).completion_ext fun k ↦ ?_
    rw [((positiveFiltration d u β).projection k).map_mul,
      ((positiveFiltration d u β).projection k).map_mul, projection_evalCompletion d u β hβ,
      projection_evalCompletion d u β hβ, AlgFiltration.projection_toCompletion,
      ← (Ideal.Quotient.mk _).map_mul, ← (Ideal.Quotient.mk _).map_mul]
    congr 1
    refine Subtype.ext ?_
    simpa only [Subalgebra.coe_mul, coe_positiveRayTrunc, coe_positiveMonomial] using
      rayTrunc_mul_monomial hβ n p k G
  rw [hcomm, mul_assoc, ← map_mul, quantumRayMultiplier]

end CompletionEval

section CompletedBCHComparison

variable {R L : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (β : LinearMap.BilinForm ℤ L)

open scoped TauCeti.QuantumTorus

/-- The truncation `∑_{1 ≤ j ≤ k} coeff j Lseries • z^{j n}` of `Lseries` along the ray of `n`, as
an element of the strictly positive Lie algebra. The constant coefficient of `Lseries` is
discarded. -/
noncomputable def rayLieTrunc (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (k : ℕ)
    (Lseries : PowerSeries R) : strictlyPositiveSubmodule d u β :=
  ∑ j ∈ (Finset.Icc 1 k).attach,
    PowerSeries.coeff j.val Lseries •
      positiveLieMonomial d u β (j.val • n) (d.monoid.nsmul_mem hn j.val)
        (d.nsmul_ne_zero hn hn0 (Finset.mem_Icc.mp j.property).1)

omit [Algebra ℚ R] in
/-- When `Lseries` has zero constant coefficient, `rayLieTrunc` is the positive ray truncation of
`Lseries`. -/
theorem val_rayLieTrunc {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (k : ℕ)
    {Lseries : PowerSeries R} (hL : PowerSeries.constantCoeff Lseries = 0) :
    (rayLieTrunc d u β n hn hn0 k Lseries).val =
      positiveRayTrunc d.monoid u β n hn k Lseries := by
  rw [rayLieTrunc, positiveRayTrunc, Submodule.coe_sum]
  simp only [Submodule.coe_smul, val_positiveLieMonomial]
  rw [Finset.sum_attach (f := fun j ↦ PowerSeries.coeff j Lseries •
    positiveMonomial d.monoid u β (j • n) (d.monoid.nsmul_mem hn j))]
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
  have hinj : ∀ j ∈ Finset.Ioc k l, j • n ≠ 0 := fun j hj ↦
    d.nsmul_ne_zero hn hn0 (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hj).1)
  have hsub : rayLieTrunc d u β n hn hn0 l Lseries - rayLieTrunc d u β n hn hn0 k Lseries =
      ∑ j ∈ (Finset.Ioc k l).attach, PowerSeries.coeff j.val Lseries •
        positiveLieMonomial d u β (j.val • n) (d.monoid.nsmul_mem hn j.val)
          (hinj j.val j.property) := by
    apply Subtype.ext
    let f (j : ℕ) := PowerSeries.coeff j Lseries •
      positiveMonomial d.monoid u β (j • n) (d.monoid.nsmul_mem hn j)
    rw [Submodule.coe_sub, rayLieTrunc, rayLieTrunc, Submodule.coe_sum, Submodule.coe_sum,
      Submodule.coe_sum]
    simp only [Submodule.coe_smul, val_positiveLieMonomial]
    rw [Finset.sum_attach (f := f), Finset.sum_attach (f := f), Finset.sum_attach (f := f)]
    have hsplit : Finset.Icc 1 l = Finset.Icc 1 k ∪ Finset.Ioc k l := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hx'; simp_all; omega),
      add_sub_cancel_left]
  rw [← LieSubmodule.mem_toSubmodule, PositiveDegrees.degreeIdeal_toSubmodule, hsub]
  refine Submodule.sum_mem _ fun j _ ↦ PositiveDegrees.le_degreeSubmodule _ _
    ((Int.ofNat_lt.mpr (Finset.mem_Ioc.mp j.property).1).trans_le
      (d.le_degree_nsmul hn hn0 j.val)) ?_
  rw [Submodule.restrictScalars_mem]
  exact Submodule.smul_mem _ _ (positiveLieMonomial_mem_strictlyPositiveGrading
    (d.monoid.nsmul_mem hn j.val) (hinj j.val j.property))

/-- The coherent element of the completed BCH group whose order-`k` component is the BCH
exponential of the class of `rayLieTrunc d u β n hn hn0 k Lseries`, the evaluation at `z^n` of the
positive-degree part of `Lseries`. For an alternating form and `Lseries = PowerSeries.logOf G`
with `PowerSeries.constantCoeff G = 1`, it acts by conjugation by `G(z^n)`
(`TauCeti.QuantumTorus.completedConjugationAction_rayBCHElement_eq`). -/
noncomputable def rayBCHElement [DecidableEq L] (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    (Lseries : PowerSeries R) :
    d.completedBCHGroup (fun m ↦ (strictlyPositiveGrading d u β m).restrictScalars ℚ) :=
  ⟨fun k ↦ BCHGroup.exp (Submodule.Quotient.mk (rayLieTrunc d u β n hn hn0 k Lseries)),
    (TauCeti.mem_completedGroup_iff _ _).mpr fun k l hkl ↦ by
      rw [PositiveDegrees.bchTower_map]
      -- `GrpCat.ofHom f` acts as `f`, so the tower map is `BCHGroup.truncationMap`.
      refine (BCHGroup.truncationMap_exp d _ hkl _).trans (congrArg BCHGroup.exp ?_)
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

private theorem projection_evalCompletion_eq_exp_rayLieTrunc (hβ : β.IsAlt)
    {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (k : ℕ) {G : PowerSeries R}
    (hG : PowerSeries.constantCoeff G = 1) :
    (positiveFiltration d u β).projection k (evalCompletion d u β n hn hn0 G) =
      IsNilpotent.exp (Ideal.Quotient.mk ((positiveFiltration d u β).ideal (k + 1))
        (rayLieTrunc d u β n hn hn0 k (PowerSeries.logOf G)).val) := by
  have hlog : PowerSeries.constantCoeff (PowerSeries.logOf G) = 0 :=
    PowerSeries.constantCoeff_logOf hG
  have hy_pow := (positiveFiltration d u β).mk_pow_eq_zero_of_mem_ideal_one
    (val_mem_positiveFiltration_ideal_one (rayLieTrunc d u β n hn hn0 k (PowerSeries.logOf G)))
    (k + 1)
  have hval : evalQuotient d u β hn hn0 k (PowerSeries.logOf G) =
      Ideal.Quotient.mk ((positiveFiltration d u β).ideal (k + 1))
        (rayLieTrunc d u β n hn hn0 k (PowerSeries.logOf G)).val := by
    rw [← projection_evalCompletion_eq_evalQuotient, projection_evalCompletion d u β hβ,
      val_rayLieTrunc d u β hn hn0 k hlog]
  rw [evalQuotient] at hval
  conv_lhs => rw [← PowerSeries.subst_exp_logOf hG]
  rw [projection_evalCompletion_eq_evalQuotient, evalQuotient, PowerSeries.aevalOfPowEqZero_subst _
    hlog, hval, IsNilpotent.exp_eq_sum hy_pow,
    Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt _ k)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mp hj)).elim,
    PowerSeries.coeff_exp, one_div, algebraMap_smul]

/-- On the completed positive subalgebra over a `ℚ`-algebra, for an alternating form and `G` with
constant coefficient one, the completed BCH action of
`rayBCHElement d u β n hn hn0 (PowerSeries.logOf G)` is conjugation by `G(z^n)`. -/
theorem completedConjugationAction_rayBCHElement_eq [DecidableEq L] (hβ : β.IsAlt)
    {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) {G : PowerSeries R}
    (hG : PowerSeries.constantCoeff G = 1) (a : (positiveFiltration d u β).completion) :
    completedConjugationAction d u β
        (rayBCHElement d u β n hn hn0 (PowerSeries.logOf G)) a =
      evalCompletion d u β n hn hn0 G * a * evalCompletion d u β n hn hn0 (G.invOfUnit 1) := by
  refine (positiveFiltration d u β).completion_ext fun k ↦ ?_
  have hproj_g : CompletedGroup.projection k
        (rayBCHElement d u β n hn hn0 (PowerSeries.logOf G)) =
      CompletedGroup.projection k (d.expToCompletion _
        (rayLieTrunc d u β n hn hn0 k (PowerSeries.logOf G))) := by
    rw [projection_rayBCHElement, PositiveDegrees.projection_expToCompletion, LieIdeal.mkQ_apply]
  rw [projection_completedConjugationAction, hproj_g, ← projection_completedConjugationAction,
    projection_completedConjugationAction_expToCompletion,
    ((positiveFiltration d u β).projection k).map_mul,
    ((positiveFiltration d u β).projection k).map_mul,
    projection_evalCompletion_eq_exp_rayLieTrunc d u β hβ hn hn0 k hG]
  -- `exp (-y)` and `G(z^n)⁻¹` are both inverses of `exp y = G(z^n)` at order `k`.
  have hmul : (positiveFiltration d u β).projection k (evalCompletion d u β n hn hn0 G) *
      (positiveFiltration d u β).projection k
        (evalCompletion d u β n hn hn0 (G.invOfUnit 1)) = 1 := by
    rw [← ((positiveFiltration d u β).projection k).map_mul,
      evalCompletion_mul_evalCompletion_invOfUnit d u β n hn hn0 hG, map_one]
  rw [projection_evalCompletion_eq_exp_rayLieTrunc d u β hβ hn hn0 k hG] at hmul
  rw [← left_inv_eq_right_inv (IsNilpotent.exp_neg_mul_exp_self ⟨k + 1,
    (positiveFiltration d u β).mk_pow_eq_zero_of_mem_ideal_one
      (val_mem_positiveFiltration_ideal_one _) (k + 1)⟩) hmul]

/-- For an alternating form and `G` with constant coefficient one, on a positive monomial `z^p`
the completed BCH action of `rayBCHElement d u β n hn hn0 (PowerSeries.logOf G)` multiplies on the
right by `quantumRayMultiplier u (β n p) G` evaluated at `z^n`. -/
theorem completedConjugationAction_rayBCHElement_monomial [DecidableEq L] (hβ : β.IsAlt)
    {n p : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (hp : p ∈ d.monoid) {G : PowerSeries R}
    (hG : PowerSeries.constantCoeff G = 1) :
    completedConjugationAction d u β
        (rayBCHElement d u β n hn hn0 (PowerSeries.logOf G))
        ((positiveFiltration d u β).toCompletion (positiveMonomial d.monoid u β p hp)) =
      (positiveFiltration d u β).toCompletion (positiveMonomial d.monoid u β p hp) *
        evalCompletion d u β n hn hn0 (quantumRayMultiplier u (β n p) G) := by
  rw [completedConjugationAction_rayBCHElement_eq d u β hβ hn hn0 hG]
  exact evalCompletion_mul_toCompletion_mul_evalCompletion_invOfUnit d u β hβ n p hn hn0 hp G

end CompletedBCHComparison

section QuantumDilog

variable {R : Type*} [CommRing R]

/-- For `r : ℕ`, `Ψ_q(q^{2r} T) Ψ_q(T)⁻¹ = ∏_{j=0}^{r-1} (1 + q^{2j+1} T)`. -/
theorem quantumRayMultiplier_quantumDilog_nat (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R)))
    (r : ℕ) :
    quantumRayMultiplier u r (PowerSeries.quantumDilog u hq) =
      ∏ j ∈ Finset.range r, (1 + PowerSeries.C ((u ^ ((2 * j + 1 : ℕ) : ℤ) : Rˣ) : R) *
        PowerSeries.X) := by
  suffices h : PowerSeries.rescale ((u ^ (2 * (r : ℤ)) : Rˣ) : R)
      (PowerSeries.quantumDilog u hq) =
      (∏ j ∈ Finset.range r, (1 + PowerSeries.C ((u ^ ((2 * j + 1 : ℕ) : ℤ) : Rˣ) : R) *
        PowerSeries.X)) * PowerSeries.quantumDilog u hq by
    rw [quantumRayMultiplier, h, mul_assoc,
      PowerSeries.mul_invOfUnit _ 1 (PowerSeries.constantCoeff_quantumDilog u hq), mul_one]
  induction r with
  | zero => simp
  | succ r ih =>
    have h := PowerSeries.rescale_zpow_quantumDilog u hq r
    push_cast at h ih ⊢
    rw [h, ih, Finset.prod_range_succ, mul_assoc, mul_left_comm]

/-- For `-(r : ℤ)`, `Ψ_q(q^{-2r} T) Ψ_q(T)⁻¹ = ∏_{j=0}^{r-1} (1 + q^{-(2j+1)} T)⁻¹`. -/
theorem quantumRayMultiplier_quantumDilog_neg_nat (u : Rˣ)
    (hq : ∀ j : ℕ, 0 < j → IsUnit (((u ^ (j : ℤ) : Rˣ) : R) - ((u ^ (-(j : ℤ)) : Rˣ) : R)))
    (r : ℕ) :
    quantumRayMultiplier u (-(r : ℤ)) (PowerSeries.quantumDilog u hq) =
      ∏ j ∈ Finset.range r,
        (1 + PowerSeries.C ((u ^ (-((2 * j + 1 : ℕ) : ℤ)) : Rˣ) : R) *
          PowerSeries.X).invOfUnit 1 := by
  suffices h : PowerSeries.rescale ((u ^ (2 * (-(r : ℤ))) : Rˣ) : R)
      (PowerSeries.quantumDilog u hq) =
      (∏ j ∈ Finset.range r,
        (1 + PowerSeries.C ((u ^ (-((2 * j + 1 : ℕ) : ℤ)) : Rˣ) : R) *
          PowerSeries.X).invOfUnit 1) * PowerSeries.quantumDilog u hq by
    rw [quantumRayMultiplier, h, mul_assoc,
      PowerSeries.mul_invOfUnit _ 1 (PowerSeries.constantCoeff_quantumDilog u hq), mul_one]
  induction r with
  | zero => simp
  | succ r ih =>
    -- The difference equation at the shift `-(r + 1)` expresses the order-`r` rescaling as
    -- `f` times the order-`(r + 1)` rescaling, and `f` is invertible.
    let f : PowerSeries R :=
      1 + PowerSeries.C ((u ^ (-((2 * r + 1 : ℕ) : ℤ)) : Rˣ) : R) * PowerSeries.X
    have hshift : 2 * (-((r + 1 : ℕ) : ℤ) + 1) = 2 * (-(r : ℤ)) := by push_cast; ring
    have hodd : 2 * (-((r + 1 : ℕ) : ℤ)) + 1 = -((2 * r + 1 : ℕ) : ℤ) := by push_cast; ring
    have h := PowerSeries.rescale_zpow_quantumDilog u hq (-((r + 1 : ℕ) : ℤ))
    rw [hshift, hodd, ih] at h
    calc PowerSeries.rescale ((u ^ (2 * (-((r + 1 : ℕ) : ℤ))) : Rˣ) : R)
          (PowerSeries.quantumDilog u hq)
        = f.invOfUnit 1 * (f * PowerSeries.rescale ((u ^ (2 * (-((r + 1 : ℕ) : ℤ))) : Rˣ) : R)
          (PowerSeries.quantumDilog u hq)) := by
          rw [← mul_assoc, PowerSeries.invOfUnit_mul f 1 (by simp [f]), one_mul]
      _ = _ := by rw [← h, Finset.prod_range_succ, mul_assoc, mul_left_comm]

end QuantumDilog

end TauCeti.QuantumTorus
