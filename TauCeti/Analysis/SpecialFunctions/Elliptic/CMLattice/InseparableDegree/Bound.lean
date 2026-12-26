/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.InseparableDegree
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Isogeny.SigmaSquare
public import TauCeti.NumberTheory.ComplexMultiplication.NumbersAtPrime
import TauCeti.NumberTheory.ComplexMultiplication.SplitGenerator
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.IntegralParameter

/-!
# The inseparable degree of a multiplier is at most its norm

Let `L` be a CM lattice for a squarefree `d ≡ 7 mod 8` (`PeriodPair.IsCMLattice`), `ι` a ring
homomorphism from `ℂ` into an ultrametric normed field, and `o(α) = L.insepDegree t a₁ ι α` the
inseparable degree of a multiplier `α` of `L`, the order modulo the maximal ideal of `y (α z)` in
the parameter `y`.

If `z ↦ α z` is an isogeny of degree `ν ≠ 0`, then `x (α z) u² = R (x)` for a unit series `u` and a
polynomial `R` with integral coefficients, one of which is a unit in some degree `i ≤ ν`. As `x` has
order `2`, comparing orders gives `2 o(α) ≤ 2 i ≤ 2 ν`.

* `PeriodPair.IsCMLattice.insepDegree_le_of_isIsogeny`: `o(α) ≤ ν` if `z ↦ α z`, `α ≠ 0`, is a
  self-isogeny of `L` of degree `ν`.
* `PeriodPair.IsCMLattice.insepDegree_le`: `o(α) ≤ ν` for a multiplier `α ≠ 0` with `α conj α = ν`.
* `PeriodPair.IsCMLattice.insepDegree_piPrime_le`: for `d` prime and every prime `p`,
  `o(π_p) ≤ q_p`, for the number `π_p = TauCeti.ComplexMultiplication.piPrime d p` and the norm
  `q_p = TauCeti.ComplexMultiplication.primeNorm d p`.

## Provenance

Adapted from `New.CMLattice.insepDegree_le` and `New.CMLattice.insepDegree_piPrime_le` in
`src/Lib/CM/FormalGroup/InseparableDegree.lean` of leanprover-community/riemann-hypothesis
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC), which descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0). There they are stated over `ℂ_[p]` for the
integers of `ℚ(√-d)`; here over any ultrametric normed field, for all multipliers of the lattice.
-/

public section

open Complex PowerSeries TauCeti
open scoped ComplexConjugate Pointwise Polynomial

namespace PeriodPair.IsCMLattice

variable {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **The inseparable degree is at most the degree**. If `z ↦ α z` (`α ≠ 0`) is a
self-isogeny of degree `ν` of a CM lattice `L`, then `o(α) ≤ ν`. -/
theorem insepDegree_le_of_isIsogeny (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (hsq : Squarefree d) (ι : ℂ →+* K) {α : ℂ} {ν : ℕ}
    (hiso : ZLattice.IsIsogeny L.lattice L.lattice α ν) (hα₀ : α ≠ 0) :
    L.insepDegree t a₁ ι α ≤ ν := by
  have hα : α ∈ L.lattice.leftOrder := Submodule.mem_leftOrder_iff.2 fun l hl ↦ hiso.mul_mem hl
  obtain ⟨R, hR_int, -, ⟨i, hi, hRi⟩, u, hu, hu₀, hkey⟩ :=
    h.exists_rescale_map_taylorSeries_translatedX_mul_sq_eq_aeval hd hsq ι hiso hα₀
  have hP := h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι
  have hY := hP.y_ne_zero
  have hx := taylorSeries_translatedX_mem_substSubring_unitClosedBall hd hsq h ι
  have hxr := rescale_mem_substSubring
    (h.rescale_map_taylorSeries_translatedY_mem_substSubring_of_mem_leftOrder hd hsq ι hα) hx
  have hu0 : substReducedOrder (Subring.unitClosedBall K)
      ((taylorSeries (L.translatedY t a₁) 0).map ι) u = 0 := by
    have := substReducedOrder_eq_of_coeff_eq_unit hP.constantCoeff_y (v := 1)
      (by simp [hP.coeff_one_y]) hu (n := 0) (by simp) (u := 1) (by simp [hu₀])
    simpa using this
  have hRint (j : ℕ) : (R.map ι).coeff j ∈ Subring.unitClosedBall K := by
    rw [Polynomial.coeff_map]
    exact Subring.mem_unitClosedBall.2 (hR_int j)
  have hunit : IsUnit (⟨(R.map ι).coeff i, hRint i⟩ : Subring.unitClosedBall K) :=
    isUnit_unitClosedBall_iff_norm_eq_one.2 (by simpa only [Polynomial.coeff_map] using hRi)
  have h2 : 2 * L.insepDegree t a₁ ι α ≤ 2 * ν := calc
    2 * L.insepDegree t a₁ ι α = substReducedOrder (Subring.unitClosedBall K)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (((taylorSeries (L.translatedX t) 0).map ι).rescale (ι α) * u ^ 2) := by
      rw [substReducedOrder_mul hP.constantCoeff_y hY hxr (pow_mem hu 2), pow_two,
        substReducedOrder_mul hP.constantCoeff_y hY hu hu, hu0, add_zero, add_zero,
        h.substReducedOrder_rescale hd hsq ι hα hx,
        h.substReducedOrder_map_taylorSeries_translatedX hd hsq ι]
    _ = substReducedOrder (Subring.unitClosedBall K) ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (Polynomial.aeval ((taylorSeries (L.translatedX t) 0).map ι) (R.map ι)) := by
      rw [hkey, Polynomial.map_aeval_eq_aeval_map (φ := ι) (ψ := PowerSeries.map ι)
        (RingHom.ext fun c ↦ by simp)]
    _ ≤ 2 * i := by
      refine (substReducedOrder_aeval_le hP.constantCoeff_y hY hx hP.constantCoeff_x hRint
        hunit).trans_eq ?_
      rw [h.substReducedOrder_map_taylorSeries_translatedX hd hsq ι]
    _ ≤ 2 * ν := by gcongr
  exact (ENat.mul_le_mul_left_iff two_ne_zero (ENat.ofNat_ne_top 2)).1 h2

/-- **The inseparable degree is at most the norm**. For a nonzero multiplier `α` of a
CM lattice with `α conj α = ν`, `o(α) ≤ ν`. -/
theorem insepDegree_le (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hsq : Squarefree d)
    (ι : ℂ →+* K) {α : ℂ} (hα : α ∈ L.lattice.leftOrder) (hα₀ : α ≠ 0) {ν : ℕ}
    (hν : α * conj α = ν) : L.insepDegree t a₁ ι α ≤ ν := by
  obtain ⟨N, hN⟩ := ZLattice.exists_isIsogeny (L := L.lattice) (L' := L.lattice) (a := α)
    fun _ hx ↦ by
      obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
      exact Submodule.mem_leftOrder_iff.1 hα l hl
  have hNν : N = ν := by exact_mod_cast hN.mul_conj_eq_degree.symm.trans hν
  exact h.insepDegree_le_of_isIsogeny hd hsq ι (hNν ▸ hN) hα₀

/-- **The inseparable degree of `π_p`**. For a CM lattice with `d` prime and every prime `p`,
`o(π_p) ≤ q_p`, where `π_p = piPrime d p` and `q_p = primeNorm d p`. -/
theorem insepDegree_piPrime_le [Fact d.Prime] (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (ι : ℂ →+* K) (p : ℕ) [hp : Fact p.Prime] :
    L.insepDegree t a₁ ι (ComplexMultiplication.piPrime d p) ≤
      ComplexMultiplication.primeNorm d p := by
  have hsq : Squarefree d := (Fact.out : d.Prime).squarefree
  have hO := complexOrder_le_leftOrder_of_cmOmega_mul_mem
    (fun l hl ↦ h.isCMPoint.cmOmega_mul_mem hl)
  by_cases hsplit : legendreSym d p = 1
  swap
  · -- If `p` does not split, `π_p conj π_p = q_p`.
    exact h.insepDegree_le hd hsq ι
      (hO (ComplexMultiplication.piPrime_mem_complexOrder (d := d) (p := p) _))
      (ComplexMultiplication.piPrime_ne_zero (d := d) hp.out.ne_zero)
      (ComplexMultiplication.piPrime_mul_conj (d := d) hp.out hsplit)
  -- If `p` splits, then `π_p = q_p = p`, and `p ^ k = α conj α` with `ι (conj α)` a unit, so that
  -- `o(p) ^ k = o(α) o(conj α) = o(α) ≤ p ^ k`.
  have hpd : p ≠ d := by
    rintro rfl
    rw [(legendreSym.eq_zero_iff p (p : ℤ)).2 (by simp)] at hsplit
    exact zero_ne_one hsplit
  rw [ComplexMultiplication.piPrime_of_ne (d := d) hpd,
    ComplexMultiplication.primeNorm_of_legendreSym_ne_neg_one (d := d) (by rw [hsplit]; decide)]
  obtain ⟨k, α, hk, hαO, hmul, hunit⟩ :=
    ComplexMultiplication.exists_mul_conj_eq_pow (d := d) (p := p) (by omega) hsplit ι
  have hα := hO hαO
  have hα' := hO (QuadraticOrder.conj_mem_complexOrder hαO)
  have hα₀ : α ≠ 0 := by
    rintro rfl
    simp at hunit
  have hpow : L.insepDegree t a₁ ι p ^ k ≤ (p : ℕ∞) ^ k := calc
    L.insepDegree t a₁ ι p ^ k = L.insepDegree t a₁ ι α * L.insepDegree t a₁ ι (conj α) := by
      rw [← h.insepDegree_pow hd hsq ι (natCast_mem _ p), ← hmul,
        h.insepDegree_mul hd hsq ι hα hα']
    _ = L.insepDegree t a₁ ι α := by rw [h.insepDegree_eq_one hd hsq ι hα' hunit, mul_one]
    _ ≤ (p : ℕ∞) ^ k := by
      exact_mod_cast h.insepDegree_le hd hsq ι hα hα₀ (by simp [hmul])
  by_contra! hlt
  exact (WithTop.pow_lt_pow_left hlt hk).not_ge hpow

end PeriodPair.IsCMLattice
