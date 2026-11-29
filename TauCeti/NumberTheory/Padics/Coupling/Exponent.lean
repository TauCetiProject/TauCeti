/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.NumberTheory.Padics.Coupling.Resolution
import TauCeti.Data.Nat.Pow
import TauCeti.RingTheory.MvPowerSeries.Dvd

/-!
# The exponent of a theta product along a resolution

The one-variable exponent is a sum of monomials of degrees `(p ^ e + 1) * p ^ j`.
After substituting the linear forms of a weighted resolution of the identity, the sum of
these exponents is congruent to the multivariate coupling sum. The congruence takes place
modulo a divisor of the prime `p`, not just modulo the maximal ideal of a valuation ring.
It gives the coefficient comparison needed to pass from a factorization of a single theta
series to the coupling normal form of a product.

The congruence is that of `New.dvd_sum_subst_sub_couplingSum` in
`grh/src/New/Derivatives/FormalGroup/ThetaProducts.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open scoped PowerSeries PowerSeries.WithPiTopology

namespace PowerSeries

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- The one-variable coupling exponent, with monomials `l e j • X ^ ((p ^ e + 1) * p ^ j)`
for `e ∈ S` and `j ≥ 0`. This is the coupling sum for one variable. -/
noncomputable def couplingExponent (p : ℕ) (S : Set ℕ) (l : ℕ → ℕ → R) : R⟦X⟧ :=
  (MvPowerSeries.couplingSum p S (fun _ (_ : Unit) ↦ ()) l : MvPowerSeries (Unit × Unit) R).subst
    (fun _ ↦ PowerSeries.X)

/-- After substitution of a series of zero constant coefficient, only terms indexed by
`e, j ≤ d.degree` can contribute to coefficient `d`. -/
theorem coeff_subst_couplingExponent [T2Space R] {p : ℕ} (hp : 1 < p) {S : Set ℕ}
    {l : ℕ → ℕ → R} {σ : Type*} {L : MvPowerSeries σ R}
    (hL : MvPowerSeries.constantCoeff L = 0) (d : σ →₀ ℕ) :
    letI := Classical.decPred (· ∈ S)
    MvPowerSeries.coeff d ((couplingExponent p S l).subst L) =
      ∑ x ∈ ((Finset.range (d.degree + 1)).subtype (· ∈ S)) ×ˢ Finset.range (d.degree + 1),
        MvPowerSeries.coeff d (l x.1 x.2 • (L ^ p ^ (x.1 : ℕ) * L) ^ p ^ x.2) := by
  classical
  have hLs := PowerSeries.HasSubst.of_constantCoeff_zero hL
  have hX : MvPowerSeries.HasSubst (fun _ : Unit × Unit ↦ (PowerSeries.X : R⟦X⟧)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ PowerSeries.constantCoeff_X
  rw [PowerSeries.subst_def, couplingExponent, MvPowerSeries.subst_comp_subst_apply hX hLs.const]
  simp only [← PowerSeries.subst_def, PowerSeries.subst_X hLs]
  rw [MvPowerSeries.coeff_subst_couplingSum_eq_sum hp (fun _ ↦ hL)]
  simp [MvPowerSeries.subst_coupling (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ hL)]

/-- The coefficient of the one-variable exponent is the sum of the weights of all monomials
of that degree, allowing different pairs `(e, j)` to contribute to the same coefficient. -/
theorem coeff_couplingExponent [T2Space R] {p : ℕ} (hp : 1 < p) (S : Set ℕ) (l : ℕ → ℕ → R)
    (n : ℕ) :
    letI := Classical.decPred (· ∈ S)
    coeff n (couplingExponent p S l) =
      ∑ x ∈ ((Finset.range (n + 1)).subtype (· ∈ S)) ×ˢ Finset.range (n + 1),
        if n = (p ^ (x.1 : ℕ) + 1) * p ^ x.2 then l x.1 x.2 else 0 := by
  classical
  have hX : (fun _ : Unit ↦ (X : R⟦X⟧)) = MvPowerSeries.X := by
    funext i
    cases i
    rfl
  have h := coeff_subst_couplingExponent hp (S := S) (l := l) (L := (X : R⟦X⟧))
    constantCoeff_X (Finsupp.single () n)
  rw [subst_def, hX, MvPowerSeries.subst_self] at h
  simpa [Finsupp.degree_single, ← pow_succ, ← pow_mul,
    ← coeff_def (s := Finsupp.single () n) (n := n) (by simp), coeff_X_pow, mul_ite] using h

/-- The one-variable coupling exponent has zero constant term. -/
@[simp] theorem constantCoeff_couplingExponent [T2Space R] {p : ℕ} (hp : 1 < p)
    (S : Set ℕ) (l : ℕ → ℕ → R) : constantCoeff (couplingExponent p S l) = 0 := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_couplingExponent hp]
  exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right (by positivity)

/-- The monomial expansion of the one-variable exponent converges coefficientwise. -/
theorem hasSum_couplingExponent [T2Space R] {p : ℕ} (hp : 1 < p) (S : Set ℕ)
    (l : ℕ → ℕ → R) :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • X ^ ((p ^ (x.1 : ℕ) + 1) * p ^ x.2))
      (couplingExponent p S l) := by
  classical
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [coeff_couplingExponent hp S l n]
  simp only [map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine hasSum_sum_of_ne_finset_zero fun ⟨⟨e, _⟩, j⟩ hx ↦ ite_eq_right ?_
  simp only [Finset.mem_product, Finset.mem_subtype, Finset.mem_range, not_and_or, not_lt] at hx
  exact (Nat.lt_add_one_mul_pow_of_lt hp (hx.imp Nat.lt_of_succ_le Nat.lt_of_succ_le)).ne

/-- Coefficient maps preserve the one-variable exponent, without a continuity hypothesis on
the coefficient map. In particular, the formula is preserved by reduction modulo an ideal. -/
@[simp] theorem map_couplingExponent [T2Space R] {A : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] (f : R →+* A) {p : ℕ} (hp : 1 < p) (S : Set ℕ) (l : ℕ → ℕ → R) :
    (couplingExponent p S l).map f = couplingExponent p S (fun e j ↦ f (l e j)) := by
  classical
  ext n
  simp only [coeff_map, coeff_couplingExponent hp, map_sum, apply_ite f, map_zero]

end PowerSeries

namespace MvPowerSeries

/-- The weighted sum of exponents substituted along a resolution is congruent to the coupling
sum. It suffices that the resolution identity and the Frobenius partner congruences hold modulo
`π`, where `π` divides the prime `p`. The input exponent `G` need only agree with the
one-variable coupling exponent modulo `π`. -/
theorem C_dvd_sum_subst_sub_couplingSum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {Φ c ι : Type*} [Fintype Φ] [Fintype c] [Fintype ι] [DecidableEq (Φ × c)]
    {p : ℕ} (hp : p.Prime) {π : R} (hπ : π ∣ (p : R)) {S : Set ℕ} {pr : ℕ → Φ → Φ}
    {l : ℕ → ℕ → R} {a b : ι → Φ × c → R} {m : ι → ℕ} {G : R⟦X⟧}
    (hG : PowerSeries.C π ∣ G - PowerSeries.couplingExponent p S l)
    (hres : ∀ x y, π ∣ (∑ i, (m i : R) * b i x * a i y) - (if x = y then 1 else 0))
    (hpartner : ∀ e ∈ S, ∀ i x, π ∣ a i x ^ p ^ e - b i (pr e x.1, x.2)) :
    C π ∣ (∑ i, m i • G.subst (∑ x, C (a i x) * X x)) - couplingSum p S pr l := by
  classical
  let L (i : ι) : MvPowerSeries (Φ × c) R := ∑ x, C (a i x) * X x
  let E := PowerSeries.couplingExponent p S l
  have hL (i : ι) : constantCoeff (L i) = 0 := by simp [L]
  have hsubst (i : ι) : C π ∣ G.subst (L i) - E.subst (L i) := by
    let hs := PowerSeries.HasSubst.of_constantCoeff_zero (hL i)
    simpa only [PowerSeries.coe_substAlgHom, PowerSeries.subst_sub hs, PowerSeries.subst_C]
      using map_dvd (PowerSeries.substAlgHom (R := R) hs) hG
  have hdiff : C π ∣ (∑ i, m i • G.subst (L i)) - ∑ i, m i • E.subst (L i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [← nsmul_sub, nsmul_eq_mul]
    exact dvd_mul_of_dvd_right (hsubst i) _
  rw [← sub_add_sub_cancel (∑ i, m i • G.subst (L i)) (∑ i, m i • E.subst (L i))]
  refine dvd_add hdiff ?_
  rw [C_dvd_iff_dvd_coeff]
  intro d
  simp only [map_sub, map_sum, map_nsmul, E, PowerSeries.coeff_subst_couplingExponent hp.one_lt
    (hL _), coeff_couplingSum hp.one_lt]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x _ ↦ ?_
  have h := (C_dvd_iff_dvd_coeff _ _).mp
    (C_dvd_sum_sub_coupling_pow hp hπ x.2 hres (hpartner x.1 x.1.property)) d
  simp only [map_sub, map_sum, ← nsmul_eq_mul, map_nsmul] at h
  simp only [coeff_smul, nsmul_eq_mul, mul_left_comm (↑(m _) : R), ← Finset.mul_sum, ← mul_sub]
  simpa only [nsmul_eq_mul, L] using dvd_mul_of_dvd_right h (l x.1 x.2)

end MvPowerSeries
