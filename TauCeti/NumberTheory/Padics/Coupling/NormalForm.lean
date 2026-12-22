/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import TauCeti.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Exp.Padic.Subst

import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.RingTheory.MvPowerSeries.Rename
import TauCeti.Data.Nat.Pow
import TauCeti.RingTheory.MvPowerSeries.NormCoeff
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Subst
import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# Couplings and normal form of `p`-adic multivariate power series

For an integer `p > 1`, finite index types `Φ` and `c`, and a partner rule `pr : ℕ → Φ → Φ`, the
`e`-th coupling is `Γ_e = ∑ x : Φ × c, X x ^ p ^ e * X (pr e x.1, x.2)`, homogeneous of degree
`p ^ e + 1`. Given `S : Set ℕ` and coefficients `l : ℕ → ℕ → R` in a topological commutative ring,
the formal sum `Ξ = ∑_{e ∈ S} ∑_j l e j • Γ_e ^ p ^ j` converges coefficientwise.

For a prime `p` and a normed field `K` extending `ℚ_[p]`, a series `F : MvPowerSeries (Φ × c) K`
has **normal form** `HasNormalForm p S pr ϖ l F` if
`F(ϖ z) = W * exp ((ϖ ^ (p + 1) / p) • Ξ)` for an integral series `W` (`∀ d, ‖coeff d W‖ ≤ 1`).

## Main definitions and results

* `MvPowerSeries.coupling`, `MvPowerSeries.couplingSum`, `MvPowerSeries.HasNormalForm`.
* `MvPowerSeries.map_couplingSum`: coefficient maps act on the weights of the coupling sum.
* `TauCeti.couplingExponent`: the coupling sum in one coordinate, a power series in `X`.
  For `1 < p` it is the coefficientwise sum `∑_{e ∈ S} ∑_j l e j • X ^ ((p ^ e + 1) * p ^ j)`
  (`TauCeti.hasSum_couplingExponent`); for `1 < p` over a Hausdorff coefficient ring its
  coefficients
  are finite sums of weights (`TauCeti.coeff_couplingExponent`). The one-variable API is
  adapted from Tau Ceti PR #48930 by sqrt-of-2.
* `MvPowerSeries.HasNormalForm.exists_subst_eq_mul_exp`, `MvPowerSeries.HasNormalForm.rescale`,
  `MvPowerSeries.HasNormalForm.exists_of_norm_eq`: substitution, rescaling, and dependence on `‖ϖ‖`.
* `MvPowerSeries.HasNormalForm.norm_coeff_subst_le_one`: if `F` has normal form with integral `l`,
  `0 ≤ r ≤ 1`, `‖ϖ ^ (p + 1) / p‖ * r ≤ p ^ (-(p - 1)⁻¹)`, and `Z` is an integral substitution
  without constant term whose couplings `Γ_e(Z)` have norm at most `r` up to degree `B` for `e ∈ S`
  with `e ≤ p.log B`, then `F(ϖ Z)` is integral in degrees at most `B`.
* `MvPowerSeries.HasNormalForm.of_norm_coeff_sub_le`: the exponent modulo `π`. If
  `F(ϖ z) = W * exp ((ϖ ^ (p + 1) / p) • Ξ')` with `W` integral, `Ξ'` without constant term and the
  coefficients of `Ξ' - Ξ` of norm at most `r`, where `‖ϖ ^ (p + 1) / p‖ * r ≤ p ^ (-(p - 1)⁻¹)`,
  then `F` has the normal form with exponent `Ξ`.

* `MvPowerSeries.HasNormalForm.mul_prod_subst_pow_of_norm_coeff_sub_le`: assemble powers of
  a rescaled one-variable factorization with an integral prefactor and an integral rescaled
  multiplier, substituting integral linear series. If the weighted exponent meets the bound of
  `HasNormalForm.of_norm_coeff_sub_le`, the product has normal form. This uses the exponential
  substitution and product formulas and `MvPowerSeries.norm_coeff_mul_prod_pow_le_one`.

## References

* L. Alpöge, `New.coupling`, `New.couplingSum`, and `New.HasNormalForm` in
  `src/New/Derivatives/Divisibility/NormalForm.lean`,
  <https://github.com/leanprover-community/riemann-hypothesis/tree/dba5aded4bf7>.
* L. Alpöge, `New.HasNormalForm.of_dvd_sub` in the same file, adapted as
  `MvPowerSeries.HasNormalForm.of_norm_coeff_sub_le`; there divisibility by `π` in the valuation
  ring of `ℂ_[p]`, here a bound `r` on the norms of the coefficients,
  <https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709>.
-/

public section

open MvPowerSeries WithPiTopology

namespace MvPowerSeries

section Coupling

variable {R : Type*} [CommRing R] {Φ c : Type*} [Fintype Φ] [Fintype c]

/-- The coupling `Γ_e = ∑ x : Φ × c, X x ^ p ^ e * X (pr e x.1, x.2)`. -/
noncomputable def coupling (p : ℕ) (pr : ℕ → Φ → Φ) (e : ℕ) : MvPowerSeries (Φ × c) R :=
  ∑ x : Φ × c, X x ^ p ^ e * X (pr e x.1, x.2)

/-- Definitional unfolding of `MvPowerSeries.coupling`. -/
theorem coupling_def (p : ℕ) (pr : ℕ → Φ → Φ) (e : ℕ) :
    (coupling p pr e : MvPowerSeries (Φ × c) R) =
      ∑ x : Φ × c, X x ^ p ^ e * X (pr e x.1, x.2) := by rfl

/-- The formal sum `Ξ = ∑_{e ∈ S} ∑_j l e j • Γ_e ^ p ^ j` in the coefficientwise topology. -/
noncomputable def couplingSum [TopologicalSpace R] (p : ℕ) (S : Set ℕ) (pr : ℕ → Φ → Φ)
    (l : ℕ → ℕ → R) : MvPowerSeries (Φ × c) R :=
  ∑' x : S × ℕ, l x.1 x.2 • coupling p pr x.1 ^ p ^ x.2

/-- Definitional unfolding of `MvPowerSeries.couplingSum`. -/
theorem couplingSum_def [TopologicalSpace R] (p : ℕ) (S : Set ℕ) (pr : ℕ → Φ → Φ)
    (l : ℕ → ℕ → R) :
    (couplingSum p S pr l : MvPowerSeries (Φ × c) R) =
      ∑' x : S × ℕ, l x.1 x.2 • coupling p pr x.1 ^ p ^ x.2 := by rfl

/-- A coefficient map preserves the coupling for each partner rule and exponent. -/
@[simp]
theorem map_coupling {S : Type*} [CommRing S] (f : R →+* S)
    (p : ℕ) (pr : ℕ → Φ → Φ) (e : ℕ) :
    map (σ := Φ × c) f (coupling p pr e) = coupling p pr e := by
  simp [coupling_def]

/-- Substituting `Z` into `coupling p pr e`. -/
theorem subst_coupling {p : ℕ} {pr : ℕ → Φ → Φ} {τ : Type*} {Z : Φ × c → MvPowerSeries τ R}
    (hZ : HasSubst Z) (e : ℕ) :
    (coupling p pr e : MvPowerSeries (Φ × c) R).subst Z =
      ∑ x : Φ × c, Z x ^ p ^ e * Z (pr e x.1, x.2) := by
  simp only [coupling_def, ← coe_substAlgHom hZ, map_sum, map_mul, map_pow, substAlgHom_X]

/-- The coupling `Γ_e` is homogeneous of degree `p ^ e + 1`. -/
theorem rescale_coupling {p : ℕ} {pr : ℕ → Φ → Φ} (α : R) (e : ℕ) :
    rescale (fun _ : Φ × c ↦ α) (coupling p pr e : MvPowerSeries (Φ × c) R) =
      α ^ (p ^ e + 1) • coupling p pr e := by
  rw [rescale_eq_subst, subst_coupling (HasSubst.smul_X _), coupling_def, Finset.smul_sum]
  simp only [Pi.smul_apply', smul_pow, smul_mul_smul_comm, pow_succ]

/-- The constant coefficient of `coupling p pr e` is `0`. -/
@[simp]
theorem constantCoeff_coupling {p : ℕ} {pr : ℕ → Φ → Φ} (e : ℕ) :
    constantCoeff (coupling p pr e : MvPowerSeries (Φ × c) R) = 0 := by
  simp [coupling_def]

/-- The coupling `Γ_e` has order at least `p ^ e + 1`. -/
theorem le_order_coupling {p : ℕ} {pr : ℕ → Φ → Φ} (e : ℕ) :
    ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (coupling p pr e : MvPowerSeries (Φ × c) R).order := by
  refine le_order fun d hd ↦ ?_
  rw [coupling_def, map_sum]
  refine Finset.sum_eq_zero fun x _ ↦ coeff_of_lt_order (hd.trans_le ?_)
  have h2 : (1 : ℕ∞) ≤ (X (pr e x.1, x.2) : MvPowerSeries (Φ × c) R).order :=
    one_le_order_iff_constCoeff_eq_zero.2 (constantCoeff_X _)
  have hpow : ((p ^ e : ℕ) : ℕ∞) ≤ (X x ^ p ^ e : MvPowerSeries (Φ × c) R).order :=
    le_order_pow_of_constantCoeff_eq_zero (p ^ e) (constantCoeff_X (R := R) x)
  have hsum : ((p ^ e + 1 : ℕ) : ℕ∞) ≤
      (X x ^ p ^ e : MvPowerSeries (Φ × c) R).order +
        (X (pr e x.1, x.2) : MvPowerSeries (Φ × c) R).order := by
    simpa [Nat.cast_add] using add_le_add hpow h2
  exact hsum.trans le_order_mul

/-- Substituting series without constant term into `Γ_e ^ p ^ j` has order at least
`(p ^ e + 1) * p ^ j`. -/
theorem le_order_subst_coupling_pow {p : ℕ} {pr : ℕ → Φ → Φ} {τ : Type*}
    {Z : Φ × c → MvPowerSeries τ R} (hZ : ∀ x, constantCoeff (Z x) = 0) (e j : ℕ) :
    (((p ^ e + 1) * p ^ j : ℕ) : ℕ∞) ≤
      ((coupling p pr e : MvPowerSeries (Φ × c) R).subst Z ^ p ^ j).order :=
  calc (((p ^ e + 1) * p ^ j : ℕ) : ℕ∞)
      = p ^ j • ((p ^ e + 1 : ℕ) : ℕ∞) := by rw [nsmul_eq_mul, Nat.cast_mul, mul_comm]
    _ ≤ p ^ j • ((coupling p pr e : MvPowerSeries (Φ × c) R).subst Z).order :=
        nsmul_le_nsmul_right
          ((le_order_coupling e).trans
            (order_le_order_subst (hasSubst_of_constantCoeff_zero hZ) hZ _)) _
    _ ≤ _ := le_order_pow (p ^ j)

/-- `Γ_e ^ p ^ j` has order at least `(p ^ e + 1) * p ^ j`. -/
theorem le_order_coupling_pow {p : ℕ} {pr : ℕ → Φ → Φ} (e j : ℕ) :
    (((p ^ e + 1) * p ^ j : ℕ) : ℕ∞) ≤
      ((coupling p pr e : MvPowerSeries (Φ × c) R) ^ p ^ j).order := by
  simpa [subst_self] using le_order_subst_coupling_pow (Z := X) (fun x ↦ constantCoeff_X x) e j

private lemma coeff_smul_coupling_pow_eq_zero {p : ℕ} (hp : 1 < p) {S : Set ℕ}
    {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → R} {D : ℕ} {m : Φ × c →₀ ℕ} (hm : m.degree ≤ D)
    {x : S × ℕ} (hx : x ∉
      letI := Classical.decPred (· ∈ S)
      ((Finset.range (D + 1)).subtype (· ∈ S)) ×ˢ Finset.range (D + 1)) :
    coeff m (l x.1 x.2 • (coupling p pr x.1 : MvPowerSeries (Φ × c) R) ^ p ^ x.2) = 0 := by
  classical
  rcases x with ⟨⟨e, _⟩, j⟩
  simp only [Finset.mem_product, Finset.mem_subtype, Finset.mem_range, not_and_or, not_lt] at hx
  have hlt : m.degree < (p ^ e + 1) * p ^ j :=
    hm.trans_lt (Nat.lt_add_one_mul_pow_of_lt hp (hx.imp Nat.lt_of_succ_le Nat.lt_of_succ_le))
  rw [coeff_smul, coeff_of_lt_order ((Nat.cast_lt.2 hlt).trans_le (le_order_coupling_pow e j)),
    mul_zero]

/-- For every multi-index `d`, only finitely many terms of `couplingSum` have nonzero `d`-th
coefficient, so the sum converges coefficientwise in any topology on `R`. -/
theorem hasSum_couplingSum [TopologicalSpace R] {p : ℕ} (hp : 1 < p) {S : Set ℕ}
    {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → R} :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • (coupling p pr x.1 : MvPowerSeries (Φ × c) R) ^ p ^ x.2)
      (couplingSum p S pr l) := by
  classical
  rw [couplingSum_def]
  refine Summable.hasSum (WithPiTopology.summable_iff_summable_coeff.2 fun d ↦ ?_)
  exact summable_of_ne_finset_zero (s :=
    ((Finset.range (d.degree + 1)).subtype (· ∈ S)) ×ˢ Finset.range (d.degree + 1))
    fun _ hx ↦ coeff_smul_coupling_pow_eq_zero hp le_rfl hx

/-- `couplingSum p S pr l` has zero constant coefficient. -/
@[simp]
theorem constantCoeff_couplingSum [TopologicalSpace R] [T2Space R] {p : ℕ} (hp : p ≠ 0)
    {S : Set ℕ} {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → R} :
    constantCoeff (couplingSum p S pr l : MvPowerSeries (Φ × c) R) = 0 := by
  rw [couplingSum_def]
  by_cases hs : Summable fun x : S × ℕ ↦
      l x.1 x.2 • (coupling p pr x.1 : MvPowerSeries (Φ × c) R) ^ p ^ x.2
  · have h0 : HasSum (fun x : S × ℕ ↦
        constantCoeff (l x.1 x.2 • (coupling p pr x.1 : MvPowerSeries (Φ × c) R) ^ p ^ x.2)) 0 := by
      convert hasSum_zero with x; simp [constantCoeff_coupling, hp]
    exact (hasSum_iff_hasSum_coeff.1 hs.hasSum 0).unique h0
  · rw [tsum_eq_zero_of_not_summable hs, map_zero]

/-- The `d`-th coefficient of `couplingSum p S pr l` equals the finite sum of the `d`-th
coefficients of the terms with `e, j ≤ d.degree`. -/
theorem coeff_couplingSum [TopologicalSpace R] [T2Space R] {p : ℕ} (hp : 1 < p) {S : Set ℕ}
    {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → R} (d : Φ × c →₀ ℕ) :
    letI := Classical.decPred (· ∈ S)
    coeff d (couplingSum p S pr l : MvPowerSeries (Φ × c) R) =
      ∑ x ∈ ((Finset.range (d.degree + 1)).subtype (· ∈ S)) ×ˢ Finset.range (d.degree + 1),
        coeff d (l x.1 x.2 • (coupling p pr x.1 : MvPowerSeries (Φ × c) R) ^ p ^ x.2) := by
  classical
  exact (hasSum_iff_hasSum_coeff.1 (hasSum_couplingSum hp (S := S) (pr := pr) (l := l)) d).unique
    (hasSum_sum_of_ne_finset_zero fun _ hx ↦ coeff_smul_coupling_pow_eq_zero hp le_rfl hx)

/-- The `d`-th coefficient of `(couplingSum p S pr l).subst Z` equals the finite sum of the
`d`-th coefficients of the terms with `e, j ≤ d.degree`. -/
theorem coeff_subst_couplingSum_eq_sum [TopologicalSpace R] [T2Space R] {p : ℕ} (hp : 1 < p)
    {S : Set ℕ} {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → R} {τ : Type*}
    {Z : Φ × c → MvPowerSeries τ R} (hZ : ∀ x, constantCoeff (Z x) = 0) (d : τ →₀ ℕ) :
    letI := Classical.decPred (· ∈ S)
    coeff d ((couplingSum p S pr l).subst Z) =
      ∑ x ∈ ((Finset.range (d.degree + 1)).subtype (· ∈ S)) ×ˢ Finset.range (d.degree + 1),
        coeff d (l x.1 x.2 • (coupling p pr x.1 : MvPowerSeries (Φ × c) R).subst Z ^ p ^ x.2) := by
  classical
  have hsub : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  set s := ((Finset.range (d.degree + 1)).subtype (· ∈ S)) ×ˢ Finset.range (d.degree + 1)
  have hrem : ∀ m : Φ × c →₀ ℕ, m.degree ≤ d.degree →
      coeff m (couplingSum p S pr l - ∑ x ∈ s, l x.1 x.2 • coupling p pr x.1 ^ p ^ x.2) = 0 := by
    intro m hm
    rw [map_sub, map_sum, sub_eq_zero]
    exact (hasSum_iff_hasSum_coeff.1 (hasSum_couplingSum hp (S := S) (pr := pr) (l := l)) m).unique
      (hasSum_sum_of_ne_finset_zero fun _ hx ↦ coeff_smul_coupling_pow_eq_zero hp hm hx)
  have hord0 : ((d.degree + 1 : ℕ) : ℕ∞) ≤
      (couplingSum p S pr l - ∑ x ∈ s, l x.1 x.2 • coupling p pr x.1 ^ p ^ x.2).order :=
    le_order fun m hm ↦ hrem m (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hm))
  have hzero : coeff d
      ((couplingSum p S pr l - ∑ x ∈ s, l x.1 x.2 • coupling p pr x.1 ^ p ^ x.2).subst Z) = 0 :=
    coeff_of_lt_order ((Nat.cast_lt.2 (Nat.lt_succ_self d.degree)).trans_le
      (hord0.trans (order_le_order_subst hsub hZ _)))
  rw [← coe_substAlgHom hsub, map_sub, map_sum, map_sub, map_sum, sub_eq_zero] at hzero
  simpa only [coe_substAlgHom, subst_smul hsub, subst_pow hsub] using hzero

/-- Multiplying all coefficients `l e j` by a constant `a` scales `couplingSum p S pr l` by `a`. -/
theorem couplingSum_const_mul [TopologicalSpace R] [T2Space R] {p : ℕ}
    (hp : 1 < p) {S : Set ℕ} {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → R} (a : R) :
    (couplingSum p S pr fun e j ↦ a * l e j : MvPowerSeries (Φ × c) R) =
      a • couplingSum p S pr l := by
  classical
  ext d
  simp only [coeff_couplingSum hp, coeff_smul, Finset.mul_sum, mul_assoc]

/-- Rescaling `couplingSum p S pr l` by `α` multiplies `l e j` by `α ^ ((p ^ e + 1) * p ^ j)`. -/
theorem rescale_couplingSum [TopologicalSpace R] [T2Space R] {p : ℕ} (hp : 1 < p)
    {S : Set ℕ} {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → R} (α : R) :
    rescale (fun _ : Φ × c ↦ α) (couplingSum p S pr l : MvPowerSeries (Φ × c) R) =
      couplingSum p S pr fun e j : ℕ ↦ α ^ ((p ^ e + 1) * p ^ j) * l e j := by
  classical
  ext d
  let Z : Φ × c → MvPowerSeries (Φ × c) R :=
    (fun _ : Φ × c ↦ α) • (X : Φ × c → MvPowerSeries (Φ × c) R)
  have hterm (x : S × ℕ) :
      l x.1 x.2 • (coupling p pr x.1 : MvPowerSeries (Φ × c) R).subst Z ^ p ^ x.2 =
        (α ^ ((p ^ (x.1 : ℕ) + 1) * p ^ x.2) * l x.1 x.2) • coupling p pr x.1 ^ p ^ x.2 := by
    have hZeq : Z = (fun _ : Φ × c ↦ α) • X := rfl
    rw [hZeq, ← rescale_eq_subst, rescale_coupling, smul_pow, smul_smul, ← pow_mul,
      mul_comm (l _ _)]
  rw [rescale_eq_subst, coeff_subst_couplingSum_eq_sum hp (fun x ↦ by simp), coeff_couplingSum hp]
  simp only [Z, hterm]

/-- Mapping the coefficients of the coupling sum by `f` maps each weight `l e j`. The map need
not be continuous. -/
@[simp]
theorem map_couplingSum [TopologicalSpace R] [T2Space R] {A : Type*} [CommRing A]
    [TopologicalSpace A] [T2Space A] (f : R →+* A) {p : ℕ} (hp : 1 < p) {S : Set ℕ}
    {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → R} :
    map f (couplingSum p S pr l : MvPowerSeries (Φ × c) R) =
      couplingSum p S pr fun e j ↦ f (l e j) := by
  classical
  ext d
  rw [coeff_map, coeff_couplingSum hp, coeff_couplingSum hp, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_smul, coeff_smul, map_mul, ← coeff_map, map_pow, map_coupling]

end Coupling

section CouplingBound

variable {R : Type*} [NormedCommRing R] {Φ c : Type*} [Fintype Φ] [Fintype c]
  {p : ℕ} {S : Set ℕ} {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → R}

/-- If `0 ≤ r ≤ 1`, `‖l e j‖ ≤ 1`, `Z` has zero constant term, and
`‖coeff d ((coupling p pr e).subst Z)‖ ≤ r` for all `e ∈ S` with `e ≤ p.log B` and `d.degree ≤ B`,
then `‖coeff d ((couplingSum p S pr l).subst Z)‖ ≤ r` for all `d.degree ≤ B`. -/
theorem norm_coeff_subst_couplingSum_le [IsUltrametricDist R] (hp : 1 < p) {τ : Type*} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hl : ∀ e j, ‖l e j‖ ≤ 1) {Z : Φ × c → MvPowerSeries τ R}
    (hZ : ∀ x, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ e ∈ S, e ≤ p.log B → ∀ d : τ →₀ ℕ, d.degree ≤ B →
      ‖coeff d ((coupling p pr e : MvPowerSeries (Φ × c) R).subst Z)‖ ≤ r)
    {d : τ →₀ ℕ} (hd : d.degree ≤ B) :
    ‖coeff d ((couplingSum p S pr l).subst Z)‖ ≤ r := by
  classical
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  rw [coeff_subst_couplingSum_eq_sum hp hZ]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun ⟨⟨e, he⟩, j⟩ _ ↦ ?_
  rw [coeff_smul]
  calc ‖l e j * coeff d ((coupling p pr e : MvPowerSeries (Φ × c) R).subst Z ^ p ^ j)‖
      ≤ ‖l e j‖ * ‖coeff d ((coupling p pr e : MvPowerSeries (Φ × c) R).subst Z ^ p ^ j)‖ :=
        norm_mul_le _ _
    _ ≤ 1 * ‖coeff d ((coupling p pr e : MvPowerSeries (Φ × c) R).subst Z ^ p ^ j)‖ :=
        mul_le_mul_of_nonneg_right (hl e j) (norm_nonneg _)
    _ = ‖coeff d ((coupling p pr e : MvPowerSeries (Φ × c) R).subst Z ^ p ^ j)‖ := one_mul _
    _ ≤ r := ?_
  obtain h_le | h_lt := le_or_gt e (p.log B)
  · exact MvPowerSeries.norm_coeff_pow_le_of_degree_le hr1 (hΓ e he h_le)
      (pow_ne_zero j hp0.ne') hd
  · have hdeg : d.degree < (p ^ e + 1) * p ^ j :=
      lt_of_lt_of_le
        ((hd.trans_lt (Nat.lt_pow_of_log_lt hp h_lt)).trans (Nat.lt_succ_self _))
        (Nat.le_mul_of_pos_right _ (pow_pos hp0 j))
    rw [coeff_of_lt_order ((Nat.cast_lt.2 hdeg).trans_le (le_order_subst_coupling_pow hZ e j)),
      norm_zero]
    exact hr0

end CouplingBound

section NormalForm

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
  {Φ c : Type*} [Fintype Φ] [Fintype c]

/-- `F` has the normal form `F(ϖ z) = W * exp ((ϖ ^ (p + 1) / p) • Ξ)` with `W` integral. -/
def HasNormalForm (p : ℕ) (S : Set ℕ) (pr : ℕ → Φ → Φ) (ϖ : K) (l : ℕ → ℕ → K)
    (F : MvPowerSeries (Φ × c) K) : Prop :=
  ∃ W : MvPowerSeries (Φ × c) K, (∀ d, ‖coeff d W‖ ≤ 1) ∧
    F.rescale (fun _ : Φ × c ↦ ϖ) =
      W * (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) • couplingSum p S pr l)

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] K] in
/-- Definitional unfolding of `MvPowerSeries.HasNormalForm`. -/
theorem hasNormalForm_iff {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : K} {l : ℕ → ℕ → K}
    {F : MvPowerSeries (Φ × c) K} :
    HasNormalForm p S pr ϖ l F ↔
      ∃ W : MvPowerSeries (Φ × c) K, (∀ d, ‖coeff d W‖ ≤ 1) ∧
        F.rescale (fun _ : Φ × c ↦ ϖ) =
          W * (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) • couplingSum p S pr l) :=
  Iff.rfl

variable {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : K} {l : ℕ → ℕ → K} {F : MvPowerSeries (Φ × c) K}

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] K] in
/-- Substituting integral `Z` without constant term into `F(ϖ z)` preserves the normal form
factorization. -/
theorem HasNormalForm.exists_subst_eq_mul_exp [IsUltrametricDist K] (hp : 1 < p)
    (hF : HasNormalForm p S pr ϖ l F) {τ : Type*} {Z : Φ × c → MvPowerSeries τ K}
    (hZ_int : ∀ x d, ‖coeff d (Z x)‖ ≤ 1) (hZ : ∀ x, constantCoeff (Z x) = 0) :
    ∃ W : MvPowerSeries τ K, (∀ d, ‖coeff d W‖ ≤ 1) ∧
      F.subst (fun x : Φ × c ↦ ϖ • Z x) =
        W * (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) • (couplingSum p S pr l).subst Z) := by
  classical
  obtain ⟨W, hW_int, hW⟩ := hF
  have hsub : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  have h_rescale : F.subst (fun x : Φ × c ↦ ϖ • Z x) = (F.rescale fun _ ↦ ϖ).subst Z := by
    rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X _) hsub]
    simp only [Pi.smul_apply', subst_smul hsub, subst_X hsub]
  refine ⟨W.subst Z, fun d ↦ ?_, ?_⟩
  · refine MvPowerSeries.norm_coeff_subst_le hsub W d zero_le_one fun m ↦ ?_
    rw [norm_mul]
    have hprod : ‖coeff d (m.prod fun x k ↦ Z x ^ k)‖ ≤ 1 := by
      have h1 := MvPowerSeries.norm_coeff_prod_le_prod_pow (s := fun _ : τ ↦ (1 : ℝ))
        (fun _ ↦ zero_le_one) (S := m.support) (f := fun x ↦ Z x ^ m x) (fun x _ t ↦ by
          simpa [Finsupp.prod] using MvPowerSeries.norm_coeff_pow_le_prod_pow
            (s := fun _ : τ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
            (fun u ↦ by simpa [Finsupp.prod] using hZ_int x u) (m x) t) d
      simpa [Finsupp.prod] using h1
    exact (mul_le_mul (hW_int m) hprod (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  · rw [h_rescale, hW, subst_mul hsub]
    congr 1
    have h0 : constantCoeff ((ϖ ^ (p + 1) / p) •
        (couplingSum p S pr l : MvPowerSeries (Φ × c) K)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_smul, coeff_zero_eq_constantCoeff,
        constantCoeff_couplingSum (Nat.ne_zero_of_lt hp), mul_zero]
    have hcomp := subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero h0).const hsub (PowerSeries.exp K)
    simpa only [PowerSeries.subst, Function.const_apply, subst_smul hsub] using hcomp

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] K] in
/-- Rescaling `F` by an integral scalar `α` (`‖α‖ ≤ 1`) preserves the normal form. -/
theorem HasNormalForm.rescale [IsUltrametricDist K] (hp : 1 < p)
    (hF : HasNormalForm p S pr ϖ l F) {α : K} (hα : ‖α‖ ≤ 1) :
    HasNormalForm p S pr ϖ (fun e j : ℕ ↦ α ^ ((p ^ e + 1) * p ^ j) * l e j)
      (F.rescale fun _ : Φ × c ↦ α) := by
  classical
  let Z : Φ × c → MvPowerSeries (Φ × c) K := fun x ↦ α • X x
  have h_subst : (F.rescale fun _ ↦ α).rescale (fun _ ↦ ϖ) = F.subst fun x ↦ ϖ • Z x := by
    rw [rescale_rescale, rescale_eq_subst]
    congr! with x; simp [Z, smul_smul, mul_comm]
  rw [hasNormalForm_iff, h_subst, ← rescale_couplingSum hp,
    rescale_eq_subst _ (couplingSum p S pr l)]
  refine hF.exists_subst_eq_mul_exp hp (fun x d ↦ ?_) (fun x ↦ by simp [Z])
  simp only [Z, coeff_smul, coeff_X]
  split_ifs <;> simp [hα]

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] K] in
/-- Existence of a normal form depends only on `‖ϖ‖`. -/
theorem HasNormalForm.exists_of_norm_eq [IsUltrametricDist K] (hp : 1 < p)
    (hF : HasNormalForm p S pr ϖ l F) {ϖ' : K} (h_norm : ‖ϖ'‖ = ‖ϖ‖) :
    ∃ l' : ℕ → ℕ → K, HasNormalForm p S pr ϖ' l' F := by
  rcases eq_or_ne ϖ 0 with rfl | hϖ
  · have hϖ' : ϖ' = 0 := norm_eq_zero.1 (h_norm.trans norm_zero)
    exact ⟨l, hϖ' ▸ hF⟩
  have hϖ' : ϖ' ≠ 0 := by rwa [← norm_ne_zero_iff, h_norm, norm_ne_zero_iff]
  let α : K := ϖ' / ϖ; let β : K := ϖ / ϖ'
  have hα : ‖α‖ ≤ 1 := by simp [α, h_norm, hϖ]
  let l₁ (e j : ℕ) : K := α ^ ((p ^ e + 1) * p ^ j) * l e j
  have h_scale : (fun _ : Φ × c ↦ ϖ') = (fun _ ↦ α) * fun _ ↦ ϖ :=
    funext fun _ ↦ (div_mul_cancel₀ ϖ' hϖ).symm
  have h_const : ϖ' ^ (p + 1) / p * β ^ (p + 1) = ϖ ^ (p + 1) / p := by
    simp [β, div_mul_eq_mul_div, ← mul_pow, mul_div_cancel₀ ϖ hϖ']
  obtain ⟨W, hW_int, hW⟩ := hF.rescale hp hα
  refine ⟨fun e j ↦ β ^ (p + 1) * l₁ e j, W, hW_int, ?_⟩
  rw [couplingSum_const_mul hp, smul_smul, h_const, ← hW, rescale_rescale, h_scale]

/-- If `F` has normal form with integral `l`, `0 ≤ r ≤ 1`,
`‖ϖ ^ (p + 1) / p‖ * r ≤ p ^ (-(p - 1)⁻¹)`, and `Z` is an integral substitution without constant
term whose couplings `Γ_e(Z)` have norm at most `r` up to degree `B` for `e ∈ S` with
`e ≤ p.log B`, then `F(ϖ Z)` is integral in degrees at most `B`. -/
theorem HasNormalForm.norm_coeff_subst_le_one (hF : HasNormalForm p S pr ϖ l F)
    (hl : ∀ e j, ‖l e j‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : ‖ϖ ^ (p + 1) / p‖ * r ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) {τ : Type*}
    {Z : Φ × c → MvPowerSeries τ K} (hZ_int : ∀ x d, ‖coeff d (Z x)‖ ≤ 1)
    (hZ : ∀ x, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ e ∈ S, e ≤ p.log B → ∀ d : τ →₀ ℕ, d.degree ≤ B →
      ‖coeff d ((coupling p pr e : MvPowerSeries (Φ × c) K).subst Z)‖ ≤ r)
    {m : τ →₀ ℕ} (hm : m.degree ≤ B) :
    ‖coeff m (F.subst fun x : Φ × c ↦ ϖ • Z x)‖ ≤ 1 := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  set Ξ : MvPowerSeries τ K := (couplingSum p S pr l).subst Z
  have hΞ0 : constantCoeff Ξ = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hZ) hZ
      (constantCoeff_couplingSum (Nat.ne_zero_of_lt hp))
  obtain ⟨W, hW_int, hW⟩ := hF.exists_subst_eq_mul_exp hp hZ_int hZ
  rw [hW]
  have h1 := MvPowerSeries.norm_coeff_mul_mul_prod_le (c := fun _ : τ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) (f := W) (g := (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) • Ξ))
    (n := m) (r := 1) (s := 1)
    (fun d _ ↦ by simpa [Finsupp.prod] using hW_int d)
    (fun d hd ↦ by
      simpa [Finsupp.prod] using PowerSeries.norm_coeff_subst_exp_smul_le_one hr hΞ0
        (fun u hu ↦ norm_coeff_subst_couplingSum_le hp hr0 hr1 hl hZ hΓ hu)
        ((Finsupp.degree_mono hd).trans hm))
  simpa [Finsupp.prod] using h1

/-- **The exponent modulo `π`.** If `F(ϖ z) = W * exp ((ϖ ^ (p + 1) / p) • Ξ')` with `W` integral,
`Ξ'` without constant term, and the coefficients of `Ξ' - Ξ` of norm at most `r`, where
`‖ϖ ^ (p + 1) / p‖ * r ≤ p ^ (-(p - 1)⁻¹)`, then `F` has the normal form `(S, pr, ϖ, l)`: the
factor `exp ((ϖ ^ (p + 1) / p) • (Ξ' - Ξ))` is integral and moves into `W`. -/
theorem HasNormalForm.of_norm_coeff_sub_le {r : ℝ}
    (hr : ‖ϖ ^ (p + 1) / p‖ * r ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) {W Ξ' : MvPowerSeries (Φ × c) K}
    (hW : ∀ d, ‖coeff d W‖ ≤ 1) (hΞ' : constantCoeff Ξ' = 0)
    (h_sub : ∀ d, ‖coeff d (Ξ' - couplingSum p S pr l)‖ ≤ r)
    (hF : F.rescale (fun _ : Φ × c ↦ ϖ) =
      W * (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) • Ξ')) :
    HasNormalForm p S pr ϖ l F := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hG : constantCoeff (Ξ' - couplingSum p S pr l : MvPowerSeries (Φ × c) K) = 0 := by
    simp [hΞ', constantCoeff_couplingSum (Nat.ne_zero_of_lt hp)]
  have h_exp : (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) • Ξ') =
      (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) • (Ξ' - couplingSum p S pr l)) *
        (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) • couplingSum p S pr l) := by
    rw [← PowerSeries.subst_exp_add (.of_constantCoeff_zero (by simp [hG]))
      (.of_constantCoeff_zero (by simp [constantCoeff_couplingSum (Nat.ne_zero_of_lt hp)])),
      ← smul_add, sub_add_cancel]
  refine ⟨_, fun d ↦ ?_, by rw [hF, h_exp, mul_assoc]⟩
  simpa using norm_coeff_mul_le_mul hW (fun t ↦ PowerSeries.norm_coeff_subst_exp_smul_le_one hr hG
    (B := t.degree) (fun d _ ↦ h_sub d) le_rfl) d

open scoped PowerSeries in
/-- Pull a one-variable exponential factorization back along integral linear series `L i`.
If the multiplicity-weighted sum of the pulled-back exponents is within `r` coefficientwise
of the coupling series, and the scaled error meets the exponential integrality threshold,
the product has coupling normal form. The exponent `G` has zero constant coefficient by its
type. The rescaled one-variable factorization must have an integral prefactor `W`, and the
additional multiplier `H` must be integral after rescaling.

This is the product assembly of `New.CMLattice.rescale_thetaProd_eq_mul_expSubst` and
`New.Parameters.exists_hasNormalForm` in `New/Derivatives/FormalGroup/ThetaProducts.lean`
of grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic, PBC,
commit `72fead1`). -/
theorem HasNormalForm.mul_prod_subst_pow_of_norm_coeff_sub_le {ι : Type*}
    {s : Finset ι} {m : ι → ℕ}
    {r : ℝ} {H : MvPowerSeries (Φ × c) K} {L : ι → MvPowerSeries (Φ × c) K}
    {θ W : K⟦X⟧} {G : RingHom.ker (PowerSeries.constantCoeff : K⟦X⟧ →+* K)}
    (hθ : θ.rescale ϖ = W * (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) • (G : K⟦X⟧)))
    (hW : ∀ n, ‖PowerSeries.coeff n W‖ ≤ 1)
    (hL : ∀ i ∈ s, ∀ d ∈ Function.support (L i), d.degree = 1)
    (hLint : ∀ i ∈ s, ∀ d, ‖coeff d (L i)‖ ≤ 1)
    (hH : ∀ d, ‖coeff d (H.rescale (fun _ ↦ ϖ))‖ ≤ 1)
    (hr : ‖ϖ ^ (p + 1) / p‖ * r ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    (hsub : ∀ d,
      ‖coeff d ((∑ i ∈ s, m i • (G : K⟦X⟧).subst (L i)) - couplingSum p S pr l)‖ ≤ r) :
    HasNormalForm p S pr ϖ l (H * ∏ i ∈ s, θ.subst (L i) ^ m i) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hG : PowerSeries.constantCoeff (G : K⟦X⟧) = 0 := RingHom.mem_ker.mp G.property
  have hL₀ (i : ι) (hi : i ∈ s) : constantCoeff (L i) = 0 :=
    (L i).constantCoeff_eq_zero_of_degree_ne_zero fun d hd ↦ by simp [hL i hi d hd]
  have hLs (i : ι) (hi : i ∈ s) : PowerSeries.HasSubst (L i) :=
    .of_constantCoeff_zero (hL₀ i hi)
  have hGsub (i : ι) (hi : i ∈ s) : constantCoeff ((G : K⟦X⟧).subst (L i)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (hL₀ i hi) _ hG
  have hGsum : constantCoeff (∑ i ∈ s, m i • (G : K⟦X⟧).subst (L i)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi ↦ by
      simp only [map_nsmul, hGsub i hi, nsmul_zero]
  have hWsub (i : ι) (hi : i ∈ s) (d : (Φ × c) →₀ ℕ) :
      ‖coeff d (W.subst (L i))‖ ≤ 1 := by
    simpa [Finsupp.prod] using PowerSeries.norm_coeff_subst_mul_prod_le
      (c := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (hLs i hi) (n := d) (ρ := 1)
      (fun e _ ↦ by simpa [Finsupp.prod] using hLint i hi e)
      (fun n ↦ by simpa only [one_pow, mul_one] using hW n)
  have hfactor (i : ι) (hi : i ∈ s) :
      (θ.subst (L i)).rescale (fun _ ↦ ϖ) = W.subst (L i) *
        (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) • (G : K⟦X⟧).subst (L i)) := by
    have hexp : PowerSeries.HasSubst ((ϖ ^ (p + 1) / p) • (G : K⟦X⟧)) :=
      (PowerSeries.HasSubst.of_constantCoeff_zero hG).smul' _
    simpa only [Function.const_def, PowerSeries.subst_smul (hLs i hi)] using
      θ.rescale_subst_eq_mul_subst_exp_of_rescale_eq (hL i hi) hexp hθ
  have hprod := H.rescale_mul_prod_pow_eq_mul_subst_exp (m := m)
    (E := fun i ↦ (ϖ ^ (p + 1) / p) • (G : K⟦X⟧).subst (L i))
    (fun i hi ↦ (PowerSeries.HasSubst.of_constantCoeff_zero (hGsub i hi)).smul' _) hfactor
  have hsum : (∑ i ∈ s, m i • ((ϖ ^ (p + 1) / p) • (G : K⟦X⟧).subst (L i))) =
      (ϖ ^ (p + 1) / p) • ∑ i ∈ s, m i • (G : K⟦X⟧).subst (L i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm (m i) (ϖ ^ (p + 1) / p) _
  rw [hsum] at hprod
  exact HasNormalForm.of_norm_coeff_sub_le hr
    ((H.rescale fun _ ↦ ϖ).norm_coeff_mul_prod_pow_le_one m hH hWsub) hGsum hsub hprod

end NormalForm

end MvPowerSeries

namespace TauCeti

open scoped _root_.PowerSeries _root_.PowerSeries.WithPiTopology

variable {R : Type*} [CommRing R]

/-- In a single coordinate, the coupling `Γ_e` is the monomial `X ^ (p ^ e + 1)`. -/
private theorem coupling_unit (p e : ℕ) :
    (MvPowerSeries.coupling p (fun _ (_ : Unit) ↦ ()) e : MvPowerSeries (Unit × Unit) R) =
      MvPowerSeries.X ((), ()) ^ (p ^ e + 1) := by
  rw [MvPowerSeries.coupling_def,
    Fintype.sum_eq_single ((), ()) fun x hx ↦ absurd (Prod.ext rfl rfl) hx, pow_succ]

/-- The degree-`n` coefficient of a term of the coupling sum in a single coordinate. -/
private theorem coeff_single_smul_coupling_unit_pow (p e j n : ℕ) (a : R) :
    MvPowerSeries.coeff (Finsupp.single ((), ()) n)
        (a • (MvPowerSeries.coupling p (fun _ (_ : Unit) ↦ ()) e :
          MvPowerSeries (Unit × Unit) R) ^ p ^ j) =
      if n = (p ^ e + 1) * p ^ j then a else 0 := by
  classical
  rw [coupling_unit, ← pow_mul, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X_pow]
  simp [(Finsupp.single_injective _).eq_iff]

/-- The one-variable monomials have the coefficients of the corresponding terms of the coupling
sum in one coordinate. -/
private theorem coeff_smul_X_pow (p e j n : ℕ) (a : R) :
    PowerSeries.coeff n (a • (PowerSeries.X : R⟦X⟧) ^ ((p ^ e + 1) * p ^ j)) =
      MvPowerSeries.coeff (Finsupp.single ((), ()) n)
        (a • (MvPowerSeries.coupling p (fun _ (_ : Unit) ↦ ()) e :
          MvPowerSeries (Unit × Unit) R) ^ p ^ j) := by
  rw [coeff_single_smul_coupling_unit_pow, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
  simp

variable [TopologicalSpace R]

/-- The one-variable coupling exponent `∑_{e ∈ S} ∑_j l e j • X ^ ((p ^ e + 1) * p ^ j)`: the
coupling sum in a single coordinate, with its variable identified with `X`. For `1 < p` the
monomial sum converges coefficientwise (`TauCeti.hasSum_couplingExponent`). -/
noncomputable def couplingExponent (p : ℕ) (S : Set ℕ) (l : ℕ → ℕ → R) : R⟦X⟧ :=
  (MvPowerSeries.couplingSum p S (fun _ (_ : Unit) ↦ ()) l :
    MvPowerSeries (Unit × Unit) R).subst fun _ ↦ PowerSeries.X

/-- Definitional unfolding of `TauCeti.couplingExponent`. -/
theorem couplingExponent_def (p : ℕ) (S : Set ℕ) (l : ℕ → ℕ → R) :
    couplingExponent p S l = (MvPowerSeries.couplingSum p S (fun _ (_ : Unit) ↦ ()) l :
      MvPowerSeries (Unit × Unit) R).subst fun _ ↦ PowerSeries.X := by rfl

/-- The coefficient of the one-variable exponent in degree `n` is that of the coupling sum at
the monomial of degree `n`. -/
theorem coeff_couplingExponent_eq_coeff_couplingSum (p : ℕ) (S : Set ℕ)
    (l : ℕ → ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (couplingExponent p S l) =
      MvPowerSeries.coeff (Finsupp.single ((), ()) n)
        (MvPowerSeries.couplingSum p S (fun _ (_ : Unit) ↦ ()) l) := by
  let e : Unit × Unit ↪ Unit := (Equiv.prodPUnit Unit).toEmbedding
  have hX : (fun _ : Unit × Unit ↦ (PowerSeries.X : R⟦X⟧)) = MvPowerSeries.X ∘ e := by
    funext
    simp [PowerSeries.X]
  rw [couplingExponent, hX, ← MvPowerSeries.rename_eq_subst,
    PowerSeries.coeff_def (s := Finsupp.embDomain e (Finsupp.single ((), ()) n)) (by simp),
    MvPowerSeries.coeff_embDomain_rename]

/-- After substitution of a series without constant coefficient, only terms indexed by
`e, j ≤ d.degree` contribute to coefficient `d`. -/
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
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by
      rw [← PowerSeries.constantCoeff_eq]
      exact PowerSeries.constantCoeff_X
  rw [PowerSeries.subst_def, couplingExponent, MvPowerSeries.subst_comp_subst_apply hX hLs.const]
  simp only [← PowerSeries.subst_def, PowerSeries.subst_X hLs]
  rw [MvPowerSeries.coeff_subst_couplingSum_eq_sum hp (fun _ ↦ hL)]
  simp [MvPowerSeries.subst_coupling (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ hL)]

/-- The coefficient of the one-variable exponent is the sum of the weights of all monomials
of that degree; different pairs `(e, j)` may contribute to the same coefficient. -/
theorem coeff_couplingExponent [T2Space R] {p : ℕ} (hp : 1 < p) (S : Set ℕ) (l : ℕ → ℕ → R)
    (n : ℕ) :
    letI := Classical.decPred (· ∈ S)
    PowerSeries.coeff n (couplingExponent p S l) =
      ∑ x ∈ ((Finset.range (n + 1)).subtype (· ∈ S)) ×ˢ Finset.range (n + 1),
        if n = (p ^ (x.1 : ℕ) + 1) * p ^ x.2 then l x.1 x.2 else 0 := by
  classical
  rw [coeff_couplingExponent_eq_coeff_couplingSum, MvPowerSeries.coeff_couplingSum hp,
    Finsupp.degree_single]
  exact Finset.sum_congr rfl fun x _ ↦ coeff_single_smul_coupling_unit_pow ..

/-- The one-variable coupling exponent has zero constant term. -/
@[simp] theorem constantCoeff_couplingExponent [T2Space R] {p : ℕ} (hp : p ≠ 0) (S : Set ℕ)
    (l : ℕ → ℕ → R) : PowerSeries.constantCoeff (couplingExponent p S l) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_couplingExponent_eq_coeff_couplingSum, Finsupp.single_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_couplingSum hp]

/-- If the coupling sum in one coordinate is summable, the monomial expansion of the one-variable
exponent converges to it. -/
private theorem hasSum_couplingExponent_of_summable {p : ℕ} {S : Set ℕ} {l : ℕ → ℕ → R}
    (hs : Summable fun x : S × ℕ ↦ l x.1 x.2 •
      (MvPowerSeries.coupling p (fun _ (_ : Unit) ↦ ()) x.1 : MvPowerSeries (Unit × Unit) R) ^
        p ^ x.2) :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • (PowerSeries.X : R⟦X⟧) ^ ((p ^ (x.1 : ℕ) + 1) * p ^ x.2))
      (couplingExponent p S l) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [coeff_couplingExponent_eq_coeff_couplingSum, MvPowerSeries.couplingSum_def]
  simpa only [coeff_smul_X_pow] using
    MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.1 hs.hasSum (Finsupp.single ((), ()) n)

/-- The monomial expansion of the one-variable exponent converges coefficientwise. -/
theorem hasSum_couplingExponent {p : ℕ} (hp : 1 < p) (S : Set ℕ) (l : ℕ → ℕ → R) :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • (PowerSeries.X : R⟦X⟧) ^ ((p ^ (x.1 : ℕ) + 1) * p ^ x.2))
      (couplingExponent p S l) :=
  hasSum_couplingExponent_of_summable
    (MvPowerSeries.hasSum_couplingSum hp (S := S) (pr := fun _ (_ : Unit) ↦ ()) (l := l)).summable

/-- The one-variable exponent as the sum of its monomials, for every `p`: if the monomials are
not summable, both sides are zero. -/
theorem couplingExponent_eq_tsum [T2Space R] (p : ℕ) (S : Set ℕ) (l : ℕ → ℕ → R) :
    couplingExponent p S l =
      ∑' x : S × ℕ, l x.1 x.2 • (PowerSeries.X : R⟦X⟧) ^ ((p ^ (x.1 : ℕ) + 1) * p ^ x.2) := by
  by_cases hs : Summable fun x : S × ℕ ↦ l x.1 x.2 •
      (MvPowerSeries.coupling p (fun _ (_ : Unit) ↦ ()) x.1 : MvPowerSeries (Unit × Unit) R) ^
        p ^ x.2
  · exact (hasSum_couplingExponent_of_summable hs).tsum_eq.symm
  · rw [tsum_eq_zero_of_not_summable fun h ↦ hs ?_]
    · ext n
      rw [coeff_couplingExponent_eq_coeff_couplingSum, MvPowerSeries.couplingSum_def,
        tsum_eq_zero_of_not_summable hs]
      simp
    · refine MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.2 fun d ↦ ?_
      have hd : d = Finsupp.single ((), ()) (d ((), ())) :=
        Finsupp.ext fun x ↦ by obtain ⟨⟨⟩, ⟨⟩⟩ := x; simp
      rw [hd]
      simpa only [coeff_smul_X_pow] using
        (PowerSeries.WithPiTopology.summable_iff_summable_coeff R).1 h (d ((), ()))

/-- Coefficient maps preserve the one-variable exponent, without a continuity hypothesis on
the coefficient map. In particular, reduction modulo an ideal maps the exponent to the exponent
with reduced weights. -/
@[simp] theorem map_couplingExponent [T2Space R] {A : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] (f : R →+* A) {p : ℕ} (hp : 1 < p) (S : Set ℕ) (l : ℕ → ℕ → R) :
    (couplingExponent p S l).map f = couplingExponent p S (fun e j ↦ f (l e j)) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_couplingExponent_eq_coeff_couplingSum,
    coeff_couplingExponent_eq_coeff_couplingSum, ← MvPowerSeries.coeff_map,
    MvPowerSeries.map_couplingSum f hp]

end TauCeti
