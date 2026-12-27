/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.ShiftedGamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean

/-!
# The gamma factor of the completed Kloosterman moment `L`-functions

Fresán, Sabbah and Yu complete the `L`-function of the `k`-th symmetric-power moment motive of the
rank-two Kloosterman sums with the gamma factor
$$G_d(s) = \pi^{-ds/2} \prod_{j=1}^{d} \Gamma\left(\frac{s - j}{2}\right),$$
where `d` is the dimension of the motive: `d = (k - 1)/2` for odd `k`, and
`d = ⌊(k - 1)/2⌋ - δ_{4 ∣ k}` for even `k` [FSY, §1.1]. This file defines it as
`TauCeti.kloostermanGammaFactor d s` and develops the properties a completed `L`-function needs.

By [FSY, Corollary 5.30], the archimedean factor of the motive given by Deligne's recipe is the
product of the real factors `Γ_ℝ(s - j) = π^{-(s - j)/2} Γ((s - j)/2)` for `1 ≤ j ≤ d`; that
identification needs the Hodge numbers of the motive and is not proved here. The product differs
from `G_d(s)` by the nonzero constant `π^{d(d + 1)/4}`, which does not change any functional
equation (`TauCeti.prod_Gammaℝ_sub_natCast`). Hence `G_d` is, up to this constant, the Hodge gamma
factor `TauCeti.hodgeGammaFactor` of the shifted real factors `Γ_ℝ(s - j)`, and the pole count of
that API computes its meromorphic order at every integer `n`: minus the number of `j ∈ [1, d]`
with `j ≥ n` and `j ≡ n (mod 2)`.

Mathlib's gamma function takes the junk value `0` at its poles, so `G_d(s)` vanishes exactly at
the poles `s = j - 2m` with `1 ≤ j ≤ d` and `m ∈ ℕ`. It is analytic everywhere else and in
meromorphic normal form on `ℂ`, and the points where it vanishes are exactly its poles.

For instance `G_0 = 1`; for `k = 3`, `G_1(s) = π^{-1/2} Γ_ℝ(s - 1)`; and for `k = 5`, the
duplication formula `Γ_ℝ(z) Γ_ℝ(z + 1) = Γ_ℂ(z)` gives `G_2(s) = π^{-3/2} Γ_ℂ(s - 2)`. The latter
is the archimedean factor of a weight-three modular form evaluated at `s - 2`, matching the
identity `L_5(s) = L(f, s - 2)` for a newform `f` of weight three and level `15` [FSY, Table 1].

## Main definitions

* `TauCeti.kloostermanGammaFactor d s`: the gamma factor `G_d(s) = π^{-ds/2} ∏_{j=1}^d Γ((s-j)/2)`.

## Main results

* `TauCeti.kloostermanGammaFactor_zero`: `G_0 = 1`.
* `TauCeti.kloostermanGammaFactor_succ`: `G_{d+1}(s) = π^{-s/2} G_d(s) Γ((s - d - 1)/2)`.
* `TauCeti.prod_Gammaℝ_sub_natCast`: `∏_{j=1}^d Γ_ℝ(s - j) = π^{d(d+1)/4} G_d(s)`.
* `TauCeti.kloostermanGammaFactor_eq_const_mul_hodgeGammaFactor`: `G_d` is `π^{-d(d+1)/4}` times
  the Hodge gamma factor of the list of the real factors `Γ_ℝ(s - j)`, `1 ≤ j ≤ d`.
* `TauCeti.kloostermanGammaFactor_one`, `TauCeti.kloostermanGammaFactor_two`: the values
  `G_1(s) = π^{-1/2} Γ_ℝ(s - 1)` and `G_2(s) = π^{-3/2} Γ_ℂ(s - 2)`.
* `TauCeti.kloostermanGammaFactor_eq_zero_iff`: `G_d(s) = 0` exactly at `s = j - 2m` with
  `1 ≤ j ≤ d`, `m ∈ ℕ`.
* `TauCeti.meromorphic_kloostermanGammaFactor`: `G_d` is meromorphic on `ℂ`.
* `TauCeti.meromorphicOrderAt_kloostermanGammaFactor_intCast`: the order of `G_d` at an integer.
* `TauCeti.analyticAt_kloostermanGammaFactor`, `TauCeti.analyticAt_kloostermanGammaFactor_iff`,
  `TauCeti.meromorphicOrderAt_kloostermanGammaFactor_neg_iff`: `G_d` is analytic exactly where it
  is nonzero, and has a pole exactly where it vanishes; so its poles are the points `j - 2m`.
* `TauCeti.meromorphicNFOn_kloostermanGammaFactor`: `G_d` is in meromorphic normal form on `ℂ`.
* `TauCeti.kloostermanGammaFactor_ne_zero_of_re_gt`: `G_d(s) ≠ 0` for `Re s > d`.

## References

* [FSY] J. Fresán, C. Sabbah and J.-D. Yu, *Hodge theory of Kloosterman connections*, Duke Math.
  J. **171** (2022), 1649–1747, §1.1 (the completed functions of Theorems 1.2 and 1.3) and §5.2.
* P. Deligne, *Valeurs de fonctions L et périodes d'intégrales*, Proc. Sympos. Pure Math. 33,
  part 2 (1979), §5.3.
-/

public section

open Complex Finset

namespace TauCeti

/-- The gamma factor `G_d(s) = π^{-ds/2} ∏_{j=1}^d Γ((s - j)/2)` with which Fresán, Sabbah and Yu
complete the `L`-function of a Kloosterman moment motive of dimension `d` [FSY, §1.1]. It differs
from the product of the standard real factors `Γ_ℝ(s - j)`, `1 ≤ j ≤ d`, by the nonzero constant
`π^{d(d+1)/4}` (`prod_Gammaℝ_sub_natCast`). -/
noncomputable def kloostermanGammaFactor (d : ℕ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-(d : ℂ) * s / 2) * ∏ j ∈ Icc 1 d, Gamma ((s - j) / 2)

/-- The defining formula `G_d(s) = π^{-ds/2} ∏_{j=1}^d Γ((s - j)/2)`. -/
theorem kloostermanGammaFactor_def (d : ℕ) (s : ℂ) :
    kloostermanGammaFactor d s =
      (Real.pi : ℂ) ^ (-(d : ℂ) * s / 2) * ∏ j ∈ Icc 1 d, Gamma ((s - j) / 2) :=
  (rfl)

/-- The gamma factor of a zero-dimensional motive is `1`. -/
@[simp]
theorem kloostermanGammaFactor_zero : kloostermanGammaFactor 0 = 1 := by
  funext s
  simp [kloostermanGammaFactor_def]

/-- The recursion `G_{d+1}(s) = π^{-s/2} G_d(s) Γ((s - (d + 1))/2)`. -/
theorem kloostermanGammaFactor_succ (d : ℕ) (s : ℂ) :
    kloostermanGammaFactor (d + 1) s =
      (Real.pi : ℂ) ^ (-s / 2) * kloostermanGammaFactor d s * Gamma ((s - (d + 1)) / 2) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [kloostermanGammaFactor_def, kloostermanGammaFactor_def, prod_Icc_succ_top (by omega),
    show -((d + 1 : ℕ) : ℂ) * s / 2 = -s / 2 + -(d : ℂ) * s / 2 by push_cast; ring,
    cpow_add _ _ hπ]
  push_cast
  ring

/-- The product of the standard real factors `Γ_ℝ(s - j)`, `1 ≤ j ≤ d`, is `π^{d(d+1)/4} G_d(s)`.
So the standard completion and the completion by `G_d` differ by a nonzero constant. -/
theorem prod_Gammaℝ_sub_natCast (d : ℕ) (s : ℂ) :
    ∏ j ∈ Icc 1 d, Gammaℝ (s - j) =
      (Real.pi : ℂ) ^ ((d : ℂ) * (d + 1) / 4) * kloostermanGammaFactor d s := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  induction d with
  | zero => simp
  | succ d ih =>
    rw [prod_Icc_succ_top (by omega), ih, kloostermanGammaFactor_succ, Gammaℝ_def]
    have h : (Real.pi : ℂ) ^ ((d : ℂ) * (d + 1) / 4) * (Real.pi : ℂ) ^ (-(s - (d + 1 : ℕ)) / 2) =
        (Real.pi : ℂ) ^ (((d + 1 : ℕ) : ℂ) * ((d + 1 : ℕ) + 1) / 4) *
          (Real.pi : ℂ) ^ (-s / 2) := by
      rw [← cpow_add _ _ hπ, ← cpow_add _ _ hπ]
      congr 1
      push_cast
      ring
    push_cast at h ⊢
    linear_combination kloostermanGammaFactor d s * Gamma ((s - (d + 1)) / 2) * h

/-- The list of the real factors `Γ_ℝ(s - j)`, `1 ≤ j ≤ d`, each with exponent one. -/
private def realShiftFactors (d : ℕ) : List (ShiftedGamma × ℕ) :=
  (List.range d).map fun i : ℕ ↦ (.real (-((i : ℤ) + 1)), 1)

private theorem hodgeGammaFactor_realShiftFactors (d : ℕ) (s : ℂ) :
    hodgeGammaFactor (realShiftFactors d) s = ∏ j ∈ Icc 1 d, Gammaℝ (s - j) := by
  induction d with
  | zero => simp [realShiftFactors]
  | succ d ih =>
    rw [prod_Icc_succ_top (by omega), ← ih]
    simp only [realShiftFactors, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      hodgeGammaFactor_append, hodgeGammaFactor_cons, hodgeGammaFactor_nil, Pi.mul_apply,
      ShiftedGamma.eval_real, pow_one, mul_one]
    push_cast
    ring_nf

private theorem gammaPoleOrder_realShiftFactors (d : ℕ) (n : ℤ) :
    gammaPoleOrder (realShiftFactors d) n =
      #((Icc 1 d).filter fun j : ℕ ↦ n ≤ j ∧ Even ((j : ℤ) - n)) := by
  induction d with
  | zero => simp [realShiftFactors]
  | succ d ih =>
    rw [card_filter, sum_Icc_succ_top (by omega), ← card_filter, ← ih]
    simp only [realShiftFactors, List.range_succ, List.map_append, gammaPoleOrder_append,
      List.map_cons, List.map_nil, gammaPoleOrder_cons, gammaPoleOrder_nil,
      ShiftedGamma.poleOrder_real]
    have h : (n + -((d : ℤ) + 1) ≤ 0 ∧ (n + -((d : ℤ) + 1)) % 2 = 0) ↔
        (n ≤ ((d + 1 : ℕ) : ℤ) ∧ Even (((d + 1 : ℕ) : ℤ) - n)) := by
      rw [Int.even_iff]
      push_cast
      omega
    simp only [h, mul_one, add_zero]

/-- `G_d(s) = π^{-d(d+1)/4} ∏_{j=1}^d Γ_ℝ(s - j)`. -/
private theorem kloostermanGammaFactor_eq_cpow_mul_prod (d : ℕ) (s : ℂ) :
    kloostermanGammaFactor d s =
      (Real.pi : ℂ) ^ (-((d : ℂ) * (d + 1) / 4)) * ∏ j ∈ Icc 1 d, Gammaℝ (s - j) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [prod_Gammaℝ_sub_natCast, cpow_neg, ← mul_assoc,
    inv_mul_cancel₀ (cpow_ne_zero_iff.mpr (.inl hπ)), one_mul]

/-- Up to the constant `π^{-d(d+1)/4}`, `G_d` is the Hodge gamma factor of the list of the real
factors `Γ_ℝ(s - j)`, `1 ≤ j ≤ d`, each with exponent one. -/
theorem kloostermanGammaFactor_eq_const_mul_hodgeGammaFactor (d : ℕ) :
    kloostermanGammaFactor d = fun s ↦ (Real.pi : ℂ) ^ (-((d : ℂ) * (d + 1) / 4)) *
      hodgeGammaFactor ((List.range d).map fun i : ℕ ↦ (.real (-((i : ℤ) + 1)), 1)) s := by
  funext s
  rw [← realShiftFactors, hodgeGammaFactor_realShiftFactors,
    kloostermanGammaFactor_eq_cpow_mul_prod]

/-- For `k = 3`: `G_1(s) = π^{-1/2} Γ_ℝ(s - 1)`. -/
theorem kloostermanGammaFactor_one (s : ℂ) :
    kloostermanGammaFactor 1 s = (Real.pi : ℂ) ^ (-(1 / 2) : ℂ) * Gammaℝ (s - 1) := by
  rw [kloostermanGammaFactor_eq_cpow_mul_prod]
  norm_num

/-- For `k = 5`: `G_2(s) = π^{-3/2} Γ_ℂ(s - 2)`, by the duplication formula
`Γ_ℝ(z) Γ_ℝ(z + 1) = Γ_ℂ(z)`. -/
theorem kloostermanGammaFactor_two (s : ℂ) :
    kloostermanGammaFactor 2 s = (Real.pi : ℂ) ^ (-(3 / 2) : ℂ) * Gammaℂ (s - 2) := by
  rw [kloostermanGammaFactor_eq_cpow_mul_prod, ← Gammaℝ_mul_Gammaℝ_add_one,
    prod_Icc_succ_top (by norm_num), Icc_self, prod_singleton]
  norm_num
  ring_nf

/-- `G_d(s)` vanishes exactly at the poles `s = j - 2m` of its gamma factors, with `1 ≤ j ≤ d` and
`m ∈ ℕ`, where Mathlib's gamma function takes the junk value `0`. -/
theorem kloostermanGammaFactor_eq_zero_iff {d : ℕ} {s : ℂ} :
    kloostermanGammaFactor d s = 0 ↔ ∃ j ∈ Icc 1 d, ∃ m : ℕ, s = j - 2 * m := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [kloostermanGammaFactor_def, mul_eq_zero, cpow_eq_zero_iff, prod_eq_zero_iff]
  simp only [hπ, false_and, false_or, Gamma_eq_zero_iff]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ exists_congr fun m ↦ ?_
  constructor <;> intro h
  · linear_combination 2 * h
  · linear_combination h / 2

/-- `G_d` is meromorphic on `ℂ`. -/
theorem meromorphic_kloostermanGammaFactor (d : ℕ) : Meromorphic (kloostermanGammaFactor d) := by
  rw [kloostermanGammaFactor_eq_const_mul_hodgeGammaFactor]
  exact fun x ↦ (MeromorphicAt.const _ x).fun_mul (meromorphic_hodgeGammaFactor _ x)

/-- At an integer `n`, `G_d` has meromorphic order minus the number of `j ∈ [1, d]` with `n ≤ j`
and `j ≡ n (mod 2)`, the number of its gamma factors `Γ((s - j)/2)` with a pole at `n`. -/
theorem meromorphicOrderAt_kloostermanGammaFactor_intCast (d : ℕ) (n : ℤ) :
    meromorphicOrderAt (kloostermanGammaFactor d) n =
      (-(#((Icc 1 d).filter fun j : ℕ ↦ n ≤ j ∧ Even ((j : ℤ) - n)) : ℤ) : WithTop ℤ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp_rw [kloostermanGammaFactor_eq_const_mul_hodgeGammaFactor, ← smul_eq_mul,
    meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt (cpow_ne_zero_iff.mpr (.inl hπ)),
    meromorphicOrderAt_hodgeGammaFactor]
  rw [← realShiftFactors, gammaPoleOrder_realShiftFactors]

/-- `G_d` is analytic at every point where it does not vanish. -/
theorem analyticAt_kloostermanGammaFactor {d : ℕ} {s : ℂ} (hs : kloostermanGammaFactor d s ≠ 0) :
    AnalyticAt ℂ (kloostermanGammaFactor d) s := by
  have hprod : ∀ j ∈ Icc 1 d, Gammaℝ (s - j) ≠ 0 := by
    rw [kloostermanGammaFactor_eq_cpow_mul_prod] at hs
    exact prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)
  rw [funext (kloostermanGammaFactor_eq_cpow_mul_prod d)]
  exact analyticAt_const.mul <| Finset.analyticAt_fun_prod _ fun j hj ↦
    (analyticAt_Gammaℝ_of_ne_zero (hprod j hj)).fun_comp (f := fun x ↦ x - (j : ℂ))
      (by fun_prop)

/-- `G_d` has a pole exactly where it vanishes, that is, at the points `j - 2m` with `1 ≤ j ≤ d`
and `m ∈ ℕ` (`kloostermanGammaFactor_eq_zero_iff`). -/
theorem meromorphicOrderAt_kloostermanGammaFactor_neg_iff {d : ℕ} {s : ℂ} :
    meromorphicOrderAt (kloostermanGammaFactor d) s < 0 ↔ kloostermanGammaFactor d s = 0 := by
  refine ⟨fun h ↦ by_contra fun hs ↦
    h.not_ge (analyticAt_kloostermanGammaFactor hs).meromorphicOrderAt_nonneg, fun hs ↦ ?_⟩
  -- A zero `s = j - 2m` is an integer at which the factor `Γ((s - j)/2)` has a pole.
  obtain ⟨j, hj, m, rfl⟩ := kloostermanGammaFactor_eq_zero_iff.mp hs
  have hpos : 0 < #((Icc 1 d).filter fun i : ℕ ↦
      (j : ℤ) - 2 * m ≤ i ∧ Even ((i : ℤ) - (j - 2 * m))) :=
    card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, by omega, ⟨m, by ring⟩⟩⟩
  rw [show (j : ℂ) - 2 * m = ((j - 2 * m : ℤ) : ℂ) by push_cast; ring,
    meromorphicOrderAt_kloostermanGammaFactor_intCast]
  exact_mod_cast (show -(_ : ℤ) < 0 from neg_neg_of_pos (Int.natCast_pos.mpr hpos))

/-- `G_d` is analytic exactly where it does not vanish. -/
theorem analyticAt_kloostermanGammaFactor_iff {d : ℕ} {s : ℂ} :
    AnalyticAt ℂ (kloostermanGammaFactor d) s ↔ kloostermanGammaFactor d s ≠ 0 :=
  ⟨fun h hs ↦ (meromorphicOrderAt_kloostermanGammaFactor_neg_iff.mpr hs).not_ge
    h.meromorphicOrderAt_nonneg, analyticAt_kloostermanGammaFactor⟩

/-- `G_d` is in meromorphic normal form on `ℂ`: its junk value at each pole is `0`. -/
theorem meromorphicNFOn_kloostermanGammaFactor (d : ℕ) :
    MeromorphicNFOn (kloostermanGammaFactor d) Set.univ := fun s _ ↦ by
  rw [meromorphicNFAt_iff_analyticAt_or]
  by_cases hs : kloostermanGammaFactor d s = 0
  · exact .inr ⟨meromorphic_kloostermanGammaFactor d s,
      meromorphicOrderAt_kloostermanGammaFactor_neg_iff.mpr hs, hs⟩
  · exact .inl (analyticAt_kloostermanGammaFactor hs)

/-- `G_d(s) ≠ 0` whenever `Re s > d`, so `G_d` is analytic on that half-plane
(`analyticAt_kloostermanGammaFactor`). -/
theorem kloostermanGammaFactor_ne_zero_of_re_gt {d : ℕ} {s : ℂ} (hs : (d : ℝ) < s.re) :
    kloostermanGammaFactor d s ≠ 0 := by
  rw [Ne, kloostermanGammaFactor_eq_zero_iff]
  rintro ⟨j, hj, m, rfl⟩
  have hjd : (j : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hj).2
  simp only [sub_re, natCast_re, mul_re, re_ofNat, im_ofNat, natCast_im, mul_zero,
    sub_zero] at hs
  linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]

end TauCeti
