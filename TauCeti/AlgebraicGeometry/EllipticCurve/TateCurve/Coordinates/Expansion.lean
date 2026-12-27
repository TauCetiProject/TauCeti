/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Coordinates.Basic
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Expansions of the Tate coordinates of `ε q ^ (c / M)`

Let `K` be a field, `ε ∈ Kˣ`, and `M ≥ 1`. In a complete normed field `L` which contains `K`, take
`w` with `0 < ‖w‖ < 1` and `q = w ^ M`, and suppose that `ε` has norm one in `L`. The point with
parameter `ε w ^ c` on the Tate curve with parameter `q` has the coordinates
`TauCeti.tateUniformizationX q (ε w ^ c)` and `TauCeti.tateUniformizationY q (ε w ^ c)`. This file
shows that they are power series in `w` whose coefficients lie in `K` and do not depend on `L`
(`TauCeti.exists_hasSum_tateUniformizationX_pow`, `TauCeti.exists_hasSum_tateUniformizationY_pow`).

When `ε` is a root of unity these are the torsion points of the Tate curve. Two choices of `L`
matter for modular forms: for `L = ℂ` and `w = exp (2 π i z / M)` the coordinates are functions on
the upper half-plane, and for `L = K⸨X⸩` and `w = X` they are the coordinates of a point of the
Tate curve over the Laurent series. The statement says that the second are the expansions of the
first.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, §V.1 and §V.3.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.
-/

public section

open PowerSeries

universe u v

namespace TauCeti

variable {K : Type u} [Field K]

/-- A quantity `F`, defined for every complete normed field `L` over `K` and every `w ∈ Lˣ`, has an
expansion if it is given by one power series over `K`, whenever `‖w‖ < 1` and `ε` has norm one. -/
private def HasExpansion (ε : Kˣ)
    (F : ∀ (L : Type v) [NormedField L] [CompleteSpace L], (K →+* L) → Lˣ → L) : Prop :=
  ∃ G : K⟦X⟧, ∀ (L : Type v) [NormedField L] [CompleteSpace L] (φ : K →+* L) (w : Lˣ),
    ‖φ ε‖ = 1 → ‖(w : L)‖ < 1 → HasSum (fun n ↦ φ (coeff n G) * (w : L) ^ n) (F L φ w)

section

variable {ε : Kˣ} {F F' : ∀ (L : Type v) [NormedField L] [CompleteSpace L], (K →+* L) → Lˣ → L}

private theorem HasExpansion.add (h : HasExpansion ε F) (h' : HasExpansion ε F') :
    HasExpansion ε fun L _ _ φ w ↦ F L φ w + F' L φ w := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hG'⟩ := h'
  exact ⟨G + G', fun L _ _ φ w hε hw ↦ by
    simpa [add_mul] using (hG L φ w hε hw).add (hG' L φ w hε hw)⟩

private theorem HasExpansion.const_mul (h : HasExpansion ε F) (a : K) :
    HasExpansion ε fun L _ _ φ w ↦ φ a * F L φ w := by
  obtain ⟨G, hG⟩ := h
  exact ⟨C a * G, fun L _ _ φ w hε hw ↦ by
    simpa [mul_assoc] using (hG L φ w hε hw).mul_left (φ a)⟩

/-- An expansion may be computed for `‖w‖ < 1` and `‖ε‖ = 1` only. -/
private theorem HasExpansion.congr (h : HasExpansion ε F)
    (hF : ∀ (L : Type v) [NormedField L] [CompleteSpace L] (φ : K →+* L) (w : Lˣ),
      ‖φ ε‖ = 1 → ‖(w : L)‖ < 1 → F' L φ w = F L φ w) : HasExpansion ε F' := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun L _ _ φ w hε hw ↦ hF L φ w hε hw ▸ hG L φ w hε hw⟩

variable (ε) in
/-- Constants of `K` have an expansion. -/
private theorem hasExpansion_const (a : K) :
    HasExpansion.{u, v} ε fun _ _ _ φ _ ↦ φ a :=
  ⟨C a, fun L _ _ φ w _ _ ↦ by
    convert hasSum_ite_eq 0 (φ a) using 2 with n
    rcases eq_or_ne n 0 with rfl | hn <;> simp [coeff_C, *]⟩

/-- A series of monomials `a i * w ^ e i` over `K` in which every exponent occurs finitely often has
an expansion as soon as it converges. -/
private theorem hasExpansion_of_hasSum {ι : Type*} {e : ι → ℕ} (he : ∀ n, (e ⁻¹' {n}).Finite)
    (a : ι → K) (hF : ∀ (L : Type v) [NormedField L] [CompleteSpace L] (φ : K →+* L) (w : Lˣ),
      ‖φ ε‖ = 1 → ‖(w : L)‖ < 1 → HasSum (fun i ↦ φ (a i) * (w : L) ^ e i) (F L φ w)) :
    HasExpansion ε F := by
  refine ⟨mk fun n ↦ ∑ i ∈ (he n).toFinset, a i, fun L _ _ φ w hε hw ↦ ?_⟩
  refine ((hF L φ w hε hw).sum_fiberwise_of_finite e he).congr_fun fun n ↦ ?_
  rw [coeff_mk, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [((he n).mem_toFinset.mp hi : e i = n)]

end

section Lambert

variable (ε : Kˣ) (s : ℤ) {r : ℕ} (hr : 0 < r) {a : ℕ → ℕ} (m : ℕ)
  (ha : ∀ k, a k ≤ (k + m).choose m) {R : ∀ (L : Type v) [NormedField L], L → L}
  (hR : ∀ (L : Type v) [NormedField L] [CompleteSpace L] (z : L), ‖z‖ < 1 →
    ∑' k : ℕ, (a k : L) * z ^ (k + 1) = R L z)

include hr ha hR

omit hR in
/-- The size of the parameters which occur below. -/
private theorem summable_norm_coeff_mul_pow {L : Type v} [NormedField L] {φ : K →+* L} {w : Lˣ}
    (hε : ‖φ ε‖ = 1) (hw : ‖(w : L)‖ < 1) :
    ‖φ ↑(ε ^ s) * (w : L) ^ r‖ < 1 ∧
      Summable fun k ↦ ‖(a k : L)‖ * ‖φ ↑(ε ^ s) * (w : L) ^ r‖ ^ k := by
  have h : ‖φ ↑(ε ^ s) * (w : L) ^ r‖ < 1 := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, norm_mul, norm_zpow, hε, one_zpow, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hw hr.ne'
  exact ⟨h, summable_norm_natCast_mul_pow m ha (norm_nonneg _) h⟩

/-- If `R z = ∑ a(k) z ^ (k + 1)`, then `R (εˢ w ^ r)` has an expansion. -/
private theorem hasExpansion_term :
    HasExpansion ε fun L _ _ φ w ↦ R L (φ ↑(ε ^ s) * (w : L) ^ r) := by
  refine hasExpansion_of_hasSum (e := fun k ↦ r * (k + 1)) (fun n ↦ ?_)
    (fun k ↦ a k * ((ε ^ s : Kˣ) : K) ^ (k + 1)) fun L _ _ φ w hε hw ↦ ?_
  · refine (Set.finite_Iio (n + 1)).subset fun k hk ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk
    simp only [Set.mem_Iio]
    nlinarith
  · obtain ⟨h, hs⟩ := summable_norm_coeff_mul_pow ε s hr m ha hε hw
    have hs' : Summable fun k ↦ (a k : L) * (φ ↑(ε ^ s) * (w : L) ^ r) ^ (k + 1) :=
      .of_norm ((hs.mul_right ‖φ ↑(ε ^ s) * (w : L) ^ r‖).congr fun k ↦ by
        rw [norm_mul (a k : L), norm_pow, pow_succ, mul_assoc])
    rw [← hR L _ h]
    refine hs'.hasSum.congr_fun fun k ↦ ?_
    simp only [map_mul, map_natCast, map_pow, mul_pow, pow_mul]
    ring

/-- If `R z = ∑ a(k) z ^ (k + 1)`, then `∑ₙ R (εˢ w ^ (M n + r))` has an expansion. -/
private theorem hasExpansion_tsum (M : ℕ) :
    HasExpansion ε fun L _ _ φ w ↦ ∑' n : ℕ, R L (φ ↑(ε ^ s) * (w : L) ^ (M * n + r)) := by
  obtain rfl | hM := eq_or_ne M 0
  · -- the sum of a constant over `ℕ` is `0` by convention
    exact (hasExpansion_const ε 0).congr fun L _ _ φ w _ _ ↦ by simp [tsum_const]
  refine hasExpansion_of_hasSum (e := fun p : ℕ × ℕ ↦ (M * p.1 + r) * (p.2 + 1)) (fun n ↦ ?_)
    (fun p ↦ a p.2 * ((ε ^ s : Kˣ) : K) ^ (p.2 + 1)) fun L _ _ φ w hε hw ↦ ?_
  · refine ((Set.finite_Iio (n + 1)).prod (Set.finite_Iio (n + 1))).subset fun p hp ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
    have hM' := Nat.pos_of_ne_zero hM
    simp only [Set.mem_prod, Set.mem_Iio]
    constructor <;> nlinarith [Nat.zero_le (M * p.1 * p.2), Nat.zero_le (r * p.2)]
  · obtain ⟨-, hs⟩ := summable_norm_coeff_mul_pow ε s hr m ha hε hw
    have hwM : (w : L) ^ M ≠ 0 := pow_ne_zero _ w.ne_zero
    have hq : ‖(w : L) ^ M‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hw hM
    have hz (n : ℕ) : ((w : L) ^ M) ^ (n + 1) * (φ ↑(ε ^ s) * (w : L) ^ r / (w : L) ^ M) =
        φ ↑(ε ^ s) * (w : L) ^ (M * n + r) := by
      field_simp
      ring
    have hd := Summable.summable_lambert (c := fun k ↦ (a k : L))
      (w := φ ↑(ε ^ s) * (w : L) ^ r / (w : L) ^ M) (by rwa [mul_div_cancel₀ _ hwM]) hq
    simp only [hz] at hd
    have hn (n : ℕ) : ‖φ ↑(ε ^ s) * (w : L) ^ (M * n + r)‖ < 1 :=
      (summable_norm_coeff_mul_pow ε s (by omega) m ha hε hw).1
    simp only [← hR L _ (hn _)]
    rw [← hd.tsum_prod]
    refine hd.hasSum.congr_fun fun p ↦ ?_
    simp only [map_mul, map_natCast, map_pow, mul_pow, pow_mul, mul_assoc]

end Lambert

/-- The common shape of the two Tate coordinates of `ε w ^ c` for `0 ≤ c < M`: a central term, and
one sum for each of the two directions. The central term is a constant if `c = 0`, and a power
series in `w` otherwise. -/
private theorem hasExpansion_coordinate (ε : Kˣ) {M c : ℕ} (hc : c < M) {a a' : ℕ → ℕ} {m m' : ℕ}
    (ha : ∀ k, a k ≤ (k + m).choose m) (ha' : ∀ k, a' k ≤ (k + m').choose m')
    {R R' : ∀ (L : Type v) [NormedField L], L → L}
    (hR : ∀ (L : Type v) [NormedField L] [CompleteSpace L] (z : L), ‖z‖ < 1 →
      ∑' k : ℕ, (a k : L) * z ^ (k + 1) = R L z)
    (hR' : ∀ (L : Type v) [NormedField L] [CompleteSpace L] (z : L), ‖z‖ < 1 →
      ∑' k : ℕ, (a' k : L) * z ^ (k + 1) = R' L z)
    {b : K} (hb : ∀ (L : Type v) [NormedField L] (φ : K →+* L), R L (φ ε) = φ b) (t : K) :
    HasExpansion ε fun L _ _ φ w ↦ R L (φ ε * (w : L) ^ c) +
      ∑' n : ℕ, R L (((w : L) ^ M) ^ (n + 1) * (φ ε * (w : L) ^ c)) +
      φ t * ∑' n : ℕ, R' L (((w : L) ^ M) ^ (n + 1) * (φ ε * (w : L) ^ c)⁻¹) := by
  have h₀ : HasExpansion ε fun L _ _ φ w ↦ R L (φ ε * (w : L) ^ c) := by
    rcases Nat.eq_zero_or_pos c with rfl | hc₀
    · simpa only [pow_zero, mul_one, hb] using hasExpansion_const ε b
    · simpa only [zpow_one] using hasExpansion_term ε 1 hc₀ m ha hR
  refine (h₀.add ?_).add (.const_mul ?_ t)
  · refine (hasExpansion_tsum ε 1 (r := M + c) (by omega) m ha hR M).congr
      fun L _ _ φ w _ _ ↦ tsum_congr fun n ↦ ?_
    rw [zpow_one]
    congr 1
    ring
  · refine (hasExpansion_tsum ε (-1) (r := M - c) (by omega) m' ha' hR' M).congr
      fun L _ _ φ w _ _ ↦ tsum_congr fun n ↦ ?_
    have hw : (w : L) ^ c ≠ 0 := pow_ne_zero _ w.ne_zero
    have hε : φ ε ≠ 0 := (map_ne_zero φ).mpr ε.ne_zero
    rw [zpow_neg_one, Units.val_inv_eq_inv_val, map_inv₀]
    have he : M * n + (M - c) + c = M * (n + 1) := by rw [mul_add, mul_one]; omega
    rw [← pow_mul, ← he, pow_add _ _ c]
    congr 1
    field_simp

/-- The divisor sum `s₁(q)` has an expansion in `w`, where `q = w ^ M`. -/
private theorem hasExpansion_divisorSumAt (ε : Kˣ) (M : ℕ) :
    HasExpansion.{u, v} ε fun L _ _ _ w ↦ divisorSumAt 1 ((w : L) ^ M) := by
  obtain rfl | hM := eq_or_ne M 0
  · exact (hasExpansion_const ε 0).congr fun L _ _ φ w _ _ ↦ by simp
  refine (hasExpansion_tsum ε 0 (Nat.pos_of_ne_zero hM) (a := (· + 1)) 1 (fun k ↦ by simp)
    (fun L _ _ ↦ tsum_natCast_succ_mul_pow_succ) M).congr fun L _ _ φ w _ hw ↦ ?_
  rw [divisorSumAt_one_eq_tsum (by simpa using pow_lt_one₀ (norm_nonneg _) hw hM)]
  simp only [zpow_zero, Units.val_one, map_one, one_mul, ← pow_mul, mul_add, mul_one]

/-- It is enough to treat the parameters `ε w ^ c` with `0 ≤ c < M`, because the coordinates only
depend on the parameter modulo `q = w ^ M`. -/
private theorem exists_hasSum_of_natCast {ε : Kˣ} {M : ℕ} (hM : M ≠ 0)
    {T : ∀ (L : Type v) [NormedField L] [CompleteSpace L], Lˣ → Lˣ → L}
    (hT : ∀ (L : Type v) [NormedField L] [CompleteSpace L] (q u : Lˣ) (k : ℤ),
      T L q (q ^ k * u) = T L q u)
    (h : ∀ c < M, HasExpansion ε fun L _ _ φ w ↦
      T L (w ^ M) (Units.map (φ : K →* L) ε * w ^ c)) (c : ℤ) :
    HasExpansion ε fun L _ _ φ w ↦ T L (w ^ M) (Units.map (φ : K →* L) ε * w ^ c) := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ (m : ℤ) (r : ℕ), r < M ∧ c = m * M + r := by
    have hM' : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h₀ := Int.emod_nonneg c hM'.ne'
    have h₁ := Int.emod_lt_of_pos c hM'
    refine ⟨c / M, (c % M).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h₀, Int.ediv_mul_add_emod]
  refine (h r hr).congr fun L _ _ φ w _ _ ↦ ?_
  rw [← hT L (w ^ M) (_ * w ^ r) m]
  congr 1
  rw [zpow_add, zpow_mul', zpow_natCast, zpow_natCast]
  exact mul_left_comm _ _ _

/-- **The expansion of the first Tate coordinate.** Let `ε ∈ Kˣ`, `M ∈ ℕ` and
`c ∈ ℤ`. There is a power series over `K` which, in every complete normed field `L` over `K` in
which `ε` has norm one, and for every `w ∈ Lˣ` with `‖w‖ < 1`, sums to the first Tate coordinate
of the parameter `ε w ^ c` for `q = w ^ M`. The case `M = 0` is degenerate, with sum `0`. -/
theorem exists_hasSum_tateUniformizationX_pow (ε : Kˣ) (M : ℕ) (c : ℤ) :
    ∃ G : K⟦X⟧, ∀ (L : Type v) [NormedField L] [CompleteSpace L] (φ : K →+* L) (w : Lˣ),
      ‖φ ε‖ = 1 → ‖(w : L)‖ < 1 → HasSum (fun n ↦ φ (coeff n G) * (w : L) ^ n)
        (tateUniformizationX (w ^ M) (Units.map (φ : K →* L) ε * w ^ c)) := by
  obtain rfl | hM := eq_or_ne M 0
  · exact ⟨0, fun L _ _ φ w _ _ ↦ by simp⟩
  refine exists_hasSum_of_natCast hM (T := fun L _ _ ↦ tateUniformizationX)
    (fun L _ _ ↦ tateUniformizationX_zpow_mul) (fun c hc ↦ ?_) c
  refine ((hasExpansion_coordinate ε hc (a := (· + 1)) (a' := (· + 1)) (m := 1) (m' := 1)
    (R := fun L _ z ↦ z / (1 - z) ^ 2) (R' := fun L _ z ↦ z / (1 - z) ^ 2) (b := ε / (1 - ε) ^ 2)
    (fun k ↦ by simp) (fun k ↦ by simp) (fun L _ _ ↦ tsum_natCast_succ_mul_pow_succ)
    (fun L _ _ ↦ tsum_natCast_succ_mul_pow_succ) (fun L _ φ ↦ by simp) 1).add
    ((hasExpansion_divisorSumAt ε M).const_mul (-2))).congr fun L _ _ φ w _ hw ↦ ?_
  rw [tateUniformizationX_eq_tsum_nat _ (by simpa using pow_lt_one₀ (norm_nonneg _) hw hM)]
  simp [sub_eq_add_neg, map_ofNat φ 2]

/-- **The expansion of the second Tate coordinate.** Let `ε ∈ Kˣ`, `M ∈ ℕ` and
`c ∈ ℤ`. There is a power series over `K` which, in every complete normed field `L` over `K` in
which `ε` has norm one, and for every `w ∈ Lˣ` with `‖w‖ < 1`, sums to the second Tate coordinate
of the parameter `ε w ^ c` for `q = w ^ M`. The case `M = 0` is degenerate, with sum `0`. -/
theorem exists_hasSum_tateUniformizationY_pow (ε : Kˣ) (M : ℕ) (c : ℤ) :
    ∃ G : K⟦X⟧, ∀ (L : Type v) [NormedField L] [CompleteSpace L] (φ : K →+* L) (w : Lˣ),
      ‖φ ε‖ = 1 → ‖(w : L)‖ < 1 → HasSum (fun n ↦ φ (coeff n G) * (w : L) ^ n)
        (tateUniformizationY (w ^ M) (Units.map (φ : K →* L) ε * w ^ c)) := by
  obtain rfl | hM := eq_or_ne M 0
  · exact ⟨0, fun L _ _ φ w _ _ ↦ by simp⟩
  refine exists_hasSum_of_natCast hM (T := fun L _ _ ↦ tateUniformizationY)
    (fun L _ _ ↦ tateUniformizationY_zpow_mul) (fun c hc ↦ ?_) c
  refine ((hasExpansion_coordinate ε hc (a := fun k ↦ (k + 1).choose 2)
    (a' := fun k ↦ (k + 2).choose 2) (m := 2) (m' := 2) (R := fun L _ z ↦ z ^ 2 / (1 - z) ^ 3)
    (R' := fun L _ z ↦ z / (1 - z) ^ 3) (b := ε ^ 2 / (1 - ε) ^ 3)
    (fun k ↦ Nat.choose_le_choose 2 (by omega)) (fun k ↦ le_rfl)
    (fun L _ _ ↦ tsum_choose_two_mul_pow_succ) (fun L _ _ z hz ↦ ?_) (fun L _ φ ↦ by simp)
    (-1)).add (hasExpansion_divisorSumAt ε M)).congr fun L _ _ φ w _ hw ↦ ?_
  · simpa [tsum_neg, neg_div] using tsum_neg_choose_two_mul_pow_succ z hz
  · rw [tateUniformizationY_eq_tsum_nat _ (by simpa using pow_lt_one₀ (norm_nonneg _) hw hM)]
    simp [neg_div, tsum_neg]

end TauCeti
