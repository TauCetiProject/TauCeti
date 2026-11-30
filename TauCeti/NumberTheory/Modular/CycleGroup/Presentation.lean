/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import TauCeti.Analysis.Complex.Fuchsian.Covolume
public import TauCeti.GroupTheory.CoprodI
public import TauCeti.MeasureTheory.Group.FundamentalDomain
public import TauCeti.NumberTheory.Modular.CycleGroup
public import TauCeti.NumberTheory.Modular.CycleGroup.Polygon
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Modular
import TauCeti.Algebra.Order.BigOperators.Group.List
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Fundamental domain, presentation and cusp stabilizer of a quadratic cycle group

For an admissible digit list `n = [n₁, …, n_ℓ]`, the cycle group `Γ(n) ≤ PSL(2, ℤ)` is generated
by the translation `Tᵐ` (`m = n₁ + ⋯ + n_ℓ`) and the order-two half-turns `S_k = T^{N_k} S T^{-N_k}`
about `N_k + i` (`0 ≤ k < ℓ`). This file establishes the theorem of Duke, Imamoglu and Tóth
(Theorem 1, p. 957) for `Γ(n)` acting on the upper half-plane `ℍ`:

* **Free-product presentation** (`cycleGroupEquiv`, `cycleGroup_presentation`): `Γ(n)` is
  isomorphic to `ℤ ∗ (∗_{k < ℓ} ℤ/2ℤ)`, sending the generator of `ℤ` to `Tᵐ` and the `k`-th
  generator of order `2` to `S_k`. The proof applies the ping-pong lemma
  (`Monoid.CoprodI.lift_injective_of_ping_pong`) to the open unit discs about the interior centres
  `N_k` together with the complement of the open strip `{0 < Re z < m}` outside the unit disc
  about `0` and inside/outside the disc about `m`.
* **Ford fundamental domain** (`cyclePolygon_fundamentalDomain`): `cyclePolygon n` is a measurable
  fundamental domain for `Γ(n)` acting on `(ℍ, volume)`. Its open interior `cyclePolygonOpen n`
  is disjoint from all ping-pong sets, and every nonidentity element of `Γ(n)` carries
  `cyclePolygonOpen n` into a ping-pong set, giving disjointness on the interior; the boundary
  `cyclePolygon n \ cyclePolygonOpen n` lies in two vertical lines and `ℓ + 1` unit circles, so it
  has measure zero; and every orbit meets `cyclePolygon n`, obtained by maximizing `(g • z).im`
  over `g ∈ Γ(n)` via `ModularGroup.tendsto_normSq_coprime_pair`, translating into `[0, m)`,
  and noting that lying inside a unit disc `|w - N_k| < 1` would increase the imaginary part under
  `S_k`.
* **Side pairings** (`T_pow_sum_smul_mem_cyclePolygon`, `T_pow_sum_mul_S_smul_mem_cyclePolygon`,
  `halfTurn_smul_mem_cyclePolygon`): `Tᵐ` pairs the left and right vertical sides, `Tᵐ S` pairs
  the quarter-circle at `0` with the quarter-circle at `m`, and `S_k` (`0 < k < ℓ`) reflects the
  semicircle at `N_k` across `N_k + i`.
* **Cusp stabilizer** (`cycleGroup_cuspStabilizer`): `Γ(n) ∩ ⟨T⟩ = ⟨Tᵐ⟩`, proved from the reduced
  word normal form on a high point of `cyclePolygonOpen n`.
* **Infinite index** (`cycleGroup_infiniteIndex`): `(cycleGroup n).index = 0`, because
  `cyclePolygon n` has infinite hyperbolic area (`volume_cyclePolygon_eq_top`) while the ambient
  modular group is cofinite (`isCofinite_psl2zToPSL2RRange`).

## References

* [W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*,
  Ann. of Math. (2) 184 (2016), 949–990](https://doi.org/10.4007/annals.2016.184.3.8), §3,
  Theorem 1 (p. 957).
-/

public section

noncomputable section

open UpperHalfPlane MeasureTheory Set
open scoped MatrixGroups Pointwise

namespace TauCeti.ModularGroup

open _root_.ModularGroup

/-! ### Coordinate formulas and side pairings for half-turns -/

section HalfTurnAction

/-- Distance from `c` is inverted by the half-turn about `c + i`:
`|S_c z - c|² = |z - c|⁻²`. -/
theorem normSq_halfTurn_smul_sub (c : ℤ) (z : ℍ) :
    Complex.normSq (((halfTurn c • z : ℍ) : ℂ) - c) = (Complex.normSq ((z : ℂ) - c))⁻¹ := by
  rw [coe_halfTurn_smul, sub_sub_cancel_left, Complex.normSq_neg, one_div, map_inv₀]

/-- The half-turn about `c + i` scales the imaginary part by `|z - c|⁻²`. -/
theorem im_halfTurn_smul (c : ℤ) (z : ℍ) :
    (halfTurn c • z).im = z.im / Complex.normSq ((z : ℂ) - c) := by
  rw [← coe_im, coe_halfTurn_smul, Complex.sub_im, Complex.intCast_im, zero_sub,
    one_div, Complex.inv_im, Complex.sub_im, coe_im, Complex.intCast_im, sub_zero, neg_div,
    neg_neg]

/-- The real part of `halfTurn c • z` is `c - (z.re - c) / |z - c|²`. -/
theorem re_halfTurn_smul (c : ℤ) (z : ℍ) :
    (halfTurn c • z).re = c - (z.re - c) / Complex.normSq ((z : ℂ) - c) := by
  rw [← coe_re, coe_halfTurn_smul, Complex.sub_re, Complex.intCast_re, one_div,
    Complex.inv_re, Complex.sub_re, coe_re, Complex.intCast_re]

/-- `Tᵐ` maps the left vertical side `Re z = 0` of `cyclePolygon n` into the right vertical side
`Re w = m`. -/
theorem T_pow_sum_smul_mem_cyclePolygon (hn : AdmissibleCycle n) {z : ℍ}
    (hz : z ∈ cyclePolygon n) (hre : z.re = 0) :
    ((T : PSL(2, ℤ)) ^ n.sum • z) ∈ cyclePolygon n ∧
      ((T : PSL(2, ℤ)) ^ n.sum • z).re = n.sum := by
  have hm : (3 : ℝ) ≤ n.sum := by exact_mod_cast hn.three_le_sum
  have hwcoe : (((T : PSL(2, ℤ)) ^ n.sum • z : ℍ) : ℂ) = (n.sum : ℂ) + z := by
    rw [← zpow_natCast, ← QuotientGroup.mk_zpow, pslMk_smul, modular_T_zpow_smul, coe_vadd,
      Complex.ofReal_intCast, Int.cast_natCast]
  have hwre : ((T : PSL(2, ℤ)) ^ n.sum • z).re = n.sum := by
    rw [← coe_re, hwcoe, Complex.add_re, Complex.natCast_re, coe_re, hre, add_zero]
  refine ⟨mem_cyclePolygon.mpr ⟨by linarith, hwre.le, fun k hk ↦ ?_⟩, hwre⟩
  rcases eq_or_lt_of_le hk with rfl | hklt
  · have hz0 := (mem_cyclePolygon.mp hz).2.2 0 (Nat.zero_le _)
    rw [List.take_length, hwcoe]
    simpa using hz0
  · have hk2 : (n.take k).sum + 2 ≤ n.sum := by
      simpa [List.take_length] using
        List.sum_take_add_le_sum_take (fun _ ↦ hn.two_le) hklt hklt
    have hk2r : ((n.take k).sum : ℝ) + 2 ≤ n.sum := by exact_mod_cast hk2
    rw [← Complex.ofReal_natCast, Complex.normSq_sub_ofReal, coe_re, hwre]
    nlinarith [z.im_pos, ((T : PSL(2, ℤ)) ^ n.sum • z).im_pos]

/-- `Tᵐ S` maps the quarter-circle at `0` in `cyclePolygon n` into the quarter-circle at `m`. -/
theorem T_pow_sum_mul_S_smul_mem_cyclePolygon (hn : AdmissibleCycle n) {z : ℍ}
    (hz : z ∈ cyclePolygon n) (hns : Complex.normSq (z : ℂ) = 1) :
    (((T : PSL(2, ℤ)) ^ n.sum * S) • z) ∈ cyclePolygon n ∧
      Complex.normSq (((((T : PSL(2, ℤ)) ^ n.sum * S) • z : ℍ) : ℂ) - (n.sum : ℂ)) = 1 := by
  have hz0 : 0 ≤ z.re := (mem_cyclePolygon.mp hz).1
  have hSre : (S • z).re = -z.re := by
    rw [← pslMk_smul, pslMk_smul, re_S_smul, hns, div_one]
  have hzre1 : z.re ≤ 1 := by
    rw [Complex.normSq_apply, coe_re, coe_im] at hns
    nlinarith [z.im_pos]
  have hm : (3 : ℝ) ≤ n.sum := by exact_mod_cast hn.three_le_sum
  have hwcoe : ((((T : PSL(2, ℤ)) ^ n.sum * S) • z : ℍ) : ℂ) =
      (n.sum : ℂ) + ((S • z : ℍ) : ℂ) := by
    rw [mul_smul, ← zpow_natCast, ← QuotientGroup.mk_zpow, pslMk_smul, modular_T_zpow_smul,
      coe_vadd, pslMk_smul, Complex.ofReal_intCast, Int.cast_natCast]
  have hwre : (((T : PSL(2, ℤ)) ^ n.sum * S) • z).re = n.sum - z.re := by
    rw [← coe_re, hwcoe, Complex.add_re, Complex.natCast_re, coe_re, hSre, sub_eq_add_neg]
  have hwns : Complex.normSq (((((T : PSL(2, ℤ)) ^ n.sum * S) • z : ℍ) : ℂ) - (n.sum : ℂ)) =
      1 := by
    rw [hwcoe, add_sub_cancel_left]
    have := normSq_halfTurn_smul_sub 0 z
    simpa [halfTurn_zero, hns] using this
  refine ⟨mem_cyclePolygon.mpr ⟨by linarith, by linarith, fun k hk ↦ ?_⟩, hwns⟩
  rcases eq_or_lt_of_le hk with rfl | hklt
  · rw [List.take_length]
    exact hwns.ge
  · have hk2 : (n.take k).sum + 2 ≤ n.sum := by
      simpa [List.take_length] using
        List.sum_take_add_le_sum_take (fun _ ↦ hn.two_le) hklt hklt
    have hk2r : ((n.take k).sum : ℝ) + 2 ≤ n.sum := by exact_mod_cast hk2
    rw [← Complex.ofReal_natCast, Complex.normSq_sub_ofReal, coe_re, hwre]
    nlinarith [(((T : PSL(2, ℤ)) ^ n.sum * S) • z).im_pos]

/-- For an interior centre `0 < k < ℓ`, the half-turn `S_k` maps the unit semicircle at `N_k` in
`cyclePolygon n` onto itself, exchanging its left and right halves. -/
theorem halfTurn_smul_mem_cyclePolygon (hn : ∀ a ∈ n, 2 ≤ a) {k : ℕ} (hk0 : 0 < k)
    (hk : k < n.length) {z : ℍ} (hz : z ∈ cyclePolygon n)
    (hns : Complex.normSq ((z : ℂ) - ((n.take k).sum : ℂ)) = 1) :
    halfTurn (n.take k).sum • z ∈ cyclePolygon n ∧
      Complex.normSq (((halfTurn (n.take k).sum • z : ℍ) : ℂ) - ((n.take k).sum : ℂ)) = 1 ∧
      ((halfTurn (n.take k).sum • z).re ≤ (n.take k).sum ↔ ((n.take k).sum : ℝ) ≤ z.re) := by
  have h2k : (2 : ℝ) ≤ (n.take k).sum := by
    have := List.sum_take_add_le_sum_take hn hk0 (List.length_pos_of_ne_nil (by
      rintro rfl; simp at hk))
    exact_mod_cast this
  have hkm : ((n.take k).sum : ℝ) + 2 ≤ n.sum := by
    have := List.sum_take_add_le_sum_take hn hk hk
    rw [List.take_length] at this
    exact_mod_cast this
  have hwns : Complex.normSq (((halfTurn (n.take k).sum • z : ℍ) : ℂ) - ((n.take k).sum : ℂ)) =
      1 := by
    have h := normSq_halfTurn_smul_sub ((n.take k).sum : ℤ) z
    simp only [Int.cast_natCast] at h
    rw [h, hns, inv_one]
  have hwre : (halfTurn (n.take k).sum • z).re = 2 * ((n.take k).sum : ℝ) - z.re := by
    have h := re_halfTurn_smul ((n.take k).sum : ℤ) z
    simp only [Int.cast_natCast] at h
    rw [h, hns, div_one]
    ring
  have hzbound : ((n.take k).sum : ℝ) - 1 ≤ z.re ∧ z.re ≤ (n.take k).sum + 1 := by
    rw [← Complex.ofReal_natCast, Complex.normSq_sub_ofReal, coe_re, coe_im] at hns
    constructor <;> nlinarith [z.im_pos]
  refine ⟨mem_cyclePolygon.mpr ⟨by linarith, by linarith, fun j hj ↦ ?_⟩, hwns, ?_⟩
  · rcases eq_or_ne j k with rfl | hjk
    · exact hwns.ge
    · by_contra! hlt
      exact Set.disjoint_left.mp
        (disjoint_setOf_normSq_sub_take_sum_le_one hn hjk hj hk.le) hlt.le hwns.le
  · rw [hwre]
    constructor <;> intro h <;> linarith

end HalfTurnAction

/-! ### The open Ford polygon and its null frontier -/

section OpenPolygon

/-- The open interior of the Ford polygon `cyclePolygon n`: the open strip `0 < Re z < m` outside
the closed unit discs about all prefix sums `N_k`, `0 ≤ k ≤ ℓ`. -/
def cyclePolygonOpen (n : List ℕ) : Set ℍ :=
  {z | 0 < z.re ∧ z.re < (n.sum : ℝ) ∧
    ∀ k ≤ n.length, 1 < Complex.normSq ((z : ℂ) - ((n.take k).sum : ℂ))}

/-- Membership in the open interior `cyclePolygonOpen n`. -/
@[simp]
theorem mem_cyclePolygonOpen {n : List ℕ} {z : ℍ} :
    z ∈ cyclePolygonOpen n ↔ 0 < z.re ∧ z.re < (n.sum : ℝ) ∧
      ∀ k ≤ n.length, 1 < Complex.normSq ((z : ℂ) - ((n.take k).sum : ℂ)) :=
  Iff.rfl

/-- The open Ford polygon `cyclePolygonOpen n` is contained in `cyclePolygon n`. -/
theorem cyclePolygonOpen_subset_cyclePolygon (n : List ℕ) :
    cyclePolygonOpen n ⊆ cyclePolygon n := by
  intro z hz
  rw [mem_cyclePolygonOpen] at hz
  exact mem_cyclePolygon.mpr ⟨hz.1.le, hz.2.1.le, fun k hk ↦ (hz.2.2 k hk).le⟩

/-- The open Ford polygon `cyclePolygonOpen n` is open in `ℍ`. -/
theorem isOpen_cyclePolygonOpen (n : List ℕ) : IsOpen (cyclePolygonOpen n) := by
  have hN (k : ℕ) : Continuous fun z : ℍ ↦ Complex.normSq ((z : ℂ) - ((n.take k).sum : ℂ)) :=
    Complex.continuous_normSq.comp (continuous_coe.sub continuous_const)
  have h : cyclePolygonOpen n = {z : ℍ | 0 < z.re} ∩ {z : ℍ | z.re < (n.sum : ℝ)} ∩
      ⋂ k ∈ Finset.range (n.length + 1),
        {z : ℍ | 1 < Complex.normSq ((z : ℂ) - ((n.take k).sum : ℂ))} := by
    ext z
    simp [cyclePolygonOpen, and_assoc]
  rw [h]
  exact ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)).inter
      (isOpen_biInter_finset fun k _ ↦ isOpen_lt continuous_const (hN k))

private theorem volume_setOf_normSq_sub_eq_one (c : ℂ) :
    (volume : Measure ℍ) {z : ℍ | Complex.normSq ((z : ℂ) - c) = 1} = 0 := by
  have hsphere : {w : ℂ | Complex.normSq (w - c) = 1} = Metric.sphere c 1 := by
    ext w
    rw [mem_ofPred_eq, Complex.normSq_eq_norm_sq, Metric.mem_sphere, dist_eq_norm]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (w - c)], fun h ↦ by rw [h, one_pow]⟩
  have hpre : UpperHalfPlane.coe ⁻¹' Metric.sphere c 1 =
      {z : ℍ | Complex.normSq ((z : ℂ) - c) = 1} := by
    rw [← hsphere]
    rfl
  rw [← hpre]
  exact UpperHalfPlane.volume_preimage_coe_null (Measure.addHaar_sphere volume c 1)

/-- The frontier `cyclePolygon n \ cyclePolygonOpen n` has hyperbolic measure zero. -/
theorem volume_cyclePolygon_sdiff_cyclePolygonOpen (n : List ℕ) :
    (volume : Measure ℍ) (cyclePolygon n \ cyclePolygonOpen n) = 0 := by
  refine measure_mono_null (t := {z : ℍ | z.re = 0} ∪ {z : ℍ | z.re = n.sum} ∪
      ⋃ k ∈ Finset.range (n.length + 1),
        {z : ℍ | Complex.normSq ((z : ℂ) - ((n.take k).sum : ℂ)) = 1}) (fun z ⟨hz, hzo⟩ ↦ ?_) ?_
  · rw [mem_cyclePolygon] at hz
    rw [mem_cyclePolygonOpen] at hzo
    simp only [mem_union, mem_iUnion, Finset.mem_range, mem_ofPred_eq, exists_prop]
    by_cases h0 : z.re = 0
    · exact Or.inl (Or.inl h0)
    by_cases hm : z.re = n.sum
    · exact Or.inl (Or.inr hm)
    push Not at hzo
    obtain ⟨k, hk, hle⟩ := hzo (lt_of_le_of_ne hz.1 (Ne.symm h0)) (lt_of_le_of_ne hz.2.1 hm)
    exact Or.inr ⟨k, Nat.lt_succ_of_le hk, le_antisymm hle (hz.2.2 k hk)⟩
  · refine measure_union_null (measure_union_null (UpperHalfPlane.volume_setOf_re_eq 0)
      (UpperHalfPlane.volume_setOf_re_eq _)) ?_
    exact (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun k _ ↦
      volume_setOf_normSq_sub_eq_one _

/-- `cyclePolygon n` is almost everywhere equal to its open interior `cyclePolygonOpen n`. -/
theorem cyclePolygon_ae_eq_cyclePolygonOpen (n : List ℕ) :
    (cyclePolygon n : Set ℍ) =ᶠ[ae (volume : Measure ℍ)] cyclePolygonOpen n :=
  ae_eq_set.mpr ⟨volume_cyclePolygon_sdiff_cyclePolygonOpen n,
    by rw [sdiff_eq_empty.mpr (cyclePolygonOpen_subset_cyclePolygon n), measure_empty]⟩

end OpenPolygon

/-! ### Ping-pong and the free-product presentation -/

section Presentation

/-- The free-product factor family for `Γ(n)`, indexed by `Option (Fin n.length)`: `none` gives
`Multiplicative ℤ` (for `Tᵐ`) and `some k` gives `Multiplicative (ZMod 2)` (for `S_k`). -/
private abbrev cycleFactor (n : List ℕ) : Option (Fin n.length) → Type
  | none => Multiplicative ℤ
  | some _ => Multiplicative (ZMod 2)

private instance (n : List ℕ) : ∀ o, Group (cycleFactor n o)
  | none => inferInstanceAs (Group (Multiplicative ℤ))
  | some _ => inferInstanceAs (Group (Multiplicative (ZMod 2)))

private instance (n : List ℕ) : ∀ o, DecidableEq (cycleFactor n o)
  | none => inferInstanceAs (DecidableEq (Multiplicative ℤ))
  | some _ => inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))

/-- The canonical homomorphisms from each factor of `cycleFactor n` into `PSL(2, ℤ)`. -/
private def cycleFactorHom (n : List ℕ) : ∀ o, cycleFactor n o →* PSL(2, ℤ)
  | none => zpowersHom PSL(2, ℤ) ((T : PSL(2, ℤ)) ^ n.sum)
  | some k => zmodLift (halfTurn (n.take k).sum) (halfTurn_sq _) (fun h ↦ by simp at h)

private theorem cycleFactorHom_none (n : List ℕ) (x : Multiplicative ℤ) :
    cycleFactorHom n none x = (T : PSL(2, ℤ)) ^ (x.toAdd * n.sum) := by
  simp only [cycleFactorHom, zpowersHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm]

private theorem cycleFactorHom_some_ne_one {n : List ℕ} (k : Fin n.length)
    {x : Multiplicative (ZMod 2)} (hx : x ≠ 1) :
    cycleFactorHom n (some k) x = halfTurn (n.take k).sum := by
  have hx1 : x = .ofAdd (1 : ZMod 2) := by
    have hadd : x.toAdd ≠ 0 := fun h ↦ hx (by simp [← toAdd_eq_zero, h])
    have hz2 : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
    exact Multiplicative.toAdd.injective (hz2 x.toAdd hadd)
  rw [hx1]
  exact zmodLift_ofAdd_one ..

/-- The ping-pong sets on `ℍ` for `Γ(n)`: `some k` gets the open unit disc around `N_k`, and
`none` gets `{Re z < 0 ∧ 1 < |z|²} ∪ {Re z > m} ∪ {|z - m|² < 1}`. -/
private def cyclePingPongSet (n : List ℕ) : Option (Fin n.length) → Set ℍ
  | none => {z | (z.re < 0 ∧ 1 < Complex.normSq (z : ℂ)) ∨ (n.sum : ℝ) < z.re ∨
      Complex.normSq ((z : ℂ) - (n.sum : ℂ)) < 1}
  | some k => {z | Complex.normSq ((z : ℂ) - ((n.take k).sum : ℂ)) < 1}

private theorem two_le_sum_take {n : List ℕ} (hn : AdmissibleCycle n) {k : ℕ} (hk0 : 0 < k) :
    (2 : ℝ) ≤ (n.take k).sum := by
  exact_mod_cast show 2 ≤ (n.take k).sum by
    simpa using List.sum_take_add_le_sum_take (fun _ ↦ hn.two_le) hk0
      (List.length_pos_of_ne_nil hn.ne_nil)

private theorem sum_take_add_two_le_sum {n : List ℕ} (hn : AdmissibleCycle n) {k : ℕ}
    (hk : k < n.length) : ((n.take k).sum : ℝ) + 2 ≤ n.sum := by
  have := List.sum_take_add_le_sum_take (fun _ ↦ hn.two_le) hk hk
  rw [List.take_length] at this
  exact_mod_cast this

private theorem re_lt_and_gt_of_normSq_sub_lt_one {z : ℍ} {c : ℝ}
    (h : Complex.normSq ((z : ℂ) - c) < 1) : c - 1 < z.re ∧ z.re < c + 1 := by
  rw [Complex.normSq_sub_ofReal, coe_re, coe_im] at h
  constructor <;> nlinarith [z.im_pos]

private theorem cyclePingPongSet_nonempty (n : List ℕ) (i : Option (Fin n.length)) :
    (cyclePingPongSet n i).Nonempty := by
  rcases i with _ | k
  · refine ⟨(-1 : ℝ) +ᵥ I, Or.inl ⟨by simp, ?_⟩⟩
    rw [coe_vadd, coe_I, Complex.ofReal_neg, Complex.ofReal_one]
    simp [Complex.normSq_apply]
  · refine ⟨mk (((n.take k).sum : ℝ) + (1 / 2 : ℝ) * Complex.I)
      (by simp [Complex.mul_im]), ?_⟩
    simp only [cyclePingPongSet, mem_ofPred_eq, ← Complex.ofReal_natCast, add_sub_cancel_left]
    simp [Complex.normSq_apply]
    norm_num

private theorem disjoint_none_some_cyclePingPongSet {n : List ℕ} (hn : AdmissibleCycle n)
    (k : Fin n.length) : Disjoint (cyclePingPongSet n none) (cyclePingPongSet n (some k)) := by
  rw [Set.disjoint_right]
  intro z hzk hzn
  have hzk' := hzk
  simp only [cyclePingPongSet, mem_ofPred_eq, ← Complex.ofReal_natCast] at hzk'
  obtain ⟨hlow, hhigh⟩ := re_lt_and_gt_of_normSq_sub_lt_one hzk'
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk0
  · have hns0 : Complex.normSq (z : ℂ) < 1 := by simpa [cyclePingPongSet, hk0] using hzk
    have hm : (3 : ℝ) ≤ n.sum := by exact_mod_cast hn.three_le_sum
    have hre1 : z.re < 1 := by simpa [hk0] using hhigh
    rcases hzn with ⟨_, hgt1⟩ | hgtm | hnsm
    · linarith
    · linarith
    · rw [← Complex.ofReal_natCast] at hnsm
      linarith [(re_lt_and_gt_of_normSq_sub_lt_one hnsm).1]
  · have h2k := two_le_sum_take hn hk0
    have hkm := sum_take_add_two_le_sum hn k.isLt
    rcases hzn with ⟨hre0, _⟩ | hgtm | hnsm
    · linarith
    · linarith
    · rw [← Complex.ofReal_natCast] at hnsm
      linarith [(re_lt_and_gt_of_normSq_sub_lt_one hnsm).1]

private theorem pairwise_disjoint_cyclePingPongSet {n : List ℕ} (hn : AdmissibleCycle n) :
    Pairwise fun i j ↦ Disjoint (cyclePingPongSet n i) (cyclePingPongSet n j) := by
  intro i j hij
  rcases i with _ | j₁ <;> rcases j with _ | j₂
  · exact absurd rfl hij
  · exact disjoint_none_some_cyclePingPongSet hn j₂
  · exact (disjoint_none_some_cyclePingPongSet hn j₁).symm
  · have hne : j₁.val ≠ j₂.val := fun h ↦ hij (congrArg some (Fin.ext h))
    exact (disjoint_setOf_normSq_sub_take_sum_le_one (fun _ ↦ hn.two_le) hne j₁.isLt.le
      j₂.isLt.le).mono
      (fun z (hz : z ∈ cyclePingPongSet n (some j₁)) ↦
        (le_of_lt hz : Complex.normSq ((z : ℂ) - ((n.take j₁).sum : ℂ)) ≤ 1))
      (fun z (hz : z ∈ cyclePingPongSet n (some j₂)) ↦
        (le_of_lt hz : Complex.normSq ((z : ℂ) - ((n.take j₂).sum : ℂ)) ≤ 1))

private theorem ping_pong_none_some {n : List ℕ} (hn : AdmissibleCycle n) (k : Fin n.length)
    {x : Multiplicative ℤ} (hx : x ≠ 1) :
    cycleFactorHom n none x • cyclePingPongSet n (some k) ⊆ cyclePingPongSet n none := by
  rintro _ ⟨z, hz, rfl⟩
  have hr : x.toAdd ≠ 0 := fun h ↦ hx (by simp [← toAdd_eq_zero, h])
  set r := x.toAdd
  have hm : (3 : ℝ) ≤ n.sum := by exact_mod_cast hn.three_le_sum
  have hcoe : ((cycleFactorHom n none x • z : ℍ) : ℂ) = ((r * n.sum : ℤ) : ℝ) + z := by
    rw [cycleFactorHom_none, ← QuotientGroup.mk_zpow, pslMk_smul, modular_T_zpow_smul, coe_vadd]
  have hre : (cycleFactorHom n none x • z).re = z.re + r * n.sum := by
    rw [← coe_re, hcoe, Complex.add_re, Complex.ofReal_re, coe_re, Int.cast_mul, Int.cast_natCast,
      add_comm]
  have hz' := hz
  simp only [cyclePingPongSet, mem_ofPred_eq, ← Complex.ofReal_natCast] at hz'
  obtain ⟨hlow, hhigh⟩ := re_lt_and_gt_of_normSq_sub_lt_one hz'
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk0
  · have hz0 : Complex.normSq (z : ℂ) < 1 := by simpa [cyclePingPongSet, hk0] using hz
    have h1 : -1 < z.re ∧ z.re < 1 := by simpa [hk0] using And.intro hlow hhigh
    rcases lt_or_gt_of_ne hr with hrneg | hrpos
    · have hr1 : (r : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hrneg
      have hwre : (cycleFactorHom n none x • z).re < -1 := by nlinarith
      refine Or.inl ⟨by linarith, ?_⟩
      rw [← coe_re] at hwre
      have hsq := Complex.normSq_apply ((cycleFactorHom n none x • z : ℍ) : ℂ)
      nlinarith
    · rcases eq_or_lt_of_le (Int.add_one_le_of_lt hrpos) with hr1 | hr2
      · refine Or.inr (Or.inr ?_)
        have hrm : r = 1 := by omega
        have hsub : ((cycleFactorHom n none x • z : ℍ) : ℂ) - (n.sum : ℂ) = z := by
          rw [hcoe, hrm, one_mul]
          simp only [Int.cast_natCast, Complex.ofReal_natCast, add_sub_cancel_left]
        rw [hsub]
        exact hz0
      · have hr2r : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        exact Or.inr (Or.inl (by nlinarith))
  · have h2k := two_le_sum_take hn hk0
    have hkm := sum_take_add_two_le_sum hn k.isLt
    rcases lt_or_gt_of_ne hr with hrneg | hrpos
    · have hr1 : (r : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hrneg
      have hwre : (cycleFactorHom n none x • z).re < -1 := by nlinarith
      refine Or.inl ⟨by linarith, ?_⟩
      rw [← coe_re] at hwre
      have hsq := Complex.normSq_apply ((cycleFactorHom n none x • z : ℍ) : ℂ)
      nlinarith
    · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
      exact Or.inr (Or.inl (by nlinarith))

private theorem one_lt_normSq_sub_of_mem_none {n : List ℕ} (hn : AdmissibleCycle n)
    (k : Fin n.length) {z : ℍ} (hz : z ∈ cyclePingPongSet n none) :
    1 < Complex.normSq ((z : ℂ) - ((n.take k).sum : ℂ)) := by
  have hm : (3 : ℝ) ≤ n.sum := by exact_mod_cast hn.three_le_sum
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk0
  · simp only [hk0, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
    rcases hz with ⟨_, hgt1⟩ | hgtm | hnsm
    · exact hgt1
    · have hre : 3 < z.re := by linarith
      rw [← coe_re] at hre
      nlinarith [Complex.normSq_apply (z : ℂ)]
    · rw [← Complex.ofReal_natCast] at hnsm
      have hre : 2 < z.re := by linarith [(re_lt_and_gt_of_normSq_sub_lt_one hnsm).1]
      rw [← coe_re] at hre
      nlinarith [Complex.normSq_apply (z : ℂ)]
  · have h2k := two_le_sum_take hn hk0
    have hkm := sum_take_add_two_le_sum hn k.isLt
    rw [← Complex.ofReal_natCast, Complex.normSq_sub_ofReal, coe_re]
    rcases hz with ⟨hre0, _⟩ | hgtm | hnsm
    · nlinarith [z.im_pos]
    · nlinarith [z.im_pos]
    · rw [← Complex.ofReal_natCast] at hnsm
      have hlow := (re_lt_and_gt_of_normSq_sub_lt_one hnsm).1
      nlinarith [z.im_pos]

private theorem cyclePingPongSet_ping_pong {n : List ℕ} (hn : AdmissibleCycle n) :
    Pairwise fun i j ↦ ∀ x : cycleFactor n i, x ≠ 1 →
      cycleFactorHom n i x • cyclePingPongSet n j ⊆ cyclePingPongSet n i := by
  intro i j hij x hx
  rcases i with _ | k₁ <;> rcases j with _ | k₂
  · exact absurd rfl hij
  · exact ping_pong_none_some hn k₂ hx
  · rintro _ ⟨z, hz, rfl⟩
    rw [cycleFactorHom_some_ne_one k₁ hx]
    have hlt := one_lt_normSq_sub_of_mem_none hn k₁ hz
    have heq := normSq_halfTurn_smul_sub ((n.take k₁).sum : ℤ) z
    simp only [Int.cast_natCast] at heq
    change Complex.normSq (((halfTurn (n.take k₁).sum • z : ℍ) : ℂ) - ((n.take k₁).sum : ℂ)) < 1
    rw [heq]
    exact inv_lt_one_of_one_lt₀ hlt
  · rintro _ ⟨z, hz, rfl⟩
    rw [cycleFactorHom_some_ne_one k₁ hx]
    have hne : k₂.val ≠ k₁.val := fun h ↦ hij (congrArg some (Fin.ext h).symm)
    have hgt : 1 < Complex.normSq ((z : ℂ) - ((n.take k₁).sum : ℂ)) := by
      by_contra! hle
      exact Set.disjoint_left.mp
        (disjoint_setOf_normSq_sub_take_sum_le_one (fun _ ↦ hn.two_le) hne k₂.isLt.le
          k₁.isLt.le) (le_of_lt hz : Complex.normSq ((z : ℂ) - ((n.take k₂).sum : ℂ)) ≤ 1) hle
    have heq := normSq_halfTurn_smul_sub ((n.take k₁).sum : ℤ) z
    simp only [Int.cast_natCast] at heq
    change Complex.normSq (((halfTurn (n.take k₁).sum • z : ℍ) : ℂ) - ((n.take k₁).sum : ℂ)) < 1
    rw [heq]
    exact inv_lt_one_of_one_lt₀ hgt

private theorem injective_lift_cycleFactorHom {n : List ℕ} (hn : AdmissibleCycle n) :
    Function.Injective (Monoid.CoprodI.lift (cycleFactorHom n)) := by
  have : Nontrivial (Option (Fin n.length)) :=
    ⟨⟨none, some ⟨0, List.length_pos_of_ne_nil hn.ne_nil⟩, by simp⟩⟩
  have : Infinite (cycleFactor n none) := inferInstanceAs (Infinite (Multiplicative ℤ))
  refine Monoid.CoprodI.lift_injective_of_ping_pong _ (Or.inr ⟨none, ?_⟩)
    (cyclePingPongSet n) (cyclePingPongSet_nonempty n) (pairwise_disjoint_cyclePingPongSet hn)
    (cyclePingPongSet_ping_pong hn)
  exact (Cardinal.natCast_lt_aleph0 (n := 3)).le.trans (Cardinal.aleph0_le_mk _)

private theorem range_lift_cycleFactorHom (n : List ℕ) :
    (Monoid.CoprodI.lift (cycleFactorHom n)).range = cycleGroup n := by
  apply le_antisymm
  · refine Monoid.CoprodI.lift_range_le _ _ ?_
    rintro (_ | k)
    · rw [IsConcreteLE.le_iff]
      rintro _ ⟨x, rfl⟩
      rw [cycleFactorHom_none]
      exact T_zpow_mul_sum_mem_cycleGroup n _
    · rw [IsConcreteLE.le_iff]
      rintro _ ⟨x, rfl⟩
      rcases eq_or_ne x 1 with rfl | hx
      · rw [map_one]
        exact Subgroup.one_mem _
      · rw [cycleFactorHom_some_ne_one k hx]
        exact halfTurn_mem_cycleGroup k.isLt
  · rw [cycleGroup_le_iff]
    refine ⟨⟨.of (i := none) (.ofAdd 1), ?_⟩, fun k hk ↦ ?_⟩
    · rw [Monoid.CoprodI.lift_of, cycleFactorHom_none, toAdd_ofAdd, one_mul, zpow_natCast]
    · refine ⟨.of (i := some ⟨k, hk⟩) (.ofAdd 1), ?_⟩
      have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
      rw [Monoid.CoprodI.lift_of, cycleFactorHom_some_ne_one ⟨k, hk⟩ h1]

/-- **Free-product decomposition of `cycleGroup n`.** For an admissible cycle `n`, `cycleGroup n`
is isomorphic to `ℤ ∗ (∗_{k < ℓ} ℤ/2ℤ)`, mapping `inl (ofAdd 1)` to `Tᵐ` and
`inr (of k (ofAdd 1))` to `halfTurn (n.take k).sum`. -/
def cycleGroupEquiv {n : List ℕ} (hn : AdmissibleCycle n) :
    Monoid.Coprod (Multiplicative ℤ)
        (Monoid.CoprodI fun _ : Fin n.length ↦ Multiplicative (ZMod 2)) ≃*
      cycleGroup n :=
  ((Monoid.CoprodI.optionEquivCoprod (cycleFactor n)).symm.trans
    ((MonoidHom.ofInjective (injective_lift_cycleFactorHom hn)).trans
      (MulEquiv.subgroupCongr (range_lift_cycleFactorHom n))))

/-- `cycleGroupEquiv` maps `inl (ofAdd j)` to `T^{j m}`. -/
@[simp]
theorem coe_cycleGroupEquiv_inl_ofAdd {n : List ℕ} (hn : AdmissibleCycle n) (j : ℤ) :
    (cycleGroupEquiv hn (.inl (.ofAdd j)) : PSL(2, ℤ)) = (T : PSL(2, ℤ)) ^ (j * n.sum) := by
  rw [cycleGroupEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply,
    Monoid.CoprodI.optionEquivCoprod_symm_inl, Monoid.CoprodI.lift_of, cycleFactorHom_none,
    toAdd_ofAdd]

/-- `cycleGroupEquiv` maps `inl (ofAdd 1)` to `Tᵐ`. -/
theorem coe_cycleGroupEquiv_inl_ofAdd_one {n : List ℕ} (hn : AdmissibleCycle n) :
    (cycleGroupEquiv hn (.inl (.ofAdd 1)) : PSL(2, ℤ)) = (T : PSL(2, ℤ)) ^ n.sum := by
  rw [coe_cycleGroupEquiv_inl_ofAdd, one_mul, zpow_natCast]

/-- `cycleGroupEquiv` maps `inr (of k (ofAdd 1))` to the half-turn `halfTurn (n.take k).sum`. -/
@[simp]
theorem coe_cycleGroupEquiv_inr_of_ofAdd_one {n : List ℕ} (hn : AdmissibleCycle n)
    (k : Fin n.length) :
    (cycleGroupEquiv hn (.inr (Monoid.CoprodI.of (i := k) (.ofAdd 1))) : PSL(2, ℤ)) =
      halfTurn (n.take k).sum := by
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  rw [cycleGroupEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply,
    Monoid.CoprodI.optionEquivCoprod_symm_inr_of, Monoid.CoprodI.lift_of,
    cycleFactorHom_some_ne_one k h1]

/-- **Free-product presentation of the cycle group.** For an admissible digit list `n`,
`cycleGroup n` is freely generated by `Tᵐ` (of infinite order) and the `ℓ` half-turns
`T^{N_k} S T^{-N_k}` (each of order two), with no further relations (DIT16, Theorem 1, p. 957). -/
theorem cycleGroup_presentation (n : List ℕ) (hn : AdmissibleCycle n) :
    ∃ e : Monoid.Coprod (Multiplicative ℤ)
        (Monoid.CoprodI fun _ : Fin n.length => Multiplicative (ZMod 2)) ≃*
          cycleGroup n,
      (e (Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ℤ))) : PSL(2, ℤ)) =
        (T : PSL(2, ℤ)) ^ n.sum ∧
      ∀ k : Fin n.length,
        (e (Monoid.Coprod.inr (Monoid.CoprodI.of (i := k)
          (Multiplicative.ofAdd (1 : ZMod 2)))) : PSL(2, ℤ)) =
          (T : PSL(2, ℤ)) ^ ((n.take k.val).sum : ℤ) *
            (S : PSL(2, ℤ)) *
            (T : PSL(2, ℤ)) ^ (-((n.take k.val).sum : ℤ)) :=
  ⟨cycleGroupEquiv hn, coe_cycleGroupEquiv_inl_ofAdd_one hn,
    fun k ↦ by simp [halfTurn_def]⟩

end Presentation

/-! ### Covering, interior disjointness, and the fundamental domain -/

section FundamentalDomain

private theorem disjoint_cyclePingPongSet_cyclePolygonOpen (n : List ℕ)
    (i : Option (Fin n.length)) :
    Disjoint (cyclePingPongSet n i) (cyclePolygonOpen n) := by
  rw [Set.disjoint_left]
  intro z hz hzp
  rw [mem_cyclePolygonOpen] at hzp
  rcases i with _ | k
  · rcases hzp with ⟨h0, hm, hns⟩
    have hzp_ns := hns n.length le_rfl
    rw [List.take_length] at hzp_ns
    rcases hz with ⟨hz0, _⟩ | hzm | hzns <;> linarith
  · exact absurd (hzp.2.2 k k.isLt.le) (not_lt.mpr (le_of_lt hz))

private theorem cycleFactorHom_smul_cyclePolygonOpen_subset {n : List ℕ} (hn : AdmissibleCycle n)
    (i : Option (Fin n.length)) {x : cycleFactor n i} (hx : x ≠ 1) :
    cycleFactorHom n i x • cyclePolygonOpen n ⊆ cyclePingPongSet n i := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_cyclePolygonOpen] at hz
  rcases i with _ | k
  · have hr : x.toAdd ≠ 0 := fun h ↦ hx (by simp [← toAdd_eq_zero, h])
    set r := x.toAdd
    have hm : (3 : ℝ) ≤ n.sum := by exact_mod_cast hn.three_le_sum
    have hcoe : ((cycleFactorHom n none x • z : ℍ) : ℂ) = ((r * n.sum : ℤ) : ℝ) + z := by
      rw [cycleFactorHom_none, ← QuotientGroup.mk_zpow, pslMk_smul, modular_T_zpow_smul, coe_vadd]
    have hre : (cycleFactorHom n none x • z).re = z.re + r * n.sum := by
      rw [← coe_re, hcoe, Complex.add_re, Complex.ofReal_re, coe_re, Int.cast_mul,
        Int.cast_natCast, add_comm]
    rcases lt_or_gt_of_ne hr with hrneg | hrpos
    · rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hrneg) with hr1 | hr2
      · have hrm : r = -1 := by omega
        have hns := hz.2.2 n.length le_rfl
        rw [List.take_length] at hns
        have hre_neg : (cycleFactorHom n none x • z).re < 0 := by
          rw [hre, hrm]
          simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
          linarith
        refine Or.inl ⟨hre_neg, ?_⟩
        have hsub : ((cycleFactorHom n none x • z : ℍ) : ℂ) = (z : ℂ) - (n.sum : ℂ) := by
          rw [hcoe, hrm, neg_one_mul, Int.cast_neg, Int.cast_natCast, Complex.ofReal_neg,
            Complex.ofReal_natCast, neg_add_eq_sub]
        rw [hsub]
        exact hns
      · have hr2r : (r : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hr2
        have hwre : (cycleFactorHom n none x • z).re < -1 := by nlinarith
        refine Or.inl ⟨by linarith, ?_⟩
        rw [← coe_re] at hwre
        nlinarith [Complex.normSq_apply ((cycleFactorHom n none x • z : ℍ) : ℂ)]
    · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
      exact Or.inr (Or.inl (by nlinarith))
  · rw [cycleFactorHom_some_ne_one k hx]
    have hns := hz.2.2 k k.isLt.le
    have heq := normSq_halfTurn_smul_sub ((n.take k).sum : ℤ) z
    simp only [Int.cast_natCast] at heq
    change Complex.normSq (((halfTurn (n.take k).sum • z : ℍ) : ℂ) - ((n.take k).sum : ℂ)) < 1
    rw [heq]
    exact inv_lt_one_of_one_lt₀ hns

private theorem lift_word_smul_cyclePolygonOpen_subset {n : List ℕ} (hn : AdmissibleCycle n)
    {i j : Option (Fin n.length)} (w : Monoid.CoprodI.NeWord (cycleFactor n) i j) :
    Monoid.CoprodI.lift (cycleFactorHom n) w.prod • cyclePolygonOpen n ⊆
      cyclePingPongSet n i := by
  induction w with
  | singleton x hx =>
    simpa using cycleFactorHom_smul_cyclePolygonOpen_subset hn _ hx
  | append w₁ hne w₂ _ ih₂ =>
    calc Monoid.CoprodI.lift (cycleFactorHom n) (w₁.append hne w₂).prod • cyclePolygonOpen n
        = Monoid.CoprodI.lift (cycleFactorHom n) w₁.prod •
            (Monoid.CoprodI.lift (cycleFactorHom n) w₂.prod • cyclePolygonOpen n) := by
          simp [mul_smul]
      _ ⊆ Monoid.CoprodI.lift (cycleFactorHom n) w₁.prod • cyclePingPongSet n _ :=
          smul_set_mono ih₂
      _ ⊆ cyclePingPongSet n _ :=
          Monoid.CoprodI.lift_word_ping_pong (cycleFactorHom n) (cyclePingPongSet n)
            (cyclePingPongSet_ping_pong hn) w₁ hne

private theorem disjoint_smul_cyclePolygonOpen {n : List ℕ} (hn : AdmissibleCycle n)
    (g : cycleGroup n) (hg : g ≠ 1) :
    Disjoint (g • cyclePolygonOpen n) (cyclePolygonOpen n) := by
  set x : Monoid.CoprodI (cycleFactor n) :=
    (Monoid.CoprodI.optionEquivCoprod (cycleFactor n)).symm ((cycleGroupEquiv hn).symm g)
  have hx1 : x ≠ 1 := by
    intro h
    apply hg
    have := congrArg (cycleGroupEquiv hn ∘ Monoid.CoprodI.optionEquivCoprod (cycleFactor n)) h
    simpa [x] using this
  have hxg : Monoid.CoprodI.lift (cycleFactorHom n) x = (g : PSL(2, ℤ)) := by
    have h := congrArg (fun y : cycleGroup n ↦ (y : PSL(2, ℤ)))
      ((cycleGroupEquiv hn).apply_symm_apply g)
    dsimp only [cycleGroupEquiv, MulEquiv.trans_apply] at h
    rw [MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply] at h
    exact h
  set w := Monoid.CoprodI.Word.equiv x
  have hw_ne : w ≠ Monoid.CoprodI.Word.empty := by
    intro h
    apply hx1
    have h' := congrArg Monoid.CoprodI.Word.prod h
    rw [Monoid.CoprodI.Word.prod_empty] at h'
    exact (Monoid.CoprodI.Word.equiv.left_inv x).symm.trans h'
  obtain ⟨i, j, w', hw'⟩ := Monoid.CoprodI.NeWord.of_word w hw_ne
  have hxw' : w'.prod = x := by
    rw [Monoid.CoprodI.NeWord.prod, hw']
    exact Monoid.CoprodI.Word.equiv.left_inv x
  have hsub : (g : PSL(2, ℤ)) • cyclePolygonOpen n ⊆ cyclePingPongSet n i := by
    rw [← hxg, ← hxw']
    exact lift_word_smul_cyclePolygonOpen_subset hn w'
  exact (disjoint_cyclePingPongSet_cyclePolygonOpen n i).mono_left hsub

/-- Every subgroup `H ≤ PSL(2, ℤ)` has an element maximizing `(g • z).im` on the `H`-orbit of
`z`, by properness of `|cz + d|²` on `Fin 2 → ℤ`. -/
private theorem exists_max_im_of_subgroup (H : Subgroup PSL(2, ℤ)) (z : ℍ) :
    ∃ g ∈ H, ∀ g' ∈ H, (g' • z).im ≤ (g • z).im := by
  let s : Set (Fin 2 → ℤ) := {cd | ∃ γ : SL(2, ℤ), (γ : PSL(2, ℤ)) ∈ H ∧ γ 1 = cd}
  have hs : s.Nonempty := ⟨![0, 1], 1, H.one_mem, by ext i; fin_cases i <;> rfl⟩
  obtain ⟨cd, ⟨γ₀, hγ₀, rfl⟩, hmin⟩ :=
    Filter.Tendsto.exists_within_forall_le hs (_root_.ModularGroup.tendsto_normSq_coprime_pair z)
  refine ⟨γ₀, hγ₀, fun g' hg' ↦ ?_⟩
  refine QuotientGroup.induction_on g' (fun γ hγ ↦ ?_) hg'
  rw [pslMk_smul, pslMk_smul, _root_.ModularGroup.im_smul_eq_div_normSq,
    _root_.ModularGroup.im_smul_eq_div_normSq, div_le_div_iff_of_pos_left z.im_pos
      (UpperHalfPlane.normSq_denom_pos _ z.im_ne_zero)
      (UpperHalfPlane.normSq_denom_pos _ z.im_ne_zero)]
  simpa [_root_.ModularGroup.denom_apply] using! hmin (γ 1) ⟨γ, hγ, rfl⟩

/-- Every `Γ(n)`-orbit on `ℍ` meets the Ford polygon `cyclePolygon n`. -/
theorem exists_smul_mem_cyclePolygon (hn : AdmissibleCycle n) (z : ℍ) :
    ∃ g : cycleGroup n, g • z ∈ cyclePolygon n := by
  obtain ⟨g₀, hg₀, hmax⟩ := exists_max_im_of_subgroup (cycleGroup n) z
  set w := g₀ • z
  have hm : (0 : ℝ) < n.sum := by exact_mod_cast lt_of_lt_of_le (by decide) hn.three_le_sum
  set j : ℤ := -Int.floor (w.re / n.sum)
  set t : PSL(2, ℤ) := (T : PSL(2, ℤ)) ^ (j * n.sum)
  have ht : t ∈ cycleGroup n := T_zpow_mul_sum_mem_cycleGroup n j
  set w' := t • w
  have hw'_coe : (w' : ℂ) = ((j * n.sum : ℤ) : ℝ) + w := by
    have hteq : t = (T : PSL(2, ℤ)) ^ (j * n.sum) := rfl
    rw [show w' = t • w from rfl, hteq, ← QuotientGroup.mk_zpow, pslMk_smul,
      modular_T_zpow_smul, coe_vadd]
  have hw'_re : w'.re = w.re + j * n.sum := by
    rw [← coe_re, hw'_coe, Complex.add_re, Complex.ofReal_re, coe_re, Int.cast_mul,
      Int.cast_natCast, add_comm]
  have hw'_im : w'.im = w.im := by
    rw [← coe_im, hw'_coe]
    simp
  have hw'0 : 0 ≤ w'.re := by
    have hfl : ((Int.floor (w.re / n.sum) : ℤ) : ℝ) ≤ w.re / n.sum := Int.floor_le _
    rw [le_div_iff₀ hm] at hfl
    have hj : (j : ℝ) = -(Int.floor (w.re / n.sum) : ℤ) := by simp [j]
    nlinarith
  have hw'm : w'.re ≤ n.sum := by
    have hfl : w.re / n.sum < (Int.floor (w.re / n.sum) : ℤ) + 1 := Int.lt_floor_add_one _
    rw [div_lt_iff₀ hm] at hfl
    have hj : (j : ℝ) = -(Int.floor (w.re / n.sum) : ℤ) := by simp [j]
    nlinarith
  refine ⟨⟨t, ht⟩ * ⟨g₀, hg₀⟩, ?_⟩
  change (t * g₀) • z ∈ cyclePolygon n
  rw [mul_smul]
  refine mem_cyclePolygon.mpr ⟨hw'0, hw'm, fun k _ ↦ ?_⟩
  by_contra! hlt
  have hSk : halfTurn (n.take k).sum ∈ cycleGroup n := halfTurn_sum_take_mem_cycleGroup hn.ne_nil k
  have hpos : 0 < Complex.normSq ((w' : ℂ) - ((n.take k).sum : ℤ)) := by
    rw [Int.cast_natCast, ← Complex.ofReal_natCast, Complex.normSq_sub_ofReal]
    exact lt_of_lt_of_le (sq_pos_of_pos w'.im_pos) (le_add_of_nonneg_left (sq_nonneg _))
  have hlt_ns : Complex.normSq ((w' : ℂ) - ((n.take k).sum : ℤ)) < 1 := by
    rw [Int.cast_natCast]
    exact hlt
  have hlt' : (w'.im : ℝ) < (halfTurn (n.take k).sum • w').im := by
    rw [im_halfTurn_smul, lt_div_iff₀ hpos]
    exact mul_lt_of_lt_one_right w'.im_pos hlt_ns
  have hle := hmax (halfTurn (n.take k).sum * t * g₀) (mul_mem (mul_mem hSk ht) hg₀)
  rw [mul_smul, mul_smul] at hle
  change (halfTurn (n.take k).sum • w').im ≤ w.im at hle
  linarith

/-- The open Ford polygon `cyclePolygonOpen n` is a fundamental domain for `cycleGroup n` acting
on `(ℍ, volume)`. -/
theorem isFundamentalDomain_cyclePolygonOpen (hn : AdmissibleCycle n) :
    IsFundamentalDomain (cycleGroup n) (cyclePolygonOpen n) volume := by
  have hcount_psl : Countable PSL(2, ℤ) := Quotient.countable
  have hcount : Countable (cycleGroup n) := Subtype.countable
  refine IsFundamentalDomain.mk'' (isOpen_cyclePolygonOpen n).measurableSet.nullMeasurableSet ?_
    (fun g hg ↦ (disjoint_smul_cyclePolygonOpen hn g hg).aedisjoint)
    (fun g ↦ (measurePreserving_smul g volume).quasiMeasurePreserving)
  rw [ae_iff]
  refine measure_mono_null
    (t := ⋃ g : cycleGroup n, (g • ·) ⁻¹' (cyclePolygon n \ cyclePolygonOpen n))
    (fun z hz ↦ ?_) (measure_iUnion_null fun g ↦
      (measurePreserving_smul g volume).quasiMeasurePreserving.preimage_null
        (volume_cyclePolygon_sdiff_cyclePolygonOpen n))
  obtain ⟨g, hg⟩ := exists_smul_mem_cyclePolygon hn z
  exact mem_iUnion.mpr ⟨g, hg, not_exists.mp hz g⟩

/-- **The Ford polygon theorem for quadratic cycle groups.** For an admissible digit list `n`,
`cyclePolygon n` is a measurable fundamental domain for `cycleGroup n` acting on `(ℍ, volume)`
(DIT16, Theorem 1, p. 957). -/
theorem cyclePolygon_fundamentalDomain (n : List ℕ) (hn : AdmissibleCycle n) :
    IsFundamentalDomain (cycleGroup n) (cyclePolygon n) volume := by
  have hcount_psl : Countable PSL(2, ℤ) := Quotient.countable
  have hcount : Countable (cycleGroup n) := Subtype.countable
  exact (isFundamentalDomain_cyclePolygonOpen hn).congr_set
    (cyclePolygon_ae_eq_cyclePolygonOpen n).symm
    fun g ↦ (measurePreserving_smul g volume).quasiMeasurePreserving

end FundamentalDomain

/-! ### Cusp stabilizer and infinite index -/

section CuspAndIndex

private theorem word_equivPair_tail_empty_of_lift_eq_T_zpow {n : List ℕ} (hn : AdmissibleCycle n)
    {x : Monoid.CoprodI (cycleFactor n)} {r : ℤ}
    (hxg : Monoid.CoprodI.lift (cycleFactorHom n) x = (T : PSL(2, ℤ)) ^ r) :
    (Monoid.CoprodI.Word.equivPair none (Monoid.CoprodI.Word.equiv x)).tail =
      Monoid.CoprodI.Word.empty := by
  set p := Monoid.CoprodI.Word.equivPair none (Monoid.CoprodI.Word.equiv x)
  have hpx : Monoid.CoprodI.of p.head * p.tail.prod = x := by
    rw [← Monoid.CoprodI.Word.prod_smul, Monoid.CoprodI.Word.equivPair_head_smul_equivPair_tail]
    exact Monoid.CoprodI.Word.equiv.left_inv x
  by_contra htail
  obtain ⟨i, j, w', hw'⟩ := Monoid.CoprodI.NeWord.of_word p.tail htail
  have hi : i ≠ none := by
    intro hnone
    subst hnone
    apply p.fstIdx_ne
    rw [← hw', Monoid.CoprodI.Word.fstIdx]
    simp [Monoid.CoprodI.NeWord.toWord]
  obtain ⟨k, rfl⟩ : ∃ k : Fin n.length, i = some k := Option.ne_none_iff_exists'.mp hi
  let z₀ : ℍ := mk (1 / 2 + 2 * Complex.I) (by norm_num)
  have hm : (3 : ℝ) ≤ n.sum := by exact_mod_cast hn.three_le_sum
  have hz₀re : z₀.re = 1 / 2 := by simp [z₀]
  have hz₀ : z₀ ∈ cyclePolygonOpen n := by
    refine mem_cyclePolygonOpen.mpr ⟨by linarith, by linarith, fun m _ ↦ ?_⟩
    rw [← Complex.ofReal_natCast, Complex.normSq_sub_ofReal, coe_im]
    simp [z₀]
    nlinarith [sq_nonneg ((1 / 2 : ℝ) - (n.take m).sum)]
  have hgt : Monoid.CoprodI.lift (cycleFactorHom n) w'.prod =
      (T : PSL(2, ℤ)) ^ (r - p.head.toAdd * n.sum) := by
    have hm1 : (T : PSL(2, ℤ)) ^ (p.head.toAdd * n.sum) *
        Monoid.CoprodI.lift (cycleFactorHom n) w'.prod = (T : PSL(2, ℤ)) ^ r := by
      rw [← cycleFactorHom_none n p.head, ← Monoid.CoprodI.lift_of (fi := cycleFactorHom n),
        Monoid.CoprodI.NeWord.prod, hw', ← map_mul, hpx, hxg]
    apply mul_left_cancel (a := (T : PSL(2, ℤ)) ^ (p.head.toAdd * n.sum))
    rw [hm1, ← zpow_add, add_sub_cancel]
  have hin : Monoid.CoprodI.lift (cycleFactorHom n) w'.prod • z₀ ∈
      cyclePingPongSet n (some k) :=
    lift_word_smul_cyclePolygonOpen_subset hn w' (smul_mem_smul_set hz₀)
  have him1 : (Monoid.CoprodI.lift (cycleFactorHom n) w'.prod • z₀).im < 1 := by
    simp only [cyclePingPongSet, mem_ofPred_eq, ← Complex.ofReal_natCast,
      Complex.normSq_sub_ofReal, coe_im] at hin
    nlinarith [sq_nonneg ((Monoid.CoprodI.lift (cycleFactorHom n) w'.prod • z₀).re -
      (n.take k).sum), (Monoid.CoprodI.lift (cycleFactorHom n) w'.prod • z₀).im_pos]
  have him2 : (Monoid.CoprodI.lift (cycleFactorHom n) w'.prod • z₀).im = 2 := by
    rw [hgt, ← QuotientGroup.mk_zpow, pslMk_smul, modular_T_zpow_smul, vadd_im]
    simp [z₀]
  linarith

/-- **The cusp stabilizer at `∞`.** For an admissible digit list `n`, the intersection of
`cycleGroup n` with `⟨T⟩` is `⟨Tᵐ⟩`, where `m = n.sum`. -/
theorem cycleGroup_cuspStabilizer (n : List ℕ) (hn : AdmissibleCycle n) :
    cycleGroup n ⊓ Subgroup.zpowers (T : PSL(2, ℤ)) =
      Subgroup.zpowers ((T : PSL(2, ℤ)) ^ n.sum) := by
  refine le_antisymm ?_ (le_inf (Subgroup.zpowers_le.mpr (T_pow_sum_mem_cycleGroup n))
    (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers _) _)))
  rintro g ⟨hg, r, rfl⟩
  let x : Monoid.CoprodI (cycleFactor n) :=
    (Monoid.CoprodI.optionEquivCoprod (cycleFactor n)).symm ((cycleGroupEquiv hn).symm ⟨_, hg⟩)
  have hxg : Monoid.CoprodI.lift (cycleFactorHom n) x = (T : PSL(2, ℤ)) ^ r := by
    have h := congrArg (fun y : cycleGroup n ↦ (y : PSL(2, ℤ)))
      ((cycleGroupEquiv hn).apply_symm_apply ⟨_, hg⟩)
    dsimp only [cycleGroupEquiv, MulEquiv.trans_apply] at h
    rw [MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply] at h
    exact h
  set p := Monoid.CoprodI.Word.equivPair none (Monoid.CoprodI.Word.equiv x)
  have hpx : Monoid.CoprodI.of p.head * p.tail.prod = x := by
    rw [← Monoid.CoprodI.Word.prod_smul, Monoid.CoprodI.Word.equivPair_head_smul_equivPair_tail]
    exact Monoid.CoprodI.Word.equiv.left_inv x
  have htail : p.tail = Monoid.CoprodI.Word.empty :=
    word_equivPair_tail_empty_of_lift_eq_T_zpow hn hxg
  have hx_eq : x = Monoid.CoprodI.of (i := none) p.head := by
    rw [← hpx, htail, Monoid.CoprodI.Word.prod_empty, mul_one]
  rw [hx_eq, Monoid.CoprodI.lift_of, cycleFactorHom_none, mul_comm, zpow_mul, zpow_natCast] at hxg
  exact ⟨p.head.toAdd, hxg⟩

/-- Pushing `cycleGroup n` forward along `psl2zToPSL2R` preserves the fundamental domain
`cyclePolygon n` in `(ℍ, volume)`. -/
theorem isFundamentalDomain_map_cycleGroup (hn : AdmissibleCycle n) :
    IsFundamentalDomain ((cycleGroup n).map psl2zToPSL2R) (cyclePolygon n) volume := by
  let e := (cycleGroup n).equivMapOfInjective psl2zToPSL2R psl2zToPSL2R_injective
  simpa only [Set.preimage_id] using
    (cyclePolygon_fundamentalDomain n hn).preimage_of_equiv
      (QuasiMeasurePreserving.id volume) e.bijective fun g τ ↦ by
        simp [e, Subgroup.smul_def, UpperHalfPlane.psl2zToPSL2R_smul]

/-- For an admissible digit list `n`, the image of `cycleGroup n` in `PSL(2, ℝ)` is not cofinite,
since its fundamental domain `cyclePolygon n` has infinite area. -/
theorem not_isCofinite_map_cycleGroup (hn : AdmissibleCycle n) :
    ¬((cycleGroup n).map psl2zToPSL2R).IsCofinite := by
  intro hcof
  exact hcof.volume_ne_top (isFundamentalDomain_map_cycleGroup hn)
    (volume_cyclePolygon_eq_top hn.exists_two_lt)

/-- **Infinite index of the cycle group.** For an admissible digit list `n`, `cycleGroup n` has
infinite index in `PSL(2, ℤ)` (encoded by `(cycleGroup n).index = 0`) (DIT16, Theorem 1,
p. 957). -/
theorem cycleGroup_infiniteIndex (n : List ℕ) (hn : AdmissibleCycle n) :
    (cycleGroup n).index = 0 := by
  by_contra hne
  have : (cycleGroup n).FiniteIndex := ⟨hne⟩
  have hmap_eq : (cycleGroup n).map psl2zToPSL2R.rangeRestrict =
      ((cycleGroup n).map psl2zToPSL2R).subgroupOf psl2zToPSL2R.range := by
    ext ⟨x, hx⟩
    simp [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subtype.ext_iff]
  have hfin : (((cycleGroup n).map psl2zToPSL2R).subgroupOf psl2zToPSL2R.range).FiniteIndex := by
    rw [← hmap_eq]
    exact Subgroup.FiniteIndex.map_of_surjective _ psl2zToPSL2R.rangeRestrict_surjective
  exact not_isCofinite_map_cycleGroup hn
    ((Subgroup.isCofinite_iff_isCofinite_and_finiteIndex (Subgroup.map_le_range _ _)).mpr
      ⟨isCofinite_psl2zToPSL2RRange, hfin⟩)

end CuspAndIndex

end TauCeti.ModularGroup
