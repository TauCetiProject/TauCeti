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
import Mathlib.NumberTheory.Modular
import TauCeti.Algebra.Order.BigOperators.Group.List
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.CoprodI.Split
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
  (`Monoid.CoprodI.lift_injective_of_ping_pong`) to the open unit discs about the centres `N_k`
  (`0 ≤ k < ℓ`) together with `{Re z < 0, |z| > 1} ∪ {Re z > m} ∪ {|z - m| < 1}`.
* **Ford fundamental domain** (`cyclePolygon_fundamentalDomain`): `cyclePolygon n` is a measurable
  fundamental domain for `Γ(n)` acting on `(ℍ, volume)`. Its open interior `cyclePolygonOpen n`
  is disjoint from all ping-pong sets, and every nonidentity element of `Γ(n)` carries
  `cyclePolygonOpen n` into a ping-pong set, giving disjointness on the interior; the boundary
  `cyclePolygon n \ cyclePolygonOpen n` has measure zero
  (`volume_cyclePolygon_sdiff_cyclePolygonOpen`); and every orbit meets `cyclePolygon n`,
  obtained by maximizing `(g • z).im` over `g ∈ Γ(n)` via
  `ModularGroup.exists_max_im_of_subgroup`, translating into `[0, m)`, and noting that lying
  inside a unit disc `|w - N_k| < 1` would increase the imaginary part under `S_k`.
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

/-! ### Helpers and side pairings -/

private theorem two_le_sum_take {n : List ℕ} (hn : ∀ a ∈ n, 2 ≤ a) (hne : n ≠ [])
    {k : ℕ} (hk0 : 0 < k) : (2 : ℝ) ≤ (n.take k).sum := by
  exact_mod_cast show 2 ≤ (n.take k).sum by
    simpa using List.sum_take_add_le_sum_take hn hk0 (List.length_pos_of_ne_nil hne)

private theorem sum_take_add_two_le_sum {n : List ℕ} (hn : ∀ a ∈ n, 2 ≤ a)
    {k : ℕ} (hk : k < n.length) : ((n.take k).sum : ℝ) + 2 ≤ n.sum := by
  have := List.sum_take_add_le_sum_take hn hk hk
  rw [List.take_length] at this
  exact_mod_cast this

section HalfTurnAction

/-- `Tᵐ` maps the left vertical side `Re z = 0` of `cyclePolygon n` into the right vertical side
`Re w = m`. -/
theorem T_pow_sum_smul_mem_cyclePolygon {n : List ℕ} {z : ℍ}
    (hz : z ∈ cyclePolygon n) (hre : z.re = 0) :
    ((T : PSL(2, ℤ)) ^ n.sum • z) ∈ cyclePolygon n ∧
      ((T : PSL(2, ℤ)) ^ n.sum • z).re = n.sum := by
  have hz1 : 1 ≤ z.im ^ 2 := by
    have hz0 := (mem_cyclePolygon.mp hz).2.2 0 (Nat.zero_le _)
    rw [List.take_zero, List.sum_nil, normSq_coe_sub_natCast, hre, Nat.cast_zero, sub_zero,
      zero_pow two_ne_zero, zero_add] at hz0
    exact hz0
  have hwre : ((T : PSL(2, ℤ)) ^ n.sum • z).re = n.sum := by
    rw [← zpow_natCast, ← QuotientGroup.mk_zpow, pslMk_smul, _root_.ModularGroup.re_T_zpow_smul,
      hre, zero_add, Int.cast_natCast]
  have hwim : ((T : PSL(2, ℤ)) ^ n.sum • z).im = z.im := by
    rw [← zpow_natCast, ← QuotientGroup.mk_zpow, pslMk_smul, _root_.ModularGroup.im_T_zpow_smul]
  refine ⟨mem_cyclePolygon.mpr ⟨by rw [hwre]; exact Nat.cast_nonneg _, hwre.le, fun k _ ↦ ?_⟩, hwre⟩
  rw [normSq_coe_sub_natCast, hwre, hwim]
  nlinarith [sq_nonneg ((n.sum : ℝ) - (n.take k).sum)]

/-- `Tᵐ S` maps the quarter-circle at `0` in `cyclePolygon n` into the quarter-circle at `m`. -/
theorem T_pow_sum_mul_S_smul_mem_cyclePolygon {n : List ℕ} (hn : ∀ a ∈ n, 2 ≤ a) {z : ℍ}
    (hz : z ∈ cyclePolygon n) (hns : Complex.normSq (z : ℂ) = 1) :
    (((T : PSL(2, ℤ)) ^ n.sum * S) • z) ∈ cyclePolygon n ∧
      Complex.normSq (((((T : PSL(2, ℤ)) ^ n.sum * S) • z : ℍ) : ℂ) - (n.sum : ℂ)) = 1 := by
  have hz0 : 0 ≤ z.re := (mem_cyclePolygon.mp hz).1
  have hSre : (S • z).re = -z.re := by
    rw [← pslMk_smul, pslMk_smul, re_S_smul, hns, div_one]
  have hzre1 : z.re ≤ 1 := by
    rw [Complex.normSq_apply, coe_re, coe_im] at hns
    nlinarith [z.im_pos]
  have hm0 : 0 ≤ (n.sum : ℝ) - z.re := by
    rcases eq_or_ne n [] with rfl | hne
    · have := (mem_cyclePolygon.mp hz).2.1
      simp only [List.sum_nil, Nat.cast_zero] at this ⊢
      linarith
    · have h2 := sum_take_add_two_le_sum hn (List.length_pos_of_ne_nil hne)
      simp only [List.take_zero, List.sum_nil, Nat.cast_zero, zero_add] at h2
      linarith
  have hwcoe : ((((T : PSL(2, ℤ)) ^ n.sum * S) • z : ℍ) : ℂ) =
      (n.sum : ℂ) + ((S • z : ℍ) : ℂ) := by
    rw [mul_smul, ← zpow_natCast, ← QuotientGroup.mk_zpow, pslMk_smul,
      _root_.ModularGroup.coe_T_zpow_smul_eq, add_comm, pslMk_smul, Int.cast_natCast]
  have hwre : (((T : PSL(2, ℤ)) ^ n.sum * S) • z).re = n.sum - z.re := by
    rw [mul_smul, ← zpow_natCast, ← QuotientGroup.mk_zpow, pslMk_smul,
      _root_.ModularGroup.re_T_zpow_smul, pslMk_smul, hSre, Int.cast_natCast, sub_eq_add_neg,
      add_comm]
  have hwns : Complex.normSq (((((T : PSL(2, ℤ)) ^ n.sum * S) • z : ℍ) : ℂ) - (n.sum : ℂ)) =
      1 := by
    rw [hwcoe, add_sub_cancel_left]
    have := normSq_halfTurn_smul_sub 0 z
    simpa [halfTurn_zero, hns] using this
  refine ⟨mem_cyclePolygon.mpr ⟨by linarith, by linarith, fun k hk ↦ ?_⟩, hwns⟩
  rcases eq_or_lt_of_le hk with rfl | hklt
  · rw [List.take_length]
    exact hwns.ge
  · have hk2r := sum_take_add_two_le_sum hn hklt
    rw [normSq_coe_sub_natCast, hwre]
    nlinarith [(((T : PSL(2, ℤ)) ^ n.sum * S) • z).im_pos]

/-- For an interior centre `0 < k < ℓ`, the half-turn `S_k` maps the unit semicircle at `N_k`
into `cyclePolygon n`, exchanging its left and right halves. -/
theorem halfTurn_smul_mem_cyclePolygon (hn : ∀ a ∈ n, 2 ≤ a) {k : ℕ} (hk0 : 0 < k)
    (hk : k < n.length) {z : ℍ}
    (hns : Complex.normSq ((z : ℂ) - ((n.take k).sum : ℂ)) = 1) :
    halfTurn (n.take k).sum • z ∈ cyclePolygon n ∧
      Complex.normSq (((halfTurn (n.take k).sum • z : ℍ) : ℂ) - ((n.take k).sum : ℂ)) = 1 ∧
      ((halfTurn (n.take k).sum • z).re ≤ (n.take k).sum ↔ ((n.take k).sum : ℝ) ≤ z.re) := by
  have h2k := two_le_sum_take hn (by rintro rfl; simp at hk) hk0
  have hkm := sum_take_add_two_le_sum hn hk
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
    rw [normSq_coe_sub_natCast] at hns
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
  have hadd : x.toAdd ≠ 0 := fun h ↦ hx (by simp [← toAdd_eq_zero, h])
  have hx1 : x = .ofAdd (1 : ZMod 2) :=
    Multiplicative.toAdd.injective ((ZMod.eq_zero_or_eq_one x.toAdd).resolve_left hadd)
  rw [hx1]
  exact zmodLift_ofAdd_one ..

/-- The ping-pong sets on `ℍ` for `Γ(n)`: `some k` gets the open unit disc around `N_k`, and
`none` gets `{Re z < 0 ∧ 1 < |z|²} ∪ {Re z > m} ∪ {|z - m|² < 1}`. -/
private def cyclePingPongSet (n : List ℕ) : Option (Fin n.length) → Set ℍ
  | none => {z | (z.re < 0 ∧ 1 < Complex.normSq (z : ℂ)) ∨ (n.sum : ℝ) < z.re ∨
      Complex.normSq ((z : ℂ) - (n.sum : ℂ)) < 1}
  | some k => {z | Complex.normSq ((z : ℂ) - ((n.take k).sum : ℂ)) < 1}

@[simp]
private theorem mem_cyclePingPongSet_some {n : List ℕ} {k : Fin n.length} {z : ℍ} :
    z ∈ cyclePingPongSet n (some k) ↔
      Complex.normSq ((z : ℂ) - ((n.take k).sum : ℂ)) < 1 :=
  Iff.rfl

private theorem cyclePingPongSet_nonempty (n : List ℕ) (i : Option (Fin n.length)) :
    (cyclePingPongSet n i).Nonempty := by
  rcases i with _ | k
  · refine ⟨(-1 : ℝ) +ᵥ I, Or.inl ⟨by norm_num [vadd_re], ?_⟩⟩
    rw [coe_vadd, coe_I]
    norm_num [Complex.normSq_apply]
  · refine ⟨mk (((n.take k).sum : ℝ) + (1 / 2 : ℝ) * Complex.I)
      (by norm_num), ?_⟩
    rw [mem_cyclePingPongSet_some, coe_mk, ← Complex.ofReal_natCast, add_sub_cancel_left]
    norm_num [Complex.normSq_apply]

private theorem one_lt_normSq_sub_of_mem_none {n : List ℕ} (hn : AdmissibleCycle n)
    (k : Fin n.length) {z : ℍ} (hz : z ∈ cyclePingPongSet n none) :
    1 < Complex.normSq ((z : ℂ) - ((n.take k).sum : ℂ)) := by
  have hm : (3 : ℝ) ≤ n.sum := by exact_mod_cast hn.three_le_sum
  have hre_of_hnsm : Complex.normSq ((z : ℂ) - (n.sum : ℂ)) < 1 →
      z.re ∈ Set.Ioo ((n.sum : ℝ) - 1) ((n.sum : ℝ) + 1) := fun hnsm ↦ by
    have hball : (z : ℂ) ∈ Metric.ball (n.sum : ℂ) 1 := by
      rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
        ← Complex.normSq_eq_norm_sq, one_pow]
      exact hnsm
    simpa only [RCLike.re_to_complex, Complex.natCast_re, coe_re] using
      RCLike.re_mem_Ioo_of_mem_ball hball
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk0
  · simp only [hk0, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero]
    rcases hz with ⟨_, hgt1⟩ | hgtm | hnsm
    · exact hgt1
    · have hre : 3 < z.re := by linarith
      rw [← coe_re] at hre
      nlinarith [Complex.normSq_apply (z : ℂ)]
    · have hre : 2 < z.re := by linarith [(hre_of_hnsm hnsm).1]
      rw [← coe_re] at hre
      nlinarith [Complex.normSq_apply (z : ℂ)]
  · have h2k := two_le_sum_take (fun _ ↦ hn.two_le) hn.ne_nil hk0
    have hkm := sum_take_add_two_le_sum (fun _ ↦ hn.two_le) k.isLt
    rw [normSq_coe_sub_natCast]
    rcases hz with ⟨hre0, _⟩ | hgtm | hnsm
    · nlinarith [z.im_pos]
    · nlinarith [z.im_pos]
    · have hmre := Set.mem_Ioo.mp (hre_of_hnsm hnsm)
      nlinarith [z.im_pos]

private theorem disjoint_none_some_cyclePingPongSet {n : List ℕ} (hn : AdmissibleCycle n)
    (k : Fin n.length) : Disjoint (cyclePingPongSet n none) (cyclePingPongSet n (some k)) :=
  Set.disjoint_left.mpr fun _ hzn hzk ↦
    (one_lt_normSq_sub_of_mem_none hn k hzn).not_gt (mem_cyclePingPongSet_some.mp hzk)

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
      (fun z hz ↦ (mem_cyclePingPongSet_some.mp hz).le)
      (fun z hz ↦ (mem_cyclePingPongSet_some.mp hz).le)

private theorem ping_pong_none_some {n : List ℕ} (hn : AdmissibleCycle n) (k : Fin n.length)
    {x : Multiplicative ℤ} (hx : x ≠ 1) :
    cycleFactorHom n none x • cyclePingPongSet n (some k) ⊆ cyclePingPongSet n none := by
  rintro _ ⟨z, hz, rfl⟩
  have hr : x.toAdd ≠ 0 := fun h ↦ hx (by simp [← toAdd_eq_zero, h])
  set r := x.toAdd
  have hm : (3 : ℝ) ≤ n.sum := by exact_mod_cast hn.three_le_sum
  have hcoe : ((cycleFactorHom n none x • z : ℍ) : ℂ) = ((r * n.sum : ℤ) : ℝ) + z := by
    rw [cycleFactorHom_none, ← QuotientGroup.mk_zpow, pslMk_smul,
      _root_.ModularGroup.coe_T_zpow_smul_eq, add_comm, Complex.ofReal_intCast]
  have hre : (cycleFactorHom n none x • z).re = z.re + r * n.sum := by
    rw [cycleFactorHom_none, ← QuotientGroup.mk_zpow, pslMk_smul,
      _root_.ModularGroup.re_T_zpow_smul, Int.cast_mul, Int.cast_natCast]
  have hzre : ((n.take k).sum : ℝ) - 1 < z.re ∧ z.re < ((n.take k).sum : ℝ) + 1 := by
    have hball : (z : ℂ) ∈ Metric.ball ((n.take k).sum : ℂ) 1 := by
      rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
        ← Complex.normSq_eq_norm_sq, one_pow]
      exact mem_cyclePingPongSet_some.mp hz
    simpa only [Set.mem_Ioo, RCLike.re_to_complex, Complex.natCast_re, coe_re] using
      RCLike.re_mem_Ioo_of_mem_ball hball
  have hmem_neg (hwre : (cycleFactorHom n none x • z).re < -1) :
      cycleFactorHom n none x • z ∈ cyclePingPongSet n none := by
    refine Or.inl ⟨by linarith, ?_⟩
    rw [← coe_re] at hwre
    nlinarith [Complex.normSq_apply ((cycleFactorHom n none x • z : ℍ) : ℂ)]
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk0
  · have hz0 : Complex.normSq (z : ℂ) < 1 := by
      simpa only [mem_cyclePingPongSet_some, hk0, List.take_zero, List.sum_nil, Nat.cast_zero,
        sub_zero] using hz
    have h1 : -1 < z.re ∧ z.re < 1 := by
      simpa only [hk0, List.take_zero, List.sum_nil, Nat.cast_zero, zero_sub, zero_add] using hzre
    rcases lt_or_gt_of_ne hr with hrneg | hrpos
    · have hr1 : (r : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hrneg
      exact hmem_neg (by nlinarith)
    · rcases eq_or_lt_of_le (Int.add_one_le_of_lt hrpos) with hr1 | hr2
      · have hrm : r = 1 := by omega
        refine Or.inr (Or.inr ?_)
        rwa [show ((cycleFactorHom n none x • z : ℍ) : ℂ) - (n.sum : ℂ) = z by
          rw [hcoe, hrm, one_mul, Int.cast_natCast, Complex.ofReal_natCast, add_sub_cancel_left]]
      · have hr2r : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        exact Or.inr (Or.inl (by nlinarith))
  · have h2k := two_le_sum_take (fun _ ↦ hn.two_le) hn.ne_nil hk0
    have hkm := sum_take_add_two_le_sum (fun _ ↦ hn.two_le) k.isLt
    rcases lt_or_gt_of_ne hr with hrneg | hrpos
    · have hr1 : (r : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hrneg
      exact hmem_neg (by nlinarith)
    · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
      exact Or.inr (Or.inl (by nlinarith))

private theorem cyclePingPongSet_ping_pong {n : List ℕ} (hn : AdmissibleCycle n) :
    Pairwise fun i j ↦ ∀ x : cycleFactor n i, x ≠ 1 →
      cycleFactorHom n i x • cyclePingPongSet n j ⊆ cyclePingPongSet n i := by
  intro i j hij x hx
  rcases i with _ | k₁ <;> rcases j with _ | k₂
  · exact absurd rfl hij
  · exact ping_pong_none_some hn k₂ hx
  · rintro _ ⟨z, hz, rfl⟩
    rw [cycleFactorHom_some_ne_one k₁ hx, mem_cyclePingPongSet_some]
    simpa only [Int.cast_natCast] using
      (normSq_halfTurn_smul_sub_lt_one_iff ((n.take k₁).sum : ℤ) z).mpr
        (one_lt_normSq_sub_of_mem_none hn k₁ hz)
  · rintro _ ⟨z, hz, rfl⟩
    rw [cycleFactorHom_some_ne_one k₁ hx, mem_cyclePingPongSet_some]
    have hne : k₂.val ≠ k₁.val := fun h ↦ hij (congrArg some (Fin.ext h).symm)
    have hgt : 1 < Complex.normSq ((z : ℂ) - ((n.take k₁).sum : ℂ)) := by
      by_contra! hle
      exact Set.disjoint_left.mp
        (disjoint_setOf_normSq_sub_take_sum_le_one (fun _ ↦ hn.two_le) hne k₂.isLt.le k₁.isLt.le)
        (mem_cyclePingPongSet_some.mp hz).le hle
    simpa only [Int.cast_natCast] using
      (normSq_halfTurn_smul_sub_lt_one_iff ((n.take k₁).sum : ℤ) z).mpr hgt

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
      rw [Monoid.CoprodI.lift_of, cycleFactorHom, zmodLift_ofAdd_one]

private def cycleFactorEquiv (n : List ℕ) :
    Monoid.Coprod (Multiplicative ℤ)
        (Monoid.CoprodI fun _ : Fin n.length ↦ Multiplicative (ZMod 2)) ≃*
      Monoid.CoprodI (cycleFactor n) :=
  (MulEquiv.coprodCongr (MulEquiv.refl _)
    (MulEquiv.coprodICongrLeft (fun j : {j // j ≠ none} ↦ cycleFactor n j.val)
      (Equiv.optionSubtype none ⟨Equiv.refl _, Equiv.refl_apply none⟩))).trans
    (Monoid.CoprodI.equivCoprodNe (cycleFactor n) none).symm

private theorem cycleFactorEquiv_inl (n : List ℕ) (x : Multiplicative ℤ) :
    cycleFactorEquiv n (.inl x) = Monoid.CoprodI.of (i := none) x :=
  calc
    cycleFactorEquiv n (.inl x)
        = (Monoid.CoprodI.equivCoprodNe (cycleFactor n) none).symm
            (.inl ((MulEquiv.refl _) x)) :=
          congrArg (Monoid.CoprodI.equivCoprodNe (cycleFactor n) none).symm
            (Monoid.Coprod.map_apply_inl _ _ x)
    _ = Monoid.CoprodI.of (i := none) x := by simp

private theorem cycleFactorEquiv_inr (n : List ℕ) (k : Fin n.length)
    (x : Multiplicative (ZMod 2)) :
    cycleFactorEquiv n (.inr (Monoid.CoprodI.of (i := k) x)) =
      Monoid.CoprodI.of (i := some k) x :=
  calc
    cycleFactorEquiv n (.inr (Monoid.CoprodI.of (i := k) x))
        = (Monoid.CoprodI.equivCoprodNe (cycleFactor n) none).symm
            (.inr (Monoid.CoprodI.of
              (M := fun j : {j // j ≠ none} ↦ cycleFactor n j.val)
              (i := ⟨some k, Option.some_ne_none k⟩) x)) :=
          congrArg (Monoid.CoprodI.equivCoprodNe (cycleFactor n) none).symm <|
            (Monoid.Coprod.map_apply_inr _ _ _).trans <| congrArg Monoid.Coprod.inr <|
              MulEquiv.coprodICongrLeft_apply_of (fun j : {j // j ≠ none} ↦ cycleFactor n j.val)
                (Equiv.optionSubtype none ⟨Equiv.refl _, Equiv.refl_apply none⟩) (i := k) x
    _ = Monoid.CoprodI.of (i := some k) x := by simp

/-- **Free-product decomposition of `cycleGroup n`.** For an admissible cycle `n`, `cycleGroup n`
is isomorphic to `ℤ ∗ (∗_{k < ℓ} ℤ/2ℤ)`, mapping `inl (ofAdd 1)` to `Tᵐ` and
`inr (of k (ofAdd 1))` to `halfTurn (n.take k).sum`. -/
def cycleGroupEquiv {n : List ℕ} (hn : AdmissibleCycle n) :
    Monoid.Coprod (Multiplicative ℤ)
        (Monoid.CoprodI fun _ : Fin n.length ↦ Multiplicative (ZMod 2)) ≃*
      cycleGroup n :=
  ((cycleFactorEquiv n).trans
    ((MonoidHom.ofInjective (injective_lift_cycleFactorHom hn)).trans
      (MulEquiv.subgroupCongr (range_lift_cycleFactorHom n))))

private theorem coe_cycleGroupEquiv_apply {n : List ℕ} (hn : AdmissibleCycle n)
    (y : Monoid.Coprod (Multiplicative ℤ)
      (Monoid.CoprodI fun _ : Fin n.length ↦ Multiplicative (ZMod 2))) :
    (cycleGroupEquiv hn y : PSL(2, ℤ)) =
      Monoid.CoprodI.lift (cycleFactorHom n) (cycleFactorEquiv n y) := by
  rw [cycleGroupEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply]

private theorem lift_cycleFactorHom_cycleFactorEquiv_symm {n : List ℕ} (hn : AdmissibleCycle n)
    (g : cycleGroup n) :
    Monoid.CoprodI.lift (cycleFactorHom n)
      (cycleFactorEquiv n ((cycleGroupEquiv hn).symm g)) = (g : PSL(2, ℤ)) := by
  rw [← coe_cycleGroupEquiv_apply hn, MulEquiv.apply_symm_apply]

/-- `cycleGroupEquiv` maps `inl (ofAdd j)` to `T^{j m}`. -/
@[simp]
theorem coe_cycleGroupEquiv_inl_ofAdd {n : List ℕ} (hn : AdmissibleCycle n) (j : ℤ) :
    (cycleGroupEquiv hn (.inl (.ofAdd j)) : PSL(2, ℤ)) = (T : PSL(2, ℤ)) ^ (j * n.sum) := by
  rw [coe_cycleGroupEquiv_apply, cycleFactorEquiv_inl, Monoid.CoprodI.lift_of,
    cycleFactorHom_none, toAdd_ofAdd]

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
  rw [coe_cycleGroupEquiv_apply, cycleFactorEquiv_inr, Monoid.CoprodI.lift_of,
    cycleFactorHom, zmodLift_ofAdd_one]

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
  · exact absurd (hzp.2.2 k k.isLt.le) (not_lt.mpr (mem_cyclePingPongSet_some.mp hz).le)

private theorem cycleFactorHom_smul_cyclePolygonOpen_subset {n : List ℕ}
    (i : Option (Fin n.length)) {x : cycleFactor n i} (hx : x ≠ 1) :
    cycleFactorHom n i x • cyclePolygonOpen n ⊆ cyclePingPongSet n i := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_cyclePolygonOpen] at hz
  rcases i with _ | k
  · have hr : x.toAdd ≠ 0 := fun h ↦ hx (by simp [← toAdd_eq_zero, h])
    set r := x.toAdd
    have hm : (1 : ℝ) ≤ n.sum := by exact_mod_cast Nat.cast_pos.mp (hz.1.trans hz.2.1)
    have hcoe : ((cycleFactorHom n none x • z : ℍ) : ℂ) = ((r * n.sum : ℤ) : ℝ) + z := by
      rw [cycleFactorHom_none, ← QuotientGroup.mk_zpow, pslMk_smul,
        _root_.ModularGroup.coe_T_zpow_smul_eq, add_comm, Complex.ofReal_intCast]
    have hre : (cycleFactorHom n none x • z).re = z.re + r * n.sum := by
      rw [cycleFactorHom_none, ← QuotientGroup.mk_zpow, pslMk_smul,
        _root_.ModularGroup.re_T_zpow_smul, Int.cast_mul, Int.cast_natCast]
    rcases lt_or_gt_of_ne hr with hrneg | hrpos
    · rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hrneg) with hr1 | hr2
      · have hrm : r = -1 := by omega
        have hns := hz.2.2 n.length le_rfl
        rw [List.take_length] at hns
        have hre_neg : (cycleFactorHom n none x • z).re < 0 := by
          rw [hre, hrm, Int.cast_neg, Int.cast_one, neg_one_mul]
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
  · rw [cycleFactorHom_some_ne_one k hx, mem_cyclePingPongSet_some]
    simpa only [Int.cast_natCast] using
      (normSq_halfTurn_smul_sub_lt_one_iff ((n.take k).sum : ℤ) z).mpr (hz.2.2 k k.isLt.le)

private theorem lift_word_smul_cyclePolygonOpen_subset {n : List ℕ} (hn : AdmissibleCycle n)
    {i j : Option (Fin n.length)} (w : Monoid.CoprodI.NeWord (cycleFactor n) i j) :
    Monoid.CoprodI.lift (cycleFactorHom n) w.prod • cyclePolygonOpen n ⊆
      cyclePingPongSet n i := by
  induction w with
  | singleton x hx =>
    simpa using cycleFactorHom_smul_cyclePolygonOpen_subset _ hx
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
    cycleFactorEquiv n ((cycleGroupEquiv hn).symm g)
  have hx1 : x ≠ 1 := by
    intro h
    apply hg
    have := congrArg (cycleGroupEquiv hn ∘ (cycleFactorEquiv n).symm) h
    simpa [x] using this
  have hxg : Monoid.CoprodI.lift (cycleFactorHom n) x = (g : PSL(2, ℤ)) :=
    lift_cycleFactorHom_cycleFactorEquiv_symm hn g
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

/-- Every `Γ(n)`-orbit on `ℍ` meets the Ford polygon `cyclePolygon n`. -/
theorem exists_smul_mem_cyclePolygon (hn : AdmissibleCycle n) (z : ℍ) :
    ∃ g : cycleGroup n, g • z ∈ cyclePolygon n := by
  obtain ⟨g₀, hg₀, hmax⟩ := exists_max_im_of_subgroup (cycleGroup n) z
  set w := g₀ • z
  have hw : w = g₀ • z := rfl
  have hm : (0 : ℝ) < n.sum := by exact_mod_cast lt_of_lt_of_le (by decide) hn.three_le_sum
  set j : ℤ := -toIcoDiv hm 0 w.re
  set t : PSL(2, ℤ) := (T : PSL(2, ℤ)) ^ (j * n.sum)
  have ht : t ∈ cycleGroup n := T_zpow_mul_sum_mem_cycleGroup n j
  set w' := t • w
  have hw' : w' = t • w := rfl
  have hw'_re : w'.re = toIcoMod hm 0 w.re := by
    rw [hw', show t = (T : PSL(2, ℤ)) ^ (j * n.sum) from rfl, ← QuotientGroup.mk_zpow,
      pslMk_smul, _root_.ModularGroup.re_T_zpow_smul, Int.cast_mul, Int.cast_natCast,
      show j = -toIcoDiv hm 0 w.re from rfl, Int.cast_neg, neg_mul, ← sub_eq_add_neg,
      ← zsmul_eq_mul, self_sub_toIcoDiv_zsmul]
  have hw'_im : w'.im = w.im := by
    rw [hw', show t = (T : PSL(2, ℤ)) ^ (j * n.sum) from rfl, ← QuotientGroup.mk_zpow,
      pslMk_smul, _root_.ModularGroup.im_T_zpow_smul]
  have hw'_mem := toIcoMod_mem_Ico' hm w.re
  have hw'0 : 0 ≤ w'.re := hw'_re ▸ hw'_mem.1
  have hw'm : w'.re ≤ n.sum := hw'_re ▸ hw'_mem.2.le
  refine ⟨⟨t, ht⟩ * ⟨g₀, hg₀⟩, ?_⟩
  rw [Subgroup.smul_def, Subgroup.coe_mul, mul_smul, ← hw, ← hw']
  refine mem_cyclePolygon.mpr ⟨hw'0, hw'm, fun k _ ↦ ?_⟩
  by_contra! hlt
  have hSk : halfTurn (n.take k).sum ∈ cycleGroup n := halfTurn_sum_take_mem_cycleGroup hn.ne_nil k
  have hpos : 0 < Complex.normSq ((w' : ℂ) - ((n.take k).sum : ℤ)) := by
    rw [Int.cast_natCast, normSq_coe_sub_natCast]
    exact lt_of_lt_of_le (sq_pos_of_pos w'.im_pos) (le_add_of_nonneg_left (sq_nonneg _))
  have hlt_ns : Complex.normSq ((w' : ℂ) - ((n.take k).sum : ℤ)) < 1 := by
    rw [Int.cast_natCast]
    exact hlt
  have hlt' : (w'.im : ℝ) < (halfTurn (n.take k).sum • w').im := by
    rw [im_halfTurn_smul, lt_div_iff₀ hpos]
    exact mul_lt_of_lt_one_right w'.im_pos hlt_ns
  have hle := hmax (halfTurn (n.take k).sum * t * g₀) (mul_mem (mul_mem hSk ht) hg₀)
  rw [mul_smul, mul_smul, ← hw, ← hw'] at hle
  linarith

/-- The open Ford polygon `cyclePolygonOpen n` is a fundamental domain for `cycleGroup n` acting
on `(ℍ, volume)`. -/
theorem isFundamentalDomain_cyclePolygonOpen (hn : AdmissibleCycle n) :
    IsFundamentalDomain (cycleGroup n) (cyclePolygonOpen n) volume := by
  have hcount_psl : Countable PSL(2, ℤ) := Quotient.countable
  have hcount : Countable (cycleGroup n) := Subtype.countable
  exact IsFundamentalDomain.mk'' (isOpen_cyclePolygonOpen n).measurableSet.nullMeasurableSet
    (MeasureTheory.ae_exists_smul_mem_of_ae_eq (ae_of_all _ (exists_smul_mem_cyclePolygon hn))
      (cyclePolygon_ae_eq_cyclePolygonOpen n)
      fun g ↦ (measurePreserving_smul g volume).quasiMeasurePreserving)
    (fun g hg ↦ (disjoint_smul_cyclePolygonOpen hn g hg).aedisjoint)
    (fun g ↦ (measurePreserving_smul g volume).quasiMeasurePreserving)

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

private theorem exists_eq_of_none_of_lift_eq_T_zpow {n : List ℕ} (hn : AdmissibleCycle n)
    {x : Monoid.CoprodI (cycleFactor n)} {r : ℤ}
    (hxg : Monoid.CoprodI.lift (cycleFactorHom n) x = (T : PSL(2, ℤ)) ^ r) :
    ∃ a : Multiplicative ℤ, x = Monoid.CoprodI.of (i := none) a := by
  set p := Monoid.CoprodI.Word.equivPair none (Monoid.CoprodI.Word.equiv x)
  have hpx : Monoid.CoprodI.of p.head * p.tail.prod = x := by
    rw [← Monoid.CoprodI.Word.prod_smul, Monoid.CoprodI.Word.equivPair_head_smul_equivPair_tail]
    exact Monoid.CoprodI.Word.equiv.left_inv x
  by_contra! hne
  have htail : p.tail ≠ Monoid.CoprodI.Word.empty := fun h ↦
    hne p.head (by rw [← hpx, h, Monoid.CoprodI.Word.prod_empty, mul_one])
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
  have hz₀re : z₀.re = 1 / 2 := by norm_num [z₀]
  have hz₀im : z₀.im = 2 := by norm_num [z₀]
  have hz₀ : z₀ ∈ cyclePolygonOpen n := by
    refine mem_cyclePolygonOpen.mpr ⟨by linarith, by linarith, fun m _ ↦ ?_⟩
    rw [normSq_coe_sub_natCast, hz₀re, hz₀im]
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
    rw [mem_cyclePingPongSet_some, normSq_coe_sub_natCast] at hin
    nlinarith [sq_nonneg ((Monoid.CoprodI.lift (cycleFactorHom n) w'.prod • z₀).re -
      (n.take k).sum), (Monoid.CoprodI.lift (cycleFactorHom n) w'.prod • z₀).im_pos]
  have him2 : (Monoid.CoprodI.lift (cycleFactorHom n) w'.prod • z₀).im = 2 := by
    rw [hgt, ← QuotientGroup.mk_zpow, pslMk_smul, _root_.ModularGroup.im_T_zpow_smul, hz₀im]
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
    cycleFactorEquiv n ((cycleGroupEquiv hn).symm ⟨_, hg⟩)
  have hxg : Monoid.CoprodI.lift (cycleFactorHom n) x = (T : PSL(2, ℤ)) ^ r :=
    lift_cycleFactorHom_cycleFactorEquiv_symm hn ⟨_, hg⟩
  obtain ⟨a, hx_eq⟩ := exists_eq_of_none_of_lift_eq_T_zpow hn hxg
  rw [hx_eq, Monoid.CoprodI.lift_of, cycleFactorHom_none, mul_comm, zpow_mul, zpow_natCast] at hxg
  exact ⟨a.toAdd, hxg⟩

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
  have hrel : ((cycleGroup n).map psl2zToPSL2R).IsFiniteRelIndex psl2zToPSL2R.range := by
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, MonoidHom.range_eq_map,
      Subgroup.relIndex_map_map_of_injective _ _ psl2zToPSL2R_injective,
      Subgroup.relIndex_top_right]
    exact hne
  exact not_isCofinite_map_cycleGroup hn
    ((Subgroup.isCofinite_iff_isCofinite_and_finiteIndex (Subgroup.map_le_range _ _)).mpr
      ⟨isCofinite_psl2zToPSL2RRange, Subgroup.isFiniteRelIndex_iff_finiteIndex.mp hrel⟩)

end CuspAndIndex

end TauCeti.ModularGroup
