/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.IsPerfect
public import TauCeti.GroupTheory.SpecificGroups.ThompsonF.EndpointSlope
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Order.Group.Action.End
import TauCeti.GroupTheory.GroupAction.DisplacedSupport
import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Generation
import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Transitive

/-!
# The commutator subgroup of Thompson's group `F` is simple

The commutator subgroup `F'` of Thompson's group `F` consists of the elements that are the identity
near `0` and near `1`, so the slopes at the two endpoints exhibit `ℤ²` as the abelianization of `F`.
Indeed, modulo commutators an element of `F` is a product of powers of the generators `x 0` and
`x 1`, and the exponents are determined by the two slopes.

Every nontrivial subgroup `N` of `F` that is normalized by `F'` contains `F'`. Hence `F'` is simple,
every nontrivial normal subgroup of `F` contains `F'`, and every proper quotient of `F` is abelian.
The proof has three steps.

* `F'` compresses compact subintervals of `(0, 1)`: conjugate into `[1/4, 1/2]`, where every
  rescaled element of `F` is available in `F'`.
* `F'` is perfect: an element of `F'` is conjugate to the copy, rescaled to `[1/4, 1/2]`, of an
  element of `F'`, and the rescaled commutators of `F` are commutators of elements of `F'`.
* Some element of `N` moves a small interval off itself. Conjugating it by elements of `F'` that
  compress a given interval `[s, t]`, one finds an element of `N` that maps the support of one given
  element of `F'` off the support of another. By Higman's argument `N` contains all commutators of
  elements of `F'`, that is, `N` contains `F'`.

## Main results

* `TauCeti.ThompsonF.mem_commutator_iff`: `F'` consists of the elements that are the identity near
  `0` and near `1`.
* `TauCeti.ThompsonF.isAbelianization_logSlopeZero_prod_logSlopeOne`: the abelianization of `F` is
  `ℤ²`, by the slopes at the endpoints.
* `TauCeti.ThompsonF.isPerfect_commutator`: `F'` is perfect.
* `TauCeti.ThompsonF.commutator_le_of_le_normalizer`, `TauCeti.ThompsonF.commutator_le_of_normal`:
  a nontrivial subgroup of `F` that is normalized by `F'`, and in particular every nontrivial normal
  subgroup of `F`, contains `F'`.
* `TauCeti.ThompsonF.isMulCommutative_quotient`: every proper quotient of `F` is abelian.
* `TauCeti.ThompsonF.isSimpleGroup_commutator`: `F'` is simple.

## References

* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256, Theorems 4.1, 4.3 and 4.5.
* G. Higman, *On infinite simple permutation groups*, Publ. Math. Debrecen 3 (1954), 221–226.
* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*).
-/

public section

open Filter Set Topology Multiplicative
open scoped Pointwise

namespace TauCeti.ThompsonF

/-! ### The abelianization -/

/-- The commutator subgroup of `F` consists of the elements that are the identity near `0` and near
`1`. -/
theorem mem_commutator_iff {f : ThompsonF} :
    f ∈ commutator ThompsonF ↔
      (∀ᶠ t in 𝓝 0, (f : ℝ ≃o ℝ) t = t) ∧ ∀ᶠ t in 𝓝 1, (f : ℝ ≃o ℝ) t = t := by
  rw [← mem_ker_logSlopeZero_prod_logSlopeOne_iff]
  refine ⟨fun h ↦ Group.Abelianization.commutator_le_ker _ h, fun h ↦ ?_⟩
  obtain ⟨h0, h1⟩ := Prod.mk_eq_one.1 h
  -- Modulo commutators, `f` is `x 0 ^ m * x 1 ^ n`; the two slopes force `m = n = 0`.
  have hmem := Subgroup.mem_map_of_mem Group.Abelianization.of
    (closure_x_zero_x_one_eq_top ▸ Subgroup.mem_top f)
  rw [MonoidHom.map_closure, image_pair, Subgroup.mem_closure_pair] at hmem
  obtain ⟨m, n, hmn⟩ := hmem
  rw [← map_zpow, ← map_zpow, ← map_mul] at hmn
  have key (φ : ThompsonF →* Multiplicative ℤ) : φ (x 0 ^ m * x 1 ^ n) = φ f := by
    simpa using congrArg (Group.Abelianization.lift φ) hmn
  obtain rfl : m = 0 := by simpa using congrArg toAdd ((key logSlopeZero).trans h0)
  obtain rfl : n = 0 := by simpa using congrArg toAdd ((key logSlopeOne).trans h1)
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, ← hmn]
  simp

/-- The base-two logarithms of the slopes at `0` and at `1` exhibit `ℤ²` as the abelianization of
Thompson's group `F`. -/
theorem isAbelianization_logSlopeZero_prod_logSlopeOne :
    Group.IsAbelianization (logSlopeZero.prod logSlopeOne) where
  surjective := logSlopeZero_prod_logSlopeOne_surjective
  ker_eq := by
    ext f
    rw [mem_ker_logSlopeZero_prod_logSlopeOne_iff, mem_commutator_iff]

/-! ### Compression by commutators -/

/-- The copy of `g` rescaled to `[1/4, 1/2]`. -/
private theorem leftShift_shift_apply (g : ThompsonF) (r : ℝ) :
    (leftShift (shift g) : ℝ ≃o ℝ) r = ((g : ℝ ≃o ℝ) (4 * r - 1) + 1) / 4 := by
  rw [leftShift_apply, shift_apply, ← mul_assoc]
  norm_num
  ring

private theorem leftShift_shift_mem_commutator (g : ThompsonF) :
    leftShift (shift g) ∈ commutator ThompsonF := by
  refine mem_commutator_iff.2 ⟨?_, ?_⟩
  · filter_upwards [Iic_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with r hr
    rw [leftShift_apply, shift_apply_of_le_half g (by linarith [mem_Iic.1 hr])]
    ring
  · filter_upwards [Ici_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
    exact leftShift_apply_of_half_le _ hr

/-- The commutator subgroup of `F` compresses compact subintervals of `(0, 1)`: for `0 < s` and
`t < 1`, and every interval `(p, q)` that meets `(0, 1)`, some element of the commutator subgroup
maps `s` to the right of `p` and `t` to the left of `q`. -/
theorem exists_mem_commutator_lt_apply_and_apply_lt {s t p q : ℝ} (hs : 0 < s) (ht : t < 1)
    (hp : p < 1) (hq : 0 < q) (hpq : p < q) :
    ∃ f ∈ commutator ThompsonF, p < (f : ℝ ≃o ℝ) s ∧ (f : ℝ ≃o ℝ) t < q := by
  -- We may assume that `0 < p` and `q < 1`.
  obtain ⟨p', hp₁, hp₂⟩ := exists_between (max_lt (lt_min hpq hp) (lt_min hq one_pos))
  obtain ⟨q', hq₁, hq₂⟩ := exists_between hp₂
  obtain ⟨hpp', hp'0⟩ := max_lt_iff.1 hp₁
  obtain ⟨hqq', hq'1⟩ := lt_min_iff.1 hq₂
  -- `u` maps all points into `(1/4, 1/2)`, where we use a rescaled element `g` of `F`.
  obtain ⟨u, hu₁, hu₂⟩ := exists_lt_apply_and_apply_lt (s := min s p') (t := max t q')
    (p := 1 / 4) (q := 1 / 2) (lt_min hs hp'0) (max_lt ht hq'1) (by norm_num) (by norm_num)
    (by norm_num)
  have mono := (u : ℝ ≃o ℝ).monotone
  have hs' := hu₁.trans_le (mono (min_le_left _ _))
  have hp' := hu₁.trans_le (mono (min_le_right _ _))
  have ht' := (mono (le_max_left _ _)).trans_lt hu₂
  have hq' := (mono (le_max_right _ _)).trans_lt hu₂
  have hpq' := (u : ℝ ≃o ℝ).strictMono hq₁
  obtain ⟨g, hg₁, hg₂⟩ := exists_lt_apply_and_apply_lt (s := 4 * (u : ℝ ≃o ℝ) s - 1)
    (t := 4 * (u : ℝ ≃o ℝ) t - 1) (p := 4 * (u : ℝ ≃o ℝ) p' - 1) (q := 4 * (u : ℝ ≃o ℝ) q' - 1)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have key (r : ℝ) : (u : ℝ ≃o ℝ) (((u⁻¹ * leftShift (shift g) * u : ThompsonF) : ℝ ≃o ℝ) r) =
      ((g : ℝ ≃o ℝ) (4 * (u : ℝ ≃o ℝ) r - 1) + 1) / 4 := by
    simp only [Subgroup.coe_mul, RelIso.mul_apply, Subgroup.coe_inv, RelIso.apply_inv_self,
      leftShift_shift_apply]
  refine ⟨u⁻¹ * leftShift (shift g) * u, ?_, hpp'.trans ((u : ℝ ≃o ℝ).lt_iff_lt.1 ?_),
    ((u : ℝ ≃o ℝ).lt_iff_lt.1 ?_).trans hqq'⟩
  · simpa using (inferInstance : (commutator ThompsonF).Normal).conj_mem _
      (leftShift_shift_mem_commutator g) u⁻¹
  · rw [key]
    linarith
  · rw [key]
    linarith

/-! ### The commutator subgroup is perfect -/

/-- An element of the commutator subgroup of `F` is the identity outside some `[s, t] ⊆ (0, 1)`. -/
theorem exists_forall_apply_eq_self_of_mem_commutator {f : ThompsonF}
    (hf : f ∈ commutator ThompsonF) :
    ∃ s t : ℝ, 0 < s ∧ t < 1 ∧ ∀ r, r ≤ s ∨ t ≤ r → (f : ℝ ≃o ℝ) r = r := by
  obtain ⟨h0, h1⟩ := mem_commutator_iff.1 hf
  obtain ⟨s, hs, hs'⟩ := (nhdsGE_basis_Icc (a := (0 : ℝ))).mem_iff.1 (mem_nhdsWithin_of_mem_nhds h0)
  obtain ⟨t, ht, ht'⟩ := (nhdsLE_basis_Icc (a := (1 : ℝ))).mem_iff.1 (mem_nhdsWithin_of_mem_nhds h1)
  refine ⟨s, t, hs, ht, fun r hr ↦ ?_⟩
  rcases le_total r 0 with h | h
  · exact apply_of_nonpos f h
  rcases le_total 1 r with h' | h'
  · exact apply_of_one_le f h'
  · exact hr.elim (fun hr ↦ hs' ⟨h, hr⟩) fun hr ↦ ht' ⟨hr, h'⟩

/-- The rescaled commutators are commutators of elements of the commutator subgroup. -/
private theorem leftShift_shift_mem_commutator_commutator {g : ThompsonF}
    (hg : g ∈ commutator ThompsonF) :
    leftShift (shift g) ∈ ⁅commutator ThompsonF, commutator ThompsonF⁆ := by
  have h : (⊤ : Subgroup ThompsonF).map (leftShift.comp shift) ≤ commutator ThompsonF := by
    rintro _ ⟨g, -, rfl⟩
    exact leftShift_shift_mem_commutator g
  have hmem := Subgroup.mem_map_of_mem (leftShift.comp shift) hg
  rw [commutator_def, Subgroup.map_commutator] at hmem
  exact Subgroup.commutator_mono h h hmem

/-- The commutator subgroup of Thompson's group `F` is perfect. -/
instance isPerfect_commutator : Group.IsPerfect (commutator ThompsonF) := by
  refine Subgroup.isPerfect_iff.2 (le_antisymm (Subgroup.commutator_le_self _) fun f hf ↦ ?_)
  obtain ⟨s, t, hs, ht, hfst⟩ := exists_forall_apply_eq_self_of_mem_commutator hf
  -- Conjugate `f` by `u` to move its support into `(1/4, 1/2)`.
  obtain ⟨u, hu₁, hu₂⟩ := exists_lt_apply_and_apply_lt (p := 1 / 4) (q := 1 / 2) hs ht
    (by norm_num) (by norm_num) (by norm_num)
  have hf' (r : ℝ) (hr : r ≤ (u : ℝ ≃o ℝ) s ∨ (u : ℝ ≃o ℝ) t ≤ r) :
      ((u * f * u⁻¹ : ThompsonF) : ℝ ≃o ℝ) r = r := by
    obtain ⟨r, rfl⟩ := (u : ℝ ≃o ℝ).surjective r
    simp only [OrderIso.le_iff_le] at hr
    simp only [Subgroup.coe_mul, RelIso.mul_apply, Subgroup.coe_inv, RelIso.inv_apply_self,
      hfst r hr]
  -- The conjugate is the copy of some `g ∈ F` rescaled to `[1/4, 1/2]`.
  obtain ⟨f₁, hf₁⟩ := mem_range_leftShift_iff.2 fun r hr ↦ hf' r (.inr (hu₂.le.trans hr.1))
  obtain ⟨g, rfl⟩ := mem_range_shift_iff.2 fun r hr ↦ show (f₁ : ℝ ≃o ℝ) r = r by
    have := hf' (r / 2) (.inl (by linarith [hr.2]))
    rw [← hf₁, leftShift_apply, mul_div_cancel₀ r two_ne_zero] at this
    linarith
  -- As `g` is the identity near `0` and near `1`, it is a product of commutators in `F`.
  have hg' (r : ℝ) (hr : (r + 1) / 4 ≤ (u : ℝ ≃o ℝ) s ∨ (u : ℝ ≃o ℝ) t ≤ (r + 1) / 4) :
      (g : ℝ ≃o ℝ) r = r := by
    have := hf' _ hr
    rw [← hf₁, leftShift_shift_apply, mul_div_cancel₀ _ four_ne_zero, add_sub_cancel_right] at this
    linarith
  have hg : g ∈ commutator ThompsonF := by
    refine mem_commutator_iff.2 ⟨?_, ?_⟩
    · filter_upwards [Iic_mem_nhds (show 0 < 4 * (u : ℝ ≃o ℝ) s - 1 by linarith)] with r hr
      exact hg' r (.inl (by linarith [mem_Iic.1 hr]))
    · filter_upwards [Ici_mem_nhds (show 4 * (u : ℝ ≃o ℝ) t - 1 < 1 by linarith)] with r hr
      exact hg' r (.inr (by linarith [mem_Ici.1 hr]))
  have hmem : u * f * u⁻¹ ∈ ⁅commutator ThompsonF, commutator ThompsonF⁆ :=
    hf₁ ▸ leftShift_shift_mem_commutator_commutator hg
  simpa [mul_assoc] using (inferInstance :
    (⁅commutator ThompsonF, commutator ThompsonF⁆ : Subgroup ThompsonF).Normal).conj_mem _ hmem u⁻¹

/-! ### Normal subgroups -/

/-- A nontrivial subgroup of `F` normalized by the commutator subgroup moves every `s > 0` to the
right of every `t < 1`. -/
theorem exists_mem_lt_apply {N : Subgroup ThompsonF} (hN : N ≠ ⊥)
    (hN' : commutator ThompsonF ≤ Subgroup.normalizer N) {s t : ℝ} (hs : 0 < s) (ht : t < 1) :
    ∃ a ∈ N, t < (a : ℝ ≃o ℝ) s := by
  -- Some element `a` of `N` moves a point `r` to the right.
  obtain ⟨a, ha, r, hr⟩ : ∃ a ∈ N, ∃ r, r < (a : ℝ ≃o ℝ) r := by
    obtain ⟨⟨a, ha⟩, ha1⟩ := N.ne_bot_iff_exists_ne_one.1 hN
    obtain ⟨r, hr⟩ : ∃ r, (a : ℝ ≃o ℝ) r ≠ r := by
      by_contra! h
      exact ha1 (Subtype.ext (ThompsonF.ext fun r _ ↦ by simp [h r]))
    rcases hr.lt_or_gt with hr | hr
    · exact ⟨a⁻¹, inv_mem ha, (a : ℝ ≃o ℝ) r, by
        rwa [Subgroup.coe_inv, RelIso.inv_apply_self]⟩
    · exact ⟨a, ha, r, hr⟩
  have hr0 : 0 < r := by
    by_contra! h
    exact hr.ne' (apply_of_nonpos a h)
  have hr1 : r < 1 := by
    by_contra! h
    exact hr.ne' (apply_of_one_le a h)
  -- Then `a` moves a neighbourhood `(p, q)` of `r` to the right of `q`.
  obtain ⟨q, hrq, hqa⟩ := exists_between hr
  obtain ⟨c, rfl⟩ := (a : ℝ ≃o ℝ).surjective q
  obtain ⟨p, hcp, hpr⟩ := exists_between ((a : ℝ ≃o ℝ).lt_iff_lt.1 hqa)
  -- Compress `[s, t]` into `(p, q)` by some `h` in the commutator subgroup, and conjugate `a`.
  obtain ⟨h, hh, hs', ht'⟩ := exists_mem_commutator_lt_apply_and_apply_lt hs ht
    (hpr.trans hr1) (hr0.trans hrq) (hpr.trans hrq)
  refine ⟨h⁻¹ * a * h, ?_, (h : ℝ ≃o ℝ).lt_iff_lt.1 ?_⟩
  · simpa using (Subgroup.mem_normalizer_iff.1 (inv_mem (hN' hh)) a).1 ha
  · simp only [Subgroup.coe_mul, RelIso.mul_apply, Subgroup.coe_inv, RelIso.apply_inv_self]
    exact ht'.trans ((a : ℝ ≃o ℝ).strictMono (hcp.trans hs'))

/-- A nontrivial subgroup of Thompson's group `F` that is normalized by the commutator subgroup
contains the commutator subgroup. -/
theorem commutator_le_of_le_normalizer {N : Subgroup ThompsonF} (hN : N ≠ ⊥)
    (hN' : commutator ThompsonF ≤ Subgroup.normalizer N) : commutator ThompsonF ≤ N := by
  rw [← Subgroup.commutator_eq_self (H := commutator ThompsonF)]
  refine Subgroup.commutator_le_of_forall_exists_disjoint_smul (α := ℝ) hN' fun f hf g hg ↦ ?_
  obtain ⟨s, _, hs, -, hfs⟩ := exists_forall_apply_eq_self_of_mem_commutator hf
  obtain ⟨_, t, -, ht, hgt⟩ := exists_forall_apply_eq_self_of_mem_commutator hg
  obtain ⟨a, ha, hst⟩ := exists_mem_lt_apply hN hN' hs ht
  -- The support of `f` lies to the right of `s`, and that of `g` to the left of `t < a s`.
  refine ⟨a, ha, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨r, hr, rfl⟩ hr'
  simp only [Set.mem_compl_iff, MulAction.mem_fixedBy, Subgroup.smul_def, RelIso.smul_def] at hr hr'
  have hsr : s < r := lt_of_not_ge fun h ↦ hr (hfs r (.inl h))
  exact hr' (hgt _ (.inr (hst.trans ((a : ℝ ≃o ℝ).strictMono hsr)).le))

/-- **Every nontrivial normal subgroup of Thompson's group `F` contains the commutator
subgroup.** -/
theorem commutator_le_of_normal {N : Subgroup ThompsonF} [N.Normal] (hN : N ≠ ⊥) :
    commutator ThompsonF ≤ N :=
  commutator_le_of_le_normalizer hN (N.normalizer_eq_top ▸ le_top)

/-- Every proper quotient of Thompson's group `F` is abelian. -/
theorem isMulCommutative_quotient {N : Subgroup ThompsonF} [N.Normal] (hN : N ≠ ⊥) :
    IsMulCommutative (ThompsonF ⧸ N) :=
  Subgroup.Normal.quotient_commutative_iff_commutator_le.2 (commutator_le_of_normal hN)

/-- **The commutator subgroup of Thompson's group `F` is simple.** -/
instance isSimpleGroup_commutator : IsSimpleGroup (commutator ThompsonF) := by
  refine Subgroup.isSimpleGroup_iff.2 ⟨fun h ↦ ?_, fun N hN hN' ↦ or_iff_not_imp_left.2 fun hN₁ ↦
    le_antisymm hN (commutator_le_of_le_normalizer hN₁ (Subgroup.normal_subgroupOf_iff_le_normalizer
      hN |>.1 hN'))⟩
  -- `F` is not abelian, as its centre is trivial.
  rw [commutator_eq_bot_iff_center_eq_top, center_eq_bot] at h
  have hx : x 0 ∈ (⊥ : Subgroup ThompsonF) := h ▸ Subgroup.mem_top _
  exact x_zero_notMem_range_shift (Subgroup.mem_bot.1 hx ▸ one_mem _)

end TauCeti.ThompsonF
