/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.BirkhoffSum.Int
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# The suspension flow under a roof function

Let `T` be an automorphism of a measurable space `X` and `r : X → ℝ` a measurable positive
function, the *roof*, whose Birkhoff sums `S_n r` along `T` tend to `±∞` as `n → ±∞` at every point
(`TauCeti.IsSuspensionRoof T r`). The *suspension space*, or space under the roof, is
`{(x, s) | 0 ≤ s < r x}` (`TauCeti.SuspensionSpace`). The *suspension flow* moves a point upwards at
unit speed, and on reaching the roof `(x, r x)` continues from `(T x, 0)`. Explicitly
`t +ᵥ (x, s) = (T^n x, s + t - S_n r x)`, where `n : ℤ` is the unique integer for which the second
coordinate lies in `[0, r (T^n x))` (`TauCeti.SuspensionSpace.vadd_eq_mk`).

The flow is the translation flow of `X × ℝ` seen through the projection
`TauCeti.SuspensionSpace.proj : X × ℝ → SuspensionSpace h`, which is constant on the orbits of
`(x, s) ↦ (T x, s - r x)` (`TauCeti.SuspensionSpace.proj_zpow`) and is the identity on the
suspension space (`TauCeti.SuspensionSpace.proj_toProd`). This gives the group law
(`TauCeti.SuspensionSpace.instAddAction`) with no case distinction on the number of crossings.

The hypotheses are imposed at every point, so that the flow is defined at every point. For a roof
that is positive only almost everywhere, one restricts first to an invariant conull set.

## Main definitions

* `TauCeti.IsSuspensionRoof T r`: the roof is measurable and positive and its sums diverge in both
  time directions.
* `TauCeti.SuspensionSpace h`: the space under the roof, with its measurable action of `ℝ`.
* `TauCeti.SuspensionSpace.proj`: the projection of `X × ℝ` onto the suspension space.
* `TauCeti.SuspensionSpace.base`: the point `(x, 0)` of the base over `x`.

## Main results

* `TauCeti.isSuspensionRoof_of_le`: a measurable roof bounded below by a positive constant
  satisfies the hypotheses at every point.
* `TauCeti.SuspensionSpace.toProd_proj_eq_of_nonneg_of_lt`: if `(T^m x, s - S_m r x)` is under
  the roof for a natural number `m`, it is the projection of `(x, s)`.
* `TauCeti.SuspensionSpace.exists_toProd_proj_eq`: for `s ≥ 0` the projection of `(x, s)` is
  `(T^m x, s - S_m r x)` for a natural number `m`, and this point is under the roof.
* `TauCeti.SuspensionSpace.instMeasurableVAdd₂`: the flow is jointly measurable.
* `TauCeti.SuspensionSpace.isLeast_return_base` and `TauCeti.SuspensionSpace.roof_vadd_base`: the
  base is a cross-section, whose first return time is `r` and whose first return map is `T`. The
  base point determines the point of `X` below it (`TauCeti.SuspensionSpace.base_injective`).

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), Definition 1.20,
  for the semiflow over a base that need not be invertible.
-/

public section

noncomputable section

open Set Filter Function

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {r : X → ℝ}

/-- The conditions on a roof function `r` over an automorphism `T` under which the suspension flow
is defined at every point: `r` is measurable and positive, and its Birkhoff sums tend to `+∞` in
positive time and to `-∞` in negative time. -/
structure IsSuspensionRoof (T : X ≃ᵐ X) (r : X → ℝ) : Prop where
  /-- The roof is measurable. -/
  measurable : Measurable r
  /-- The roof is positive. -/
  pos : ∀ x, 0 < r x
  /-- The sums diverge in positive time. -/
  tendsto_atTop : ∀ x, Tendsto (fun n : ℤ ↦ birkhoffSumInt T.toEquiv r n x) atTop atTop
  /-- The sums diverge in negative time. -/
  tendsto_atBot : ∀ x, Tendsto (fun n : ℤ ↦ birkhoffSumInt T.toEquiv r n x) atBot atBot

/-- A measurable roof bounded below by a positive constant is a suspension roof. -/
theorem isSuspensionRoof_of_le (T : X ≃ᵐ X) (hr : Measurable r) {c : ℝ} (hc : 0 < c)
    (hcr : ∀ x, c ≤ r x) : IsSuspensionRoof T r where
  measurable := hr
  pos x := hc.trans_le (hcr x)
  tendsto_atTop x := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_intCast_atTop_atTop.atTop_mul_const hc)
    filter_upwards [eventually_ge_atTop 0] with n hn
    lift n to ℕ using hn
    simpa using nsmul_le_birkhoffSum (f := T.toEquiv) hcr n x
  tendsto_atBot x := by
    refine tendsto_atBot_mono' _ ?_ ((tendsto_intCast_atBot_iff.2 tendsto_id).atBot_mul_const hc)
    filter_upwards [eventually_le_atBot 0] with n hn
    obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn
    simpa using birkhoffSumInt_neg_natCast_le (T := T.toEquiv) hcr m x

namespace IsSuspensionRoof

/-- The Birkhoff sums of a suspension roof are strictly increasing in time. -/
theorem strictMono_birkhoffSumInt (h : IsSuspensionRoof T r) (x : X) :
    StrictMono fun n : ℤ ↦ birkhoffSumInt T.toEquiv r n x :=
  strictMono_int_of_lt_succ fun n ↦ by
    simpa [birkhoffSumInt_add_one_apply] using h.pos _

/-- Every height `s` over `x` lies between exactly one pair of consecutive Birkhoff sums. -/
theorem existsUnique_int (h : IsSuspensionRoof T r) (p : X × ℝ) :
    ∃! n : ℤ, birkhoffSumInt T.toEquiv r n p.1 ≤ p.2 ∧
      p.2 < birkhoffSumInt T.toEquiv r (n + 1) p.1 := by
  have hmono := h.strictMono_birkhoffSumInt p.1
  obtain ⟨b, hb⟩ := ((h.tendsto_atTop p.1).eventually_gt_atTop p.2).exists
  obtain ⟨a, ha⟩ := ((h.tendsto_atBot p.1).eventually_le_atBot p.2).exists
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n ↦ birkhoffSumInt T.toEquiv r n p.1 ≤ p.2)
    ⟨b, fun z hz ↦ (hmono.lt_iff_lt.1 (hz.trans_lt hb)).le⟩ ⟨a, ha⟩
  refine ⟨n, ⟨hn, not_le.1 fun hle ↦ ?_⟩, fun m hm ↦ ?_⟩
  · have := hmax _ hle
    omega
  · have h₁ := hmax m hm.1
    have h₂ := hmono.lt_iff_lt.1 (hn.trans_lt hm.2)
    omega

/-- The signed number of crossings of the roof on the vertical line from `(x, 0)` to `(x, s)`: the
unique `n : ℤ` with `S_n r x ≤ s < S_(n+1) r x`. It is nonnegative for `s ≥ 0`, and negative for
`s < 0`, where the roof is crossed backwards. -/
def crossings (h : IsSuspensionRoof T r) (p : X × ℝ) : ℤ :=
  (h.existsUnique_int p).choose

theorem crossings_eq_iff (h : IsSuspensionRoof T r) {p : X × ℝ} {n : ℤ} :
    h.crossings p = n ↔ birkhoffSumInt T.toEquiv r n p.1 ≤ p.2 ∧
      p.2 < birkhoffSumInt T.toEquiv r (n + 1) p.1 :=
  ⟨fun hn ↦ hn ▸ (h.existsUnique_int p).choose_spec.1,
    fun hn ↦ ((h.existsUnique_int p).choose_spec.2 n hn).symm⟩

/-- The number of crossings from `(x, 0)` to `(x, s)` is the `n : ℤ` for which the point
`(T^n x, s - S_n r x)` is under the roof. -/
theorem crossings_eq_iff_sub (h : IsSuspensionRoof T r) {p : X × ℝ} {n : ℤ} :
    h.crossings p = n ↔ 0 ≤ p.2 - birkhoffSumInt T.toEquiv r n p.1 ∧
      p.2 - birkhoffSumInt T.toEquiv r n p.1 < r ((T.toEquiv ^ n) p.1) := by
  rw [h.crossings_eq_iff, birkhoffSumInt_add_one_apply, sub_nonneg, sub_lt_iff_lt_add']

/-- A line going upwards from the base crosses the roof a nonnegative number of times. -/
theorem crossings_nonneg (h : IsSuspensionRoof T r) {p : X × ℝ} (hp : 0 ≤ p.2) :
    0 ≤ h.crossings p := by
  by_contra! hneg
  have hlt := (h.crossings_eq_iff.1 (rfl : h.crossings p = _)).2
  have hle := (h.strictMono_birkhoffSumInt p.1).monotone (Int.add_one_le_iff.2 hneg)
  simp only [birkhoffSumInt_zero_apply] at hle
  exact (hp.trans_lt hlt).not_ge hle

@[fun_prop]
theorem measurable_crossings (h : IsSuspensionRoof T r) : Measurable h.crossings := by
  refine measurable_to_countable' fun n ↦ ?_
  have : h.crossings ⁻¹' {n} = {p : X × ℝ | birkhoffSumInt T.toEquiv r n p.1 ≤ p.2} ∩
      {p | p.2 < birkhoffSumInt T.toEquiv r (n + 1) p.1} := by
    ext p
    exact h.crossings_eq_iff
  rw [this]
  have hr := h.measurable
  exact (measurableSet_le (by fun_prop) measurable_snd).inter
    (measurableSet_lt measurable_snd (by fun_prop))

/-- The region between `-t` and `r - t` is measurable. It is the vertical translate by `-t`
of the space under the roof. -/
theorem measurableSet_setOf_snd_add (h : IsSuspensionRoof T r) (t : ℝ) :
    MeasurableSet {p : X × ℝ | 0 ≤ p.2 + t ∧ p.2 + t < r p.1} :=
  (measurableSet_le measurable_const (measurable_snd.add_const t)).inter
    (measurableSet_lt (measurable_snd.add_const t) (h.measurable.comp measurable_fst))

end IsSuspensionRoof

/-- The suspension space of `T` under the roof `r`: the pairs `(x, s)` with `0 ≤ s < r x`. It
carries the suspension flow as its action of `ℝ`. -/
def SuspensionSpace (_h : IsSuspensionRoof T r) : Type _ :=
  {p : X × ℝ // 0 ≤ p.2 ∧ p.2 < r p.1}

namespace SuspensionSpace

variable {h : IsSuspensionRoof T r}

instance instMeasurableSpace : MeasurableSpace (SuspensionSpace h) :=
  inferInstanceAs (MeasurableSpace {p : X × ℝ // 0 ≤ p.2 ∧ p.2 < r p.1})

/-- The point `(x, s)` of the suspension space, for `0 ≤ s < r x`. -/
def mk (x : X) (s : ℝ) (hs : 0 ≤ s ∧ s < r x) : SuspensionSpace h := ⟨(x, s), hs⟩

/-- The inclusion of the suspension space in `X × ℝ`. -/
def toProd (q : SuspensionSpace h) : X × ℝ := q.val

@[simp]
theorem toProd_mk (x : X) (s : ℝ) (hs : 0 ≤ s ∧ s < r x) :
    toProd (mk x s hs : SuspensionSpace h) = (x, s) := (rfl)

theorem toProd_injective : Injective (toProd : SuspensionSpace h → X × ℝ) :=
  Subtype.val_injective

@[ext]
theorem ext {p q : SuspensionSpace h} (h₁ : p.toProd.1 = q.toProd.1)
    (h₂ : p.toProd.2 = q.toProd.2) : p = q :=
  toProd_injective (Prod.ext h₁ h₂)

theorem snd_nonneg (q : SuspensionSpace h) : 0 ≤ q.toProd.2 := q.property.1

theorem snd_lt (q : SuspensionSpace h) : q.toProd.2 < r q.toProd.1 := q.property.2

theorem range_toProd :
    range (toProd : SuspensionSpace h → X × ℝ) = {p | 0 ≤ p.2 ∧ p.2 < r p.1} :=
  Set.ext fun p ↦ ⟨fun ⟨q, hq⟩ ↦ hq ▸ ⟨q.snd_nonneg, q.snd_lt⟩, fun hp ↦ ⟨mk p.1 p.2 hp, rfl⟩⟩

theorem measurableSet_range_toProd :
    MeasurableSet (range (toProd : SuspensionSpace h → X × ℝ)) := by
  simpa only [range_toProd, add_zero] using h.measurableSet_setOf_snd_add 0

theorem measurableEmbedding_toProd :
    MeasurableEmbedding (toProd : SuspensionSpace h → X × ℝ) :=
  MeasurableEmbedding.subtypeVal (s := {p : X × ℝ | 0 ≤ p.2 ∧ p.2 < r p.1})
    (range_toProd (h := h) ▸ measurableSet_range_toProd)

@[fun_prop]
theorem measurable_toProd : Measurable (toProd : SuspensionSpace h → X × ℝ) :=
  measurableEmbedding_toProd.measurable

variable (h) in
/-- The projection of `X × ℝ` onto the suspension space: follow the vertical line from `(x, 0)` to
`(x, s)`, passing from `(y, r y)` to `(T y, 0)` at each crossing of the roof. -/
def proj (p : X × ℝ) : SuspensionSpace h :=
  mk ((T.toEquiv ^ h.crossings p) p.1) (p.2 - birkhoffSumInt T.toEquiv r (h.crossings p) p.1)
    (h.crossings_eq_iff_sub.1 rfl)

theorem toProd_proj (p : X × ℝ) : (proj h p).toProd =
    ((T.toEquiv ^ h.crossings p) p.1,
      p.2 - birkhoffSumInt T.toEquiv r (h.crossings p) p.1) := (rfl)

/-- The projection of `(x, s)` is `(T^n x, s - S_n r x)` for any `n` putting this point under the
roof. -/
theorem proj_eq_mk {x : X} {s : ℝ} {n : ℤ}
    (hs : 0 ≤ s - birkhoffSumInt T.toEquiv r n x ∧
      s - birkhoffSumInt T.toEquiv r n x < r ((T.toEquiv ^ n) x)) :
    proj h (x, s) = mk ((T.toEquiv ^ n) x) (s - birkhoffSumInt T.toEquiv r n x) hs := by
  have hn : h.crossings (x, s) = n := h.crossings_eq_iff_sub.2 hs
  apply toProd_injective
  rw [toProd_proj, hn, toProd_mk]

/-- If the point `(T^m x, s - S_m r x)` is under the roof for a natural number `m`, it is the
projection of `(x, s)`. -/
theorem toProd_proj_eq_of_nonneg_of_lt {x : X} {s : ℝ} {m : ℕ}
    (h₀ : 0 ≤ s - birkhoffSum T r m x) (h₁ : s - birkhoffSum T r m x < r (T^[m] x)) :
    (proj h (x, s)).toProd = (T^[m] x, s - birkhoffSum T r m x) := by
  rw [proj_eq_mk (n := m) (by
    rw [birkhoffSumInt_natCast_apply, T.toEquiv_zpow_natCast_apply]
    exact ⟨h₀, h₁⟩), toProd_mk, birkhoffSumInt_natCast_apply,
    T.toEquiv_zpow_natCast_apply, MeasurableEquiv.coe_toEquiv]

variable (h) in
/-- The projection of a point `(x, s)` with `s ≥ 0` is `(T^m x, s - S_m r x)` for some natural
number `m`, and this point is under the roof. Conversely, a natural number `m` with these bounds
gives the projection, by `TauCeti.SuspensionSpace.toProd_proj_eq_of_nonneg_of_lt`. -/
theorem exists_toProd_proj_eq (x : X) {s : ℝ} (hs : 0 ≤ s) :
    ∃ m : ℕ, (proj h (x, s)).toProd = (T^[m] x, s - birkhoffSum T r m x) ∧
      0 ≤ s - birkhoffSum T r m x ∧ s - birkhoffSum T r m x < r (T^[m] x) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (h.crossings_nonneg (p := (x, s)) hs)
  have hproj : (proj h (x, s)).toProd = (T^[m] x, s - birkhoffSum T r m x) := by
    rw [toProd_proj, hm, birkhoffSumInt_natCast_apply, T.toEquiv_zpow_natCast_apply,
      MeasurableEquiv.coe_toEquiv]
  exact ⟨m, hproj, by simpa only [hproj] using (proj h (x, s)).snd_nonneg,
    by simpa only [hproj] using (proj h (x, s)).snd_lt⟩

/-- The projection fixes the points under the roof. -/
@[simp]
theorem proj_toProd (q : SuspensionSpace h) : proj h q.toProd = q := by
  have := proj_eq_mk (h := h) (x := q.toProd.1) (s := q.toProd.2) (n := 0)
    (by simpa using ⟨q.snd_nonneg, q.snd_lt⟩)
  rw [Prod.mk.eta] at this
  rw [this]
  ext <;> simp

theorem proj_surjective : Surjective (proj h) := fun q ↦ ⟨q.toProd, proj_toProd q⟩

/-- The projection is constant along the iterates of `(x, s) ↦ (T x, s - r x)`. -/
theorem proj_zpow (n : ℤ) (x : X) (s : ℝ) :
    proj h ((T.toEquiv ^ n) x, s - birkhoffSumInt T.toEquiv r n x) = proj h (x, s) := by
  set m := h.crossings (x, s) with hm
  have hm' := h.crossings_eq_iff_sub.1 hm.symm
  have hz : (T.toEquiv ^ (m - n)) ((T.toEquiv ^ n) x) = (T.toEquiv ^ m) x := by
    rw [← Equiv.Perm.zpow_add_apply, sub_add_cancel]
  have hS : birkhoffSumInt T.toEquiv r (m - n) ((T.toEquiv ^ n) x) =
      birkhoffSumInt T.toEquiv r m x - birkhoffSumInt T.toEquiv r n x := by
    rw [eq_sub_iff_add_eq', ← birkhoffSumInt_add_right_apply, add_sub_cancel]
  rw [proj_eq_mk (n := m - n) (by simpa only [hz, hS, sub_sub_sub_cancel_right] using hm')]
  ext
  · simp [toProd_proj, hz, ← hm]
  · simp [toProd_proj, hS, ← hm]

/-- Two points of `X × ℝ` have the same projection exactly when they are on the same orbit of
`(x, s) ↦ (T x, s - r x)`. -/
theorem proj_eq_proj_iff {p q : X × ℝ} : proj h p = proj h q ↔
    ∃ n : ℤ, ((T.toEquiv ^ n) p.1, p.2 - birkhoffSumInt T.toEquiv r n p.1) = q := by
  refine ⟨fun hpq ↦ ?_, fun ⟨n, hn⟩ ↦ by rw [← hn, proj_zpow]⟩
  have hpq' := congrArg toProd hpq
  rw [toProd_proj, toProd_proj, Prod.mk.injEq] at hpq'
  set m := h.crossings p
  set n := h.crossings q
  have hx : (T.toEquiv ^ (m - n)) p.1 = q.1 := (T.toEquiv ^ n).injective <| by
    rw [← Equiv.Perm.zpow_add_apply, add_sub_cancel, hpq'.1]
  refine ⟨m - n, Prod.ext hx ?_⟩
  have := birkhoffSumInt_add_right_apply T.toEquiv r (m - n) n p.1
  rw [sub_add_cancel, hx] at this
  dsimp only
  linarith [hpq'.2]

/-- Translating before or after projecting gives the same result after a further projection. This is
`TauCeti.SuspensionSpace.vadd_proj` before the group law of the flow is available. -/
private theorem proj_toProd_proj_add (p : X × ℝ) (t : ℝ) :
    proj h ((proj h p).toProd.1, (proj h p).toProd.2 + t) = proj h (p.1, p.2 + t) := by
  rw [toProd_proj, ← proj_zpow (h.crossings p) p.1 (p.2 + t)]
  congr 2
  ring

/-- The **suspension flow**: `t +ᵥ (x, s)` is the projection of `(x, s + t)`. -/
instance instVAdd : VAdd ℝ (SuspensionSpace h) where
  vadd t q := proj h (q.toProd.1, q.toProd.2 + t)

theorem vadd_def (t : ℝ) (q : SuspensionSpace h) :
    t +ᵥ q = proj h (q.toProd.1, q.toProd.2 + t) := (rfl)

/-- The suspension flow is an action of `ℝ`. -/
instance instAddAction : AddAction ℝ (SuspensionSpace h) where
  zero_vadd q := by rw [vadd_def, add_zero, proj_toProd]
  add_vadd s t q := by
    rw [vadd_def (s + t), vadd_def s, vadd_def t, proj_toProd_proj_add, add_assoc, add_comm s t]

/-- The projection carries vertical translation to the suspension flow. -/
theorem vadd_proj (t : ℝ) (p : X × ℝ) : t +ᵥ proj h p = proj h (p.1, p.2 + t) :=
  proj_toProd_proj_add p t

/-- The formula for the suspension flow: `t +ᵥ (x, s) = (T^n x, s + t - S_n r x)` for any `n : ℤ`
putting the second coordinate in `[0, r (T^n x))`. -/
theorem vadd_eq_mk {t : ℝ} {q : SuspensionSpace h} {n : ℤ}
    (hn : 0 ≤ q.toProd.2 + t - birkhoffSumInt T.toEquiv r n q.toProd.1 ∧
      q.toProd.2 + t - birkhoffSumInt T.toEquiv r n q.toProd.1 <
        r ((T.toEquiv ^ n) q.toProd.1)) :
    t +ᵥ q = mk ((T.toEquiv ^ n) q.toProd.1)
      (q.toProd.2 + t - birkhoffSumInt T.toEquiv r n q.toProd.1) hn := by
  rw [vadd_def, proj_eq_mk hn]

/-- The base coordinate of `t +ᵥ q` is on the `T`-orbit of that of `q`. -/
theorem exists_fst_vadd_eq (t : ℝ) (q : SuspensionSpace h) :
    ∃ n : ℤ, (t +ᵥ q).toProd.1 = (T.toEquiv ^ n) q.toProd.1 :=
  ⟨_, by rw [vadd_def, toProd_proj]⟩

/-! ### Measurability -/

/-- The projection of `X × ℝ` onto the suspension space is measurable. -/
@[fun_prop]
theorem measurable_proj : Measurable (proj h) := by
  refine measurableEmbedding_toProd.measurable_comp_iff.1 ?_
  simp only [comp_def, toProd_proj]
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_from_prod_countable_right (f := fun a : ℤ × X ↦ (T.toEquiv ^ a.1) a.2)
      T.measurable_toEquiv_zpow).comp (h.measurable_crossings.prodMk measurable_fst)
  · exact measurable_snd.sub ((measurable_from_prod_countable_right
      (f := fun a : ℤ × X ↦ birkhoffSumInt T.toEquiv r a.1 a.2)
      (measurable_birkhoffSumInt T h.measurable)).comp
        (h.measurable_crossings.prodMk measurable_fst))

/-- The suspension flow is jointly measurable. -/
instance instMeasurableVAdd₂ : MeasurableVAdd₂ ℝ (SuspensionSpace h) where
  measurable_vadd := by
    simp only [vadd_def]
    fun_prop

/-! ### The base is a cross-section -/

variable (h) in
/-- The point `(x, 0)` of the base of the suspension space over `x`. -/
def base (x : X) : SuspensionSpace h := mk x 0 ⟨le_rfl, h.pos x⟩

@[simp]
theorem toProd_base (x : X) : (base h x).toProd = (x, 0) := (rfl)

theorem base_eq_proj (x : X) : base h x = proj h (x, 0) := by
  rw [← toProd_base (h := h), proj_toProd]

/-- Different points of the base space give different points of the cross-section. -/
theorem base_injective : Injective (base h) := fun x y hxy ↦ by
  simpa using congrArg (fun q ↦ q.toProd.1) hxy

@[simp]
theorem base_inj {x y : X} : base h x = base h y ↔ x = y := base_injective.eq_iff

theorem mem_range_base {q : SuspensionSpace h} : q ∈ range (base h) ↔ q.toProd.2 = 0 :=
  ⟨fun ⟨x, hx⟩ ↦ by simp [← hx], fun hq ↦ ⟨q.toProd.1, by ext <;> simp [hq]⟩⟩

@[fun_prop]
theorem measurable_base : Measurable (base h) := by
  refine measurableEmbedding_toProd.measurable_comp_iff.1 ?_
  simp only [comp_def, toProd_base]
  fun_prop

/-- Every point is reached from the base point below it in time equal to its height. -/
@[simp]
theorem snd_vadd_base (q : SuspensionSpace h) : q.toProd.2 +ᵥ base h q.toProd.1 = q := by
  rw [vadd_def, toProd_base, zero_add]
  exact proj_toProd q

/-- The flow carries the base point over `x`, after time `r x`, to the base point over `T x`. -/
@[simp]
theorem roof_vadd_base (x : X) : r x +ᵥ base h x = base h (T x) := by
  rw [vadd_eq_mk (n := 1) (by simpa using h.pos _)]
  ext <;> simp

/-- The return time of the base point over `x` to the base is `r x`: this is the least positive time
at which its trajectory meets the base. By `TauCeti.SuspensionSpace.roof_vadd_base` the return map
is `T`. -/
theorem isLeast_return_base (x : X) :
    IsLeast {t : ℝ | 0 < t ∧ t +ᵥ base h x ∈ range (base h)} (r x) := by
  refine ⟨⟨h.pos x, T x, (roof_vadd_base x).symm⟩, fun t ⟨ht, hmem⟩ ↦ not_lt.1 fun hlt ↦ ?_⟩
  rw [vadd_eq_mk (n := 0) (by simpa using ⟨ht.le, hlt⟩), mem_range_base] at hmem
  simp [ht.ne'] at hmem

end SuspensionSpace

end TauCeti
