/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Real.Dyadic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.UnitInterval
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Set.Image
import Mathlib.Order.Interval.Set.OrderIso
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Order.Fin.Basic
import TauCeti.Order.Hom.Set
import TauCeti.Order.Interval.Finite
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.Order.NeighborhoodBasis

/-!
# Thompson's group `F`

Thompson's group `F` is the group of piecewise linear homeomorphisms of `[0, 1]` that have
finitely many breakpoints, all at dyadic numbers, and whose slopes are integer powers of `2`.
We realise it as the subgroup `TauCeti.ThompsonF` of the group `ℝ ≃o ℝ` of order automorphisms of
the line, consisting of the maps that are the identity outside `[0, 1]` and dyadic piecewise linear
on `[0, 1]`; restriction to `[0, 1]` identifies it with the group of homeomorphisms above.
Multiplication is composition, `(f * g) t = f (g t)`.

## Main definitions

* `TauCeti.IsDyadicPLWith f p k`: the points `0 = p 0 < ⋯ < p n = 1` are dyadic and `f` is affine
  with slope `2 ^ k i` on each interval `[p i, p (i + 1)]`.
* `TauCeti.IsDyadicPL f`: `f` is dyadic piecewise linear on `[0, 1]`, i.e. `IsDyadicPLWith f p k`
  for some subdivision `p` and exponents `k`.
* `TauCeti.ThompsonF`: Thompson's group `F`, as a subgroup of `ℝ ≃o ℝ`.
* `TauCeti.ThompsonF.ofIsDyadicPL`: the element of `F` that agrees on `[0, 1]` with a dyadic
  piecewise linear map fixing `0` and `1`.
* `TauCeti.ThompsonF.restrictUnitInterval`: restriction to `[0, 1]`, a homomorphism to the group
  of homeomorphisms of the unit interval.

## Main results

* `TauCeti.IsDyadicPLWith.strictMonoOn`, `TauCeti.IsDyadicPLWith.surjOn`: a dyadic piecewise
  linear map is strictly increasing on `[0, 1]` and maps it onto `[f 0, f 1]`.
* `TauCeti.IsDyadicPL.comp`: the composition of dyadic piecewise linear maps is dyadic piecewise
  linear when the inner map is an order automorphism fixing `0` and `1`.
* `TauCeti.IsDyadicPL.of_finset`, `TauCeti.IsDyadicPLWith.exists_zpow_affine`: a map that is
  affine with slope a power of `2` between any two consecutive points of a finite set containing
  `0` and `1`, whose points in `[0, 1]` are dyadic, is dyadic piecewise linear;
  conversely, a dyadic piecewise linear map is affine with slope a power of `2` on every interval
  free of subdivision points.
* `TauCeti.IsDyadicPLWith.eventually_nhdsGT_zero_apply_eq`,
  `TauCeti.IsDyadicPLWith.eventually_nhdsLT_one_apply_eq`: near `0` and near `1`, a dyadic
  piecewise linear map has the slope of the first and of the last interval of the subdivision.
* `TauCeti.IsDyadicPLWith.symm`: the subdivision points of the inverse of a dyadic piecewise
  linear order automorphism fixing `0` and `1` are the images of those of the map, and the slopes
  are inverse. Hence the inverse is dyadic piecewise linear (`TauCeti.IsDyadicPL.symm`).
* `TauCeti.ThompsonF.apply_zero`, `TauCeti.ThompsonF.apply_one`, `TauCeti.ThompsonF.image_Icc`,
  `TauCeti.ThompsonF.isDyadic_apply_iff`: every element of `F` fixes `0` and `1`, maps `[0, 1]`
  onto itself, and maps dyadic numbers exactly to dyadic numbers.
* `TauCeti.ThompsonF.exists_eventually_nhdsGE_apply_eq`,
  `TauCeti.ThompsonF.exists_eventually_nhdsLE_apply_eq`: near every point, an element of `F` is
  affine with slope a power of `2` to the right of the point, and also to the left of it.
* `TauCeti.ThompsonF.ext`: elements of `F` agreeing on `[0, 1]` are equal.
* `TauCeti.ThompsonF.restrictUnitInterval_injective`,
  `TauCeti.ThompsonF.mem_range_restrictUnitInterval_iff`: restriction to `[0, 1]` is injective,
  and its range consists of the homeomorphisms of `[0, 1]` that are dyadic piecewise linear (such a
  homeomorphism automatically fixes `0` and `1`).

## References

* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256.
* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*), Exercise 1.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

/-- `IsDyadicPLWith f p k` says that the points `0 = p 0 < p 1 < ⋯ < p n = 1` are dyadic and that
`f` is affine with slope `2 ^ k i` on each interval `[p i, p (i + 1)]`. -/
structure IsDyadicPLWith (f : ℝ → ℝ) {n : ℕ} (p : Fin (n + 1) → ℝ) (k : Fin n → ℤ) : Prop where
  /-- The subdivision points are strictly increasing. -/
  strictMono : StrictMono p
  /-- The first subdivision point is `0`. -/
  head_eq : p 0 = 0
  /-- The last subdivision point is `1`. -/
  last_eq : p (Fin.last n) = 1
  /-- The subdivision points are dyadic. -/
  isDyadic (i : Fin (n + 1)) : (p i).IsDyadic
  /-- On the `i`-th interval, `f` is affine with slope `2 ^ k i`. -/
  apply_eq (i : Fin n) : ∀ t ∈ Icc (p i.castSucc) (p i.succ),
    f t = f (p i.castSucc) + (2 : ℝ) ^ k i * (t - p i.castSucc)

/-- A map `f : ℝ → ℝ` is *dyadic piecewise linear* on `[0, 1]` when there is a subdivision of
`[0, 1]` at finitely many dyadic points such that `f` is affine with slope an integer power of `2`
on each of its intervals. -/
def IsDyadicPL (f : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (p : Fin (n + 1) → ℝ) (k : Fin n → ℤ), IsDyadicPLWith f p k

theorem isDyadicPL_iff {f : ℝ → ℝ} :
    IsDyadicPL f ↔ ∃ (n : ℕ) (p : Fin (n + 1) → ℝ) (k : Fin n → ℤ), IsDyadicPLWith f p k :=
  Iff.rfl

namespace IsDyadicPLWith

variable {f g : ℝ → ℝ} {n : ℕ} {p : Fin (n + 1) → ℝ} {k : Fin n → ℤ}

theorem isDyadicPL (h : IsDyadicPLWith f p k) : IsDyadicPL f :=
  ⟨n, p, k, h⟩

/-- The subdivision points lie in `[0, 1]`. -/
theorem mem_Icc (h : IsDyadicPLWith f p k) (i : Fin (n + 1)) : p i ∈ Icc (0 : ℝ) 1 :=
  h.strictMono.monotone.mem_Icc_of_map_zero_of_map_last h.head_eq h.last_eq i

/-- Each interval of the subdivision lies in `[0, 1]`. -/
theorem Icc_subset (h : IsDyadicPLWith f p k) (i : Fin n) :
    Icc (p i.castSucc) (p i.succ) ⊆ Icc (0 : ℝ) 1 := by
  simpa only [h.head_eq, h.last_eq] using h.strictMono.monotone.Icc_castSucc_succ_subset i

/-- The property only depends on the values of `f` on `[0, 1]`. -/
theorem congr (h : IsDyadicPLWith f p k) (hfg : EqOn f g (Icc 0 1)) : IsDyadicPLWith g p k where
  strictMono := h.strictMono
  head_eq := h.head_eq
  last_eq := h.last_eq
  isDyadic := h.isDyadic
  apply_eq i t ht := by
    rw [← hfg (h.Icc_subset i ht), ← hfg (h.mem_Icc _), h.apply_eq i t ht]

private theorem strictMonoOn_piece (h : IsDyadicPLWith f p k) (i : Fin n) :
    StrictMonoOn f (Icc (p i.castSucc) (p i.succ)) := by
  intro s hs t ht hst
  rw [h.apply_eq i s hs, h.apply_eq i t ht]
  gcongr

private theorem surjOn_piece (h : IsDyadicPLWith f p k) (i : Fin n) :
    SurjOn f (Icc (p i.castSucc) (p i.succ)) (Icc (f (p i.castSucc)) (f (p i.succ))) := by
  have hab : p i.castSucc ≤ p i.succ := (h.strictMono Fin.castSucc_lt_succ).le
  have hc : ContinuousOn f (Icc (p i.castSucc) (p i.succ)) :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      |>.congr (h.apply_eq i)
  exact hc.surjOn_Icc (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)

private theorem strictMonoOn_Icc_head (h : IsDyadicPLWith f p k) (i : Fin (n + 1)) :
    StrictMonoOn f (Icc (p 0) (p i)) := by
  induction i using Fin.induction with
  | zero => rw [Icc_self]; exact subsingleton_singleton.strictMonoOn f
  | succ i ih =>
    have h₁ : p 0 ≤ p i.castSucc := h.strictMono.monotone (Fin.zero_le _)
    have h₂ : p i.castSucc ≤ p i.succ := (h.strictMono Fin.castSucc_lt_succ).le
    rw [← Icc_union_Icc_eq_Icc h₁ h₂]
    exact ih.union (h.strictMonoOn_piece i) (isGreatest_Icc h₁) (isLeast_Icc h₂)

/-- A dyadic piecewise linear map is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn (h : IsDyadicPLWith f p k) : StrictMonoOn f (Icc 0 1) := by
  simpa only [h.head_eq, h.last_eq] using h.strictMonoOn_Icc_head (Fin.last n)

private theorem surjOn_Icc_head (h : IsDyadicPLWith f p k) (i : Fin (n + 1)) :
    SurjOn f (Icc (p 0) (p i)) (Icc (f (p 0)) (f (p i))) := by
  induction i using Fin.induction with
  | zero =>
    rw [Icc_self, Icc_self]
    exact fun y hy ↦ ⟨p 0, rfl, hy.symm⟩
  | succ i ih =>
    have h₁ : p 0 ≤ p i.castSucc := h.strictMono.monotone (Fin.zero_le _)
    have h₂ : p i.castSucc ≤ p i.succ := (h.strictMono Fin.castSucc_lt_succ).le
    have hf₁ : f (p 0) ≤ f (p i.castSucc) :=
      h.strictMonoOn.monotoneOn (h.mem_Icc _) (h.mem_Icc _) h₁
    have hf₂ : f (p i.castSucc) ≤ f (p i.succ) :=
      h.strictMonoOn.monotoneOn (h.mem_Icc _) (h.mem_Icc _) h₂
    rw [← Icc_union_Icc_eq_Icc h₁ h₂, ← Icc_union_Icc_eq_Icc hf₁ hf₂]
    exact ih.union_union (h.surjOn_piece i)

/-- A dyadic piecewise linear map maps `[0, 1]` onto `[f 0, f 1]`. -/
theorem surjOn (h : IsDyadicPLWith f p k) : SurjOn f (Icc 0 1) (Icc (f 0) (f 1)) := by
  simpa only [h.head_eq, h.last_eq] using h.surjOn_Icc_head (Fin.last n)

/-- On an interval `[a, b] ⊆ [0, 1]` containing no subdivision point in its interior, `f` is
affine with slope a power of `2`. -/
theorem exists_zpow_affine (h : IsDyadicPLWith f p k) {a b : ℝ} (h0 : 0 ≤ a)
    (hab : a < b) (h1 : b ≤ 1) (hp : ∀ i, p i ∉ Ioo a b) :
    ∃ k : ℤ, ∀ t ∈ Icc a b, f t = f a + (2 : ℝ) ^ k * (t - a) := by
  obtain ⟨i, hi⟩ := exists_Icc_subset_Icc_castSucc_succ (h.head_eq.le.trans h0) hab
    (h1.trans h.last_eq.ge) hp
  refine ⟨k i, fun t ht ↦ ?_⟩
  rw [h.apply_eq i t (hi ht), h.apply_eq i a (hi (left_mem_Icc.2 hab.le))]
  ring

/-- To the right of `0`, a dyadic piecewise linear map has the slope of its first interval. -/
theorem eventually_nhdsGT_zero_apply_eq {n : ℕ} {p : Fin (n + 2) → ℝ} {k : Fin (n + 1) → ℤ}
    (h : IsDyadicPLWith f p k) : ∀ᶠ t in 𝓝[>] 0, f t = f 0 + (2 : ℝ) ^ k 0 * t := by
  have h0 : p (Fin.castSucc 0) = 0 := h.head_eq
  have hlt : 0 < p (Fin.succ 0) := h0 ▸ h.strictMono Fin.castSucc_lt_succ
  filter_upwards [Ioc_mem_nhdsGT hlt] with t ht
  rw [h.apply_eq 0 t ⟨h0.trans_le ht.1.le, ht.2⟩, h0, sub_zero]

/-- To the left of `1`, a dyadic piecewise linear map has the slope of its last interval. -/
theorem eventually_nhdsLT_one_apply_eq {n : ℕ} {p : Fin (n + 2) → ℝ} {k : Fin (n + 1) → ℤ}
    (h : IsDyadicPLWith f p k) :
    ∀ᶠ t in 𝓝[<] 1, f t = f 1 + (2 : ℝ) ^ k (Fin.last n) * (t - 1) := by
  have h1 : p (Fin.last n).succ = 1 := h.last_eq
  have hlt : p (Fin.last n).castSucc < 1 := h1 ▸ h.strictMono Fin.castSucc_lt_succ
  filter_upwards [Ico_mem_nhdsLT hlt] with t ht
  rw [h.apply_eq _ t ⟨ht.1, ht.2.le.trans_eq h1.symm⟩, h.apply_eq _ 1 ⟨hlt.le, h1.ge⟩]
  ring

private theorem isDyadic_apply_point (h : IsDyadicPLWith f p k) (h0 : (f 0).IsDyadic)
    (i : Fin (n + 1)) : (f (p i)).IsDyadic := by
  induction i using Fin.induction with
  | zero => rwa [h.head_eq]
  | succ i ih =>
    rw [h.apply_eq i _ ⟨(h.strictMono Fin.castSucc_lt_succ).le, le_rfl⟩]
    exact ih.add (((h.isDyadic _).sub (h.isDyadic _)).two_zpow_mul _)

/-- If `f 0` is dyadic, then `f` maps the dyadic numbers of `[0, 1]` to dyadic numbers. -/
theorem isDyadic_apply (h : IsDyadicPLWith f p k) (h0 : (f 0).IsDyadic) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (htd : t.IsDyadic) : (f t).IsDyadic := by
  obtain ⟨i, hi⟩ :=
    exists_mem_Icc_castSucc_succ_of_map_zero_of_map_last zero_ne_one h.head_eq h.last_eq ht
  rw [h.apply_eq i t hi]
  exact (h.isDyadic_apply_point h0 _).add ((htd.sub (h.isDyadic _)).two_zpow_mul _)

/-- The inverse of a dyadic piecewise linear order automorphism `f` fixing `0` and `1` is dyadic
piecewise linear: its subdivision points are the images under `f` of those of `f`, and its slopes
are the inverses of those of `f`. -/
theorem symm {f : ℝ ≃o ℝ} (h : IsDyadicPLWith f p k) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    IsDyadicPLWith f.symm (f ∘ p) (-k) where
  strictMono := f.strictMono.comp h.strictMono
  head_eq := by simp [h.head_eq, h0]
  last_eq := by simp [h.last_eq, h1]
  isDyadic i := h.isDyadic_apply (by simp [h0]) (h.mem_Icc i) (h.isDyadic i)
  apply_eq i t ht := by
    obtain ⟨s, rfl⟩ := f.surjective t
    have hs : s ∈ Icc (p i.castSucc) (p i.succ) := ⟨f.le_iff_le.mp ht.1, f.le_iff_le.mp ht.2⟩
    simp only [Function.comp_apply, OrderIso.symm_apply_apply, Pi.neg_apply, zpow_neg]
    rw [h.apply_eq i s hs]
    field_simp
    ring

end IsDyadicPLWith

namespace IsDyadicPL

variable {f g : ℝ → ℝ}

/-- Being dyadic piecewise linear only depends on the values on `[0, 1]`. -/
theorem congr (h : IsDyadicPL f) (hfg : EqOn f g (Icc 0 1)) : IsDyadicPL g := by
  obtain ⟨n, p, k, h⟩ := h
  exact (h.congr hfg).isDyadicPL

/-- A dyadic piecewise linear map is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn (h : IsDyadicPL f) : StrictMonoOn f (Icc 0 1) := by
  obtain ⟨n, p, k, h⟩ := h
  exact h.strictMonoOn

/-- A dyadic piecewise linear map maps `[0, 1]` onto `[f 0, f 1]`. -/
theorem surjOn (h : IsDyadicPL f) : SurjOn f (Icc 0 1) (Icc (f 0) (f 1)) := by
  obtain ⟨n, p, k, h⟩ := h
  exact h.surjOn

/-- The inverse of a dyadic piecewise linear order automorphism fixing `0` and `1` is dyadic
piecewise linear. -/
theorem symm {f : ℝ ≃o ℝ} (h : IsDyadicPL f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    IsDyadicPL f.symm := by
  obtain ⟨n, p, k, h⟩ := h
  exact (h.symm h0 h1).isDyadicPL

/-- A map that is affine with slope a power of `2` on each gap `[a, b]` between consecutive points
of a finite set `S` containing `0` and `1`, whose points in `[0, 1]` are dyadic, is dyadic piecewise
linear. -/
theorem of_finset (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Icc (0 : ℝ) 1 → x.IsDyadic)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → (∀ x ∈ S, x ∉ Ioo a b) →
      ∃ k : ℤ, ∀ t ∈ Icc a b, f t = f a + (2 : ℝ) ^ k * (t - a)) :
    IsDyadicPL f := by
  obtain ⟨m, d, hd, hdS, hd0, hd1, hgap⟩ :=
    S.finite_toSet.exists_strictMono_fin_consecutive (Finset.mem_coe.2 h0) (Finset.mem_coe.2 h1)
      zero_lt_one
  choose k hk using fun i : Fin (m + 1) ↦
    hf _ (hdS i.castSucc) _ (hdS i.succ) (hd Fin.castSucc_lt_succ) fun x hx hxi ↦
      hgap i hx hxi.1 hxi.2
  exact ⟨m + 1, d, k, hd, hd0, hd1, fun i ↦ hS _ (hdS i)
    ⟨hd0 ▸ hd.monotone (Fin.zero_le i), hd1 ▸ hd.monotone (Fin.le_last i)⟩, hk⟩

/-- The composition `f ∘ g` of dyadic piecewise linear maps is dyadic piecewise linear when `g` is
an order automorphism fixing `0` and `1`. -/
theorem comp {f : ℝ → ℝ} {g : ℝ ≃o ℝ} (hf : IsDyadicPL f) (hg : IsDyadicPL g)
    (hg₀ : g 0 = 0) (hg₁ : g 1 = 1) : IsDyadicPL (f ∘ g) := by
  obtain ⟨n, p, kf, hp⟩ := hf
  obtain ⟨m, q, kg, hq⟩ := hg
  have hqi := hq.symm hg₀ hg₁
  have hsym {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : g.symm x ∈ Icc (0 : ℝ) 1 :=
    ⟨g.le_symm_apply.2 (hg₀.trans_le hx.1), g.symm_apply_le.2 (hx.2.trans hg₁.ge)⟩
  -- The subdivision points: those of `g`, and the preimages under `g` of those of `f`.
  refine of_finset (Finset.univ.image q ∪ Finset.univ.image (fun i ↦ g.symm (p i)))
    (fun x hx _ ↦ ?_)
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, hq.head_eq⟩))
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨Fin.last m, Finset.mem_univ _, hq.last_eq⟩)) ?_
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨j, rfl⟩ | ⟨i, rfl⟩ := hx
    · exact hq.isDyadic j
    · exact hqi.isDyadic_apply (by rw [g.symm_apply_eq.2 hg₀.symm]; exact Real.isDyadic_zero)
        (hp.mem_Icc i) (hp.isDyadic i)
  · intro a ha b hb hab gap
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at gap ha hb
    have ha01 : a ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨j, rfl⟩ | ⟨i, rfl⟩ := ha
      · exact hq.mem_Icc j
      · exact hsym (hp.mem_Icc i)
    have hb01 : b ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨j, rfl⟩ | ⟨i, rfl⟩ := hb
      · exact hq.mem_Icc j
      · exact hsym (hp.mem_Icc i)
    obtain ⟨k', hk'⟩ := hq.exists_zpow_affine ha01.1 hab hb01.2
      fun j ↦ gap _ (Or.inl ⟨j, rfl⟩)
    obtain ⟨k, hk⟩ := hp.exists_zpow_affine (by simpa [hg₀] using g.monotone ha01.1)
      (g.strictMono hab) (by simpa [hg₁] using g.monotone hb01.2)
      fun i hi ↦ gap _ (Or.inr ⟨i, rfl⟩) ⟨g.lt_symm_apply.2 hi.1, g.symm_apply_lt.2 hi.2⟩
    refine ⟨k + k', fun t ht ↦ ?_⟩
    simp only [Function.comp_apply]
    rw [hk (g t) ⟨g.monotone ht.1, g.monotone ht.2⟩, hk' t ht, zpow_add₀ two_ne_zero]
    ring

end IsDyadicPL

/-- The identity is dyadic piecewise linear. -/
theorem isDyadicPL_id : IsDyadicPL id :=
  IsDyadicPLWith.isDyadicPL (n := 1) (p := fun i ↦ (i : ℕ)) (k := 0)
    { strictMono := Nat.strictMono_cast.comp Fin.val_strictMono
      head_eq := by simp
      last_eq := by simp
      isDyadic := fun i ↦ Real.isDyadic_natCast _
      apply_eq := fun _ _ _ ↦ by simp }

/-- **Thompson's group `F`**: the order automorphisms of the real line that are the identity
outside `[0, 1]` and dyadic piecewise linear on `[0, 1]`, i.e. affine with slopes integer powers
of `2` on the intervals of a subdivision of `[0, 1]` at finitely many dyadic points. -/
def ThompsonF : Subgroup (ℝ ≃o ℝ) where
  carrier := {f | (∀ t ∉ Icc (0 : ℝ) 1, f t = t) ∧ IsDyadicPL f}
  mul_mem' {f g} hf hg := by
    refine ⟨fun t ht ↦ by rw [RelIso.mul_apply, hg.1 t ht, hf.1 t ht], ?_⟩
    rw [RelIso.coe_mul]
    exact hf.2.comp hg.2 (OrderIso.apply_eq_self_of_isLeast hg.1 (isLeast_Icc zero_le_one))
      (OrderIso.apply_eq_self_of_isGreatest hg.1 (isGreatest_Icc zero_le_one))
  one_mem' := ⟨fun _ _ ↦ rfl, by rw [RelIso.coe_one]; exact isDyadicPL_id⟩
  inv_mem' {f} hf :=
    ⟨fun t ht ↦ f.injective (by rw [RelIso.apply_inv_self, hf.1 t ht]),
      hf.2.symm (OrderIso.apply_eq_self_of_isLeast hf.1 (isLeast_Icc zero_le_one))
        (OrderIso.apply_eq_self_of_isGreatest hf.1 (isGreatest_Icc zero_le_one))⟩

theorem mem_ThompsonF {f : ℝ ≃o ℝ} :
    f ∈ ThompsonF ↔ (∀ t ∉ Icc (0 : ℝ) 1, f t = t) ∧ IsDyadicPL f :=
  Iff.rfl

namespace ThompsonF

variable (f : ThompsonF)

/-- An element of `F` is the identity outside `[0, 1]`. -/
theorem apply_of_notMem {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) : (f : ℝ ≃o ℝ) t = t :=
  f.property.1 t ht

/-- An element of `F` is dyadic piecewise linear on `[0, 1]`. -/
theorem isDyadicPL : IsDyadicPL (f : ℝ ≃o ℝ) :=
  f.property.2

@[simp]
theorem apply_zero : (f : ℝ ≃o ℝ) 0 = 0 :=
  OrderIso.apply_eq_self_of_isLeast f.property.1 (isLeast_Icc zero_le_one)

@[simp]
theorem apply_one : (f : ℝ ≃o ℝ) 1 = 1 :=
  OrderIso.apply_eq_self_of_isGreatest f.property.1 (isGreatest_Icc zero_le_one)

/-- An element of `F` fixes every point of `(-∞, 0]`. -/
theorem apply_of_nonpos {t : ℝ} (ht : t ≤ 0) : (f : ℝ ≃o ℝ) t = t := by
  rcases ht.lt_or_eq with ht | rfl
  · exact apply_of_notMem f fun h ↦ ht.not_ge h.1
  · exact apply_zero f

/-- An element of `F` fixes every point of `[1, ∞)`. -/
theorem apply_of_one_le {t : ℝ} (ht : 1 ≤ t) : (f : ℝ ≃o ℝ) t = t := by
  rcases ht.lt_or_eq with ht | rfl
  · exact apply_of_notMem f fun h ↦ ht.not_ge h.2
  · exact apply_one f

/-- Near every point `x`, an element of `F` is affine with slope a power of `2` to the right
of `x`. -/
theorem exists_eventually_nhdsGE_apply_eq (x : ℝ) :
    ∃ k : ℤ, ∀ᶠ t in 𝓝[≥] x, (f : ℝ ≃o ℝ) t = (f : ℝ ≃o ℝ) x + (2 : ℝ) ^ k * (t - x) := by
  rcases lt_or_ge x 0 with h0 | h0
  · refine ⟨0, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h0)] with t ht
    simp [apply_of_nonpos f (le_of_lt ht), apply_of_nonpos f h0.le]
  rcases le_or_gt 1 x with h1 | h1
  · refine ⟨0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [apply_of_one_le f (h1.trans ht), apply_of_one_le f h1]
  obtain ⟨n, p, k, hf⟩ := isDyadicPL_iff.1 (isDyadicPL f)
  -- Some open interval around `x` contains no subdivision point other than `x`.
  obtain ⟨N, hN, -, hNp⟩ := (finite_range p).exists_ordConnected_mem_nhds x
  obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
  obtain ⟨k, hk⟩ := hf.exists_zpow_affine h0 (lt_min hxb h1) (min_le_right _ _) fun i hi ↦
    hi.1.ne' (hNp ⟨hab ⟨hax.trans hi.1, hi.2.trans_le (min_le_left _ _)⟩, mem_range_self i⟩)
  exact ⟨k, mem_of_superset (Icc_mem_nhdsGE (lt_min hxb h1)) hk⟩

/-- Near every point `x`, an element of `F` is affine with slope a power of `2` to the left
of `x`. -/
theorem exists_eventually_nhdsLE_apply_eq (x : ℝ) :
    ∃ k : ℤ, ∀ᶠ t in 𝓝[≤] x, (f : ℝ ≃o ℝ) t = (f : ℝ ≃o ℝ) x + (2 : ℝ) ^ k * (t - x) := by
  rcases le_or_gt x 0 with h0 | h0
  · refine ⟨0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [apply_of_nonpos f (le_trans ht h0), apply_of_nonpos f h0]
  rcases lt_or_ge 1 x with h1 | h1
  · refine ⟨0, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1)] with t ht
    simp [apply_of_one_le f (le_of_lt ht), apply_of_one_le f h1.le]
  obtain ⟨n, p, k, hf⟩ := isDyadicPL_iff.1 (isDyadicPL f)
  -- Some open interval around `x` contains no subdivision point other than `x`.
  obtain ⟨N, hN, -, hNp⟩ := (finite_range p).exists_ordConnected_mem_nhds x
  obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
  have hlt := max_lt hax h0
  obtain ⟨k, hk⟩ := hf.exists_zpow_affine (le_max_right a 0) hlt h1 fun i hi ↦
    hi.2.ne (hNp ⟨hab ⟨(le_max_left _ _).trans_lt hi.1, hi.2.trans hxb⟩, mem_range_self i⟩)
  refine ⟨k, mem_of_superset (Icc_mem_nhdsLE hlt) fun t ht ↦ ?_⟩
  rw [mem_ofPred_eq, hk t ht, hk x (right_mem_Icc.2 hlt.le)]
  ring

@[simp]
theorem zero_le_apply_iff {t : ℝ} : 0 ≤ (f : ℝ ≃o ℝ) t ↔ 0 ≤ t := by
  conv_lhs => rw [← apply_zero f]
  exact (f : ℝ ≃o ℝ).le_iff_le

@[simp]
theorem apply_le_one_iff {t : ℝ} : (f : ℝ ≃o ℝ) t ≤ 1 ↔ t ≤ 1 := by
  conv_lhs => rw [← apply_one f]
  exact (f : ℝ ≃o ℝ).le_iff_le

/-- An element of `F` maps `[0, 1]` onto itself. -/
theorem image_Icc : (f : ℝ ≃o ℝ) '' Icc 0 1 = Icc 0 1 := by
  rw [OrderIso.image_Icc, apply_zero, apply_one]

theorem apply_mem_Icc_iff {t : ℝ} : (f : ℝ ≃o ℝ) t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
  simp

/-- An element of `F` maps dyadic numbers exactly to dyadic numbers. -/
@[simp]
theorem isDyadic_apply_iff {t : ℝ} : ((f : ℝ ≃o ℝ) t).IsDyadic ↔ t.IsDyadic := by
  have key (g : ThompsonF) {s : ℝ} (hs : s.IsDyadic) : ((g : ℝ ≃o ℝ) s).IsDyadic := by
    by_cases h : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨n, p, k, hg⟩ := isDyadicPL g
      exact hg.isDyadic_apply (by simp) h hs
    · rwa [apply_of_notMem g h]
  refine ⟨fun h ↦ ?_, key f⟩
  simpa using key f⁻¹ h

/-- Two elements of `F` that agree on `[0, 1]` are equal. -/
@[ext]
theorem ext {f g : ThompsonF} (h : ∀ t ∈ Icc (0 : ℝ) 1, (f : ℝ ≃o ℝ) t = (g : ℝ ≃o ℝ) t) :
    f = g := by
  refine Subtype.ext (OrderIso.ext (funext fun t ↦ ?_))
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact h t ht
  · rw [apply_of_notMem f ht, apply_of_notMem g ht]

private theorem strictMono_piecewise {g : ℝ → ℝ} (hg : IsDyadicPL g) (h0 : g 0 = 0)
    (h1 : g 1 = 1) : StrictMono ((Icc (0 : ℝ) 1).piecewise g id) := by
  have hmaps : MapsTo g (Icc 0 1) (Icc 0 1) := by
    simpa [h0, h1] using hg.strictMonoOn.monotoneOn.mapsTo_Icc
  intro s t hst
  by_cases hs : s ∈ Icc (0 : ℝ) 1 <;> by_cases ht : t ∈ Icc (0 : ℝ) 1 <;>
    simp only [piecewise_eq_of_mem, piecewise_eq_of_notMem, hs, ht, not_false_eq_true, id]
  · exact hg.strictMonoOn hs ht hst
  · have : 1 < t := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with ht | ht
      · linarith [hs.1]
      · exact ht
    linarith [(hmaps hs).2]
  · have : s < 0 := by
      simp only [mem_Icc, not_and_or, not_le] at hs
      rcases hs with hs | hs
      · exact hs
      · linarith [ht.2]
    linarith [(hmaps ht).1]
  · exact hst

private theorem surjective_piecewise {g : ℝ → ℝ} (hg : IsDyadicPL g) (h0 : g 0 = 0)
    (h1 : g 1 = 1) : Function.Surjective ((Icc (0 : ℝ) 1).piecewise g id) := by
  intro y
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · obtain ⟨t, ht, rfl⟩ := hg.surjOn (by rwa [h0, h1])
    exact ⟨t, piecewise_eq_of_mem _ _ _ ht⟩
  · exact ⟨y, piecewise_eq_of_notMem _ _ _ hy⟩

/-- The element of `F` that agrees on `[0, 1]` with a dyadic piecewise linear map `g` fixing `0`
and `1`. -/
def ofIsDyadicPL (g : ℝ → ℝ) (hg : IsDyadicPL g) (h0 : g 0 = 0) (h1 : g 1 = 1) : ThompsonF :=
  ⟨StrictMono.orderIsoOfSurjective ((Icc (0 : ℝ) 1).piecewise g id) (strictMono_piecewise hg h0 h1)
      (surjective_piecewise hg h0 h1),
    fun _ ht ↦ by rw [StrictMono.coe_orderIsoOfSurjective, piecewise_eq_of_notMem _ _ _ ht, id_eq],
    hg.congr fun _ ht ↦ by rw [StrictMono.coe_orderIsoOfSurjective, piecewise_eq_of_mem _ _ _ ht]⟩

private theorem coe_ofIsDyadicPL {g : ℝ → ℝ} (hg : IsDyadicPL g) (h0 : g 0 = 0) (h1 : g 1 = 1) :
    ⇑(ofIsDyadicPL g hg h0 h1 : ℝ ≃o ℝ) = (Icc (0 : ℝ) 1).piecewise g id := by
  rw [ofIsDyadicPL, StrictMono.coe_orderIsoOfSurjective]

@[simp]
theorem ofIsDyadicPL_apply_of_mem {g : ℝ → ℝ} (hg : IsDyadicPL g) (h0 : g 0 = 0) (h1 : g 1 = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (ofIsDyadicPL g hg h0 h1 : ℝ ≃o ℝ) t = g t := by
  rw [coe_ofIsDyadicPL, piecewise_eq_of_mem _ _ _ ht]

@[simp]
theorem ofIsDyadicPL_apply_of_notMem {g : ℝ → ℝ} (hg : IsDyadicPL g) (h0 : g 0 = 0)
    (h1 : g 1 = 1) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) : (ofIsDyadicPL g hg h0 h1 : ℝ ≃o ℝ) t = t := by
  rw [coe_ofIsDyadicPL, piecewise_eq_of_notMem _ _ _ ht, id_eq]

/-- Restriction to the unit interval, as a homomorphism from `F` to the group of homeomorphisms of
`[0, 1]`. -/
def restrictUnitInterval : ThompsonF →* (unitInterval ≃ₜ unitInterval) where
  toFun f := (f : ℝ ≃o ℝ).toHomeomorph.subtype fun _ ↦ by
    rw [OrderIso.coe_toHomeomorph, apply_mem_Icc_iff]
  map_one' := by ext; simp
  map_mul' f g := by ext; simp

@[simp]
theorem coe_restrictUnitInterval_apply (t : unitInterval) :
    (restrictUnitInterval f t : ℝ) = (f : ℝ ≃o ℝ) t := by
  simp [restrictUnitInterval]

/-- Restriction to `[0, 1]` is injective. -/
theorem restrictUnitInterval_injective : Function.Injective restrictUnitInterval := by
  intro f g h
  ext t ht
  simpa using congrArg (fun φ : unitInterval ≃ₜ unitInterval ↦ (φ ⟨t, ht⟩ : ℝ)) h

/-- The range of the restriction to `[0, 1]` consists of the homeomorphisms of `[0, 1]` that are
dyadic piecewise linear. Such a homeomorphism is strictly increasing, so it fixes `0` and `1`. -/
theorem mem_range_restrictUnitInterval_iff {h : unitInterval ≃ₜ unitInterval} :
    h ∈ restrictUnitInterval.range ↔
      IsDyadicPL (IccExtend zero_le_one fun t : unitInterval ↦ (h t : ℝ)) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact (isDyadicPL f).congr fun t ht ↦ by simp [IccExtend_of_mem _ _ ht]
  · intro hg
    set g := IccExtend zero_le_one fun t : unitInterval ↦ (h t : ℝ)
    have hg' (t : unitInterval) : g t = h t := IccExtend_val _ _ t
    -- `g` is increasing on `[0, 1]` and `h` is onto, so `h` fixes `0` and `1`.
    have h0 : g 0 = 0 := by
      obtain ⟨s, hs⟩ := h.surjective 0
      refine le_antisymm ?_ ((hg' 0).trans_ge (h 0).property.1)
      have := hg.strictMonoOn.monotoneOn (left_mem_Icc.2 zero_le_one) s.property s.property.1
      rwa [hg' s, hs] at this
    have h1 : g 1 = 1 := by
      obtain ⟨s, hs⟩ := h.surjective 1
      refine le_antisymm ((hg' 1).trans_le (h 1).property.2) ?_
      have := hg.strictMonoOn.monotoneOn s.property (right_mem_Icc.2 zero_le_one) s.property.2
      rwa [hg' s, hs] at this
    refine ⟨ofIsDyadicPL g hg h0 h1, ?_⟩
    ext t
    simp [ofIsDyadicPL_apply_of_mem hg h0 h1 t.property, hg']

end ThompsonF

end TauCeti
