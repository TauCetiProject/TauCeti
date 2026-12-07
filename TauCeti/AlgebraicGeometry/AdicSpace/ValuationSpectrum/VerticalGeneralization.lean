/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Basic
public import TauCeti.RingTheory.Valuation.Coarsen
public import Mathlib.RingTheory.Valuation.RankOne

import Mathlib.GroupTheory.ArchimedeanDensely

/-!
# Vertical generizations: chains, rank at most one, and lifting along ring maps

A point `x` of `Spv A` is a *vertical generization* of `x₀` when `x ⤳ x₀` and both have the same
support. Every comparison `x₀(f) ≤ x₀(g)` then holds at `x`
(`TauCeti.ValuationSpectrum.valuation_le_of_specializes_of_supp_eq`), so `x` coarsens the order
of `x₀`. Two vertical generizations of the same point are comparable
(`TauCeti.ValuationSpectrum.specializes_or_specializes_of_supp_eq`): if each saw a strict
inequality the other does not, multiplying the two comparisons would contradict the total order
of `x₀`. The trivial valuation of the support is always a vertical generization
(`TauCeti.ValuationSpectrum.trivialSection_suppFun_specializes`), and a point of rank at most one
has no nontrivial vertical generization other than itself
(`TauCeti.ValuationSpectrum.eq_of_specializes_of_isRankLeOne`), by the archimedean property of
its value group. So a point has at most one nontrivial vertical generization of rank at most one.
These are the facts behind Gleason's olivine spectrum, whose points pair a point of an adic
spectrum with a vertical generization of rank at most one.

The file also shows that vertical generizations lift along every ring map `φ : A →+* B`: if
`x₀` is the pullback of `y ∈ Spv B` and `x` is a vertical generization of `x₀`, then some
generization of `y` pulls back to `x`
(`TauCeti.ValuationSpectrum.exists_specializes_comap_eq`). No finiteness or integrality of `φ`
is needed.

The lift is a coarsening. Write `w` for a valuation representing `y`, with values in `Δ₀`. The
quotients `w(φ c) / w(φ d)` with `x(c) = x(d) ≠ 0` and `w(φ c) ≥ w(φ d)` form a multiplicatively
closed set of units of `Δ₀`; let `H` be the convex subgroup it generates. Coarsening `w` by `H`
gives a generization of `y` (`TauCeti.ValuationSpectrum.ofValuation_coarsenByUnits_specializes`),
and it pulls back to `x` (`TauCeti.ValuationSpectrum.comap_ofValuation_coarsenByUnits_eq`). The
key point is that an element of `H` is bounded by one of the generating quotients, and a bound by
such a quotient between values of elements of `A` is seen by `x`.

## Main results

* `TauCeti.ValuationSpectrum.specializes_or_specializes_of_supp_eq`: the vertical generizations of
  a point form a chain.
* `TauCeti.ValuationSpectrum.eq_of_specializes_of_isRankLeOne`: a nontrivial vertical
  generization of a point of rank at most one is the point itself.
* `TauCeti.ValuationSpectrum.isRankLeOne_ofValuation`,
  `TauCeti.ValuationSpectrum.isRankLeOne_comap`: archimedean valuations and pullbacks of points
  of rank at most one have rank at most one.
* `TauCeti.ValuationSpectrum.ofValuation_coarsenByUnits_specializes`: a coarsening of a valuation
  is a generization of it.
* `TauCeti.ValuationSpectrum.ofValuation_valuation_specializes_of_le`: for valuation subrings
  `W ⊆ O` of a field, the point of `O` is a generization of the point of `W`.
* `TauCeti.ValuationSpectrum.ofValuation_valuation_specializes_iff`: conversely, over a field
  this is the only way one such point specializes to another.
* `TauCeti.ValuationSpectrum.comap_ofValuation_coarsenByUnits_eq`: a vertical generization of the
  pullback of `ofValuation w` is the pullback of a coarsening of `w`.
* `TauCeti.ValuationSpectrum.exists_specializes_comap_eq`: vertical generizations lift along ring
  maps.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Chapter 4, for vertical
  generizations as coarsenings by convex subgroups.
* I. Gleason, *Specialization maps for Scholze's category of diamonds*, arXiv:2012.05483, §2.1,
  for vertical generizations of rank at most one.
-/

public section

namespace TauCeti.ValuationSpectrum

open Valuation

variable {A B : Type*} [CommRing A] [CommRing B]
  {Δ₀ : Type*} [LinearOrderedCommGroupWithZero Δ₀]

/-- **A coarsening is a generization.** Coarsening a valuation `w` by a convex subgroup of the
units of its value monoid gives a point of `Spv B` that specializes to `ofValuation w`. -/
theorem ofValuation_coarsenByUnits_specializes (w : Valuation B Δ₀) (H : ConvexSubgroup Δ₀ˣ) :
    ofValuation (w.coarsenByUnits H) ⤳ ofValuation w := by
  refine specializes_of_forall_mem_basicOpen fun f s hfs ↦ ?_
  rw [mem_basicOpen_iff, vle_ofValuation, vle_ofValuation, map_zero, nonpos_iff_eq_zero] at hfs ⊢
  rw [coarsenByUnits_apply, coarsenByUnits_apply, map_eq_zero]
  exact ⟨coarsenMapOfValueGroup_monotone H hfs.1, hfs.2⟩

/-- **A larger valuation subring is a generization.** For valuation subrings `W ⊆ O` of a field
`K`, the point of `Spv K` given by `O` specializes to the point given by `W`. -/
theorem ofValuation_valuation_specializes_of_le {K : Type*} [Field K] {O W : ValuationSubring K}
    (h : W ≤ O) : ofValuation O.valuation ⤳ ofValuation W.valuation := by
  refine specializes_of_forall_mem_basicOpen fun f s hfs ↦ ?_
  rw [mem_basicOpen_iff, vle_ofValuation, vle_ofValuation, map_zero, nonpos_iff_eq_zero] at hfs ⊢
  rw [← W.mapOfLE_valuation_apply O h, ← W.mapOfLE_valuation_apply O h, map_eq_zero]
  exact ⟨W.monotone_mapOfLE O h hfs.1, hfs.2⟩

/-- **Specialization of points of a field is reverse inclusion of valuation subrings.** For
valuation subrings `O` and `W` of a field `K`, the point of `Spv K` given by `O` specializes to the
point given by `W` exactly when `W ⊆ O`: an element `a ∈ W` puts the point of `W` in the basic open
`{v(a) ≤ v(1) ≠ 0}`, which then contains the point of `O`. -/
theorem ofValuation_valuation_specializes_iff {K : Type*} [Field K] {O W : ValuationSubring K} :
    ofValuation O.valuation ⤳ ofValuation W.valuation ↔ W ≤ O := by
  refine ⟨fun h a ha ↦ ?_, ofValuation_valuation_specializes_of_le⟩
  have hle := vle_of_specializes h (f := a) (s := 1)
    (by rw [vle_ofValuation, map_one, W.valuation_le_one_iff]; exact ha)
    (by simp)
  rwa [vle_ofValuation, map_one, O.valuation_le_one_iff] at hle

/-! ### The vertical generizations of a single point -/

section Chain

variable {v a a' : Spv A}

/-- **A vertical generization coarsens the order.** If `a` is a vertical generization of `v`,
that is `a ⤳ v` with the same support, then every comparison `v(f) ≤ v(g)` holds at `a`. -/
theorem valuation_le_of_specializes_of_supp_eq (h : a ⤳ v) (hsupp : a.supp = v.supp) {f g : A}
    (hfg : v.valuation f ≤ v.valuation g) : a.valuation f ≤ a.valuation g := by
  rcases eq_or_ne (v.valuation g) 0 with hg | hg
  · -- `g`, hence `f`, lies in the common support
    rw [(valuation_eq_zero_iff_of_supp_eq hsupp f).mpr (nonpos_iff_eq_zero.mp (hg ▸ hfg))]
    exact zero_le
  · rw [valuation_le_iff] at hfg ⊢
    refine vle_of_specializes h hfg fun hg0 ↦ hg ?_
    rw [← mem_supp_iff_valuation_eq_zero, mem_supp_iff]
    exact hg0

/-- **The vertical generizations of a point form a chain.** Two vertical generizations `a` and
`a'` of the same point `v` are comparable for specialization. -/
theorem specializes_or_specializes_of_supp_eq (ha : a ⤳ v) (ha' : a' ⤳ v)
    (hsupp : a.supp = v.supp) (hsupp' : a'.supp = v.supp) : a ⤳ a' ∨ a' ⤳ a := by
  by_contra! h
  -- each failure of specialization is witnessed by a basic open
  have hwit {b b' : Spv A} (hb : b.supp = v.supp) (hb' : b'.supp = v.supp) (hbb' : ¬ b ⤳ b') :
      ∃ f s : A, b'.valuation f ≤ b'.valuation s ∧ b'.valuation s ≠ 0 ∧
        b.valuation s < b.valuation f := by
    contrapose! hbb'
    refine specializes_of_forall_mem_basicOpen fun f s hfs ↦ ?_
    rw [mem_basicOpen_iff_valuation] at hfs ⊢
    refine ⟨hbb' f s hfs.1 hfs.2, ?_⟩
    rw [Ne, valuation_eq_zero_iff_of_supp_eq (hb.trans hb'.symm)]
    exact hfs.2
  obtain ⟨f, s, hfs, hs, hsf⟩ := hwit hsupp hsupp' h.1
  obtain ⟨f', s', hfs', hs', hsf'⟩ := hwit hsupp' hsupp h.2
  -- compare `v(f s')` and `v(f' s)`: either comparison contradicts one of the two witnesses
  rcases le_total (v.valuation (f * s')) (v.valuation (f' * s)) with hv | hv
  · have hle := valuation_le_of_specializes_of_supp_eq ha hsupp hv
    rw [map_mul, map_mul] at hle
    have : a.valuation f * a.valuation s' ≤ a.valuation s * a.valuation s' :=
      hle.trans (by rw [mul_comm (a.valuation s)]; exact mul_le_mul_left hfs' _)
    exact hsf.not_ge (le_of_mul_le_mul_right this (pos_iff_ne_zero.mpr hs'))
  · have hle := valuation_le_of_specializes_of_supp_eq ha' hsupp' hv
    rw [map_mul, map_mul] at hle
    have : a'.valuation f' * a'.valuation s ≤ a'.valuation s' * a'.valuation s :=
      hle.trans (by rw [mul_comm (a'.valuation s')]; exact mul_le_mul_left hfs _)
    exact hsf'.not_ge (le_of_mul_le_mul_right this (pos_iff_ne_zero.mpr hs))

/-- **The trivial valuation of the support is a vertical generization.** Every point `v` of
`Spv A` specializes from the trivial valuation with the same support. -/
theorem trivialSection_suppFun_specializes (v : Spv A) : trivialSection (suppFun v) ⤳ v := by
  refine specializes_of_forall_mem_basicOpen fun f s hfs ↦ ?_
  rw [mem_basicOpen_iff] at hfs ⊢
  have hs : s ∉ (suppFun v).asIdeal := by
    rw [suppFun_asIdeal, mem_supp_iff]
    exact hfs.2
  exact ⟨(trivialSection_vle_iff _ f s).mpr (Or.inr hs),
    fun h ↦ hs (by simpa using (trivialSection_vle_iff _ s 0).mp h)⟩

/-- **A point of rank at most one has no vertical generizations but itself and the trivial
one.** If `a` is a vertical generization of a point `v` of rank at most one and `a` is not a
trivial valuation, then `a = v`. -/
theorem eq_of_specializes_of_isRankLeOne (h : a ⤳ v) (hsupp : a.supp = v.supp)
    (hv : @ValuativeRel.IsRankLeOne A _ v.toValuativeRel) (ha : a ∉ Set.range trivialSection) :
    a = v := by
  let := v.toValuativeRel
  refine ext' fun f g ↦ ⟨fun hfg ↦ ?_, fun hfg ↦ ?_⟩
  swap
  · rw [← valuation_le_iff] at hfg ⊢
    exact valuation_le_of_specializes_of_supp_eq h hsupp hfg
  -- suppose `a(f) ≤ a(g)` but `v(g) < v(f)`
  rw [← valuation_le_iff] at hfg ⊢
  by_contra! hgf
  have hzero := valuation_eq_zero_iff_of_supp_eq hsupp
  have hf : v.valuation f ≠ 0 := (zero_le.trans_lt hgf).ne'
  have hg : a.valuation g ≠ 0 := fun hg ↦ hf ((hzero f).mp (nonpos_iff_eq_zero.mp (hg ▸ hfg)))
  -- the nontrivial point `a` separates two elements `x`, `y` outside the support
  obtain ⟨x, y, hx, hxy⟩ : ∃ x y : A, a.valuation x ≠ 0 ∧ a.valuation x < a.valuation y := by
    rw [mem_range_trivialSection_iff] at ha
    push Not at ha
    obtain ⟨t, ht0, ht1⟩ := ha
    rw [← valuation_le_iff, map_zero, nonpos_iff_eq_zero] at ht0
    rw [← valuation_le_iff, ← valuation_le_iff, map_one] at ht1
    rcases le_total 1 (a.valuation t) with h1 | h1
    · exact ⟨1, t, by simp, by rw [map_one]; exact lt_of_le_of_ne h1 fun h ↦ (ht1 h1) h.ge⟩
    · exact ⟨t, 1, ht0, by rw [map_one]; exact lt_of_le_of_ne h1 fun h ↦ ht1 h.ge h1⟩
  have hvx : v.valuation x ≠ 0 := fun h0 ↦ hx ((hzero x).mpr h0)
  have hvy : v.valuation y ≠ 0 := fun h0 ↦ (zero_le.trans_lt hxy).ne' ((hzero y).mpr h0)
  -- the value group of `v` is archimedean: `(v(g) / v(f))ⁿ < v(x) / v(y)` for some `n`
  obtain ⟨n, hn⟩ := exists_pow_lt₀ ((div_lt_one₀ (pos_iff_ne_zero.mpr hf)).mpr hgf)
    (Units.mk0 (v.valuation x / v.valuation y) (div_ne_zero hvx hvy))
  rw [Units.val_mk0, div_pow, div_lt_div_iff₀ (pow_pos (pos_iff_ne_zero.mpr hf) n)
    (pos_iff_ne_zero.mpr hvy)] at hn
  -- so `v(gⁿ y) ≤ v(x fⁿ)`, which `a` inherits; with `a(f) ≤ a(g)` this gives `a(y) ≤ a(x)`
  have hle := valuation_le_of_specializes_of_supp_eq h hsupp
    (f := g ^ n * y) (g := x * f ^ n) (by rw [map_mul, map_mul, map_pow, map_pow]; exact hn.le)
  rw [map_mul, map_mul, map_pow, map_pow] at hle
  have hle' : a.valuation g ^ n * a.valuation y ≤ a.valuation g ^ n * a.valuation x := by
    rw [mul_comm _ (a.valuation x)]
    exact hle.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le hfg n) _)
  exact hxy.not_ge (le_of_mul_le_mul_left hle' (pow_pos (pos_iff_ne_zero.mpr hg) n))

end Chain

/-- The set of units generating the convex subgroup by which `w` is coarsened: the quotients
`w(φ c) / w(φ d) ≥ 1` with `x(c) = x(d) ≠ 0`. -/
private def liftSet (φ : A →+* B) (w : Valuation B Δ₀) (x : Spv A) : Set Δ₀ˣ :=
  {σ | 1 ≤ σ ∧ ∃ c d : A, x.valuation c = x.valuation d ∧ x.valuation d ≠ 0 ∧
    (σ : Δ₀) * w (φ d) = w (φ c)}

variable {φ : A →+* B} {w : Valuation B Δ₀} {x : Spv A}

/-- On a vertical generization `x` of the pullback of `w`, the supports agree: `x(a) = 0` iff
`w(φ a) = 0`. -/
private theorem valuation_eq_zero_iff_of_supp_eq_comap
    (hsupp : x.supp = (comap φ (ofValuation w)).supp) (a : A) :
    x.valuation a = 0 ↔ w (φ a) = 0 := by
  rw [← mem_supp_iff_valuation_eq_zero, hsupp, supp_comap, supp_ofValuation, Ideal.mem_comap,
    Valuation.mem_supp_iff]

/-- On a vertical generization `x` of the pullback of `w`, comparisons of `w` at images of
elements of `A` hold at `x`. -/
private theorem valuation_le_of_le (hx : x ⤳ comap φ (ofValuation w))
    (hsupp : x.supp = (comap φ (ofValuation w)).supp) {a b : A} (hab : w (φ a) ≤ w (φ b)) :
    x.valuation a ≤ x.valuation b :=
  valuation_le_of_specializes_of_supp_eq hx hsupp
    (by rwa [valuation_le_iff, comap_vle, vle_ofValuation])

private theorem one_mem_liftSet : (1 : Δ₀ˣ) ∈ liftSet φ w x :=
  ⟨le_rfl, 1, 1, rfl, by simp, by simp⟩

private theorem mul_mem_liftSet {σ τ : Δ₀ˣ} (hσ : σ ∈ liftSet φ w x) (hτ : τ ∈ liftSet φ w x) :
    σ * τ ∈ liftSet φ w x := by
  obtain ⟨hσ1, c, d, hcd, hd, hσ⟩ := hσ
  obtain ⟨hτ1, c', d', hcd', hd', hτ⟩ := hτ
  refine ⟨one_le_mul hσ1 hτ1, c * c', d * d', by simp [hcd, hcd'], by simp [hd, hd'], ?_⟩
  rw [map_mul, map_mul, Units.val_mul, map_mul, map_mul, ← hσ, ← hτ, mul_mul_mul_comm]

/-- An element of the convex subgroup generated by `liftSet` that is a quotient of values of
images of elements of `A` is seen by `x`. -/
private theorem valuation_le_of_mem_closure (hx : x ⤳ comap φ (ofValuation w))
    (hsupp : x.supp = (comap φ (ofValuation w)).supp) {a b : A} (ha : w (φ a) ≠ 0)
    (hb : w (φ b) ≠ 0)
    (hmem : (Units.mk0 _ hb)⁻¹ * Units.mk0 _ ha ∈ ConvexSubgroup.closure (liftSet φ w x)) :
    x.valuation a ≤ x.valuation b := by
  rw [ConvexSubgroup.mem_closure_of_nonempty_of_mul_mem_of_one_le ⟨1, one_mem_liftSet⟩
    (fun _ hσ _ hτ ↦ mul_mem_liftSet hσ hτ) (fun _ hσ ↦ hσ.1)] at hmem
  obtain ⟨σ, ⟨-, c, d, hcd, hd, hσ⟩, -, hle⟩ := hmem
  -- `w(φ a) ≤ σ w(φ b)`, so `w(φ (a d)) ≤ w(φ (b c))`
  rw [inv_mul_le_iff_le_mul, ← Units.val_le_val, Units.val_mul, Units.val_mk0,
    Units.val_mk0] at hle
  have hwd : w (φ (a * d)) ≤ w (φ (b * c)) := by
    rw [map_mul, map_mul, map_mul, map_mul, ← hσ, ← mul_assoc]
    exact mul_le_mul_left hle _
  have hxd := valuation_le_of_le hx hsupp hwd
  rw [map_mul, map_mul, hcd] at hxd
  exact le_of_mul_le_mul_right hxd (pos_iff_ne_zero.mpr hd)

/-- **Vertical generizations are pullbacks of coarsenings.** Let `x` be a vertical generization of
the pullback along `φ` of the point of `Spv B` defined by a valuation `w`: `x` specializes to it
and has the same support. Then `x` is the pullback of the coarsening of `w` by a convex subgroup
of the units of the value monoid of `w`. -/
theorem comap_ofValuation_coarsenByUnits_eq (hx : x ⤳ comap φ (ofValuation w))
    (hsupp : x.supp = (comap φ (ofValuation w)).supp) :
    ∃ H : ConvexSubgroup Δ₀ˣ, comap φ (ofValuation (w.coarsenByUnits H)) = x := by
  refine ⟨ConvexSubgroup.closure (liftSet φ w x), ext' fun a b ↦ ?_⟩
  rw [comap_vle, vle_ofValuation, coarsenByUnits_apply, coarsenByUnits_apply,
    ← valuation_le_iff]
  have hzero := valuation_eq_zero_iff_of_supp_eq_comap hsupp
  rcases eq_or_ne (w (φ a)) 0 with ha | ha
  · rw [ha, (hzero a).mpr ha, map_zero]
    exact iff_of_true zero_le zero_le
  rcases eq_or_ne (w (φ b)) 0 with hb | hb
  · rw [hb, (hzero b).mpr hb, map_zero, nonpos_iff_eq_zero, nonpos_iff_eq_zero, map_eq_zero, hzero]
  rw [coarsenMapOfValueGroup_le_iff _ ha hb]
  refine ⟨fun h ↦ h.elim (fun h ↦ valuation_le_of_le hx hsupp h)
    (valuation_le_of_mem_closure hx hsupp ha hb), fun h ↦ ?_⟩
  refine (le_or_gt (w (φ a)) (w (φ b))).imp id fun hlt ↦ ConvexSubgroup.subset_closure _ ?_
  -- `w(φ b) < w(φ a)` forces `x(a) = x(b)`, so the quotient is a generator
  refine ⟨?_, a, b, le_antisymm h (valuation_le_of_le hx hsupp hlt.le), mt (hzero b).mp hb, ?_⟩
  · rw [le_inv_mul_iff_mul_le, mul_one, ← Units.val_le_val, Units.val_mk0, Units.val_mk0]
    exact hlt.le
  · simp [mul_right_comm _ (w (φ a)), hb]

/-- **Vertical generizations lift along ring maps.** If `x ∈ Spv A` specializes to the pullback
of `y ∈ Spv B` along `φ` and has the same support, then some generization of `y` pulls back to
`x`. -/
theorem exists_specializes_comap_eq {y : Spv B} (hx : x ⤳ comap φ y)
    (hsupp : x.supp = (comap φ y).supp) : ∃ y' : Spv B, y' ⤳ y ∧ comap φ y' = x := by
  rw [← ofValuation_valuation y] at hx hsupp ⊢
  obtain ⟨H, hH⟩ := comap_ofValuation_coarsenByUnits_eq hx hsupp
  exact ⟨_, ofValuation_coarsenByUnits_specializes _ H, hH⟩

/-- **Archimedean valuations have rank at most one.** The point of `Spv A` given by a valuation
with values in a `MulArchimedean` group with zero has rank at most one. -/
theorem isRankLeOne_ofValuation {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [MulArchimedean Γ₀] (w : Valuation A Γ₀) :
    @ValuativeRel.IsRankLeOne A _ (ofValuation w).toValuativeRel :=
  letI := (ofValuation w).toValuativeRel
  haveI : w.Compatible := ⟨fun f g ↦ vle_ofValuation w f g⟩
  ValuativeRel.IsRankLeOne.of_compatible_mulArchimedean w

/-- **Pullbacks of points of rank at most one have rank at most one.** The value group of
`comap φ v` embeds into that of `v`. -/
theorem isRankLeOne_comap (φ : A →+* B) {v : Spv B}
    (hv : @ValuativeRel.IsRankLeOne B _ v.toValuativeRel) :
    @ValuativeRel.IsRankLeOne A _ (comap φ v).toValuativeRel :=
  letI := v.toValuativeRel
  letI := (comap φ v).toValuativeRel
  haveI : (v.valuation.comap φ).Compatible :=
    ⟨fun f g ↦ by rw [Valuation.comap_apply, Valuation.comap_apply, valuation_le_iff, ← comap_vle]⟩
  ValuativeRel.IsRankLeOne.of_compatible_mulArchimedean (v.valuation.comap φ)

/-- **Trivial valuations have rank at most one.** -/
theorem isRankLeOne_trivialSection (p : PrimeSpectrum A) :
    @ValuativeRel.IsRankLeOne A _ (trivialSection p).toValuativeRel := by
  rw [trivialSection_eq_ofValuation]
  exact isRankLeOne_ofValuation _

end TauCeti.ValuationSpectrum
