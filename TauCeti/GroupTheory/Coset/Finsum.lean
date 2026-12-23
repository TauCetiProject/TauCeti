/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Sums over a set parametrised by the cosets of a subgroup

Let `M` be a group, `L ≤ M` a subgroup and `r : M → X` a map whose fibres are the left cosets of
`L`, so that `r` parametrises its image by `M ⧸ L`. For a function `F` on `X`:

* if translation by some `a ∈ M` multiplies `F ∘ r` by a constant `c ≠ 1`, then `F` has sum zero
  over the image of `r` (`QuotientGroup.finsum_mem_range_eq_zero_of_translate`): the translation
  permutes `M ⧸ L`;
* if `M` is a topological group, `L` is open and every point of the image where `F` does not
  vanish comes from a compact set, there are finitely many such points
  (`QuotientGroup.finite_range_inter_support`): a compact set meets finitely many cosets of an
  open subgroup.

## Main results

* `QuotientGroup.finsum_mem_range_eq_zero_of_translate`
* `QuotientGroup.finite_range_inter_support`

## Provenance

Adapted from `New.Variety.finsum_mem_range_eq_zero_of_translate` and
`New.Variety.finite_range_inter_support` in `src/Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean`
of the community repository `https://github.com/leanprover-community/riemann-hypothesis` at commit
`bc0e48a9c6` (Apache 2.0), which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026
Anthropic, PBC. The values lie in any domain in place of `ℂ`.
-/

public section

open Function Set MulAction

namespace QuotientGroup

variable {M X : Type*} [Group M] {L : Subgroup M} {r : M → X}

/-- The descent of `r : M → X` to the left cosets `M ⧸ L` when its fibres are the cosets of `L`. -/
private noncomputable abbrev liftCoset (hr : ∀ m m' : M, r m = r m' ↔ m⁻¹ * m' ∈ L) : M ⧸ L → X :=
  Quotient.lift r fun m m' h ↦ (hr m m').2 (leftRel_apply.1 h)

/-- The descent of `r` has the same range as `r`. -/
private theorem range_liftCoset (hr : ∀ m m' : M, r m = r m' ↔ m⁻¹ * m' ∈ L) :
    range (liftCoset hr) = range r :=
  (mk_surjective.range_comp (liftCoset hr)).symm

/-- **Sums that a translation multiplies by a constant `c ≠ 1` vanish.** Let the fibres of `r` be
the cosets of `L`. If translation by `a` multiplies `F ∘ r` by a constant `c ≠ 1`, the sum of `F`
over the image of `r` is zero. -/
theorem finsum_mem_range_eq_zero_of_translate {R : Type*} [Ring R] [IsDomain R] {F : X → R}
    (hr : ∀ m m' : M, r m = r m' ↔ m⁻¹ * m' ∈ L) {a : M} {c : R} (hc : c ≠ 1)
    (h_translate : ∀ m : M, F (r (a * m)) = c * F (r m)) :
    ∑ᶠ p ∈ range r, F p = 0 := by
  have h_inj : Injective (liftCoset hr) :=
    Quotient.ind₂ fun m m' h ↦ QuotientGroup.eq.2 ((hr m m').1 h)
  -- translation by `a` permutes the cosets and multiplies the sum by `c`
  have h_sum : c * ∑ᶠ q : M ⧸ L, F (liftCoset hr q) = ∑ᶠ q : M ⧸ L, F (liftCoset hr q) := by
    rw [mul_finsum]
    exact finsum_eq_of_bijective (MulAction.toPerm a) (MulAction.toPerm a).bijective
      (Quotient.ind fun m ↦ (h_translate m).symm)
  rw [← range_liftCoset hr, finsum_mem_range h_inj]
  exact eq_zero_of_mul_eq_self_left hc h_sum

/-- **Finitely many points of a parametrised set come from a compact set.** Let the fibres of `r`
be the cosets of an open subgroup `L`. If every point of the image of `r` where `F` is not zero
comes from a compact set `C`, there are finitely many such points. -/
theorem finite_range_inter_support [TopologicalSpace M] [IsTopologicalGroup M] {R : Type*} [Zero R]
    {F : X → R} (hL : IsOpen (L : Set M)) (hr : ∀ m m' : M, r m = r m' ↔ m⁻¹ * m' ∈ L)
    {C : Set M} (hC : IsCompact C) (h_supp : ∀ m : M, F (r m) ≠ 0 → ∃ m' ∈ C, r m' = r m) :
    (range r ∩ {p : X | F p ≠ 0}).Finite := by
  refine ((hC.finite_image_mk ⟨L, hL⟩).image (liftCoset hr)).subset ?_
  rintro _ ⟨⟨m, rfl⟩, hm⟩
  obtain ⟨m', hm', h_eq⟩ := h_supp m hm
  exact ⟨m', ⟨m', hm', rfl⟩, h_eq⟩

end QuotientGroup
