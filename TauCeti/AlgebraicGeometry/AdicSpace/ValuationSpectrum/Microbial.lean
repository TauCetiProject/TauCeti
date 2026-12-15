/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.VerticalGeneralization
public import TauCeti.RingTheory.Valuation.Microbial

/-!
# Microbial points and their vertical generizations of rank at most one

A valuation `v` is *microbial* (Wedhorn, Definition 5.46(v)) when some convex subgroup `H` of its
value group `Γ_v` has a nontrivial archimedean quotient. Coarsening `v` by `H` then gives a
vertical generization of `v` of rank one. This file proves the converse, so that for a point `v`
of `Spv A`:

```text
v is microbial ↔ v has a nontrivial vertical generization of rank at most one.
```

The converse rests on the fact that every vertical generization of `v` is a coarsening `v/H`
(`TauCeti.ValuationSpectrum.exists_ofValuation_coarsenByUnits_eq`), which is a trivial valuation
exactly when `H = Γ_v`
(`TauCeti.ValuationSpectrum.ofValuation_coarsenByUnits_restrict_mem_range_trivialSection_iff`) and
has rank at most one exactly when `Γ_v ⧸ H` is archimedean
(`TauCeti.ValuationSpectrum.isRankLeOne_ofValuation_coarsenByUnits_restrict_iff`). These general
facts about coarsenings are in `ValuationSpectrum/VerticalGeneralization.lean`.

Over a Huber ring, such a nontrivial vertical generization of a point of `Spa(A, A⁺)` again lies
in `Spa(A, A⁺)` (`TauCeti.ValuationSpectrum.mem_spa_of_specializes_of_supp_eq`, in
`Spa/Analytic.lean`). This is how Gleason's olivine spectrum detects microbial points: a point `z`
of `Spa(A, A⁺)` carries a d-analytic olivine point exactly when `z` is microbial.

## Main results

* `TauCeti.ValuationSpectrum.exists_coarsenByUnits_of_isMicrobial`: a microbial point has a
  nontrivial vertical generization of rank at most one, obtained by coarsening.
* `TauCeti.ValuationSpectrum.isMicrobial_iff_exists_specializes`: a point is microbial exactly when
  it has a nontrivial vertical generization of rank at most one.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Definition 5.46(v),
  Remark 4.12 and Remark 7.42.
* I. Gleason, *Specialization maps for Scholze's category of diamonds*, arXiv:2012.05483, §2.1.
-/

public section

namespace TauCeti.ValuationSpectrum

open Valuation

variable {A : Type*} [CommRing A]

/-- **The rank-one coarsening of a microbial point.** A microbial point `v` of `Spv A` has a
vertical generization obtained by coarsening `v` by a proper convex subgroup whose quotient is
nontrivial and archimedean. -/
theorem exists_coarsenByUnits_of_isMicrobial {v : Spv A} (hv : v.valuation.IsMicrobial) :
    ∃ H : ConvexSubgroup (v.valuation.ValueGroup₀)ˣ, H ≠ ⊤ ∧
      Nontrivial ((v.valuation.ValueGroup₀)ˣ ⧸ H.toSubgroup) ∧
      MulArchimedean ((v.valuation.ValueGroup₀)ˣ ⧸ H.toSubgroup) ∧
      (ofValuation (v.valuation.restrict.coarsenByUnits H)).supp = v.supp ∧
      ofValuation (v.valuation.restrict.coarsenByUnits H) ⤳ v := by
  obtain ⟨H, hnt, harch⟩ := isMicrobial_iff.mp hv
  refine ⟨H, ConvexSubgroup.nontrivial_quotient_iff_ne_top.mp hnt, hnt, harch, ?_, ?_⟩
  · rw [supp_ofValuation, coarsenByUnits_supp, ← supp_ofValuation, ofValuation_valuation_restrict]
  · simpa only [ofValuation_valuation_restrict] using
      ofValuation_coarsenByUnits_specializes v.valuation.restrict H

/-- **Microbial points are those with a rank-one vertical generization.** A point `v` of `Spv A`
is microbial exactly when it has a vertical generization of rank at most one that is not a
trivial valuation. -/
theorem isMicrobial_iff_exists_specializes {v : Spv A} :
    v.valuation.IsMicrobial ↔ ∃ a : Spv A, a ⤳ v ∧ a.supp = v.supp ∧
      @ValuativeRel.IsRankLeOne A _ a.toValuativeRel ∧ a ∉ Set.range trivialSection := by
  constructor
  · intro hv
    obtain ⟨H, hH, -, harch, hsupp, hspec⟩ := exists_coarsenByUnits_of_isMicrobial hv
    exact ⟨ofValuation (v.valuation.restrict.coarsenByUnits H), hspec, hsupp,
      (isRankLeOne_ofValuation_coarsenByUnits_restrict_iff _ H).mpr harch,
      (ofValuation_coarsenByUnits_restrict_mem_range_trivialSection_iff _ H).not.mpr hH⟩
  · rintro ⟨a, h, hsupp, hrank, htriv⟩
    obtain ⟨H, rfl⟩ := exists_ofValuation_coarsenByUnits_eq h hsupp
    exact isMicrobial_iff.mpr ⟨H, ConvexSubgroup.nontrivial_quotient_iff_ne_top.mpr
      ((ofValuation_coarsenByUnits_restrict_mem_range_trivialSection_iff _ H).not.mp htriv),
      (isRankLeOne_ofValuation_coarsenByUnits_restrict_iff _ H).mp hrank⟩

end TauCeti.ValuationSpectrum
