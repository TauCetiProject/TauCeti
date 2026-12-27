/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic

/-!
# Points of the adic spectrum with prescribed support

Wedhorn Proposition 7.51, for open prime ideals: an open prime ideal `𝔭` of `A` is the support
of a point of `Spa(A, A⁺)`, namely the point of its trivial valuation, `trivialSection ⟨𝔭, ‹_›⟩`
(Wedhorn, Remark 4.6) — it is continuous because the only value sets to check are `∅` and `𝔭`,
and sub-unit on every subring because the trivial valuation never exceeds `1`.

For complete Hausdorff linearly topologized rings whose topologically nilpotent locus is open,
every maximal ideal is open, by `Ideal.isOpen_of_isMaximal_of_isOpen_isTopologicallyNilpotent`
(`TauCeti.Topology.Algebra.Nonarchimedean.MaximalIdeals`). A nonzero Tate ring, complete or not, has
no open maximal ideal (`TauCeti.Huber.IsTateRing.not_isOpen_of_isMaximal`). For Huber pairs,
`TauCeti/AlgebraicGeometry/AdicSpace/Spa/Support.lean` has Propositions 7.51 and 7.52(2) over a
henselian pair, and the pointwise criteria for generating the unit ideal and for being a unit
assuming only that maximal ideals are closed. The covering equivalence of Corollary 7.53, which
says that a finite set generates the unit ideal exactly when its standard rational family covers
the spectrum, is in `TauCeti/AlgebraicGeometry/AdicSpace/Spa/RationalSubset/Cover.lean` and
assumes that the pair is henselian.

## Main results

* `TauCeti.ValuationSpectrum.exists_mem_spa_supp_eq` : Proposition 7.51 — an open prime ideal
  is the support of a point of the adic spectrum.
* `TauCeti.ValuationSpectrum.eq_trivialSection_of_supp_eq` : conversely, the only point of
  `Spa(A, A)` supported on a maximal ideal is its trivial valuation.

## Provenance

Adapted from AINTLIB (see References), section `Prop752` of the source file, with the
valuation-spectrum vocabulary adapted to this repository's `Spv`/`ValuativeRel` interface
(`trivialSection`, `mem_spa_iff`, `supp`) and the statement of 7.51 weakened from maximal to prime
ideals. The trivial-valuation witness is also that file's, but it no longer lives here: it was
factored out as `trivialSection_mem_spa_iff` in
`TauCeti/AlgebraicGeometry/AdicSpace/Spa/Basic.lean`, which carries the credit for it.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Remark 4.6, Proposition
  7.51.
* [C. Birkbeck, *AINTLIB*](https://github.com/CBirkbeck/AINTLIB), branch `dev/adic-spaces`,
  commit `37bbdaeb`, `projects/AdicSpaces/Adic spaces/AdicSpectrum.lean`.
-/

namespace TauCeti.ValuationSpectrum

public section

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- **Proposition 7.51**, for open prime ideals: an open prime ideal `𝔭` is the support of a
point of the adic spectrum — the point of its trivial valuation, `trivialSection ⟨𝔭, ‹_›⟩`.
Wedhorn states the proposition for maximal ideals; the proof needs only primality. -/
theorem exists_mem_spa_supp_eq (Aplus : Subring A) (𝔭 : Ideal A) [𝔭.IsPrime]
    (h𝔭 : IsOpen (𝔭 : Set A)) : ∃ v ∈ spa Aplus, supp v = 𝔭 := by
  refine ⟨trivialSection ⟨𝔭, ‹_›⟩, (trivialSection_mem_spa_iff Aplus _).mpr h𝔭, ?_⟩
  exact supp_trivialSection _

/-- **A point of `Spa(A, A)` supported on a maximal ideal is the trivial valuation there.** Such
a point is at most `1` on all of `A`, hence trivial on the residue field: an element outside the
maximal ideal is invertible modulo it, and two values at most `1` with product `1` are both `1`.
-/
theorem eq_trivialSection_of_supp_eq {v : Spv A} (hv : v ∈ spa (⊤ : Subring A))
    (p : PrimeSpectrum A) (hp : p.asIdeal.IsMaximal) (hsupp : v.supp = p.asIdeal) :
    v = trivialSection p := by
  have hle (a : A) : v.valuation a ≤ 1 := valuation_le_one_of_mem_spa hv trivial
  have hzero {a : A} (ha : a ∈ p.asIdeal) : v.valuation a = 0 := by
    rwa [← hsupp, supp_eq_valuation_supp, Valuation.mem_supp_iff] at ha
  have hone {a : A} (ha : a ∉ p.asIdeal) : v.valuation a = 1 := by
    obtain ⟨b, i, hi, hab⟩ := hp.exists_inv ha
    have hi' : i ∈ v.valuation.supp := by rwa [← supp_eq_valuation_supp, hsupp]
    have h1 : v.valuation a * v.valuation b = 1 := by
      rw [← map_mul, mul_comm, ← Valuation.map_add_supp _ _ hi', hab, map_one]
    exact (hle a).antisymm (not_lt.mp fun hlt ↦ (mul_lt_one_of_lt_of_le hlt (hle b)).ne h1)
  refine ext' fun x y ↦ ?_
  rw [trivialSection_vle_iff, ← valuation_le_iff]
  by_cases hx : x ∈ p.asIdeal
  · simp [hx, hzero hx]
  by_cases hy : y ∈ p.asIdeal
  · simp [hx, hy, hone hx, hzero hy]
  · simp [hy, hone hy, hle]

end

end TauCeti.ValuationSpectrum
