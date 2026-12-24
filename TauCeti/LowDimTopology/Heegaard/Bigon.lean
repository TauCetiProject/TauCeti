/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HatDifferential
import Mathlib.Tactic.Linarith

/-!
# Bigon regions of a Heegaard diagram

A bigon region `R` of a Heegaard diagram, a region with two corners, is bounded by one `α`-arc and
one `β`-arc. This file treats a bigon to the left of the `α`-arc starting at a point `p` and to the
right of some `β`-arc, on the incidence data `TauCeti.HeegaardRegionSystem`, and computes its
contribution to the hat differential.

**The sides of the bigon.** The two corners of `R` are those at the two ends `p` and `p⁺` of the
`α`-arc. So the `β`-arc also starts at `p`
(`TauCeti.HeegaardRegionSystem.eq_of_alphaLeft_eq_of_betaRight_eq`) and ends at `p⁺`
(`TauCeti.HeegaardRegionSystem.betaNext_eq_alphaNext_of_cornerCount_eq_two`), and `R` lies on no
other side of any arc.

**The bigon as a domain.** The region `R`, with multiplicity one, is a domain from a generator `x`
using `p` to the generator which uses `p⁺` instead and agrees with `x` elsewhere
(`TauCeti.HeegaardRegionSystem.isDomainBetween_single_of_cornerCount_eq_two`). In a weakly
admissible diagram it has Maslov index one, so the hat differential counts it if it contains no
basepoint (`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.single_mem_hatDomains`).

**Counted domains through the bigon.** In a weakly admissible nice diagram, a counted domain which
covers `R` and neither of the two regions across its sides is `R` itself
(`TauCeti.HeegaardRegionSystem.IsNice.eq_single_of_mem_hatDomains`): the corner condition at `p`
forces the source to use `p`, and removing `R` leaves a nonnegative domain of Maslov index zero.

## Main results

* `TauCeti.HeegaardRegionSystem.betaNext_eq_alphaNext_of_cornerCount_eq_two`: the two sides of a
  bigon have the same ends.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.single_mem_hatDomains`: a bigon without
  basepoints is counted by the hat differential.
* `TauCeti.HeegaardRegionSystem.IsNice.eq_single_of_mem_hatDomains`: a counted domain covering a
  bigon and none of its neighbours is the bigon.
* `TauCeti.HeegaardRegionSystem.IsNice.hatCoefficient_eq_one`: the resulting coefficient of the
  hat differential.

## References

* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), [arXiv:math/0607777](https://arxiv.org/abs/math/0607777), §3 (the domains
  counted in a nice diagram are empty embedded bigons and rectangles).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §7
  (bigons in the invariance under nice moves).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} [Fintype Point] [DecidableEq Region]
  {r : Region} {p q : Point}

section Sides

/-- The corners of a region with two corners to the left of the `α`-arc starting at `p` are the
corner at the start of the arc and the one at its end. -/
private theorem eq_or_eq_of_cornerRegion_eq (hr : H.cornerCount r = 2) (hp : H.alphaLeft p = r)
    {k : Fin 4} (hq : H.cornerRegion q k = r) :
    (q = p ∧ k = 2) ∨ (q = H.alphaNext p ∧ k = 0) := by
  classical
  have hsub : ({(p, 2), (H.alphaNext p, 0)} : Finset (Point × Fin 4)) ⊆
      ({c : Point × Fin 4 | H.cornerRegion c.1 c.2 = r} : Finset (Point × Fin 4)) := by
    simp [Finset.insert_subset_iff, cornerRegion_eq, hp]
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [← H.cornerCount_eq_card, hr, Finset.card_pair (by simp)])
  have hmem : (q, k) ∈ ({(p, 2), (H.alphaNext p, 0)} : Finset (Point × Fin 4)) := by
    rw [heq]
    simpa using hq
  simpa using hmem

/-- A bigon is to the left of only one `α`-arc. -/
theorem alphaLeft_eq_iff_of_cornerCount_eq_two (hr : H.cornerCount r = 2)
    (hp : H.alphaLeft p = r) : H.alphaLeft q = r ↔ q = p := by
  refine ⟨fun hq => ?_, fun hq => hq ▸ hp⟩
  simpa using eq_or_eq_of_cornerRegion_eq hr hp (q := q) (k := 2) (by simpa [cornerRegion_eq])

/-- A bigon to the left of an `α`-arc is to the right of none. -/
theorem alphaRight_ne_of_cornerCount_eq_two (hr : H.cornerCount r = 2) (hp : H.alphaLeft p = r)
    (q : Point) : H.alphaRight q ≠ r := fun hq => by
  simpa using eq_or_eq_of_cornerRegion_eq hr hp (q := q) (k := 3) (by simpa [cornerRegion_eq])

/-- **The two sides of a bigon start at the same point**, when the bigon is to the left of an
`α`-arc and to the right of a `β`-arc. -/
theorem eq_of_alphaLeft_eq_of_betaRight_eq (hr : H.cornerCount r = 2) (hp : H.alphaLeft p = r)
    (hq : H.betaRight q = r) : q = p := by
  rcases isCrossingCompatible_iff.mp (H.crossingCompatible q) with ⟨-, -, h, -⟩ | ⟨-, h, -, -⟩
  · exact (alphaLeft_eq_iff_of_cornerCount_eq_two hr hp).mp (h.trans hq)
  · exact absurd (h.trans hq) (alphaRight_ne_of_cornerCount_eq_two hr hp _)

/-- **The two sides of a bigon end at the same point.** -/
theorem betaNext_eq_alphaNext_of_cornerCount_eq_two (hr : H.cornerCount r = 2)
    (hα : H.alphaLeft p = r) (hβ : H.betaRight p = r) : H.betaNext p = H.alphaNext p := by
  rcases isCrossingCompatible_iff.mp (H.crossingCompatible (H.betaNext p)) with
    ⟨-, -, -, h⟩ | ⟨h, -, -, -⟩ <;> rw [Equiv.symm_apply_apply, hβ] at h
  · exact absurd h (alphaRight_ne_of_cornerCount_eq_two hr hα _)
  · exact (Equiv.symm_apply_eq _).mp ((alphaLeft_eq_iff_of_cornerCount_eq_two hr hα).mp h)

/-- A bigon to the left of an `α`-arc and to the right of a `β`-arc is to the left of no
`β`-arc. -/
theorem betaLeft_ne_of_cornerCount_eq_two (hr : H.cornerCount r = 2) (hα : H.alphaLeft p = r)
    (hβ : H.betaRight p = r) (q : Point) : H.betaLeft q ≠ r := by
  intro hq
  rcases isCrossingCompatible_iff.mp (H.crossingCompatible q) with ⟨h, -, -, h'⟩ | ⟨-, -, -, h⟩
  · -- The crossing at `q` is the end of the two sides, where the bigon is to the right of the
    -- incoming `β`-arc.
    have hqp := (alphaLeft_eq_iff_of_cornerCount_eq_two hr hα).mp (h.trans hq)
    rw [Equiv.symm_apply_eq, ← betaNext_eq_alphaNext_of_cornerCount_eq_two hr hα hβ,
      ← Equiv.symm_apply_eq] at hqp
    rw [hqp, hβ] at h'
    exact alphaRight_ne_of_cornerCount_eq_two hr hα _ h'
  · exact alphaRight_ne_of_cornerCount_eq_two hr hα _ (h.trans hq)

end Sides

section Domain

/-- The `α`-part of the boundary of a bigon is its `α`-side. -/
theorem alphaBoundary_single_of_cornerCount_eq_two [DecidableEq Point] (hr : H.cornerCount r = 2)
    (hα : H.alphaLeft p = r) : H.alphaBoundary (Pi.single r 1) = Pi.single p 1 := by
  ext q
  simp [Pi.single_apply, alphaLeft_eq_iff_of_cornerCount_eq_two hr hα,
    alphaRight_ne_of_cornerCount_eq_two hr hα]

/-- The `β`-part of the boundary of a bigon to the right of its `β`-side is minus that side. -/
theorem betaBoundary_single_of_cornerCount_eq_two [DecidableEq Point] (hr : H.cornerCount r = 2)
    (hα : H.alphaLeft p = r) (hβ : H.betaRight p = r) :
    H.betaBoundary (Pi.single r 1) = -Pi.single p 1 := by
  ext q
  have hq : H.betaRight q = r ↔ q = p :=
    ⟨eq_of_alphaLeft_eq_of_betaRight_eq hr hα, fun h => h ▸ hβ⟩
  simp [Pi.single_apply, hq, betaLeft_ne_of_cornerCount_eq_two hr hα hβ]

omit [Fintype Point] [DecidableEq Region] in
/-- The `0`-chains of two generators which differ only on the curve of `p`, where the first uses
`p` and the second uses its successor. -/
private theorem generatorChain_sub_generatorChain [DecidableEq Point] {x y : H.Generator}
    (hx : H.point x (H.alpha p) = p)
    (hy : H.point y = Function.update (H.point x) (H.alpha p) (H.alphaNext p)) :
    H.generatorChain y - H.generatorChain x =
      Pi.single (H.alphaNext p) 1 - Pi.single p 1 := by
  rw [H.generatorChain_eq_sum_single, H.generatorChain_eq_sum_single, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single (H.alpha p) (fun i _ hi => by rw [hy, Function.update_of_ne hi, sub_self])
      (by simp), hy, Function.update_self, hx]

/-- **A bigon is a domain** from a generator using the start of its sides to the generator using
their end instead. -/
theorem isDomainBetween_single_of_cornerCount_eq_two (hr : H.cornerCount r = 2)
    (hα : H.alphaLeft p = r) (hβ : H.betaRight p = r) {x y : H.Generator}
    (hx : H.point x (H.alpha p) = p)
    (hy : H.point y = Function.update (H.point x) (H.alpha p) (H.alphaNext p)) :
    H.IsDomainBetween x y (Pi.single r 1) := by
  classical
  rw [isDomainBetween_iff, ← neg_sub (H.generatorChain y), generatorChain_sub_generatorChain hx hy,
    alphaBoundary_single_of_cornerCount_eq_two hr hα,
    betaBoundary_single_of_cornerCount_eq_two hr hα hβ]
  constructor <;> ext q
  · simp [Pi.single_apply, Equiv.symm_apply_eq]
  · simp [Pi.single_apply, Equiv.symm_apply_eq,
      betaNext_eq_alphaNext_of_cornerCount_eq_two hr hα hβ, neg_add_eq_sub]

/-- The two ends of the sides of a bigon without basepoints are distinct in a weakly admissible
diagram: otherwise the bigon would be a periodic domain. -/
theorem WeaklyAdmissible.alphaNext_ne_of_cornerCount_eq_two (hW : H.WeaklyAdmissible)
    (hr : H.cornerCount r = 2) (hz : ∀ z, H.basepoint z ≠ r) (hα : H.alphaLeft p = r)
    (hβ : H.betaRight p = r) : H.alphaNext p ≠ p := by
  classical
  intro h
  have hβ' := (betaNext_eq_alphaNext_of_cornerCount_eq_two hr hα hβ).trans h
  have h0 := weaklyAdmissible_iff.mp hW (Pi.single r 1) (mem_periodicDomains_iff.mpr
    ⟨fun z => Pi.single_eq_of_ne (hz z) 1, by
      rw [alphaBoundary_single_of_cornerCount_eq_two hr hα]
      ext q
      simp [Pi.single_apply, Equiv.symm_apply_eq, h], by
      rw [betaBoundary_single_of_cornerCount_eq_two hr hα hβ]
      ext q
      simp [Pi.single_apply, Equiv.symm_apply_eq, hβ']⟩)
    (Pi.single_nonneg.mpr zero_le_one)
  simpa using congrFun h0 r

/-- The point measure of a bigon at a generator which uses exactly one end of its sides is
`1/4`. -/
private theorem generatorPointMeasure_single (hr : H.cornerCount r = 2) (hα : H.alphaLeft p = r)
    (hne : H.alphaNext p ≠ p) {x : H.Generator}
    (hx : H.point x (H.alpha p) = p ∨ H.point x (H.alpha p) = H.alphaNext p) :
    H.generatorPointMeasure x (Pi.single r 1) = 1 / 4 := by
  classical
  have hpm (q : Point) : H.pointMeasure (Pi.single r 1) q =
      ((if q = H.alphaNext p then 1 else 0) + if q = p then 1 else 0) / 4 := by
    simp [Pi.single_apply, alphaLeft_eq_iff_of_cornerCount_eq_two hr hα,
      alphaRight_ne_of_cornerCount_eq_two hr hα, Equiv.symm_apply_eq]
  rw [generatorPointMeasure_apply, Finset.sum_eq_single (H.alpha p)]
  · rcases hx with hx | hx <;>
      simp [hpm, hx, hne, hne.symm, -HeegaardIntersectionSystem.point_apply]
  · intro i _ hi
    have hi' : H.alpha (H.point x i) = i := by simp
    rw [hpm, ite_eq_right fun h => hi (by rw [← hi', h, alpha_alphaNext]),
      ite_eq_right fun h => hi (by rw [← hi', h])]
    simp
  · simp

variable [Fintype Region] {χ : Region → ℤ} {x y : H.Generator}

/-- **A bigon is counted by the hat differential** of a weakly admissible diagram, when it is a
disc without basepoints. -/
theorem WeaklyAdmissible.single_mem_hatDomains (hW : H.WeaklyAdmissible) (hχ : χ r = 1)
    (hr : H.cornerCount r = 2) (hz : ∀ z, H.basepoint z ≠ r) (hα : H.alphaLeft p = r)
    (hβ : H.betaRight p = r) (hx : H.point x (H.alpha p) = p)
    (hy : H.point y = Function.update (H.point x) (H.alpha p) (H.alphaNext p)) :
    Pi.single r 1 ∈ H.hatDomains χ x y := by
  have hne := hW.alphaNext_ne_of_cornerCount_eq_two hr hz hα hβ
  refine mem_hatDomains_iff.mpr ⟨isDomainBetween_single_of_cornerCount_eq_two hr hα hβ hx hy,
    fun z => Pi.single_eq_of_ne (hz z) 1, Pi.single_nonneg.mpr zero_le_one, ?_⟩
  rw [maslovIndex_apply, eulerMeasure_single, hr, hχ,
    generatorPointMeasure_single hr hα hne (Or.inl hx),
    generatorPointMeasure_single hr hα hne (Or.inr (by rw [hy, Function.update_self]))]
  norm_num

/-- **A counted domain covering a bigon and none of its neighbours is the bigon.** In a weakly
admissible nice diagram, let `D` be a domain counted by the hat differential from `x` to `y` which
is nonzero on the bigon `r` to the left of the `α`-arc and to the right of the `β`-arc starting at
`p`, and zero on the regions across these two arcs. Then `D` is `r`, the generator `x` uses `p`,
and `y` uses the other end of the two arcs instead. -/
theorem IsNice.eq_single_of_mem_hatDomains (h : H.IsNice χ) (hW : H.WeaklyAdmissible)
    (hr : H.cornerCount r = 2) (hα : H.alphaLeft p = r) (hβ : H.betaRight p = r)
    {D : Region → ℤ} (hD : D ∈ H.hatDomains χ x y) (hDr : D r ≠ 0)
    (hDα : D (H.alphaRight p) = 0) (hDβ : D (H.betaLeft p) = 0) :
    D = Pi.single r 1 ∧ H.point x (H.alpha p) = p ∧
      H.point y = Function.update (H.point x) (H.alpha p) (H.alphaNext p) := by
  classical
  obtain ⟨hD, hDz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
  have hz (z : Basepoint) : H.basepoint z ≠ r := fun hz => hDr (hz ▸ hDz z)
  have hDr1 : 1 ≤ D r := lt_of_le_of_ne (hD0 r) (Ne.symm hDr)
  -- The crossing at `p` has the bigon between its outgoing arcs.
  have hcross : H.alphaLeft (H.alphaNext.symm p) = H.betaLeft p := by
    rcases isCrossingCompatible_iff.mp (H.crossingCompatible p) with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact h
    · exact absurd (h.trans hβ) (alphaRight_ne_of_cornerCount_eq_two hr hα _)
  -- The corner condition at `p` forces `x` to use `p`.
  have hx : H.point x (H.alpha p) = p := by
    by_contra hx
    have hc := congrFun (isDomainBetween_iff.mp hD).1 p
    have h1 := hD0 (H.alphaRight (H.alphaNext.symm p))
    have h2 := H.generatorChain_eq_zero_or_eq_one y p
    simp only [alphaArcBoundary_apply, alphaBoundary_apply, hcross, hα, hDα, hDβ, Pi.sub_apply,
      H.generatorChain_apply x p, ite_eq_right hx, Pi.zero_apply] at hc h1
    omega
  -- Remove the bigon: what is left has Maslov index zero.
  obtain ⟨z, hz'⟩ := H.exists_point_eq_update x (q := H.alphaNext p) (by
    rw [← betaNext_eq_alphaNext_of_cornerCount_eq_two hr hα hβ, beta_betaNext,
      betaNext_eq_alphaNext_of_cornerCount_eq_two hr hα hβ, alpha_alphaNext, ← H.beta_coe,
      ← H.point_apply, hx])
  rw [alpha_alphaNext] at hz'
  obtain ⟨hB, hBz, -, hBμ⟩ := mem_hatDomains_iff.mp
    (hW.single_mem_hatDomains (χ := χ) (isNice_iff.mp h r hz).1 hr hz hα hβ hx hz')
  have hE : H.IsDomainBetween z y (-Pi.single r 1 + D) := hB.neg.add hD
  have hEμ := hB.neg.maslovIndex_add χ hD
  rw [maslovIndex_neg, hBμ, hμ, neg_add_cancel] at hEμ
  have hE0 : 0 ≤ -Pi.single r 1 + D := by
    intro s
    by_cases hs : s = r
    · subst hs
      simpa using hDr1
    · simpa [hs] using hD0 s
  have hEz := h.eq_zero_of_maslovIndex_nonpos hW hE hE0
    (fun b => by rw [Pi.add_apply, Pi.neg_apply, hBz b, hDz b, neg_zero, add_zero]) hEμ.le
  rw [hEz, isDomainBetween_zero_iff] at hE
  exact ⟨(neg_add_eq_zero.mp hEz).symm, hx, hE ▸ hz'⟩

/-- **The coefficient of a bigon.** In a weakly admissible nice diagram, let `x` use the start `p`
of the sides of a bigon `r` without basepoints and let `y` use their end instead. If every domain
counted from `x` to `y` covers `r` and neither of the regions across its sides, then the
coefficient of `y` in the hat differential of `x` is one. -/
theorem IsNice.hatCoefficient_eq_one (h : H.IsNice χ) (hW : H.WeaklyAdmissible)
    (hr : H.cornerCount r = 2) (hz : ∀ z, H.basepoint z ≠ r) (hα : H.alphaLeft p = r)
    (hβ : H.betaRight p = r) (hx : H.point x (H.alpha p) = p)
    (hy : H.point y = Function.update (H.point x) (H.alpha p) (H.alphaNext p))
    (hD : ∀ D ∈ H.hatDomains χ x y,
      D r ≠ 0 ∧ D (H.alphaRight p) = 0 ∧ D (H.betaLeft p) = 0) :
    H.hatCoefficient χ x y = 1 := by
  have hs : H.hatDomains χ x y = {Pi.single r 1} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨hW.single_mem_hatDomains (isNice_iff.mp h r hz).1 hr hz hα hβ hx hy, fun D hDm =>
      (h.eq_single_of_mem_hatDomains hW hr hα hβ hDm (hD D hDm).1 (hD D hDm).2.1
        (hD D hDm).2.2).1⟩
  rw [hatCoefficient_def, hs, Set.ncard_singleton, Nat.cast_one]

end Domain

end HeegaardRegionSystem

end TauCeti
