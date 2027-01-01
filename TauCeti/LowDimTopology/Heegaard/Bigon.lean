/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Corner

/-!
# Bigon regions of a Heegaard diagram

A bigon region `R` of a Heegaard diagram, a region with two corners, is bounded by one `α`-arc and
one `β`-arc. This file treats a bigon to the left of the `α`-arc starting at a point `p` and to the
right of some `β`-arc, on the incidence data `TauCeti.HeegaardRegionSystem`, and computes its
contribution to the hat differential.

**Corners and folding.** The two arcs from a corner of a region with two corners lead to its other
corner (`TauCeti.HeegaardRegionSystem.IsCrossingSign.crossBeta_alphaStep_eq_of_cornerCount_eq_two`),
and the steps along the two curves lead to the opposite quadrant (see
`TauCeti.HeegaardRegionSystem.IsCrossingSign.alphaStep_betaStep_eq_opposite_of_cornerCount_eq_two`).
So a row of squares which ends at a bigon is folded there: the curve on its side turns around the
bigon (`TauCeti.HeegaardRegionSystem.IsCrossingSign.alphaStep_pow_eq_opposite_betaStep`).

**The sides of the bigon.** The two corners of `R` are those at the two ends `p` and `p⁺` of the
`α`-arc. So the `β`-arc also starts at `p`
(`TauCeti.HeegaardRegionSystem.eq_of_cornerCount_eq_two_of_alphaLeft_eq_of_betaRight_eq`) and ends
at `p⁺` (`TauCeti.HeegaardRegionSystem.betaNext_eq_alphaNext_of_cornerCount_eq_two`), and `R` lies
on no other side of any arc.

**The bigon as a domain.** The region `R`, with multiplicity one, is a domain from a generator `x`
using `p` to the generator which uses `p⁺` instead and agrees with `x` elsewhere
(`TauCeti.HeegaardRegionSystem.isDomainBetween_single_of_cornerCount_eq_two`). The two ends `p` and
`p⁺` are distinct (`TauCeti.HeegaardRegionSystem.alphaNext_ne_of_cornerCount_eq_two`). If `R` has
Euler characteristic one, the domain `R` has Maslov index one, so the hat differential counts it if
`R` contains no basepoint
(`TauCeti.HeegaardRegionSystem.single_mem_hatDomains_of_cornerCount_eq_two`). In a diagram weakly
admissible at the target, it is the only domain counted between these two generators which covers
`R`, so the coefficient is one when every domain counted between them covers `R`
(`TauCeti.HeegaardRegionSystem.hatCoefficient_eq_one_of_cornerCount_eq_two`).

**Counted domains through the bigon.** In a nice diagram, a counted domain which covers `R` and
neither of the two regions across its sides is `R` itself
(`TauCeti.HeegaardRegionSystem.IsNice.eq_single_of_mem_hatDomains_of_cornerCount_eq_two`): the
corner condition at `p` forces the source to use `p`, and removing `R` leaves a nonnegative domain
of Maslov index zero.

## Main results

* `TauCeti.HeegaardRegionSystem.IsCrossingSign.alphaStep_pow_eq_opposite_betaStep`: a row of squares
  folds at a bigon.
* `TauCeti.HeegaardRegionSystem.betaNext_eq_alphaNext_of_cornerCount_eq_two`: the two sides of a
  bigon have the same ends.
* `TauCeti.HeegaardRegionSystem.single_mem_hatDomains_of_cornerCount_eq_two`: a bigon with Euler
  characteristic one and without basepoints is counted by the hat differential.
* `TauCeti.HeegaardRegionSystem.hatCoefficient_eq_one_of_cornerCount_eq_two`: the coefficient of
  such a bigon, when every counted domain covers it.
* `TauCeti.HeegaardRegionSystem.IsNice.eq_single_of_mem_hatDomains_of_cornerCount_eq_two`: in a nice
  diagram, a counted domain covering a bigon and none of its neighbours is the bigon.
* `TauCeti.HeegaardRegionSystem.IsNice.hatCoefficient_eq_ite_of_cornerCount_eq_two`: the resulting
  coefficients of the hat differential between generators which differ at the ends of a bigon.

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

section Corners

open Corner

variable {σ : Point → Bool} {c : Corner Point}

/-- A region with two corners, one of them at the quadrant `c`, has its other corner at the other
end of the `α`-arc bounding `c`. -/
theorem regionAt_eq_iff_of_cornerCount_eq_two (h : H.cornerCount (H.regionAt c) = 2)
    {d : Corner Point} :
    H.regionAt d = H.regionAt c ↔ d = c ∨ d = (H.alphaStep c).crossBeta := by
  classical
  have hs : ({c, (H.alphaStep c).crossBeta} : Finset (Corner Point)) =
      ({d | H.regionAt d = H.regionAt c} : Finset (Corner Point)) :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff]) (by
      rw [← cornerCount_eq_card_regionAt, h,
        Finset.card_pair (ne_of_not_isPositive_iff (by simp)).symm])
  simpa using (Finset.ext_iff.mp hs d).symm

/-- **The corners of a bigon.** The boundary of the `α`-part of the boundary of a region with two
corners is supported at its corners. -/
theorem alphaArcBoundary_alphaBoundary_single_of_cornerCount_eq_two [DecidableEq Point]
    (h : H.cornerCount (H.regionAt c) = 2) (hc : c.IsPositive) :
    H.alphaArcBoundary (H.alphaBoundary (Pi.single (H.regionAt c) 1)) =
      Pi.single (H.alphaStep c).point 1 - Pi.single c.point 1 := by
  ext p
  rw [H.alphaArcBoundary_alphaBoundary_eq_corner _ ⟨p, true, true⟩]
  simp only [Pi.single_apply, regionAt_eq_iff_of_cornerCount_eq_two h, Pi.sub_apply]
  rcases c with ⟨q, _ | _, _ | _⟩ <;>
    simp_all [isPositive_iff, Corner.ext_iff, point_alphaStep, sub_eq_neg_add]

/-- **The two sides of a bigon have the same ends**: from a corner of a region with two corners,
the two arcs which bound it lead to the same corner. -/
theorem IsCrossingSign.crossBeta_alphaStep_eq_of_cornerCount_eq_two (hσ : H.IsCrossingSign σ)
    (h : H.cornerCount (H.regionAt c) = 2) :
    (H.alphaStep c).crossBeta = (H.betaStep σ c).crossAlpha :=
  (((regionAt_eq_iff_of_cornerCount_eq_two h).mp
    (hσ.regionAt_crossAlpha_betaStep c)).resolve_left (ne_of_not_isPositive_iff (by simp))).symm

/-- From a corner of a bigon, a step along the `β`-curve followed by a step along the `α`-curve
leads to the opposite quadrant. -/
theorem IsCrossingSign.alphaStep_betaStep_eq_opposite_of_cornerCount_eq_two
    (hσ : H.IsCrossingSign σ) (h : H.cornerCount (H.regionAt c) = 2) :
    H.alphaStep (H.betaStep σ c) = c.opposite := by
  have e := hσ.crossBeta_alphaStep_eq_of_cornerCount_eq_two h
  rw [← crossAlpha_crossAlpha (H.betaStep σ c), ← e, alphaStep_crossAlpha,
    alphaStep_crossBeta_alphaStep, crossAlpha_crossBeta]

/-- **A row of squares folds at a bigon.** Suppose that `k` squares followed by a bigon are reached
by `α`-steps from the quadrant `c`. Then the `α`-curve turns around the bigon: the quadrants reached
by `i` and by `j` steps with `i + j = 2 * k + 1` are at the two ends of a `β`-arc across the row. -/
theorem IsCrossingSign.alphaStep_pow_eq_opposite_betaStep (hσ : H.IsCrossingSign σ) {k : ℕ}
    (hsq : ∀ i < k, H.IsSquareAt σ ((H.alphaStep ^ i) c))
    (h : H.cornerCount (H.regionAt ((H.alphaStep ^ k) c)) = 2) {i j : ℕ} (hij : i + j = 2 * k + 1) :
    (H.alphaStep ^ j) c = (H.betaStep σ ((H.alphaStep ^ i) c)).opposite := by
  have key (t : ℕ) (ht : t ≤ k) :
      (H.alphaStep ^ (k + 1 + t)) c = (H.betaStep σ ((H.alphaStep ^ (k - t)) c)).opposite := by
    induction t with
    | zero =>
      rw [add_zero, Nat.sub_zero, pow_succ', Equiv.Perm.mul_apply, ← crossBeta_crossAlpha,
        ← hσ.crossBeta_alphaStep_eq_of_cornerCount_eq_two h, crossBeta_crossBeta]
    | succ t ih =>
      rw [← add_assoc, pow_succ', Equiv.Perm.mul_apply, ih (by omega),
        show k - t = k - (t + 1) + 1 by omega, pow_succ' _ (k - (t + 1)), Equiv.Perm.mul_apply,
        (hsq (k - (t + 1)) (by omega)).betaStep_alphaStep hσ, alphaStep_opposite_alphaStep]
  rcases Nat.lt_or_ge k j with hj | hj
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show i = k - t by omega]
    exact key t (by omega)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ i by omega)
    rw [key t (by omega), betaStep_opposite_betaStep, opposite_opposite,
      show k - t = j by omega]

end Corners

section Sides

/-- A bigon is to the left of only one `α`-arc. -/
theorem alphaLeft_eq_iff_of_cornerCount_eq_two (hr : H.cornerCount r = 2)
    (hp : H.alphaLeft p = r) : H.alphaLeft q = r ↔ q = p := by
  have h := regionAt_eq_iff_of_cornerCount_eq_two (H := H) (c := ⟨p, true, true⟩)
    (by rwa [regionAt_mk_true_true, hp]) (d := ⟨q, true, true⟩)
  rw [regionAt_mk_true_true, regionAt_mk_true_true, hp] at h
  simp [h, Corner.ext_iff]

/-- A bigon to the left of an `α`-arc is to the right of none. -/
theorem alphaRight_ne_of_cornerCount_eq_two (hr : H.cornerCount r = 2) (hp : H.alphaLeft p = r)
    (q : Point) : H.alphaRight q ≠ r := fun hq => by
  have h := (regionAt_eq_iff_of_cornerCount_eq_two (H := H) (c := ⟨p, true, true⟩)
    (by rwa [regionAt_mk_true_true, hp]) (d := ⟨q, true, false⟩)).mp (by simp [hp, hq])
  simp [Corner.ext_iff] at h

/-- **The two sides of a bigon start at the same point**, when the bigon is to the left of an
`α`-arc and to the right of a `β`-arc. -/
theorem eq_of_cornerCount_eq_two_of_alphaLeft_eq_of_betaRight_eq (hr : H.cornerCount r = 2)
    (hp : H.alphaLeft p = r) (hq : H.betaRight q = r) : q = p := by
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
    ⟨eq_of_cornerCount_eq_two_of_alphaLeft_eq_of_betaRight_eq hr hα, fun h => h ▸ hβ⟩
  simp [Pi.single_apply, hq, betaLeft_ne_of_cornerCount_eq_two hr hα hβ]

/-- **A bigon is a domain** from a generator using the start of its sides to the generator using
their end instead. -/
theorem isDomainBetween_single_of_cornerCount_eq_two (hr : H.cornerCount r = 2)
    (hα : H.alphaLeft p = r) (hβ : H.betaRight p = r) {x y : H.Generator}
    (hx : H.point x (H.alpha p) = p)
    (hy : H.point y = Function.update (H.point x) (H.alpha p) (H.alphaNext p)) :
    H.IsDomainBetween x y (Pi.single r 1) := by
  classical
  rw [← alpha_alphaNext] at hy
  rw [isDomainBetween_iff, ← neg_sub (H.generatorChain y),
    H.generatorChain_sub_generatorChain_of_point_eq_update hy, alpha_alphaNext, hx,
    alphaBoundary_single_of_cornerCount_eq_two hr hα,
    betaBoundary_single_of_cornerCount_eq_two hr hα hβ]
  constructor <;> ext q
  · simp [Pi.single_apply, Equiv.symm_apply_eq]
  · simp [Pi.single_apply, Equiv.symm_apply_eq,
      betaNext_eq_alphaNext_of_cornerCount_eq_two hr hα hβ, neg_add_eq_sub]

/-- At the start of the sides of a bigon, the region across the `β`-side is to the left of the
`α`-arc ending there. -/
private theorem alphaLeft_alphaNext_symm_eq_betaLeft (hr : H.cornerCount r = 2)
    (hα : H.alphaLeft p = r) (hβ : H.betaRight p = r) :
    H.alphaLeft (H.alphaNext.symm p) = H.betaLeft p := by
  rcases isCrossingCompatible_iff.mp (H.crossingCompatible p) with ⟨h, -⟩ | ⟨-, h, -⟩
  · exact h
  · exact absurd (h.trans hβ) (alphaRight_ne_of_cornerCount_eq_two hr hα _)

/-- The two ends of the sides of a bigon are distinct: otherwise the bigon would also be across its
`β`-side. -/
theorem alphaNext_ne_of_cornerCount_eq_two (hr : H.cornerCount r = 2) (hα : H.alphaLeft p = r)
    (hβ : H.betaRight p = r) : H.alphaNext p ≠ p := by
  intro h
  have h' := alphaLeft_alphaNext_symm_eq_betaLeft hr hα hβ
  rw [(Equiv.symm_apply_eq _).mpr h.symm, hα] at h'
  exact betaLeft_ne_of_cornerCount_eq_two hr hα hβ p h'.symm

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

/-- **A bigon is counted by the hat differential** when it is a disc without basepoints. -/
theorem single_mem_hatDomains_of_cornerCount_eq_two (hχ : χ r = 1) (hr : H.cornerCount r = 2)
    (hz : ∀ z, H.basepoint z ≠ r) (hα : H.alphaLeft p = r) (hβ : H.betaRight p = r)
    (hx : H.point x (H.alpha p) = p)
    (hy : H.point y = Function.update (H.point x) (H.alpha p) (H.alphaNext p)) :
    Pi.single r 1 ∈ H.hatDomains χ x y := by
  have hne := alphaNext_ne_of_cornerCount_eq_two hr hα hβ
  refine mem_hatDomains_iff.mpr ⟨isDomainBetween_single_of_cornerCount_eq_two hr hα hβ hx hy,
    fun z => Pi.single_eq_of_ne (hz z) 1, Pi.single_nonneg.mpr zero_le_one, ?_⟩
  rw [maslovIndex_apply, eulerMeasure_single, hr, hχ,
    generatorPointMeasure_single hr hα hne (Or.inl hx),
    generatorPointMeasure_single hr hα hne (Or.inr (by rw [hy, Function.update_self]))]
  norm_num

/-- **The coefficient of a bigon.** Let `x` use the start `p` of the sides of a bigon `r` without
basepoints and with Euler characteristic one, and let `y` use their end instead. If the diagram is
weakly admissible at `y` and every domain counted from `x` to `y` covers `r`, then the coefficient
of `y` in the hat differential of `x` is one. -/
theorem hatCoefficient_eq_one_of_cornerCount_eq_two (hW : H.WeaklyAdmissibleAt χ y)
    (hχ : χ r = 1) (hr : H.cornerCount r = 2) (hz : ∀ z, H.basepoint z ≠ r)
    (hα : H.alphaLeft p = r) (hβ : H.betaRight p = r) (hx : H.point x (H.alpha p) = p)
    (hy : H.point y = Function.update (H.point x) (H.alpha p) (H.alphaNext p))
    (hD : ∀ D ∈ H.hatDomains χ x y, D r ≠ 0) :
    H.hatCoefficient χ x y = 1 := by
  have hB := single_mem_hatDomains_of_cornerCount_eq_two hχ hr hz hα hβ hx hy
  have hs : H.hatDomains χ x y = {Pi.single r 1} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨hB, fun D hDm =>
      hW.eq_of_mem_hatDomains_of_le hDm hB (single_le_of_mem_hatDomains hDm (hD D hDm))⟩
  rw [hatCoefficient_def, hs, Set.ncard_singleton, Nat.cast_one]

/-- **A counted domain covering a bigon and none of its neighbours is the bigon.** In a nice
diagram, let `D` be a domain counted by the hat differential from `x` to `y` which is nonzero on the
bigon `r` to the left of the `α`-arc and to the right of the `β`-arc starting at `p`, and zero on
the regions across these two arcs. Then `D` is `r`, the generator `x` uses `p`, and `y` uses the
other end of the two arcs instead. -/
theorem IsNice.eq_single_of_mem_hatDomains_of_cornerCount_eq_two (h : H.IsNice χ)
    (hr : H.cornerCount r = 2) (hα : H.alphaLeft p = r) (hβ : H.betaRight p = r)
    {D : Region → ℤ} (hD : D ∈ H.hatDomains χ x y) (hDr : D r ≠ 0)
    (hDα : D (H.alphaRight p) = 0) (hDβ : D (H.betaLeft p) = 0) :
    D = Pi.single r 1 ∧ H.point x (H.alpha p) = p ∧
      H.point y = Function.update (H.point x) (H.alpha p) (H.alphaNext p) := by
  classical
  have hDm := hD
  obtain ⟨hD, hDz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  have hz (z : Basepoint) : H.basepoint z ≠ r := fun hz => hDr (hz ▸ hDz z)
  -- The corner condition at `p` forces `x` to use `p`.
  have hx : H.point x (H.alpha p) = p := by
    by_contra hx
    have hc := congrFun (isDomainBetween_iff.mp hD).1 p
    have h1 := hD0 (H.alphaRight (H.alphaNext.symm p))
    have h2 := H.generatorChain_eq_zero_or_eq_one y p
    have h3 := hD0 r
    simp only [alphaArcBoundary_apply, alphaBoundary_apply,
      alphaLeft_alphaNext_symm_eq_betaLeft hr hα hβ, hα, hDα, hDβ, Pi.sub_apply,
      H.generatorChain_apply x p, ite_eq_right hx, Pi.zero_apply] at hc h1 h3
    omega
  -- The bigon is a counted domain from `x` below `D`, so the two end at the same generator.
  obtain ⟨z, hz'⟩ := H.exists_point_eq_update x (q := H.alphaNext p) (by
    rw [← betaNext_eq_alphaNext_of_cornerCount_eq_two hr hα hβ, beta_betaNext,
      betaNext_eq_alphaNext_of_cornerCount_eq_two hr hα hβ, alpha_alphaNext, ← H.beta_coe,
      ← H.point_apply, hx])
  rw [alpha_alphaNext] at hz'
  have hBm := single_mem_hatDomains_of_cornerCount_eq_two (χ := χ) (isNice_iff.mp h r hz).1 hr hz
    hα hβ hx hz'
  have hle := single_le_of_mem_hatDomains hDm hDr
  obtain rfl : z = y := h.right_eq_of_mem_hatDomains_of_le hDm hBm hle
  exact ⟨(h.weaklyAdmissibleAt z).eq_of_mem_hatDomains_of_le hDm hBm hle, hx, hz'⟩

/-- **The coefficients at the two ends of a bigon.** In a nice diagram, let every domain
counted from `x` to `y` cover the bigon `r`, which contains no basepoint, to the left of the `α`-arc
and to the right of the `β`-arc starting at `p`, and neither of the regions across these two arcs.
Then the coefficient of `y` in the hat differential of `x` is one if `x` uses `p` and `y` uses the
other end of the two arcs instead, and zero otherwise. -/
theorem IsNice.hatCoefficient_eq_ite_of_cornerCount_eq_two (h : H.IsNice χ)
    (hr : H.cornerCount r = 2) (hz : ∀ z, H.basepoint z ≠ r) (hα : H.alphaLeft p = r)
    (hβ : H.betaRight p = r)
    (hD : ∀ D ∈ H.hatDomains χ x y,
      D r ≠ 0 ∧ D (H.alphaRight p) = 0 ∧ D (H.betaLeft p) = 0) :
    H.hatCoefficient χ x y = open scoped Classical in
      if H.point x (H.alpha p) = p ∧
        H.point y = Function.update (H.point x) (H.alpha p) (H.alphaNext p) then 1 else 0 := by
  split_ifs with hxy
  · exact hatCoefficient_eq_one_of_cornerCount_eq_two (h.weaklyAdmissibleAt y)
      (isNice_iff.mp h r hz).1 hr hz hα hβ hxy.1 hxy.2 fun D hDm => (hD D hDm).1
  · by_contra hne
    obtain ⟨D, hDm⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero hne
    obtain ⟨hr', hα', hβ'⟩ := hD D hDm
    exact hxy (h.eq_single_of_mem_hatDomains_of_cornerCount_eq_two hr hα hβ hDm hr' hα' hβ').2

end Domain

end HeegaardRegionSystem

end TauCeti
