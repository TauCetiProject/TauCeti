/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount.Rigid
public import TauCeti.Geometry.Symplectic.JHolomorphic.PointConfigurationCount

/-!
# Point configurations in the class of a candidate through all the points

Let `S` be a candidate image that passes through all of finitely many points, and suppose that
some additive functional `f` on the group of classes bounds the number of points on every other
candidate, while `f [S]` is smaller than the total number of points. For an embedded
pseudoholomorphic curve `S` in a four-manifold, positivity of intersections makes the intersection
number with `S` such a functional as soon as there are more than `[S] · [S]` points, since the
points on another curve are among its intersections with `S`. If the candidates moreover have
positive area, then the only point configuration in the class `[S]` is `S` itself, with multiplicity
one (`TauCeti.pointConfigurations_eq_singleton`), so the weighted count in this class through the
points is the weight `w S 1` (`TauCeti.pointConfigurationCount_eq_of_card_lt`).

Indeed, the components of a configuration `l` in the class `[S]` cover the points. If `S` were not
among them, there would be at most `∑ l c f [c] = f [S]` points. So `S` is a component, and it
exhausts the area of the class.

For the multiples of a class on which some functional is negative no points are needed; see
`TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount.Rigid`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

namespace TauCeti

variable {ι H P R : Type*} [AddCommMonoid H] [Fintype P] {r : ι → ι → Prop} {cls : ι → H}
  {pts : ι → Finset P} {s : Set ι} {ω : H →+ ℝ} {f : H →+ ℤ} {S : ι}

/-- **Point configurations in the class of a candidate through all the points.** Suppose that the
candidates have positive area, that the candidate `S` contains all the points, and that an additive
functional `f` is at least the number of points on every other candidate, but smaller on the class
of `S` than the total number of points. Then the only point configuration in the class of `S` is `S`
with multiplicity one. -/
theorem pointConfigurations_eq_singleton (hpos : ∀ c ∈ s, 0 < ω (cls c)) (hS : S ∈ s)
    (hSpts : ∀ p, p ∈ pts S) (hfS : f (cls S) < Fintype.card P)
    (hf : ∀ c ∈ s, c ≠ S → ((pts c).card : ℤ) ≤ f (cls c)) :
    pointConfigurations r cls pts s (cls S) = {Finsupp.single S 1} := by
  have hsingle : Finsupp.single S 1 ∈ compatibleConfigurations r cls s (cls S) := by
    simpa using single_mem_compatibleConfigurations_nsmul (r := r) (cls := cls) hS 1
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_pointConfigurations.2 ⟨hsingle, fun p ↦
    ⟨S, by simp, hSpts p⟩⟩, fun l hl ↦ ?_⟩
  have hl' := mem_compatibleConfigurations.1 (pointConfigurations_subset hl)
  refine eq_single_of_mem_compatibleConfigurations_nsmul hpos hS
    (by simpa using pointConfigurations_subset hl)
    (Nat.one_le_iff_ne_zero.2 fun hlS ↦ hfS.not_ge ?_)
  -- If `S` is not a component, the components have at most `f (cls S)` points altogether.
  calc (Fintype.card P : ℤ) ≤ ∑ c ∈ l.support, ((pts c).card : ℤ) :=
        mod_cast card_le_sum_card_of_mem_pointConfigurations hl
    _ ≤ ∑ c ∈ l.support, l c • f (cls c) := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        have hc0 := Finsupp.mem_support_iff.1 hc
        have h := hf c (hl'.1 hc) fun h ↦ hc0 (h ▸ hlS)
        exact h.trans (le_self_nsmul ((Nat.cast_nonneg _).trans h) hc0)
    _ = f (cls S) := by
        rw [← hl'.2.2, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
        simp only [map_nsmul]

/-- **The count in the class of a candidate through all the points.** Under the hypotheses of
`TauCeti.pointConfigurations_eq_singleton`, the weighted count through the points in the class of
`S` is the weight `w S 1` of `S` with multiplicity one. -/
theorem pointConfigurationCount_eq_of_card_lt [CommSemiring R] {w : ι → ℕ → R}
    (hpos : ∀ c ∈ s, 0 < ω (cls c)) (hS : S ∈ s) (hSpts : ∀ p, p ∈ pts S)
    (hfS : f (cls S) < Fintype.card P)
    (hf : ∀ c ∈ s, c ≠ S → ((pts c).card : ℤ) ≤ f (cls c)) :
    pointConfigurationCount r cls pts w s (cls S) = w S 1 := by
  rw [pointConfigurationCount_def, pointConfigurations_eq_singleton hpos hS hSpts hfS hf,
    finsum_mem_singleton, Finsupp.prod, Finsupp.support_single S one_ne_zero,
    Finset.prod_singleton, Finsupp.single_eq_same]

end TauCeti
