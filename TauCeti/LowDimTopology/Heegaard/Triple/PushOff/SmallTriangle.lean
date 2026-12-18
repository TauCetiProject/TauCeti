/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Triple.PushOff.Admissibility
public import TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap
public import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# The small triangles of the push-off triple

Let `(Σ, α, β, γ, z)` be the push-off triple `TauCeti.HeegaardRegionSystem.pushOffTriple` of a
pointed Heegaard diagram `H = (Σ, α, β, z)`: every `γⱼ` is a push-off of `βⱼ` to its right, with a
finger back across `βⱼ` just after a chosen point `pⱼ ∈ α ∩ βⱼ`, and `γⱼ` meets `βⱼ` in the two
points `θⱼ⁰`, `θⱼ¹` of the finger. Ozsváth and Szabó compare the Floer complexes of `(α, β)` and
`(α, γ)` by the triangle map `x ↦ F(x ⊗ Θ)` at the top generator `Θ = (θ₁⁰, …, θₙ⁰)` of `(β, γ)`,
and the first step is that every generator `x` of `(α, β)` is joined to its copy `x'` in `(α, γ)`
by a thin triangle, of index zero when the pieces of the thin regions are disks (`χ = 1` on
them). This file constructs these triangles on the incidence data and shows that, for a weakly
admissible `H` whose thin-region pieces are disks, the small triangle is the only domain counted
by the hat triangle map from `x ⊗ Θ` to `x'`.

* **Positions along the `β`-curves.** The points of `α ∩ βⱼ` are numbered by their position along
  `βⱼ`, starting after the chosen point `pⱼ`, which comes last
  (`TauCeti.HeegaardRegionSystem.pushOffBetaPosition`).
* **The small triangle.** The thin region between `βⱼ` and `γⱼ` is cut into pieces, one starting at
  each point of `βⱼ`. The small triangle of `x` is the sum, over `j`, of the pieces from the point
  `xⱼ` of `x` on `βⱼ` forward to `pⱼ`: the pieces starting at the points of position at least that
  of `xⱼ` (`TauCeti.HeegaardRegionSystem.pushOffSmallTriangle`). Its boundary runs along `α` from
  `xⱼ` to its copy `xⱼ'`, along `γⱼ` from `xⱼ'` to `θⱼ⁰`, and back along `βⱼ` to `xⱼ`
  (`TauCeti.HeegaardRegionSystem.isTriangleDomain_pushOffSmallTriangle`).
* **Its Maslov index.** For a domain carried by the pieces starting at the points of `α ∩ β`,
  every piece being a disk, Sarkar's Euler measure, point measures and intersection number reduce
  to the multiplicities of the pieces next to each point. For the small triangle the Euler measure,
  the point measures at `x` and at `x'` are each `n / 4` and `∂_β D · ∂_γ D = -n / 4`, so its
  Maslov index is `0` (`TauCeti.HeegaardRegionSystem.maslovIndex_pushOffSmallTriangle`).
* **Uniqueness.** Two triangle domains with the same corners and basepoint multiplicities differ by
  a triply periodic domain, which is a periodic domain of `H` plus thin annuli. If `H` is weakly
  admissible and the other domain is nonnegative, the periodic domain of `H` vanishes, and
  nonnegativity on the bigon and on the piece starting at `θⱼ¹` kills the annuli, following the
  annulus argument of `TauCeti.HeegaardRegionSystem.weaklyAdmissible_pushOffTriple_iff`
  (`TauCeti.HeegaardRegionSystem.eq_zero_of_mem_triplyPeriodicDomains_pushOffTriple`). Hence, when
  moreover the pieces of the thin regions are disks, the hat triangle domains from `x ⊗ Θ` to `x'`
  are exactly the small triangle
  (`TauCeti.HeegaardRegionSystem.hatTriangleDomains_pushOffTriple_pushOffTheta_zero`), and the
  coefficient of `x'` in `F(x ⊗ Θ)` is `1`
  (`TauCeti.HeegaardRegionSystem.hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero`).

The other coefficients of `F(x ⊗ Θ)`, which Ozsváth and Szabó control by an area filtration, and
the minus flavor, in which periodic domains of `H` with positive basepoint multiplicity also
contribute, are not treated here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.pushOffBetaPosition`: the position of a point along its `β`-curve,
  counted from the point after the chosen point.
* `TauCeti.HeegaardRegionSystem.pushOffSmallTriangle`: the small triangle of a generator.

## Main results

* `TauCeti.HeegaardRegionSystem.isTriangleDomain_pushOffSmallTriangle`: the small triangle of `x`
  is a triangle domain with corners `x`, `Θ` and `x'`.
* `TauCeti.HeegaardRegionSystem.maslovIndex_pushOffSmallTriangle`: its Maslov index is zero when
  the pieces of the thin regions are disks (`χ = 1` on them).
* `TauCeti.HeegaardRegionSystem.hatTriangleDomains_pushOffTriple_pushOffTheta_zero` and
  `TauCeti.HeegaardRegionSystem.hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero`: for a
  weakly admissible `H` whose thin-region pieces are disks (`χ = 1` on them), the small triangle is
  the only hat triangle domain from `x ⊗ Θ` to `x'`, so the coefficient of `x'` in `F(x ⊗ Θ)` is
  `1`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §9 (the small triangles from
  `x ⊗ Θ` to the nearest generator `x'` when `γ` is a small isotopic translate of `β`).
* S. Sarkar, *Maslov index formulas for Whitney n-gons*, J. Symplectic Geom. **9** (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673), §2 (the Maslov index of a triangle
  domain from its Euler measure, point measures and boundary intersection number) and Theorem 3.5
  (a domain of a triangle that is a disjoint union of small triangles has Maslov index zero).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

open Equiv Equiv.Perm Finset

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {p : Fin n → Point}

/-! ### Positions along the `β`-curves -/

section Position

variable (hp : ∀ j, H.beta (p j) = j)

/-- Every point has positive period under the successor along the `β`-curves. -/
private theorem minimalPeriod_betaNext_pos (q : Point) :
    0 < Function.minimalPeriod H.betaNext q := by
  have := H.pointFintype
  exact H.betaNext.minimalPeriod_pos q

include hp in
/-- Every point `q` of `α ∩ β` lies on the cycle of the successor along its `β`-curve through the
point after the chosen point of that curve. -/
private theorem sameCycle_betaNext_pushOffStart (q : Point) :
    H.betaNext.SameCycle (H.betaNext (p (H.beta q))) q :=
  H.sameCycle_betaNext_of_beta_eq (by simp [hp])

variable (H p) in
/-- The position of a point `q` of `α ∩ β` along its `β`-curve `βⱼ`: the number of steps forward
along `βⱼ` from the point after the chosen point `p j` to `q`, read off the enumeration
`Equiv.Perm.cycleIterateEquiv` of the cycle of `βⱼ` from that point. The chosen point has the
largest position on its curve (`TauCeti.HeegaardRegionSystem.pushOffBetaPosition_le`). -/
noncomputable def pushOffBetaPosition (q : Point) : ℕ :=
  (H.betaNext.cycleIterateEquiv _ (minimalPeriod_betaNext_pos _)).symm
    ⟨q, sameCycle_betaNext_pushOffStart hp q⟩

/-- The position of `q` is its iterate index in the enumeration
`Equiv.Perm.cycleIterateEquiv` of the cycle of its `β`-curve from the point `a` after the chosen
point. The point `a` is a variable, so that this equation applies after `a` has been rewritten. -/
theorem pushOffBetaPosition_eq {q a : Point} (ha : H.betaNext (p (H.beta q)) = a)
    (hpos : 0 < Function.minimalPeriod H.betaNext a) (hq : H.betaNext.SameCycle a q) :
    H.pushOffBetaPosition p hp q = (Perm.cycleIterateEquiv H.betaNext a hpos).symm ⟨q, hq⟩ := by
  subst ha
  rfl

/-- Going forward along its `β`-curve from the point after the chosen point, a point is reached
after as many steps as its position. -/
theorem pow_pushOffBetaPosition_apply (q : Point) :
    (H.betaNext ^ H.pushOffBetaPosition p hp q) (H.betaNext (p (H.beta q))) = q := by
  rw [pushOffBetaPosition_eq hp rfl (minimalPeriod_betaNext_pos _)
    (sameCycle_betaNext_pushOffStart hp q)]
  exact H.betaNext.pow_cycleIterateEquiv_symm_apply _ _ _

/-- The position of `q` is at most any number of steps leading to `q` from the point after the
chosen point. -/
theorem pushOffBetaPosition_le_of_pow_eq {q : Point} {k : ℕ}
    (hk : (H.betaNext ^ k) (H.betaNext (p (H.beta q))) = q) : H.pushOffBetaPosition p hp q ≤ k := by
  rw [pushOffBetaPosition_eq hp rfl (minimalPeriod_betaNext_pos _)
    (sameCycle_betaNext_pushOffStart hp q)]
  exact H.betaNext.cycleIterateEquiv_symm_le_of_pow_apply_eq _ _
    ⟨q, sameCycle_betaNext_pushOffStart hp q⟩ hk

/-- Two points of the same `β`-curve with the same position are equal. -/
theorem eq_of_pushOffBetaPosition_eq {q q' : Point} (h : H.beta q = H.beta q')
    (h' : H.pushOffBetaPosition p hp q = H.pushOffBetaPosition p hp q') : q = q' := by
  have e := pow_pushOffBetaPosition_apply hp q
  rw [h, h'] at e
  exact e.symm.trans (pow_pushOffBetaPosition_apply hp q')

/-- The point after the chosen point is the only point of position zero. -/
theorem pushOffBetaPosition_eq_zero_iff {q : Point} :
    H.pushOffBetaPosition p hp q = 0 ↔ p (H.beta q) = H.betaNext.symm q := by
  rw [pushOffBetaPosition_eq hp rfl (minimalPeriod_betaNext_pos _)
    (sameCycle_betaNext_pushOffStart hp q), Perm.cycleIterateEquiv_symm_eq_zero_iff,
    Equiv.eq_symm_apply, eq_comm]

/-- Going one step forward along a `β`-curve increases the position by one, except from the chosen
point. -/
theorem pushOffBetaPosition_eq_add_one {q : Point} (hq : p (H.beta q) ≠ H.betaNext.symm q) :
    H.pushOffBetaPosition p hp q = H.pushOffBetaPosition p hp (H.betaNext.symm q) + 1 := by
  obtain ⟨r, rfl⟩ := H.betaNext.surjective q
  rw [Equiv.symm_apply_apply, H.beta_betaNext] at hq
  rw [Equiv.symm_apply_apply, pushOffBetaPosition_eq hp rfl (minimalPeriod_betaNext_pos _)
    (sameCycle_betaNext_pushOffStart hp r), pushOffBetaPosition_eq hp (by rw [H.beta_betaNext])
    (minimalPeriod_betaNext_pos _) (sameCycle_betaNext_pushOffStart hp r).apply_right]
  exact H.betaNext.cycleIterateEquiv_symm_apply_right_val _ _
    ⟨r, sameCycle_betaNext_pushOffStart hp r⟩ fun h => hq (H.betaNext.injective h).symm

/-- The chosen point of a `β`-curve has the largest position on it: going forward from the point
after it, it is reached last. -/
theorem pushOffBetaPosition_le (q : Point) :
    H.pushOffBetaPosition p hp q ≤ H.pushOffBetaPosition p hp (p (H.beta q)) := by
  have h := H.betaNext.cycleIterateEquiv_symm_le_symm_apply_symm _ (minimalPeriod_betaNext_pos _)
    ⟨q, sameCycle_betaNext_pushOffStart hp q⟩
  rwa [← pushOffBetaPosition_eq hp rfl,
    ← pushOffBetaPosition_eq hp (by rw [Equiv.symm_apply_apply, hp]), Equiv.symm_apply_apply] at h

end Position

/-! ### Domains carried by the pieces starting at the points of `α ∩ β` -/

section Thin

variable {hp : ∀ j, H.beta (p j) = j} {D : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}

/-- The `α`-boundary of a domain carried by the pieces starting at the points of `α ∩ β`: the short
`α`-arc between a point `q` and its copy `q'` separates the piece starting at `q` from the piece
ending at `q`. -/
private theorem alphaArcBoundary_alphaBoundary_pushOffTriple (hinl : ∀ r, D (.inl r) = 0) :
    (H.pushOffTriple p hp).alphaArcBoundary ((H.pushOffTriple p hp).alphaBoundary D) =
      Sum.elim (fun q => D (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) - D (.inr (.inl q)))
        fun q => D (.inr (.inl q)) - D (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) := by
  funext y
  obtain ⟨q, rfl | rfl⟩ := H.exists_eq_pushOffAlphaFirst_or_eq_pushOffAlphaSecond y <;>
    by_cases hq : H.IsPositiveCrossing q <;>
    simp [pushOffTriple_alphaLeft_pushOffAlphaFirst_of_isPositiveCrossing,
      pushOffTriple_alphaRight_pushOffAlphaFirst_of_isPositiveCrossing,
      pushOffTriple_alphaLeft_pushOffAlphaFirst_of_not_isPositiveCrossing,
      pushOffTriple_alphaRight_pushOffAlphaFirst_of_not_isPositiveCrossing, hq, hinl] <;>
    simp [pushOffAlphaFirst_of_isPositiveCrossing, pushOffAlphaFirst_of_not_isPositiveCrossing,
      pushOffAlphaSecond_of_isPositiveCrossing, pushOffAlphaSecond_of_not_isPositiveCrossing, hq]

/-- The `β`-boundary of a domain carried by the pieces starting at the points of `α ∩ β`. -/
private theorem betaArcBoundary_betaBoundary_pushOffTriple (hinl : ∀ r, D (.inl r) = 0)
    (hθ : ∀ y, D (.inr (.inr y)) = 0) :
    (H.pushOffTriple p hp).betaArcBoundary ((H.pushOffTriple p hp).betaBoundary D) =
      Sum.elim (fun q => D (.inr (.inl q)) - D (.inr ((H.pushOffBetaNext p hp).symm (.inl q))))
        fun y => if y.2 = 0 then -D (.inr (.inl (p y.1))) else 0 := by
  funext y
  rcases y with q | ⟨j, k⟩
  · simp [hinl, neg_add_eq_sub]
  · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp [hinl, hθ]

/-- The `γ`-boundary of a domain carried by the pieces starting at the points of `α ∩ β`. -/
private theorem gammaArcBoundary_gammaBoundary_pushOffTriple (hinl : ∀ r, D (.inl r) = 0)
    (hθ : ∀ y, D (.inr (.inr y)) = 0) :
    (H.pushOffTriple p hp).gammaArcBoundary ((H.pushOffTriple p hp).gammaBoundary D) =
      Sum.elim (fun y => if y.2 = 0 then D (.inr (.inl (p y.1))) else 0)
        fun q => D (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) - D (.inr (.inl q)) := by
  funext y
  rcases y with ⟨j, k⟩ | q
  · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
      simp [hinl, hθ, pushOffGammaNext_symm_inl_zero, pushOffGammaNext_symm_inl_one]
  · simp [hinl]

/-- The point measure at a point `q` of `α ∩ β` of a domain carried by the pieces starting at the
points of `α ∩ β`: a quarter of the multiplicities of the pieces starting and ending at `q`. -/
private theorem alphaBetaPointMeasure_pushOffTriple (hinl : ∀ r, D (.inl r) = 0) (q : Point) :
    (H.pushOffTriple p hp).alphaBetaPointMeasure D q =
      ((D (.inr (.inl q)) + D (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) : ℤ) : ℚ) / 4 := by
  rw [HeegaardTripleRegionSystem.alphaBetaPointMeasure_apply_beta]
  simp [hinl, add_comm]

/-- The point measure at the copy `q'` of a point `q` of a domain carried by the pieces starting at
the points of `α ∩ β`: the same as at `q`. -/
private theorem alphaGammaPointMeasure_pushOffTriple (hinl : ∀ r, D (.inl r) = 0) (q : Point) :
    (H.pushOffTriple p hp).alphaGammaPointMeasure D q =
      ((D (.inr (.inl q)) + D (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) : ℤ) : ℚ) / 4 := by
  rw [HeegaardTripleRegionSystem.alphaGammaPointMeasure_apply_gamma]
  simp [hinl, add_comm]

/-- The point measures at `θⱼ⁰` and `θⱼ¹` of a domain carried by the pieces starting at the points
of `α ∩ β`: only the piece starting at `pⱼ`, which ends at `θⱼ⁰`, meets them. -/
private theorem betaGammaPointMeasure_pushOffTriple (hinl : ∀ r, D (.inl r) = 0)
    (hθ : ∀ y, D (.inr (.inr y)) = 0) (y : Fin n × Fin 2) :
    (H.pushOffTriple p hp).betaGammaPointMeasure D y =
      if y.2 = 0 then (D (.inr (.inl (p y.1))) : ℚ) / 4 else 0 := by
  obtain ⟨j, k⟩ := y
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
    simp [HeegaardTripleRegionSystem.betaGammaPointMeasure_apply, hinl, hθ]

/-- Summing the multiplicities of the pieces ending at the points of `α ∩ β` misses only the
pieces ending at the points `θⱼ⁰`, which start at the chosen points. -/
private theorem sum_pushOffBetaNext_symm_pushOffTriple [Fintype Point]
    (hθ : ∀ y, D (.inr (.inr y)) = 0) :
    ∑ q, D (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) =
      ∑ q, D (.inr (.inl q)) - ∑ j, D (.inr (.inl (p j))) := by
  have h := Equiv.sum_comp (H.pushOffBetaNext p hp).symm fun y => D (.inr y)
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    pushOffBetaNext_symm_inr_zero, pushOffBetaNext_symm_inr_one, hθ, add_zero,
    sum_const_zero] at h
  linarith

/-- The intersection number `∂_β D · ∂_γ D` of a domain carried by the pieces starting at the
points of `α ∩ β`: its `β`- and `γ`-boundaries meet only at the points `θⱼ⁰`, where the piece
starting at `pⱼ` has a corner. -/
private theorem betaGammaIntersection_pushOffTriple (hinl : ∀ r, D (.inl r) = 0)
    (hθ : ∀ y, D (.inr (.inr y)) = 0) :
    (H.pushOffTriple p hp).betaGammaIntersection D D =
      -(∑ j, D (.inr (.inl (p j))) ^ 2 : ℤ) / 4 := by
  rw [HeegaardTripleRegionSystem.betaGammaIntersection_apply]
  simp [Fintype.sum_prod_type, hinl, hθ, pushOffGammaNext_symm_inl_zero,
    pushOffGammaNext_symm_inl_one, sq, neg_div]

section Measure

variable [Fintype Point] [Fintype Region]

/-- The Euler measure of a domain carried by the pieces starting at the points of `α ∩ β`, when
these pieces are disks, is a quarter of the multiplicities of the pieces starting at the chosen
points: every other piece has four corners. -/
private theorem eulerMeasure_pushOffTriple {χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}
    (hχ : ∀ q, χ (.inr (.inl q)) = 1) (hinl : ∀ r, D (.inl r) = 0)
    (hθ : ∀ y, D (.inr (.inr y)) = 0) :
    (H.pushOffTriple p hp).eulerMeasure χ D = (∑ j, D (.inr (.inl (p j))) : ℤ) / 4 := by
  have hsum : ∑ q, (D (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) : ℚ) =
      ∑ q, (D (.inr (.inl q)) : ℚ) - ∑ j, (D (.inr (.inl (p j))) : ℚ) := by
    exact_mod_cast sum_pushOffBetaNext_symm_pushOffTriple (hp := hp) hθ
  -- Each of the four sums in the Euler measure, in terms of the pieces next to the points.
  have hr : ∑ r, (χ r : ℚ) * D r = ∑ q, (D (.inr (.inl q)) : ℚ) := by
    simp [Fintype.sum_sum_type, hinl, hθ, hχ]
  have hab : ∑ q, (H.pushOffTriple p hp).alphaBetaPointMeasure D q =
      (∑ q, (D (.inr (.inl q)) : ℚ) +
        ∑ q, (D (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) : ℚ)) / 4 := by
    rw [Fintype.sum_congr _ _ (alphaBetaPointMeasure_pushOffTriple hinl)]
    simp [← sum_div, sum_add_distrib]
  have hag : ∑ q, (H.pushOffTriple p hp).alphaGammaPointMeasure D q =
      (∑ q, (D (.inr (.inl q)) : ℚ) +
        ∑ q, (D (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) : ℚ)) / 4 := by
    rw [Fintype.sum_congr _ _ (alphaGammaPointMeasure_pushOffTriple hinl)]
    simp [← sum_div, sum_add_distrib]
  have hbg : ∑ y, (H.pushOffTriple p hp).betaGammaPointMeasure D y =
      (∑ j, (D (.inr (.inl (p j))) : ℚ)) / 4 := by
    rw [Fintype.sum_congr _ _ (betaGammaPointMeasure_pushOffTriple hinl hθ)]
    simp [Fintype.sum_prod_type, ← sum_div]
  rw [HeegaardTripleRegionSystem.eulerMeasure_apply, hr, hab, hbg, hag, hsum]
  push_cast
  ring

end Measure

end Thin

/-! ### The small triangles -/

section Triangle

variable {hp : ∀ j, H.beta (p j) = j}

/-- The point of a generator of the diagram `(α, β)` of the push-off triple on the `β`-curve `j`
lies on `j`. -/
private theorem beta_betaPoint_pushOffTriple (x : (H.pushOffTriple p hp).alphaBeta.Generator)
    (j : Fin n) : H.beta ((H.pushOffTriple p hp).alphaBeta.betaPoint x j) = j := by
  simpa using (H.pushOffTriple p hp).alphaBeta.beta_betaPoint x j

open scoped Classical in
/-- **The small triangle** of a generator `x` of the diagram `(α, β)` of the push-off triple: along
every `β`-curve `βⱼ`, the sum of the pieces of the thin region between `βⱼ` and `γⱼ` from the point
`xⱼ` of `x` on `βⱼ` forward to the chosen point `pⱼ`, that is of the pieces starting at the points
of `α ∩ βⱼ` whose position is at least that of `xⱼ`. It is the domain of the thin triangle with
corners `x`, the top generator `Θ` of `(β, γ)` and the copy `x'` of `x`
(`TauCeti.HeegaardRegionSystem.isTriangleDomain_pushOffSmallTriangle`). -/
noncomputable def pushOffSmallTriangle (x : (H.pushOffTriple p hp).alphaBeta.Generator) :
    Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ :=
  Sum.elim 0 (Sum.elim (fun q => if H.pushOffBetaPosition p hp
    ((H.pushOffTriple p hp).alphaBeta.betaPoint x (H.beta q)) ≤ H.pushOffBetaPosition p hp q
      then 1 else 0) 0)

variable (x : (H.pushOffTriple p hp).alphaBeta.Generator)

@[simp]
theorem pushOffSmallTriangle_inl (r : Region) : H.pushOffSmallTriangle x (.inl r) = 0 :=
  (rfl)

open scoped Classical in
theorem pushOffSmallTriangle_inr_inl (q : Point) :
    H.pushOffSmallTriangle x (.inr (.inl q)) = if H.pushOffBetaPosition p hp
      ((H.pushOffTriple p hp).alphaBeta.betaPoint x (H.beta q)) ≤ H.pushOffBetaPosition p hp q
        then 1 else 0 :=
  (rfl)

@[simp]
theorem pushOffSmallTriangle_inr_inr (y : Fin n × Fin 2) :
    H.pushOffSmallTriangle x (.inr (.inr y)) = 0 :=
  (rfl)

theorem pushOffSmallTriangle_nonneg : 0 ≤ H.pushOffSmallTriangle x := by
  rintro (r | q | y)
  · simp
  · rw [pushOffSmallTriangle_inr_inl]
    split_ifs <;> simp
  · simp

/-- The small triangle contains the piece starting at every chosen point. -/
@[simp]
theorem pushOffSmallTriangle_inr_inl_self (j : Fin n) :
    H.pushOffSmallTriangle x (.inr (.inl (p j))) = 1 := by
  have h := pushOffBetaPosition_le hp ((H.pushOffTriple p hp).alphaBeta.betaPoint x j)
  rw [beta_betaPoint_pushOffTriple] at h
  simp [pushOffSmallTriangle_inr_inl, hp, h]

/-- **The corners of the small triangle.** The multiplicity of the small triangle of `x` on the
piece starting at a point `q` of `α ∩ β`, minus that on the piece ending at `q`, is `1` when `q`
is a point of `x` and `0` otherwise. -/
theorem pushOffSmallTriangle_inr_inl_sub (q : Point) :
    H.pushOffSmallTriangle x (.inr (.inl q)) -
        H.pushOffSmallTriangle x (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) =
      (H.pushOffTriple p hp).alphaBeta.generatorChain x q := by
  classical
  set d := H.pushOffBetaPosition p hp ((H.pushOffTriple p hp).alphaBeta.betaPoint x (H.beta q))
  have hd : H.pushOffBetaPosition p hp q = d ↔
      (H.pushOffTriple p hp).alphaBeta.betaPoint x (H.beta q) = q :=
    ⟨fun h => eq_of_pushOffBetaPosition_eq hp (beta_betaPoint_pushOffTriple x _) h.symm,
      fun h => by rw [← h]⟩
  rw [HeegaardIntersectionSystem.generatorChain_apply,
    HeegaardIntersectionSystem.point_alpha_eq_iff_betaPoint_beta_eq, pushOffTriple_alphaBeta_beta,
    ← hd, pushOffSmallTriangle_inr_inl]
  rcases pushOffBetaNext_symm_inl_eq_or hp q with ⟨h, hne⟩ | ⟨h, hq⟩
  · rw [h, pushOffSmallTriangle_inr_inl, H.beta_betaNext_symm,
      pushOffBetaPosition_eq_add_one hp hne]
    split_ifs <;> omega
  · rw [h, pushOffSmallTriangle_inr_inr, (pushOffBetaPosition_eq_zero_iff hp).2 hq]
    split_ifs <;> omega

variable {x} {x' : (H.pushOffTriple p hp).alphaGamma.Generator}

/-- **The small triangles of the push-off triple.** Let `x` be a generator of `(α, β)` and `x'`
the generator of `(α, γ)` at the copies of its points. Then the small triangle of `x` is a triangle
domain with corners `x`, the top generator `Θ` of `(β, γ)` and `x'`. -/
theorem isTriangleDomain_pushOffSmallTriangle
    (hx' : (H.pushOffTriple p hp).alphaGamma.point x' = (H.pushOffTriple p hp).alphaBeta.point x) :
    (H.pushOffTriple p hp).IsTriangleDomain x (H.pushOffTheta p hp 0) x'
      (H.pushOffSmallTriangle x) := by
  classical
  have hchain (q : Point) : (H.pushOffTriple p hp).alphaGamma.generatorChain x' q =
      (H.pushOffTriple p hp).alphaBeta.generatorChain x q := by
    simp only [HeegaardIntersectionSystem.generatorChain_apply, hx', pushOffTriple_alphaGamma_alpha,
      pushOffTriple_alphaBeta_alpha]
  have hsub := pushOffSmallTriangle_inr_inl_sub x
  refine HeegaardTripleRegionSystem.isTriangleDomain_iff.2
    ⟨?_, ?_, ?_⟩
  · rw [alphaArcBoundary_alphaBoundary_pushOffTriple (pushOffSmallTriangle_inl x)]
    funext y
    rcases y with q | q
    · simp only [Sum.elim_inl, Pi.neg_apply, ← hsub]
      ring
    · simp only [Sum.elim_inr, hchain, hsub]
  · rw [betaArcBoundary_betaBoundary_pushOffTriple (pushOffSmallTriangle_inl x)
      (pushOffSmallTriangle_inr_inr x)]
    funext y
    rcases y with q | ⟨j, k⟩
    · simp [hsub]
    · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp
  · rw [gammaArcBoundary_gammaBoundary_pushOffTriple (pushOffSmallTriangle_inl x)
      (pushOffSmallTriangle_inr_inr x)]
    funext y
    rcases y with ⟨j, k⟩ | q
    · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp
    · simp only [Sum.elim_inr, Pi.neg_apply, hchain, ← hsub]
      ring

/-- At a point of `x`, the small triangle of `x` contains the piece starting at that point but not
the piece ending there. -/
private theorem pushOffSmallTriangle_add_of_generatorChain_eq_one {q : Point}
    (hq : (H.pushOffTriple p hp).alphaBeta.generatorChain x q = 1) :
    H.pushOffSmallTriangle x (.inr (.inl q)) +
      H.pushOffSmallTriangle x (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) = 1 := by
  have h := pushOffSmallTriangle_inr_inl_sub x q
  have h₁ : H.pushOffSmallTriangle x (.inr (.inl q)) ≤ 1 := by
    rw [pushOffSmallTriangle_inr_inl]
    split_ifs <;> simp
  have h₀ := pushOffSmallTriangle_nonneg x (.inr ((H.pushOffBetaNext p hp).symm (.inl q)))
  simp only [Pi.zero_apply] at h₀
  omega

/-- **The small triangles have Maslov index zero**, for region Euler characteristics `χ` that are
`1` on the pieces of the thin regions starting at the points of `α ∩ β`, which are disks. -/
theorem maslovIndex_pushOffSmallTriangle [Fintype Point] [Fintype Region]
    {χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ} (hχ : ∀ q, χ (.inr (.inl q)) = 1)
    (hx' : (H.pushOffTriple p hp).alphaGamma.point x' = (H.pushOffTriple p hp).alphaBeta.point x) :
    (H.pushOffTriple p hp).maslovIndex χ x x' (H.pushOffSmallTriangle x) = 0 := by
  classical
  have hinl := pushOffSmallTriangle_inl (hp := hp) x
  have hθ := pushOffSmallTriangle_inr_inr (hp := hp) x
  have hpt (i : Fin n) : (((H.pushOffSmallTriangle x (.inr (.inl
      ((H.pushOffTriple p hp).alphaBeta.point x i))) + H.pushOffSmallTriangle x
        (.inr ((H.pushOffBetaNext p hp).symm
          (.inl ((H.pushOffTriple p hp).alphaBeta.point x i))))) : ℤ) : ℚ) / 4 = 1 / 4 := by
    rw [pushOffSmallTriangle_add_of_generatorChain_eq_one
      (HeegaardIntersectionSystem.generatorChain_point _ _ i)]
    simp
  -- The Euler measure and the point measures at `x` and at `x'` are each `n / 4`, and the
  -- intersection number `∂_β D · ∂_γ D` is `-n / 4`.
  rw [HeegaardTripleRegionSystem.maslovIndex_apply, eulerMeasure_pushOffTriple hχ hinl hθ,
    betaGammaIntersection_pushOffTriple hinl hθ,
    HeegaardTripleRegionSystem.alphaBetaGeneratorPointMeasure_apply,
    HeegaardTripleRegionSystem.alphaGammaGeneratorPointMeasure_apply, hx']
  simp only [alphaBetaPointMeasure_pushOffTriple hinl, alphaGammaPointMeasure_pushOffTriple hinl,
    hpt, pushOffSmallTriangle_inr_inl_self, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Int.cast_natCast]
  ring

/-- **The small triangle is counted by the hat triangle map**: it is a nonnegative triangle domain
with corners `x`, `Θ`, `x'`, with multiplicity zero at every basepoint and Maslov index zero, when
the pieces of the thin regions are disks. -/
theorem pushOffSmallTriangle_mem_hatTriangleDomains [Fintype Point] [Fintype Region]
    {χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ} (hχ : ∀ q, χ (.inr (.inl q)) = 1)
    (hx' : (H.pushOffTriple p hp).alphaGamma.point x' = (H.pushOffTriple p hp).alphaBeta.point x) :
    H.pushOffSmallTriangle x ∈
      (H.pushOffTriple p hp).hatTriangleDomains χ x (H.pushOffTheta p hp 0) x' :=
  HeegaardTripleRegionSystem.mem_hatTriangleDomains_iff.2
    ⟨isTriangleDomain_pushOffSmallTriangle hx', fun z => by simp, pushOffSmallTriangle_nonneg x,
      maslovIndex_pushOffSmallTriangle hχ hx'⟩

/-- **Uniqueness of the small triangle.** When `H` is weakly admissible, the small triangle of `x`
is the only nonnegative triangle domain with corners `x`, `Θ`, `x'` and multiplicity zero at every
basepoint, whatever its Maslov index. The proof follows the annulus argument of
`TauCeti.HeegaardRegionSystem.weaklyAdmissible_pushOffTriple_iff`. -/
theorem eq_pushOffSmallTriangle_of_isTriangleDomain (hH : H.WeaklyAdmissible)
    (hx' : (H.pushOffTriple p hp).alphaGamma.point x' = (H.pushOffTriple p hp).alphaBeta.point x)
    {D : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}
    (hD : (H.pushOffTriple p hp).IsTriangleDomain x (H.pushOffTheta p hp 0) x' D)
    (hz : ∀ z, D ((H.pushOffTriple p hp).basepoint z) = 0) (hD₀ : 0 ≤ D) :
    D = H.pushOffSmallTriangle x := by
  have hP : D - H.pushOffSmallTriangle x ∈ (H.pushOffTriple p hp).triplyPeriodicDomains :=
    (isTriangleDomain_pushOffSmallTriangle hx').sub_mem_triplyPeriodicDomains_iff.2
      ⟨hD, fun z => by simpa using hz z⟩
  -- The difference is a periodic domain of `H` plus thin annuli, and the periodic domain of `H`
  -- is nonnegative, so it vanishes; nonnegativity of `D` on the bigons and on the pieces
  -- starting at the points `θⱼ¹` then kills the annuli.
  refine sub_eq_zero.1 (eq_zero_of_mem_triplyPeriodicDomains_pushOffTriple hP
    (weaklyAdmissible_iff.1 hH _
      (comp_inl_mem_periodicDomains_of_mem_triplyPeriodicDomains_pushOffTriple hP)
      fun r => by simpa using hD₀ (.inl r)) (fun j => ?_) fun j => ?_) <;>
    simpa using hD₀ _

/-- **The hat triangle domains from `x ⊗ Θ` to `x'`.** When `H` is weakly admissible and the pieces
of the thin regions are disks, the only domain counted by the hat triangle map of the push-off
triple from `x ⊗ Θ` to the copy `x'` of `x` is the small triangle of `x`. -/
theorem hatTriangleDomains_pushOffTriple_pushOffTheta_zero [Fintype Point] [Fintype Region]
    (hH : H.WeaklyAdmissible) {χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}
    (hχ : ∀ q, χ (.inr (.inl q)) = 1)
    (hx' : (H.pushOffTriple p hp).alphaGamma.point x' = (H.pushOffTriple p hp).alphaBeta.point x) :
    (H.pushOffTriple p hp).hatTriangleDomains χ x (H.pushOffTheta p hp 0) x' =
      {H.pushOffSmallTriangle x} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨pushOffSmallTriangle_mem_hatTriangleDomains hχ hx',
    fun _ hD => by
      obtain ⟨hD, hz, hD₀, -⟩ := HeegaardTripleRegionSystem.mem_hatTriangleDomains_iff.1 hD
      exact eq_pushOffSmallTriangle_of_isTriangleDomain hH hx' hD hz hD₀⟩

/-- **The coefficient of `x'` in `F(x ⊗ Θ)` is one.** When `H` is weakly admissible and the pieces
of the thin regions are disks, the hat triangle map of the push-off triple sends `x ⊗ Θ` to the
copy `x'` of `x` with coefficient `1`, counting the small triangle. -/
theorem hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero [Fintype Point] [Fintype Region]
    (hH : H.WeaklyAdmissible) {χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}
    (hχ : ∀ q, χ (.inr (.inl q)) = 1)
    (hx' : (H.pushOffTriple p hp).alphaGamma.point x' = (H.pushOffTriple p hp).alphaBeta.point x) :
    (H.pushOffTriple p hp).hatTriangleCoefficient χ x (H.pushOffTheta p hp 0) x' = 1 := by
  rw [HeegaardTripleRegionSystem.hatTriangleCoefficient_def,
    hatTriangleDomains_pushOffTriple_pushOffTheta_zero hH hχ hx', Set.ncard_singleton,
    Nat.cast_one]

end Triangle

end HeegaardRegionSystem

end TauCeti
