/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlphaComponent
public import TauCeti.LowDimTopology.Heegaard.BetaComponent
public import TauCeti.LowDimTopology.Heegaard.HatDifferential
public import TauCeti.LowDimTopology.Heegaard.RegionBoundary
public import TauCeti.LowDimTopology.Heegaard.Nice.SweptDomain
import TauCeti.LowDimTopology.Heegaard.Swap.Differential

/-!
# The two decompositions of a composite domain in a nice Heegaard diagram

In a nice Heegaard diagram let `A` be a domain counted by the hat differential from `x` to `y`, and
`B` one counted from `y` to `z`. By additivity of the Maslov index, `A + B` is a domain of index two
from `x` to `z` which avoids the basepoints. Any nonnegative domain below it which goes from `x` to
some generator, other than zero and `A + B` itself, cuts it into two counted domains
(`TauCeti.HeegaardRegionSystem.IsNice.mem_hatDomains_of_le`).

Suppose moreover that the regions without basepoints have connected boundary
(`TauCeti.HeegaardRegionSystem.IsConnectedCrossingSign`), and that every component of the
complement of the `α`-curves, and of that of the `β`-curves, contains a basepoint. When `A` and `B`
move the point of `y` on the same `α`-curve, `A + B` then has exactly two such decompositions
(`TauCeti.HeegaardRegionSystem.IsNice.exists_setOf_eq_pair`). This is the combinatorial counterpart
of the two ends of a one-dimensional moduli space of holomorphic disks.

The two domains are bigons or rectangles, and their quadrants at the common point are on the two
sides of one of the two curves there. Suppose that it is the `β`-curve; the other case is this one
in the diagram with the two families of curves exchanged.

* **Existence.** Both domains have a side on the `β`-curve, and the shorter one ends in the interior
  of the longer one. The `α`-curve there enters the domain with the longer side. Following it until
  it leaves the two domains cuts `A + B` in a second way. The regions along it form a grid of
  squares and bigons (`TauCeti.LowDimTopology.Heegaard.Nice.QuadGrid`), so the new piece is a
  counted domain again. The two sides cannot have equal length: `A + B` would then be a union of
  components of the complement of the `α`-curves, and would contain a basepoint, by the hypothesis
  on these components.
* **Uniqueness.** Each first factor of `A + B` covers one of two opposite quadrants at the end of
  the shorter side, and the multiplicities of `A + B` near this point determine the lengths of the
  sides of the factor.

## Main results

* `TauCeti.HeegaardRegionSystem.IsNice.mem_hatDomains_of_le`: a nonnegative domain from `x` below a
  domain of index two from `x` which avoids the basepoints, other than zero and the whole domain,
  cuts it into two counted domains.
* `TauCeti.HeegaardRegionSystem.IsNice.mem_hatDomains_of_le_add`: the same for the sum of two
  successive counted domains.
* `TauCeti.HeegaardRegionSystem.IsNice.exists_setOf_eq_pair`: the sum of two successive counted
  domains which share a moved curve has exactly two decompositions, when the regions without
  basepoints have connected boundary and every component of the complement of the `α`-curves, and
  of that of the `β`-curves, contains a basepoint.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §6
  (Theorem 6.11).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

open Corner Finset

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {σ : Point → Bool} {c : Corner Point}
  {k l : ℕ} [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}
  {x y z : H.Generator} {D E : Region → ℤ}

/-! ### Factors -/

/-- In a nice diagram, a domain of Maslov index two from `x` to `z` avoiding the basepoints is cut
by any nonnegative domain below it which goes from `x` to some generator `y`, other than zero and
itself, into two counted domains. -/
theorem IsNice.mem_hatDomains_of_le (hN : H.IsNice χ) (hD : H.IsDomainBetween x z D)
    (hz : ∀ w, D (H.basepoint w) = 0) (hμ : H.maslovIndex χ x z D = 2)
    (hE : H.IsDomainBetween x y E) (hE0 : 0 ≤ E) (hle : E ≤ D) (hne : E ≠ 0) (hne' : E ≠ D) :
    E ∈ H.hatDomains χ x y ∧ D - E ∈ H.hatDomains χ y z := by
  have hF : H.IsDomainBetween y z (D - E) := by
    rw [sub_eq_neg_add]
    exact hE.neg.add hD
  have hF0 : 0 ≤ D - E := sub_nonneg.mpr hle
  have hEz (w : Basepoint) : E (H.basepoint w) = 0 := le_antisymm (hz w ▸ hle _) (hE0 _)
  have hFz (w : Basepoint) : (D - E) (H.basepoint w) = 0 := by rw [Pi.sub_apply, hz, hEz, sub_zero]
  have hadd := hE.maslovIndex_add χ hF
  rw [add_sub_cancel, hμ] at hadd
  -- Both indices are positive integers, and their sum is two.
  have h₁ : 0 < H.maslovIndex χ x y E := lt_of_not_ge fun h =>
    hne (hN.eq_zero_of_maslovIndex_nonpos hE hE0 hEz h)
  have h₂ : 0 < H.maslovIndex χ y z (D - E) := lt_of_not_ge fun h =>
    hne' (sub_eq_zero.mp (hN.eq_zero_of_maslovIndex_nonpos hF hF0 hFz h)).symm
  obtain ⟨a, ha⟩ := hE.exists_maslovIndex_eq_intCast χ
  obtain ⟨b, hb⟩ := hF.exists_maslovIndex_eq_intCast χ
  rw [ha, hb] at hadd
  rw [ha] at h₁
  rw [hb] at h₂
  norm_cast at hadd h₁ h₂
  exact ⟨HeegaardRegionSystem.mem_hatDomains_iff.mpr ⟨hE, hEz, hE0, by rw [ha]; norm_cast; omega⟩,
    HeegaardRegionSystem.mem_hatDomains_iff.mpr ⟨hF, hFz, hF0, by rw [hb]; norm_cast; omega⟩⟩

/-- In a nice diagram, the sum of a domain counted from `x` to `y` and one counted from `y` to `z`
is cut by any nonnegative domain below it which goes from `x` to some generator `w`, other than
zero and the sum itself, into two counted domains. -/
theorem IsNice.mem_hatDomains_of_le_add (hN : H.IsNice χ) {A B : Region → ℤ}
    (hA : A ∈ H.hatDomains χ x y) (hB : B ∈ H.hatDomains χ y z) {w : H.Generator}
    (hE : H.IsDomainBetween x w E) (hE0 : 0 ≤ E) (hle : E ≤ A + B) (hne : E ≠ 0)
    (hne' : E ≠ A + B) : E ∈ H.hatDomains χ x w ∧ A + B - E ∈ H.hatDomains χ w z := by
  obtain ⟨hA', hAz, -, hAμ⟩ := HeegaardRegionSystem.mem_hatDomains_iff.mp hA
  obtain ⟨hB', hBz, -, hBμ⟩ := HeegaardRegionSystem.mem_hatDomains_iff.mp hB
  exact hN.mem_hatDomains_of_le (hA'.add hB') (fun b => by simp [hAz b, hBz b])
    (by rw [hA'.maslovIndex_add χ hB', hAμ, hBμ]; norm_num) hE hE0 hle hne hne'

variable (H χ) in
/-- The domain `E` is the first factor of `D` in a decomposition of `D` into two domains counted
from `x` to some `y` and from there to `z`, if `c` is positive. If `c` is not positive, the two
domains are counted from `y` to `x` and from `z` to `y`. -/
private def IsFactor (c : Corner Point) (x z : H.Generator) (D E : Region → ℤ) : Prop :=
  ∃ y, E ∈ H.cornerDomains χ c x y ∧ D - E ∈ H.cornerDomains χ c y z

/-- Unfolding `TauCeti.HeegaardRegionSystem.IsFactor`. -/
private theorem isFactor_iff : H.IsFactor χ c x z D E ↔
    ∃ y, E ∈ H.cornerDomains χ c x y ∧ D - E ∈ H.cornerDomains χ c y z :=
  Iff.rfl

/-- The complement of a factor is a factor in the opposite direction. -/
private theorem isFactor_sub_iff {d : Corner Point} (h : d.IsPositive ↔ ¬c.IsPositive) :
    H.IsFactor χ c x z D (D - E) ↔ H.IsFactor χ d z x D E := by
  simp only [isFactor_iff, sub_sub_cancel, cornerDomains_comm h]
  exact exists_congr fun _ => and_comm

/-- A factor of `D` is at most `D`. -/
private theorem IsFactor.le (h : H.IsFactor χ c x z D E) : E ≤ D :=
  have ⟨_, _, h⟩ := h
  sub_nonneg.mp (nonneg_of_mem_cornerDomains h)

/-- The factors in one direction are the complements of the factors in the other one. -/
private theorem exists_setOf_eq_pair_of_sub {G : Type*} [AddCommGroup G] {P Q : G → Prop}
    {a b e : G} (he : e ≠ b) (h : {g | Q g} = {b, e}) (hPQ : ∀ g, Q (a + b - g) ↔ P g) :
    ∃ e, e ≠ a ∧ {g | P g} = {a, e} := by
  -- The factors in one direction are the image of those in the other one under `g ↦ a + b - g`.
  have hs : {g | P g} = (fun g => a + b - g) '' {g | Q g} := by
    rw [Set.image_eq_preimage_of_inverse (fun g => sub_sub_cancel _ g) fun g => sub_sub_cancel _ g]
    exact Set.ext fun g => (hPQ g).symm
  refine ⟨a + b - e, fun h' => he (add_left_cancel (sub_eq_iff_eq_add.mp h')).symm, ?_⟩
  rw [hs, h, Set.image_pair, add_sub_cancel_right]

/-- The corners of a domain which has a factor. -/
private theorem IsFactor.alphaArcBoundary_alphaBoundary (h : H.IsFactor χ c x z D E) :
    H.alphaArcBoundary (H.alphaBoundary D) =
      (if c.IsPositive then 1 else -1 : ℤ) • (H.generatorChain z - H.generatorChain x) := by
  obtain ⟨y, h₁, h₂⟩ := h
  rw [← add_sub_cancel E D, map_add, map_add,
    alphaArcBoundary_alphaBoundary_of_mem_cornerDomains h₁,
    alphaArcBoundary_alphaBoundary_of_mem_cornerDomains h₂, ← smul_add]
  congr 1
  abel

/-- In a nice diagram, a nonnegative domain from `x` below a domain which has a factor is a factor
too, unless it is zero or the whole domain. -/
private theorem IsFactor.of_le (hN : H.IsNice χ) (h : H.IsFactor χ c x z D E) {E' : Region → ℤ}
    (h0 : 0 ≤ E') (hle : E' ≤ D) (hne : E' ≠ 0) (hne' : E' ≠ D)
    (hE' : H.alphaArcBoundary (H.alphaBoundary E') =
      (if c.IsPositive then 1 else -1 : ℤ) • (H.generatorChain y - H.generatorChain x)) :
    H.IsFactor χ c x z D E' := by
  have hdom {y z : H.Generator} {D : Region → ℤ} (h : H.alphaArcBoundary (H.alphaBoundary D) =
      H.generatorChain z - H.generatorChain y) : H.IsDomainBetween y z D := by
    refine isDomainBetween_iff.mpr ⟨h, ?_⟩
    rw [eq_neg_of_add_eq_zero_right (H.boundary_boundary_eq_zero D), h, neg_sub]
  obtain ⟨w, h₁, h₂⟩ := h
  refine ⟨y, ?_⟩
  by_cases hc : c.IsPositive
  · simp only [cornerDomains_of_isPositive hc] at h₁ h₂ ⊢
    rw [ite_eq_left hc, one_smul] at hE'
    have := hN.mem_hatDomains_of_le_add h₁ h₂ (hdom hE') h0 (by rwa [add_sub_cancel]) hne
      (by rwa [add_sub_cancel])
    rwa [add_sub_cancel] at this
  · simp only [cornerDomains_of_not_isPositive hc] at h₁ h₂ ⊢
    rw [ite_eq_right hc, neg_one_zsmul, neg_sub] at hE'
    have hD := (mem_hatDomains_iff.mp h₂).1.add (mem_hatDomains_iff.mp h₁).1
    rw [sub_add_cancel] at hD
    have := hN.mem_hatDomains_of_le_add (E := D - E') h₂ h₁ (by
        rw [sub_eq_add_neg]
        exact hD.add (hdom hE').neg) (sub_nonneg.mpr hle)
      (by rw [sub_add_cancel]; exact sub_le_self _ h0)
      (sub_ne_zero.mpr hne'.symm) (by simpa using hne)
    rw [sub_add_cancel, sub_sub_cancel] at this
    exact this.symm

/-! ### Uniqueness -/

section Unique

variable (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)

include hN hσ

/-- Let `T` be the step along one of the curves and `t` the crossing of that curve. Suppose that the
multiplicity of `D` does not drop across the curve at the corner `c`, at a point of `x`. Then it
does not drop along the curve either, until the curve returns to `c`: only the point of `x` could
raise the drop. So the side of a factor `E₁` of `D` from `c` cannot end, at `p`, in the interior of
the side of another factor `E₂`. -/
private theorem IsFactor.false_of_side {E₁ E₂ : Region → ℤ} (h₂ : H.IsFactor χ c x z D E₂)
    (T : Equiv.Perm (Corner Point)) (t : Corner Point → Corner Point)
    (hT : ∀ d, (T d).IsPositive ↔ d.IsPositive) (ht : ∀ d, (t d).point = d.point)
    (htne : ∀ d, t d ≠ d)
    (hstep : ∀ d, D (H.regionAt (T d)) - D (H.regionAt (t (T d))) =
      D (H.regionAt d) - D (H.regionAt (t d)) -
        (if d.IsPositive then 1 else -1) * H.alphaArcBoundary (H.alphaBoundary D) (T d).point)
    {m : ℕ} (hx : ∀ i, H.point x (H.alpha ((T ^ i) c).point) = ((T ^ i) c).point → (T ^ i) c = c)
    (hc : D (H.regionAt c) ≤ D (H.regionAt (t c))) {y : H.Generator} {q : Corner Point} {a : Fin n}
    (hy : E₁ ∈ H.cornerDomains χ c x y) (hy' : D - E₁ ∈ H.cornerDomains χ c y z)
    (hp : ((T ^ m) c).point = H.point y a) (hp₂ : 1 ≤ E₂ (H.regionAt ((T ^ m) c)))
    (hq : q.point = ((T ^ m) c).point) (hq₁ : 1 ≤ E₁ (H.regionAt q)) (hqp : q ≠ (T ^ m) c)
    (hqt : q ≠ t ((T ^ m) c)) : False := by
  classical
  have hdrop (i : ℕ) : D (H.regionAt ((T ^ i) c)) ≤ D (H.regionAt (t ((T ^ i) c))) ∧
      (((T ^ i) c).IsPositive ↔ c.IsPositive) := by
    induction i with
    | zero => simpa using hc
    | succ i ih =>
      by_cases hxi : H.point x (H.alpha ((T ^ (i + 1)) c).point) = ((T ^ (i + 1)) c).point
      · rw [hx _ hxi]
        exact ⟨hc, Iff.rfl⟩
      · rw [pow_succ', Equiv.Perm.mul_apply] at hxi ⊢
        refine ⟨?_, (hT _).trans ih.2⟩
        have h := hstep ((T ^ i) c)
        have h₀ := H.generatorChain_eq_zero_or_eq_one z (T ((T ^ i) c)).point
        rw [IsFactor.alphaArcBoundary_alphaBoundary ⟨y, hy, hy'⟩, Pi.smul_apply, Pi.sub_apply,
          H.generatorChain_apply x, ite_eq_right hxi, sub_zero, smul_eq_mul, ← mul_assoc] at h
        simp only [ih.2] at h
        rcases ih with ⟨ih, -⟩
        split_ifs at h <;> omega
  -- At the end of the side `E₁` leaves the two quadrants along the curve to the other factor.
  have hp₁ := hN.regionAt_eq_zero_of_ne hσ hy (.inr (hq.trans hp)) hq₁ hq.symm hqp.symm
  have hpt := hN.regionAt_eq_zero_of_ne hσ hy (.inr (hq.trans hp)) hq₁ ((ht _).trans hq.symm)
    hqt.symm
  have hDp := hp₂.trans (h₂.le _)
  have ht₀ := hN.regionAt_eq_zero_of_ne hσ hy' (.inl hp)
    (by rw [Pi.sub_apply, hp₁]; omega) (ht _) (htne _)
  rw [Pi.sub_apply] at ht₀
  have := (hdrop m).1
  omega

/-- If the multiplicity of `D` does not drop from `c` across the `α`-curve, then the grid of a
factor of `D` is at least as wide as that of any other one. -/
private theorem IsFactor.width_le {E₁ E₂ : Region → ℤ} (h₂ : H.IsFactor χ c x z D E₂)
    {y₁ y₂ : H.Generator} {k₁ k₂ l₁ l₂ : ℕ} (s₁ : H.IsSweptDomain σ χ x y₁ E₁ c k₁ l₁)
    (s₂ : H.IsSweptDomain σ χ x y₂ E₂ c k₂ l₂) (hE : D - E₁ ∈ H.cornerDomains χ c y₁ z)
    (hD : D (H.regionAt c) ≤ D (H.regionAt c.crossAlpha)) : k₂ ≤ k₁ := by
  by_contra! hk
  have e := H.gridCorner_zero_right σ c k₁
  have hq := s₁.one_le (i := k₁ - 1) (Nat.sub_one_lt s₁.width_pos.ne') s₁.height_pos
  rw [← regionAt_crossBeta_gridCorner_succ, Nat.sub_add_cancel s₁.width_pos, e] at hq
  refine h₂.false_of_side hN hσ H.alphaStep crossAlpha (fun _ => by simp) point_crossAlpha
    crossAlpha_ne (H.sub_crossAlpha_alphaStep D) (m := k₁) (fun i hi => ?_) hD s₁.mem hE
    (by rw [← e, s₁.point_right]) (by rw [← e]; exact s₂.one_le hk s₂.height_pos)
    (point_crossBeta _) hq (crossBeta_ne _) (crossAlpha_ne_crossBeta _).symm
  rw [← H.gridCorner_zero_right σ, alpha_point_gridCorner_zero, s₁.point_start] at hi
  exact (eq_or_eq_opposite_of_point_eq (by rw [← H.gridCorner_zero_right σ, hi])
    (by rw [← H.gridCorner_zero_right σ, isPositive_gridCorner])).resolve_right
      (H.alphaStep_pow_ne_opposite c i)

/-- If the multiplicity of `D` does not drop from `c` across the `β`-curve, then the grid of a
factor of `D` is at least as high as that of any other one. -/
private theorem IsFactor.height_le {E₁ E₂ : Region → ℤ} (h₂ : H.IsFactor χ c x z D E₂)
    {y₁ y₂ : H.Generator} {k₁ k₂ l₁ l₂ : ℕ} (s₁ : H.IsSweptDomain σ χ x y₁ E₁ c k₁ l₁)
    (s₂ : H.IsSweptDomain σ χ x y₂ E₂ c k₂ l₂) (hE : D - E₁ ∈ H.cornerDomains χ c y₁ z)
    (hD : D (H.regionAt c) ≤ D (H.regionAt c.crossBeta)) : l₂ ≤ l₁ := by
  by_contra! hl
  have e := H.gridCorner_zero_left σ c l₁
  have hq := s₁.one_le s₁.width_pos (j := l₁ - 1) (Nat.sub_one_lt s₁.height_pos.ne')
  rw [← (s₁.isQuadGrid hN hσ).regionAt_crossAlpha_gridCorner_succ hσ.isCrossingSign
    (Nat.zero_le _) (Nat.sub_one_lt s₁.height_pos.ne'), Nat.sub_add_cancel s₁.height_pos, e] at hq
  refine h₂.false_of_side hN hσ (H.betaStep σ) crossBeta (fun _ => by simp) point_crossBeta
    crossBeta_ne (hσ.isCrossingSign.sub_crossBeta_betaStep D) (m := l₁) (fun i hi => ?_) hD s₁.mem
    hE (by rw [← e, s₁.point_top]) (by rw [← e]; exact s₂.one_le s₂.width_pos hl)
    (point_crossAlpha _) hq (crossAlpha_ne _) (crossAlpha_ne_crossBeta _)
  rw [H.point_alpha_eq_iff_betaPoint_beta_eq, ← gridCorner_zero_left,
    beta_point_gridCorner_zero, (H.point_alpha_eq_iff_betaPoint_beta_eq x _).mp s₁.point_start]
    at hi
  exact (eq_or_eq_opposite_of_point_eq (by rw [← gridCorner_zero_left, hi])
    (by rw [← gridCorner_zero_left, isPositive_gridCorner])).resolve_right
      (H.betaStep_pow_ne_opposite σ c i)

/-- **Uniqueness of a factor at a corner.** Let `c` be a quadrant at a point of `x`, and suppose
that the multiplicity of `D` does not drop from `c` across one of the two curves. Then at most one
factor of `D` covers `c`. -/
private theorem IsFactor.eq_of_one_le {E₁ E₂ : Region → ℤ} (h₁ : H.IsFactor χ c x z D E₁)
    (h₂ : H.IsFactor χ c x z D E₂) (hc : H.point x (H.alpha c.point) = c.point)
    (hc₁ : 1 ≤ E₁ (H.regionAt c)) (hc₂ : 1 ≤ E₂ (H.regionAt c))
    (hD : D (H.regionAt c) ≤ D (H.regionAt c.crossAlpha) ∨
      D (H.regionAt c) ≤ D (H.regionAt c.crossBeta)) : E₁ = E₂ := by
  obtain ⟨y₁, m₁, n₁⟩ := id h₁
  obtain ⟨y₂, m₂, n₂⟩ := id h₂
  obtain ⟨k₁, l₁, s₁⟩ := hN.exists_isSweptDomain hσ m₁ hc hc₁
  obtain ⟨k₂, l₂, s₂⟩ := hN.exists_isSweptDomain hσ m₂ hc hc₂
  -- On the side along which the multiplicity does not drop the two grids have the same length.
  rcases hD with hD | hD
  · have hk := le_antisymm (h₁.width_le hN hσ s₂ s₁ n₂ hD) (h₂.width_le hN hσ s₁ s₂ n₁ hD)
    rcases le_total l₁ l₂ with hl | hl
    · exact s₁.eq_of_le hN hσ s₂ hk.le hl
    · exact (s₂.eq_of_le hN hσ s₁ hk.ge hl).symm
  · have hl := le_antisymm (h₁.height_le hN hσ s₂ s₁ n₂ hD) (h₂.height_le hN hσ s₁ s₂ n₁ hD)
    rcases le_total k₁ k₂ with hk | hk
    · exact s₁.eq_of_le hN hσ s₂ hk hl.le
    · exact (s₂.eq_of_le hN hσ s₁ hk hl.ge).symm

end Unique

/-! ### Factors from grids -/

/-- **Factors from grids.** Suppose that a grid is explored from a corner at a point of `x`, that
its last corner is at a point of `x` too, and that the grid, with one further cell, is contained in
`D`, or in `2 • D` if the grid has a half turn. Then the grid covers a factor of `D`, once or
twice. -/
private theorem IsFactor.exists_of_grid (hN : H.IsNice χ) (hσ : H.IsCrossingSign σ)
    (h : H.IsFactor χ c x z D E) {c' : Corner Point} (hc' : c'.IsPositive ↔ c.IsPositive)
    (hk : 0 < k) (hl : 0 < l) (hg : H.IsQuadGrid σ c' k l)
    (hs : H.point x (H.alpha c'.point) = c'.point)
    (hf : H.point x (H.alpha (H.gridCorner σ c' k l).point) = (H.gridCorner σ c' k l).point)
    (e : Corner Point)
    (hbox : H.alpha c'.point ≠ H.alpha (H.gridCorner σ c' k l).point ∧
        H.quadDomain σ c' k l + H.quadCell e ≤ D ∨
      H.gridCorner σ c' k l = c'.opposite ∧
        H.quadDomain σ c' k l + H.quadCell e ≤ (2 : ℤ) • D) :
    ∃ E', H.IsFactor χ c x z D E' ∧
      ∀ i < k, ∀ j < l, 1 ≤ E' (H.regionAt (H.gridCorner σ c' i j)) := by
  classical
  have h₁ {i j : ℕ} (hi : i < k) (hj : j < l) := one_le_quadDomain (H := H) (σ := σ) (c := c') hi hj
  have he := one_le_quadCell (H := H) (c := e)
  have he₀ (r : Region) : 0 ≤ H.quadCell e r := quadCell_nonneg r
  have h₀ (r : Region) : 0 ≤ H.quadDomain σ c' k l r := quadDomain_nonneg r
  rcases hbox with ⟨hne, hle⟩ | ⟨hopp, hle⟩
  · have hbd := hg.alphaArcBoundary_alphaBoundary_quadDomain hσ
    obtain ⟨y, hy⟩ := H.exists_generatorChain_sub_generatorChain_eq_of_beta_eq x hs hf hne
      (by rw [alpha_point_gridCorner, gridCorner_zero_zero])
      (H.alpha_point_gridCorner σ c' k l).symm (hg.beta_point_gridCorner hσ le_rfl le_rfl).symm
      (H.beta_point_gridCorner_zero σ c' l)
    simp only [hc', ← hy] at hbd
    refine ⟨H.quadDomain σ c' k l, h.of_le hN h₀ (fun r => ?_) (fun h0 => ?_) (fun hD => ?_)
      hbd, fun i hi j hj => h₁ hi hj⟩
    · have := hle r
      have := he₀ r
      simp only [Pi.add_apply] at *
      omega
    · have := h₁ hk hl
      simp [h0] at this
    · have := hle (H.regionAt e)
      simp only [hD, Pi.add_apply] at this
      omega
  · obtain ⟨E', y, hE, hbd⟩ := hg.exists_quadDomain_eq_two_smul hσ hs hopp
    have hE' := congrFun hE
    simp only [hc'] at hbd
    simp only [hE', hE, Pi.le_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₀ hle
    refine ⟨E', h.of_le hN (fun r => ?_) (fun r => ?_) (fun h0 => ?_) (fun hD => ?_) hbd,
      fun i hi j hj => ?_⟩
    · have := h₀ r
      simp only [Pi.zero_apply]
      omega
    · have h₂ := hle r
      have h₃ := he₀ r
      exact le_of_mul_le_mul_left (a := (2 : ℤ)) (by omega) two_pos
    · have := h₁ hk hl
      simp [h0] at this
    · have := hle (H.regionAt e)
      simp only [hD] at this
      omega
    · have := h₁ hi hj
      omega

/-! ### The second factor -/

section Partner

variable (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ) {A B : Region → ℤ} {a : Corner Point}
  {k₁ l₁ k₂ l₂ : ℕ}

omit hN hσ in
/-- The first of two counted domains which are juxtaposed along a `β`-curve, at the end of the first
row of the first one, is a factor of their sum. -/
private theorem IsSweptDomain.isFactor_add (hA : H.IsSweptDomain σ χ x y A a k₁ l₁)
    (hB : H.IsSweptDomain σ χ y z B (H.gridCorner σ a k₁ 0) k₂ l₂) :
    H.IsFactor χ a x z (A + B) A := by
  refine isFactor_iff.mpr ⟨y, hA.mem, ?_⟩
  rw [add_sub_cancel_left, ← cornerDomains_congr (H.isPositive_gridCorner σ a k₁ 0)]
  exact hB.mem

include hN hσ

/-- The second factor when the second domain is a rectangle whose other corner is not moved by the
first domain: the part of this rectangle above the first domain. -/
private theorem exists_factor_of_point_eq (hA : H.IsSweptDomain σ χ x y A a k₁ l₁)
    (hB : H.IsSweptDomain σ χ y z B (H.gridCorner σ a k₁ 0) k₂ l₂)
    (hl : l₁ < l₂) (hne : H.quadDomain σ (H.gridCorner σ a k₁ 0) k₂ l₂ = B)
    (hq : H.point x (H.alpha (H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ l₂).point) =
      (H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ l₂).point) :
    ∃ E, H.IsFactor χ a x z (A + B) E ∧ 1 ≤ E (H.regionAt (H.gridCorner σ a k₁ l₁)) := by
  have hr := (hA.isQuadGrid hN hσ).gridCorner_gridCorner_zero hσ.isCrossingSign
  set b := H.gridCorner σ a k₁ 0
  have hgB := hB.isQuadGrid hN hσ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl
  rw [add_assoc] at hB hne hq hgB
  have hfar : H.gridCorner σ (H.gridCorner σ b 0 l₁) k₂ (d + 1) =
      H.gridCorner σ b k₂ (l₁ + (d + 1)) := by
    rw [gridCorner_gridCorner_zero_left, add_comm]
  have hrow := quadDomain_add_right (H := H) (σ := σ) (c := b) (k := k₂) (l := l₁) (d + 1)
  have hcell := quadCell_le_quadDomain (H := H) (σ := σ) (c := b) hB.width_pos hA.height_pos
  have hle : H.quadDomain σ (H.gridCorner σ b 0 l₁) k₂ (d + 1) +
      H.quadCell (H.gridCorner σ b 0 0) ≤ A + B := fun s => by
    have h₁ := congrFun hrow s
    have h₂ := hcell s
    have h₃ := nonneg_of_mem_cornerDomains hA.mem s
    rw [hne] at h₁
    simp only [Pi.add_apply, Pi.zero_apply] at *
    omega
  -- Otherwise the two domains would share the corner `r` of the first one.
  have hαne : H.alpha (H.gridCorner σ b 0 l₁).point ≠
      H.alpha (H.gridCorner σ (H.gridCorner σ b 0 l₁) k₂ (d + 1)).point := fun e => by
    rw [hfar, hr] at e
    exact (hA.point_ne_iff _).mpr (.inr rfl) (by rw [e, hq, hB.point_far])
  obtain ⟨E, hE, hE₁⟩ := (hA.isFactor_add hB).exists_of_grid (k := k₂) (l := d + 1)
    (c' := H.gridCorner σ b 0 l₁) hN
    hσ.isCrossingSign (by simp [b]) hB.width_pos d.succ_pos
    (hgB.gridCorner_zero le_rfl) (by rw [hr, hA.point_far]) (by rw [hfar, hq])
    (H.gridCorner σ b 0 0) (.inl ⟨hαne, hle⟩)
  refine ⟨E, hE, ?_⟩
  simpa [hr] using hE₁ 0 hB.width_pos 0 d.succ_pos

/-- The second factor when the second domain is a bigon, and the `α`-curve which enters it at the
end of the side of the first domain leaves it above this side: the bigon cut off by this curve. -/
private theorem exists_factor_of_bigon_of_lt (hA : H.IsSweptDomain σ χ x y A a k₁ l₁)
    (hB : H.IsSweptDomain σ χ y z B (H.gridCorner σ a k₁ 0) k₂ l₂)
    {d : ℕ} (hd : 0 < d) (hl : l₂ = l₁ + d + l₁)
    (hopp : H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ (l₁ + d) =
      (H.gridCorner σ a k₁ l₁).opposite)
    (hB₂ : H.quadDomain σ (H.gridCorner σ a k₁ 0) k₂ l₂ = (2 : ℤ) • B) :
    ∃ E, H.IsFactor χ a x z (A + B) E ∧ 1 ≤ E (H.regionAt (H.gridCorner σ a k₁ l₁)) := by
  subst hl
  have hr := (hA.isQuadGrid hN hσ).gridCorner_gridCorner_zero hσ.isCrossingSign
  set b := H.gridCorner σ a k₁ 0
  have hgB := hB.isQuadGrid hN hσ
  have hfar : H.gridCorner σ (H.gridCorner σ b 0 l₁) k₂ d = (H.gridCorner σ b 0 l₁).opposite := by
    rw [gridCorner_gridCorner_zero_left, add_comm, hopp, hr]
  have hrow := quadDomain_add_right (H := H) (σ := σ) (c := b) (k := k₂) (l := l₁) d
  have hrow' := quadDomain_add_right (H := H) (σ := σ) (c := b) (k := k₂) (l := l₁ + d) l₁
  have hcell := quadCell_le_quadDomain (H := H) (σ := σ) (c := b) hB.width_pos hA.height_pos
  have hle : H.quadDomain σ (H.gridCorner σ b 0 l₁) k₂ d +
      H.quadCell (H.gridCorner σ b 0 0) ≤ (2 : ℤ) • (A + B) := fun s => by
    have h₁ := congrFun hrow s
    have h₂ := hcell s
    have h₃ := nonneg_of_mem_cornerDomains hA.mem s
    have h₄ := congrFun hrow' s
    have h₅ := quadDomain_nonneg (H := H) (σ := σ) (c := H.gridCorner σ b 0 (l₁ + d)) (k := k₂)
      (l := l₁) s
    rw [hB₂] at h₄
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at *
    omega
  obtain ⟨E, hE, hE₁⟩ := (hA.isFactor_add hB).exists_of_grid (k := k₂) (l := d)
    (c' := H.gridCorner σ b 0 l₁) hN
    hσ.isCrossingSign (by simp [b]) hB.width_pos hd
    (hgB.gridCorner_zero (by omega)) (by rw [hr, hA.point_far])
    (by rw [hfar, point_opposite, hr, hA.point_far]) (H.gridCorner σ b 0 0)
    (.inr ⟨hfar, hle⟩)
  refine ⟨E, hE, ?_⟩
  simpa [hr] using hE₁ 0 hB.width_pos 0 hd

/-- The second factor when the first domain is a rectangle, the second one is a bigon, and the
`α`-curve which enters the bigon at the end of the side of the first domain leaves it on this side:
the part of the two domains below this curve. -/
private theorem exists_factor_of_bigon_of_gt (hA : H.IsSweptDomain σ χ x y A a k₁ l₁)
    (hB : H.IsSweptDomain σ χ y z B (H.gridCorner σ a k₁ 0) k₂ l₂)
    {d : ℕ} (hd : 0 < d) (hdl : d < l₁) (hl : l₂ = d + l₁)
    (hopp : H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ d = (H.gridCorner σ a k₁ l₁).opposite)
    (hne : H.alpha a.point ≠ H.alpha (H.gridCorner σ a k₁ l₁).point)
    (hA₁ : H.quadDomain σ a k₁ l₁ = A) (hc : H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ l₂ =
      (H.gridCorner σ a k₁ 0).opposite)
    (hB₂ : H.quadDomain σ (H.gridCorner σ a k₁ 0) k₂ l₂ = (2 : ℤ) • B) :
    ∃ E, H.IsFactor χ a x z (A + B) E ∧ 1 ≤ E (H.regionAt (H.gridCorner σ a k₁ l₁)) := by
  subst hl
  have hgA := hA.isQuadGrid hN hσ
  have hgB := hB.isQuadGrid hN hσ
  have hfar : H.gridCorner σ a (k₁ + k₂) d = (H.gridCorner σ a k₁ l₁).opposite := by
    rw [← hopp, hgA.gridCorner_gridCorner hσ.isCrossingSign k₂ le_rfl (by omega), add_comm,
      add_zero]
  have hgA' := hgA.mono le_rfl hdl.le
  have hg := hgA'.add_left hσ.isCrossingSign (hgB.mono le_rfl (Nat.le_add_right d l₁))
  have hcol := hgA'.quadDomain_add_left hσ.isCrossingSign k₂
  set b := H.gridCorner σ a k₁ 0
  -- The upper `l₁` rows of the grid of the bigon repeat the lower ones.
  have hturn : H.gridCorner σ b 0 d = (H.gridCorner σ b k₂ l₁).opposite := by
    have := hgB.gridCorner_opposite hσ.isCrossingSign (Nat.zero_le k₂) (Nat.le_add_right d l₁)
    rwa [hc, opposite_opposite, Nat.sub_zero, Nat.add_sub_cancel_left] at this
  have hrow := quadDomain_add_right (H := H) (σ := σ) (c := b) (k := k₂) (l := d) l₁
  rw [hturn, (hgB.mono le_rfl (Nat.le_add_left l₁ d)).quadDomain_opposite hσ.isCrossingSign,
    hB₂] at hrow
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hdl
  rw [add_assoc] at *
  have hrowA := quadDomain_add_right (H := H) (σ := σ) (c := a) (k := k₁) (l := d) (m + 1)
  have hrowB := quadDomain_add_right (H := H) (σ := σ) (c := b) (k := k₂) (l := d) (m + 1)
  have hcell := quadCell_le_quadDomain (H := H) (σ := σ) (c := H.gridCorner σ a 0 d)
    (l := m + 1) hA.width_pos m.succ_pos
  have hle : H.quadDomain σ a (k₁ + k₂) d +
      H.quadCell (H.gridCorner σ (H.gridCorner σ a 0 d) 0 0) ≤ A + B := fun s => by
    have h₁ := congrFun hrow s
    have h₂ := hcell s
    have h₃ := congrFun hrowA s
    have h₄ := congrFun hrowB s
    have h₅ := quadDomain_nonneg (H := H) (σ := σ) (c := H.gridCorner σ b 0 d) (k := k₂)
      (l := m + 1) s
    have h₆ := congrFun hcol s
    rw [hA₁] at h₃
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at *
    omega
  obtain ⟨E, hE, hE₁⟩ := (hA.isFactor_add hB).exists_of_grid (k := k₁ + k₂) (l := d) (c' := a) hN
    hσ.isCrossingSign Iff.rfl (by have := hA.width_pos; omega) hd hg hA.point_start
    (by rw [hfar, point_opposite, hA.point_far]) (H.gridCorner σ (H.gridCorner σ a 0 d) 0 0)
    (.inl ⟨by rwa [hfar, point_opposite], hle⟩)
  refine ⟨E, hE, ?_⟩
  have h := hE₁ (k₁ + k₂ - 1) (by have := hA.width_pos; omega) (d - 1) (by omega)
  have h' := hg.regionAt_opposite_gridCorner_succ hσ.isCrossingSign (i := k₁ + k₂ - 1)
    (j := d - 1) (by have := hA.width_pos; omega) (by omega)
  rw [Nat.sub_add_cancel (by have := hA.width_pos; omega), Nat.sub_add_cancel hd, hfar,
    opposite_opposite] at h'
  rwa [← h'] at h

/-- If two rectangles are juxtaposed along a `β`-curve at one of their common corners and along an
`α`-curve at the other one, then the one which is higher is narrower, and its last row continues the
first rectangle after a half turn. -/
private theorem gridCorner_eq_opposite_of_opposite (hA : H.IsSweptDomain σ χ x y A a k₁ l₁)
    (hB : H.IsSweptDomain σ χ y z B (H.gridCorner σ a k₁ 0) k₂ l₂) (hl : l₁ < l₂)
    (hq : H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ l₂ = (H.gridCorner σ a 0 l₁).opposite) :
    k₂ < k₁ ∧
      H.gridCorner σ (H.gridCorner σ a k₁ 0) 0 l₂ = (H.gridCorner σ a k₂ l₁).opposite := by
  have hr := (hA.isQuadGrid hN hσ).gridCorner_gridCorner_zero hσ.isCrossingSign
  have hrow (i : ℕ) : H.gridCorner σ a i l₁ = (H.alphaStep ^ i) (H.gridCorner σ a 0 l₁) := by
    rw [← gridCorner_add_left, add_zero]
  constructor
  · -- Otherwise the second rectangle would cover two quadrants next to its own side.
    by_contra! hk
    have e : H.gridCorner σ (H.gridCorner σ a k₁ 0) (k₂ - k₁) l₂ =
        (H.gridCorner σ a k₁ l₁).opposite := by
      apply (H.alphaStep ^ k₁).injective
      rw [← gridCorner_add_left, Nat.add_sub_cancel' hk, hq, hrow k₁,
        alphaStep_pow_opposite_alphaStep_pow]
    have h₁ := hB.one_le (i := k₂ - k₁) (j := l₂ - 1) (by have := hA.width_pos; omega) (by omega)
    rw [← (hB.isQuadGrid hN hσ).regionAt_crossAlpha_gridCorner_succ hσ.isCrossingSign (by omega)
      (by omega), Nat.sub_add_cancel (by omega), e, crossAlpha_opposite, ← hr,
      hB.regionAt_crossBeta_eq_zero hN hσ hl] at h₁
    omega
  · apply (H.alphaStep ^ k₂).injective
    rw [← gridCorner_add_left, add_zero, hq, hrow k₂, alphaStep_pow_opposite_alphaStep_pow]

/-- The second factor when the two domains are rectangles which are juxtaposed along a `β`-curve at
one of their common corners and along an `α`-curve at the other one: the part of the second
rectangle above the first one, and the part of the first one below the second one. -/
private theorem exists_factor_of_opposite (hA : H.IsSweptDomain σ χ x y A a k₁ l₁)
    (hB : H.IsSweptDomain σ χ y z B (H.gridCorner σ a k₁ 0) k₂ l₂)
    (hl : l₁ < l₂)
    (hq : H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ l₂ = (H.gridCorner σ a 0 l₁).opposite)
    (hne : H.alpha a.point ≠ H.alpha (H.gridCorner σ a k₁ l₁).point)
    (hA₁ : H.quadDomain σ a k₁ l₁ = A)
    (hB₁ : H.quadDomain σ (H.gridCorner σ a k₁ 0) k₂ l₂ = B) :
    ∃ E, H.IsFactor χ a x z (A + B) E ∧ 1 ≤ E (H.regionAt (H.gridCorner σ a k₁ l₁)) := by
  have hgA := hA.isQuadGrid hN hσ
  have hgB := hB.isQuadGrid hN hσ
  have hr := hgA.gridCorner_gridCorner_zero hσ.isCrossingSign
  obtain ⟨hk, hturn⟩ := gridCorner_eq_opposite_of_opposite hN hσ hA hB hl hq
  set b := H.gridCorner σ a k₁ 0
  have hgA' := hgA.mono hk.le le_rfl
  have hcol := hgA'.quadDomain_add_left hσ.isCrossingSign (k₁ - k₂)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl
  rw [add_assoc] at *
  -- The first rectangle continues the second one, after a half turn.
  have hturn' : H.gridCorner σ (H.gridCorner σ b 0 l₁) 0 (d + 1) =
      (H.gridCorner σ a k₂ l₁).opposite := by
    rw [gridCorner_gridCorner_zero_left, add_comm, hturn]
  have hg : H.IsQuadGrid σ (H.gridCorner σ b 0 l₁) k₂ (d + 1 + l₁) := by
    refine (hgB.gridCorner_zero le_rfl).add_right (isQuadGrid_iff.mpr fun i hi j hj => ?_)
    have h₁ := hA.one_le (i := k₂ - 1 - i) (j := l₁ - 1 - j) (by omega) (by omega)
    rw [← hgA'.regionAt_gridCorner_opposite hσ.isCrossingSign hi hj] at h₁
    rw [hturn']
    refine hN.isQuadAt hσ fun w e => ?_
    rw [← e, basepoint_eq_zero_of_mem_cornerDomains hA.mem] at h₁
    omega
  have hfar : H.gridCorner σ (H.gridCorner σ b 0 l₁) k₂ (d + 1 + l₁) = a.opposite := by
    rw [add_comm (d + 1), ← gridCorner_gridCorner_zero_left, hturn',
      hgA'.gridCorner_opposite hσ.isCrossingSign le_rfl le_rfl, Nat.sub_self, Nat.sub_self,
      gridCorner_zero_zero]
  have hrow := quadDomain_add_right (H := H) (σ := σ) (c := b) (k := k₂) (l := l₁) (d + 1)
  have hrow' := quadDomain_add_right (H := H) (σ := σ) (c := H.gridCorner σ b 0 l₁) (k := k₂)
    (l := d + 1) l₁
  rw [hturn', hgA'.quadDomain_opposite hσ.isCrossingSign] at hrow'
  have hcell := quadCell_le_quadDomain (H := H) (σ := σ) (c := b) hB.width_pos hA.height_pos
  have hle : H.quadDomain σ (H.gridCorner σ b 0 l₁) k₂ (d + 1 + l₁) +
      H.quadCell (H.gridCorner σ b 0 0) ≤ A + B := fun s => by
    have h₁ := congrFun hrow s
    have h₂ := hcell s
    have h₃ := congrFun hrow' s
    have h₄ := congrFun hcol s
    have h₅ := quadDomain_nonneg (H := H) (σ := σ) (c := H.gridCorner σ a k₂ 0) (k := k₁ - k₂)
      (l := l₁) s
    rw [Nat.add_sub_cancel' hk.le, hA₁] at h₄
    rw [hB₁] at h₁
    simp only [Pi.add_apply, Pi.zero_apply] at *
    omega
  obtain ⟨E, hE, hE₁⟩ := (hA.isFactor_add hB).exists_of_grid (k := k₂) (l := d + 1 + l₁)
    (c' := H.gridCorner σ b 0 l₁) hN hσ.isCrossingSign (by simp [b]) hB.width_pos (by omega) hg
    (by rw [hr, hA.point_far]) (by rw [hfar, point_opposite, hA.point_start])
    (H.gridCorner σ b 0 0) (.inl ⟨by rw [hfar, point_opposite, hr]; exact hne.symm, hle⟩)
  refine ⟨E, hE, ?_⟩
  simpa [hr] using hE₁ 0 hB.width_pos 0 (by omega)

/-- The second factor when the two domains share both of their `β`-sides: the strip between the
sides and the `α`-curve which enters the second domain at the end of the side of the first one. -/
private theorem exists_factor_of_strip (hA : H.IsSweptDomain σ χ x y A a k₁ l₁)
    (hB : H.IsSweptDomain σ χ y z B (H.gridCorner σ a k₁ 0) k₂ l₂)
    (hl : l₁ < l₂)
    (hba : H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ l₂ = H.gridCorner σ a 0 l₁)
    (hne : ∀ m, (H.alphaStep ^ m) (H.gridCorner σ a k₁ l₁) ≠ a)
    (hQ : H.alpha a.point ≠ H.alpha (H.gridCorner σ a k₁ l₁).point ∧
        H.quadDomain σ a k₁ l₁ + H.quadDomain σ (H.gridCorner σ a k₁ 0) k₂ l₂ = A + B ∨
      H.gridCorner σ a k₁ l₁ = a.opposite ∧
        H.quadDomain σ a k₁ l₁ + H.quadDomain σ (H.gridCorner σ a k₁ 0) k₂ l₂ =
          (2 : ℤ) • (A + B)) :
    ∃ E, H.IsFactor χ a x z (A + B) E ∧ 1 ≤ E (H.regionAt (H.gridCorner σ a k₁ l₁)) := by
  have hr := (hA.isQuadGrid hN hσ).gridCorner_gridCorner_zero hσ.isCrossingSign
  obtain ⟨K, h, hK, hh, hg, hend, hsum⟩ := exists_strip hσ.isCrossingSign hl hA.height_pos
    (hA.isQuadGrid hN hσ) (hB.isQuadGrid hN hσ) rfl hba (by rwa [hr])
  have hcell := quadCell_le_quadDomain (H := H) (σ := σ) (c := H.gridCorner σ a k₁ 0) hB.width_pos
    one_pos
  have hle := (add_le_add_right hcell _).trans hsum
  rw [hr] at hg hend hle
  have hK₀ := hB.width_pos.trans_le hK
  obtain ⟨E, hE, hE₁⟩ := (hA.isFactor_add hB).exists_of_grid hN hσ.isCrossingSign (by simp) hK₀ hh
    hg hA.point_far
    (by rw [hend, hA.point_start]) _ (hQ.imp (fun h => ⟨by rw [hend]; exact h.1.symm, h.2 ▸ hle⟩)
      fun h => ⟨by rw [hend, h.1, opposite_opposite], h.2 ▸ hle⟩)
  exact ⟨E, hE, by simpa using hE₁ 0 hK₀ 0 hh⟩

/-- **The second factor.** Let `A` and `B` be counted domains which are juxtaposed along a `β`-curve
at a common corner `b`, and suppose that the side of `A` is the shorter one. Its end `r`, at a point
of `x`, lies on the side of `B`. Then `A + B` has a factor which covers the quadrant at `r` across
the two curves from `A`. -/
private theorem exists_factor (hA : H.IsSweptDomain σ χ x y A a k₁ l₁)
    (hB : H.IsSweptDomain σ χ y z B (H.gridCorner σ a k₁ 0) k₂ l₂)
    (hl : l₁ < l₂) :
    ∃ E, H.IsFactor χ a x z (A + B) E ∧ 1 ≤ E (H.regionAt (H.gridCorner σ a k₁ l₁)) := by
  have hgA := hA.isQuadGrid hN hσ
  have hgB := hB.isQuadGrid hN hσ
  have hr := hgA.gridCorner_gridCorner_zero hσ.isCrossingSign
  have hαb := H.alpha_point_gridCorner_zero σ a k₁
  rcases hB.quadDomain_eq with ⟨hne, hB₁⟩ | ⟨hc, hB₂⟩
  · by_cases hq : H.point x (H.alpha (H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ l₂).point) =
        (H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ l₂).point
    · exact exists_factor_of_point_eq hN hσ hA hB hl hB₁ hq
    -- The two domains are rectangles which share both of their corners at points of `y`.
    have hαq := ((hA.point_ne_iff _).mp (by rw [hB.point_far]; exact hq)).resolve_left
      fun e => hne (hαb.trans e.symm)
    obtain ⟨hneA, hA₁⟩ := hA.quadDomain_eq.resolve_right fun h => hne (by
      rw [hαb, hαq, h.1, point_opposite])
    have hp := hB.point_far
    rw [hαq, hA.point_top] at hp
    rcases eq_or_eq_opposite_of_point_eq hp.symm (by simp) with hba | hba
    · refine exists_factor_of_strip hN hσ hA hB hl hba (fun m e => hneA ?_)
        (.inl ⟨hneA, by rw [hA₁, hB₁]⟩)
      have : H.alpha (H.gridCorner σ a (m + k₁) l₁).point = H.alpha a.point := by
        rw [gridCorner_add_left, e]
      rw [← this, alpha_point_gridCorner, ← H.alpha_point_gridCorner σ a k₁]
    · exact exists_factor_of_opposite hN hσ hA hB hl hba hneA hA₁ hB₁
  · have hopp : H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ (l₂ - l₁) =
        (H.gridCorner σ a k₁ l₁).opposite := by
      have := hgB.gridCorner_opposite hσ.isCrossingSign le_rfl (Nat.sub_le l₂ l₁)
      rwa [hc, opposite_opposite, Nat.sub_self, Nat.sub_sub_self hl.le, hr] at this
    rcases hA.quadDomain_eq with ⟨hneA, hA₁⟩ | ⟨hcA, hA₂⟩
    · rcases Nat.lt_trichotomy l₁ (l₂ - l₁) with h | h | h
      · refine exists_factor_of_bigon_of_lt hN hσ hA hB (d := l₂ - l₁ - l₁) (by omega)
          (by omega) ?_ hB₂
        rw [← hopp]
        congr 1
        omega
      · -- The `α`-curve cannot return to `r` from the other side.
        refine absurd ?_ (H.alphaStep_pow_ne_opposite (H.gridCorner σ a k₁ l₁) k₂)
        rw [← hopp, ← h, ← hr, ← gridCorner_add_left, add_zero]
      · exact exists_factor_of_bigon_of_gt hN hσ hA hB (by omega) h (by omega) hopp hneA hA₁ hc hB₂
    · refine exists_factor_of_strip hN hσ hA hB hl ?_ (fun m e => ?_)
        (.inr ⟨hcA, by rw [hA₂, hB₂, smul_add]⟩)
      · have := hgA.gridCorner_opposite hσ.isCrossingSign (Nat.zero_le k₁) le_rfl
        rw [hcA, opposite_opposite, Nat.sub_zero, Nat.sub_self] at this
        rw [hc, this]
      · rw [hcA] at e
        exact H.alphaStep_pow_ne_opposite a.opposite m (by rw [e, opposite_opposite])

/-! ### The two factors -/

/-- Suppose that the domain `D` covers once two opposite quadrants at a point of `x`. Then each
factor of `D` covers one of them, if they have the sign of the factors. -/
private theorem IsFactor.one_le_or_one_le_opposite {D : Region → ℤ} (hE : H.IsFactor χ a x z D E)
    {d : Corner Point} (hd : d.IsPositive ↔ a.IsPositive)
    (hx : H.point x (H.alpha d.point) = d.point) (h₁ : 1 ≤ D (H.regionAt d))
    (h₂ : 1 ≤ D (H.regionAt d.opposite)) :
    1 ≤ E (H.regionAt d) ∨ 1 ≤ E (H.regionAt d.opposite) := by
  classical
  obtain ⟨w, m₁, m₂⟩ := isFactor_iff.mp hE
  by_cases hw : H.point x (H.alpha d.point) = H.point w (H.alpha d.point)
  · -- Otherwise the second domain would cover both quadrants.
    have h₃ {e : Corner Point} (he : e.point = d.point) :=
      hN.regionAt_eq_zero_of_mem_cornerDomains hσ m₁ hw (he.trans hx.symm)
    refine absurd (hN.eq_of_mem_cornerDomains hσ m₂ (.inl (by rw [← hw, hx])) (point_opposite d)
      ?_ ?_) (opposite_ne d)
    · rwa [Pi.sub_apply, h₃ rfl, sub_zero]
    · rwa [Pi.sub_apply, h₃ (point_opposite _), sub_zero]
  · refine H.one_le_regionAt_or_one_le_regionAt_opposite (nonneg_of_mem_cornerDomains m₁) _ ?_
    have hx₁ : H.generatorChain x d.point = 1 := by rw [H.generatorChain_apply, ite_eq_left hx]
    have hw₀ : H.generatorChain w d.point = 0 := by
      rw [H.generatorChain_apply, ite_eq_right fun e => hw (hx.trans e.symm)]
    rw [alphaArcBoundary_alphaBoundary_of_mem_cornerDomains m₁, Pi.smul_apply, Pi.sub_apply, hx₁,
      hw₀]
    simp only [hd]
    split_ifs <;> norm_num

/-- **There are two factors.** When two counted domains are juxtaposed along a `β`-curve and the
side of the first one is shorter, their sum has exactly two factors. Each of them covers one of the
two quadrants at the end of this side which have the sign of the first domain. -/
private theorem exists_setOf_isFactor_eq_pair_of_lt (hA : H.IsSweptDomain σ χ x y A a k₁ l₁)
    (hB : H.IsSweptDomain σ χ y z B (H.gridCorner σ a k₁ 0) k₂ l₂) (hl : l₁ < l₂) :
    ∃ E, E ≠ A ∧ {E' | H.IsFactor χ a x z (A + B) E'} = {A, E} := by
  have hAB := hA.isFactor_add hB
  obtain ⟨E, hE, hE₁⟩ := exists_factor hN hσ hA hB hl
  -- The multiplicities of the two domains on the quadrants at the end `r` of the side.
  obtain ⟨hA₁, hA₀⟩ := (hA.opposite hσ.isCrossingSign (hA.isQuadGrid hN hσ)).regionAt_start hN hσ
  obtain ⟨hB₁, hB₂, hB₀⟩ := hB.regionAt_side hN hσ hA.height_pos hl
  rw [(hA.isQuadGrid hN hσ).gridCorner_gridCorner_zero hσ.isCrossingSign] at hB₁ hB₂ hB₀
  have hxr := hA.point_far
  have hsign := H.isPositive_gridCorner σ a k₁ l₁
  set r := H.gridCorner σ a k₁ l₁
  rw [point_opposite] at hA₀
  have hAr := hA₀ r rfl (opposite_ne _).symm
  have hAα := hA₀ r.crossAlpha (point_crossAlpha r) (opposite_ne_crossAlpha r).symm
  have huniq {E E' : Region → ℤ} (hE : H.IsFactor χ a x z (A + B) E)
      (hE' : H.IsFactor χ a x z (A + B) E') {d : Corner Point} (hd : d = r ∨ d = r.opposite)
      (h : 1 ≤ E (H.regionAt d)) (h' : 1 ≤ E' (H.regionAt d)) : E = E' := by
    have hd' : d.IsPositive ↔ a.IsPositive := by rcases hd with rfl | rfl <;> simp [hsign]
    rw [isFactor_iff] at hE hE'
    simp only [← cornerDomains_congr hd'] at hE hE'
    refine IsFactor.eq_of_one_le hN hσ hE hE' (by rcases hd with rfl | rfl <;> simpa using hxr) h h'
      ?_
    simp only [Pi.add_apply]
    rcases hd with rfl | rfl
    · left
      omega
    · right
      rw [crossBeta_opposite]
      omega
  refine ⟨E, fun e => by rw [e] at hE₁; omega, Set.ext fun E' => ⟨fun hE' => ?_, ?_⟩⟩
  · rcases IsFactor.one_le_or_one_le_opposite hN hσ hE' hsign hxr
      (by rw [Pi.add_apply]; omega) (by rw [Pi.add_apply]; omega) with h | h
    · exact .inr (huniq hE' hE (.inl rfl) h hE₁)
    · exact .inl (huniq hE' hAB (.inr rfl) h hA₁.ge)
  · rintro (rfl | rfl)
    exacts [hAB, hE]

/-- When the sides of the two domains have the same length, the second domain ends where the first
one starts. -/
private theorem gridCorner_eq_and_eq (hA : H.IsSweptDomain σ χ x y A a k₁ l)
    (hB : H.IsSweptDomain σ χ y z B (H.gridCorner σ a k₁ 0) k₂ l) :
    H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ 0 = a ∧ x = z := by
  have hr := (hA.isQuadGrid hN hσ).gridCorner_gridCorner_zero hσ.isCrossingSign
  have hα₀ := H.alpha_point_gridCorner_zero σ a k₁
  have hα₁ := (hA.isQuadGrid hN hσ).alpha_point_gridCorner_gridCorner hσ.isCrossingSign k₂
  have hq : H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ l = H.gridCorner σ a 0 l := by
    have hp := hB.point_far
    rw [hα₁, hA.point_top] at hp
    refine (eq_or_eq_opposite_of_point_eq hp.symm (by simp)).resolve_right fun e => ?_
    refine H.alphaStep_pow_ne_opposite (H.gridCorner σ a 0 l) (k₂ + k₁) ?_
    rw [← e, ← gridCorner_add_left, add_zero, gridCorner_add_left, ← hr, ← gridCorner_add_left,
      add_zero]
  have hs : H.gridCorner σ (H.gridCorner σ a k₁ 0) k₂ 0 = a :=
    (H.betaStep σ ^ l).injective <| by
      rw [(hB.isQuadGrid hN hσ).betaStep_pow_gridCorner hσ.isCrossingSign le_rfl le_rfl, add_zero,
        hq, gridCorner_zero_left]
  refine ⟨hs, H.point_injective <| funext fun i => ?_⟩
  by_cases h₁ : i = H.alpha a.point
  · rw [h₁, hA.point_start, ← hα₀, hB.point_right, hs]
  by_cases h₂ : i = H.alpha (H.gridCorner σ a k₁ l).point
  · rw [h₂, hA.point_far, ← hα₁, hB.point_top, hr]
  · exact (hA.point_eq_of_ne h₁ h₂).trans (hB.point_eq_of_ne (hα₀ ▸ h₁) (hα₁ ▸ h₂))

/-- When the sides of the two domains have the same length, their sum is a union of components of
the complement of the `α`-curves: it has no `β`-boundary. -/
private theorem betaBoundary_add_eq_zero (hA : H.IsSweptDomain σ χ x y A a k₁ l)
    (hB : H.IsSweptDomain σ χ y z B (H.gridCorner σ a k₁ 0) k₂ l) :
    H.betaBoundary (A + B) = 0 := by
  have hr := (hA.isQuadGrid hN hσ).gridCorner_gridCorner_zero hσ.isCrossingSign
  have hα₀ := H.alpha_point_gridCorner_zero σ a k₁
  have hα₁ := (hA.isQuadGrid hN hσ).alpha_point_gridCorner_gridCorner hσ.isCrossingSign k₂
  obtain ⟨hs, rfl⟩ := gridCorner_eq_and_eq hN hσ hA hB
  -- At every point of `x` the multiplicity does not change across the `β`-curve.
  refine betaBoundary_eq_zero_of_forall (x := x) ?_ fun i => ?_
  · have h₂ := alphaArcBoundary_alphaBoundary_of_mem_cornerDomains hB.mem
    simp only [isPositive_gridCorner] at h₂
    rw [map_add, map_add, alphaArcBoundary_alphaBoundary_of_mem_cornerDomains hA.mem, h₂,
      ← smul_add]
    simp
  by_cases h₁ : i = H.alpha a.point
  · refine ⟨a, by rw [h₁, hA.point_start], ?_⟩
    have sB := hB.crossBeta hσ.isCrossingSign (hB.isQuadGrid hN hσ)
    obtain ⟨hA₁, hA₀⟩ := hA.regionAt_start hN hσ
    obtain ⟨hB₁, hB₀⟩ := sB.regionAt_start hN hσ
    rw [hs] at hB₁ hB₀
    rw [Pi.add_apply, Pi.add_apply, hA₁, hB₁, hA₀ _ (point_crossBeta a) (crossBeta_ne a),
      hB₀ a (point_crossBeta a).symm (crossBeta_ne a).symm, add_zero, zero_add]
  by_cases h₂ : i = H.alpha (H.gridCorner σ a k₁ l).point
  · refine ⟨H.gridCorner σ a k₁ l, by rw [h₂, hA.point_far], ?_⟩
    have sB := hB.crossBeta hσ.isCrossingSign (hB.isQuadGrid hN hσ)
    obtain ⟨-, hA₀⟩ := (hA.opposite hσ.isCrossingSign (hA.isQuadGrid hN hσ)).regionAt_start hN hσ
    obtain ⟨-, hB₀⟩ := (sB.opposite hσ.isCrossingSign (sB.isQuadGrid hN hσ)).regionAt_start hN hσ
    rw [(hB.isQuadGrid hN hσ).gridCorner_crossBeta hσ.isCrossingSign le_rfl le_rfl, Nat.sub_self,
      hr, ← crossAlpha_crossBeta, crossBeta_crossBeta] at hB₀
    rw [point_opposite] at hA₀
    rw [point_crossAlpha] at hB₀
    rw [Pi.add_apply, Pi.add_apply, hA₀ _ rfl (opposite_ne _).symm,
      hB₀ _ rfl (crossAlpha_ne _).symm,
      hA₀ _ (point_crossBeta _) (opposite_ne_crossBeta _).symm,
      hB₀ _ (point_crossBeta _) (crossAlpha_ne_crossBeta _).symm]
  · have h₃ := hA.point_eq_of_ne h₁ h₂
    have h₄ := hB.point_eq_of_ne (hα₀ ▸ h₁) (hα₁ ▸ h₂)
    refine ⟨⟨H.point x i, true, true⟩, rfl, ?_⟩
    simp only [Pi.add_apply]
    rw [hN.regionAt_eq_zero_of_mem_cornerDomains hσ hA.mem h₃ rfl,
      hN.regionAt_eq_zero_of_mem_cornerDomains hσ hB.mem h₄ h₃,
      hN.regionAt_eq_zero_of_mem_cornerDomains hσ hA.mem h₃ (point_crossBeta _),
      hN.regionAt_eq_zero_of_mem_cornerDomains hσ hB.mem h₄ ((point_crossBeta _).trans h₃)]

/-- Two counted domains which are juxtaposed along a `β`-curve at a point of `y`, where the first
one ends and the second one starts, have a sum with exactly two factors. -/
private theorem exists_setOf_isFactor_eq_pair
    (hcover : ∀ r, ∃ w, H.SameAlphaComponent r (H.basepoint w)) (hA : A ∈ H.cornerDomains χ c x y)
    (hB : B ∈ H.cornerDomains χ c y z) {e : Corner Point}
    (he : H.point y (H.alpha e.point) = e.point) (hAe : 1 ≤ A (H.regionAt e))
    (hBe : 1 ≤ B (H.regionAt e.crossBeta)) :
    ∃ E, E ≠ A ∧ {E' | H.IsFactor χ c x z (A + B) E'} = {A, E} := by
  -- Sweep out the two domains from their common corner.
  have hb : e.crossBeta.IsPositive ↔ c.IsPositive :=
    hN.isPositive_iff_of_mem_cornerDomains hσ hB (by simpa using he) hBe
  have he' : e.IsPositive ↔ ¬c.IsPositive := by rw [← hb, isPositive_crossBeta, not_not]
  obtain ⟨k₁, l₁, sA⟩ := hN.exists_isSweptDomain (x := y) (y := x) (c := e) hσ
    (by rwa [cornerDomains_comm he']) he hAe
  obtain ⟨k₂, l₂, sB⟩ := hN.exists_isSweptDomain (x := y) (y := z) (c := e.crossBeta) hσ
    (by rwa [cornerDomains_congr hb]) (by simpa using he) hBe
  have hA' : H.gridCorner σ (H.gridCorner σ e k₁ 0).crossBeta k₁ 0 = e.crossBeta := by
    rw [(sA.isQuadGrid hN hσ).gridCorner_crossBeta hσ.isCrossingSign le_rfl (Nat.zero_le _),
      Nat.sub_self, gridCorner_zero_zero]
  have hB' : H.gridCorner σ (H.gridCorner σ e.crossBeta k₂ 0).crossBeta k₂ 0 = e := by
    rw [(sB.isQuadGrid hN hσ).gridCorner_crossBeta hσ.isCrossingSign le_rfl (Nat.zero_le _),
      Nat.sub_self, gridCorner_zero_zero, crossBeta_crossBeta]
  rcases Nat.lt_trichotomy l₁ l₂ with hl | rfl | hl
  · have hs : (H.gridCorner σ e k₁ 0).crossBeta.IsPositive ↔ c.IsPositive := by simp [he']
    obtain ⟨E, hE, h⟩ := exists_setOf_isFactor_eq_pair_of_lt hN hσ
      (sA.crossBeta hσ.isCrossingSign (sA.isQuadGrid hN hσ))
      (by rwa [hA']) hl
    exact ⟨E, hE, by simpa only [isFactor_iff, cornerDomains_congr hs] using h⟩
  · -- Otherwise the sum of the two domains would be zero.
    have hβ : H.betaBoundary (A + B) = 0 :=
      betaBoundary_add_eq_zero hN hσ (k₂ := k₂) (z := z)
        (sA.crossBeta hσ.isCrossingSign (sA.isQuadGrid hN hσ)) (by rwa [hA'])
    have h₀ := eq_zero_of_betaBoundary_eq_zero hcover (fun w => by
      rw [Pi.add_apply, basepoint_eq_zero_of_mem_cornerDomains hA,
        basepoint_eq_zero_of_mem_cornerDomains hB, add_zero]) hβ
    have h₁ := congrFun h₀ (H.regionAt e)
    have h₂ := nonneg_of_mem_cornerDomains hB (H.regionAt e)
    simp only [Pi.add_apply, Pi.zero_apply] at h₁ h₂
    omega
  · have hs : (H.gridCorner σ e.crossBeta k₂ 0).crossBeta.IsPositive ↔ ¬c.IsPositive := by
      simp [he']
    obtain ⟨E, hE, h⟩ := exists_setOf_isFactor_eq_pair_of_lt hN hσ
      (sB.crossBeta hσ.isCrossingSign (sB.isQuadGrid hN hσ))
      (by rwa [hB']) hl
    rw [add_comm B A] at h
    exact exists_setOf_eq_pair_of_sub hE h fun E' => by rw [← isFactor_sub_iff hs, sub_sub_cancel]

end Partner

/-! ### Domains sharing a curve -/

/-- **Two decompositions.** Consider a nice diagram whose regions without basepoints have connected
boundary (`hσ`), and in which every component of the complement of the `α`-curves, and of that of
the `β`-curves, contains a basepoint. Let `A` be a domain counted
from `x` to `y` and `B` one counted from `y` to `z`, such that both move the point of `y` on the
same `α`-curve. Then `A + B` has exactly two decompositions into a domain counted from `x` and a
domain counted to `z`. -/
theorem IsNice.exists_setOf_eq_pair (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)
    (hα : ∀ r, ∃ w, H.SameAlphaComponent r (H.basepoint w))
    (hβ : ∀ r, ∃ w, H.SameBetaComponent r (H.basepoint w)) {A B : Region → ℤ}
    (hA : A ∈ H.hatDomains χ x y) (hB : B ∈ H.hatDomains χ y z) {i : Fin n}
    (hxy : H.point x i ≠ H.point y i) (hyz : H.point y i ≠ H.point z i) :
    ∃ E, E ≠ A ∧
      {E' | ∃ w, E' ∈ H.hatDomains χ x w ∧ A + B - E' ∈ H.hatDomains χ w z} = {A, E} := by
  obtain ⟨hAd, -, hA0, -⟩ := HeegaardRegionSystem.mem_hatDomains_iff.mp hA
  obtain ⟨hBd, -, hB0, -⟩ := HeegaardRegionSystem.mem_hatDomains_iff.mp hB
  obtain ⟨e, he, he', hAe⟩ := hAd.exists_not_isPositive_one_le hA0 hxy
  obtain ⟨b, hb, hb', hBb⟩ := hBd.exists_isPositive_one_le hB0 hyz
  have hey : H.point y (H.alpha e.point) = e.point := by rw [he]; simp
  rcases eq_or_eq_of_point_eq (hb.trans he.symm) with rfl | rfl | rfl | rfl
  · exact absurd hb' he'
  · -- Exchange the two families of curves.
    obtain ⟨d, hd, hd₁, hd₂⟩ := H.exists_regionAt_swap e.crossAlpha
    rw [crossAlpha_crossAlpha] at hd₂
    let c : Corner Point := ⟨e.point, true, true⟩
    have hc : c.IsPositive := c.isPositive_iff.mpr rfl
    have hchain : H.swap.point (H.swapGeneratorEquiv y) (H.swap.alpha d.point) = d.point := by
      classical
      have h := congrFun (H.generatorChain_swapGeneratorEquiv y) d.point
      rw [H.swap.generatorChain_apply, H.generatorChain_apply, hd, point_crossAlpha,
        ite_eq_left hey] at h
      rw [hd, point_crossAlpha]
      by_contra hne
      rw [ite_eq_right hne] at h
      exact zero_ne_one h
    obtain ⟨E, hE, h⟩ := exists_setOf_isFactor_eq_pair (H := H.swap) (A := B) (B := A) (c := c)
      (x := H.swapGeneratorEquiv z) (y := H.swapGeneratorEquiv y) (z := H.swapGeneratorEquiv x)
      (e := d) (H.isNice_swap.mpr hN) hσ.swap (fun r => by
        simpa [sameAlphaComponent_iff, sameBetaComponent_iff] using hβ r)
      (by rwa [cornerDomains_of_isPositive hc, hatDomains_swap])
      (by rwa [cornerDomains_of_isPositive hc, hatDomains_swap]) hchain (by rwa [hd₁])
      (by rwa [hd₂])
    refine exists_setOf_eq_pair_of_sub hE h fun E' => ?_
    simp only [isFactor_iff, cornerDomains_of_isPositive hc]
    rw [add_comm B A, sub_sub_cancel, H.swapGeneratorEquiv.surjective.exists]
    simp only [hatDomains_swap]
    exact exists_congr fun _ => and_comm
  · simpa only [isFactor_iff, cornerDomains_of_isPositive hb'] using
      exists_setOf_isFactor_eq_pair (c := e.crossBeta) hN hσ hα
        (by rwa [cornerDomains_of_isPositive hb']) (by rwa [cornerDomains_of_isPositive hb'])
        hey hAe hBb
  · simp [he'] at hb'

end HeegaardRegionSystem

end TauCeti
