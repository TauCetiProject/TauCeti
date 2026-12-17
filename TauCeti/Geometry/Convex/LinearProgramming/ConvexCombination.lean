/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.Combination
import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.Geometry.Convex.Cone.Relations

/-!
# Least weighted height of convex combinations

Let `s` be a finite set in a vector space `E` over a linearly ordered field, carrying heights
`ω : E → 𝕜`, and let `x` be a point of the convex hull of `s`. Among the ways of writing `x` as a
convex combination of the points of `s`, minimize the weighted mean height
`∑ y ∈ s, w y * ω y`. This is a linear program, and this file proves the facts about it that are
needed for lower faces of lifted point sets, directly in `E` and without coordinates.

* **Support reduction.** Nonnegative weights whose support is affinely dependent can be moved,
  without changing the total or the combination and without raising the mean height, until a
  weight vanishes (`TauCeti.exists_affineIndependent_sum_mul_le`). This is Carathéodory's
  reduction step, `TauCeti.exists_pos_sub_smul_nonneg_support_ssubset`, along an affine dependence
  chosen not to raise the heights (`TauCeti.exists_affine_dependence_sum_mul_nonneg`).
* **Attainment.** Affinely independent supports determine their weights, so only finitely many
  mean heights are attained by reduced combinations, and some combination has the least mean
  height (`TauCeti.exists_forall_sum_mul_le`).
* **Dual certificate.** At the least mean height `z`, Tucker's theorem of the alternative,
  `TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos`, gives a linear
  functional on `E × 𝕜` positive on the upward direction and nonnegative on the lifted points
  relative to `(x, z)` (`TauCeti.exists_dual_nonneg_of_forall_le`).
* **Supporting affine function.** Hence some affine function lies below the heights on `s` and
  agrees with them at points whose convex hull contains `x`
  (`TauCeti.exists_affineMap_le_mem_convexHull`). Complementary slackness is the statement that a
  convex combination whose weighted gap to an affine minorant vanishes lies in the convex hull of
  the points where the minorant is attained (`TauCeti.sum_smul_mem_convexHull_of_sum_mul_le`).

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, §7.8 (Carathéodory's
  theorem) and §7.9 (the duality theorem and complementary slackness).
-/

public section

open Finset

namespace TauCeti

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {s t : Finset E} {ω : E → 𝕜} {x : E}

/-- **Complementary slackness.** If an affine function `g` lies below the heights `ω` on `s`, and
a convex combination of the points of `s` has mean height at most the value of `g` at it, then the
combination lies in the convex hull of the points of `s` where `g` equals `ω`. -/
theorem sum_smul_mem_convexHull_of_sum_mul_le {w : E → 𝕜} (hw₀ : ∀ y ∈ s, 0 ≤ w y)
    (hw : ∑ y ∈ s, w y = 1) {g : E →ᵃ[𝕜] 𝕜} (hle : ∀ y ∈ s, g y ≤ ω y)
    (hgap : ∑ y ∈ s, w y * ω y ≤ g (∑ y ∈ s, w y • y)) :
    ∑ y ∈ s, w y • y ∈ convexHull 𝕜 {y | y ∈ s ∧ g y = ω y} := by
  have hnonneg (y : E) (hy : y ∈ s) : 0 ≤ w y * (ω y - g y) :=
    mul_nonneg (hw₀ y hy) (sub_nonneg.2 (hle y hy))
  have h0 : ∑ y ∈ s, w y * (ω y - g y) = 0 := by
    refine le_antisymm ?_ (sum_nonneg hnonneg)
    rw [g.apply_sum_smul s _ hw] at hgap
    simpa [mul_sub, sum_sub_distrib] using hgap
  refine s.sum_smul_mem_convexHull hw₀ hw fun y hy hwy => ⟨hy, ?_⟩
  have := (sum_eq_zero_iff_of_nonneg hnonneg).1 h0 y hy
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hwy)).symm

/-- An affinely dependent subset `t` of `s` has an affine dependence supported on `t` whose
weighted sum of heights is nonnegative. -/
theorem exists_affine_dependence_sum_mul_nonneg (ω : E → 𝕜) (hts : t ⊆ s)
    (ht : ¬ AffineIndependent 𝕜 ((↑) : t → E)) : ∃ c : E → 𝕜, (∀ y ∉ t, c y = 0) ∧
      ∑ y ∈ s, c y • y = 0 ∧ ∑ y ∈ s, c y = 0 ∧ (∃ y ∈ s, c y ≠ 0) ∧
      0 ≤ ∑ y ∈ s, c y * ω y := by
  classical
  obtain ⟨c, hc, hc₀, ⟨y, hy, hcy⟩, hcω⟩ : ∃ c : E → 𝕜, ∑ y ∈ t, c y • y = 0 ∧ ∑ y ∈ t, c y = 0 ∧
      (∃ y ∈ t, c y ≠ 0) ∧ 0 ≤ ∑ y ∈ t, c y * ω y := by
    obtain ⟨c, hc, hc₀, hcne⟩ := exists_nontrivial_relation_sum_zero_of_not_affine_ind ht
    rcases le_total 0 (∑ y ∈ t, c y * ω y) with h | h
    · exact ⟨c, hc, hc₀, hcne, h⟩
    · exact ⟨-c, by simp [hc], by simp [hc₀], by simpa using hcne, by simpa using h⟩
  have hst : s ∩ t = t := Finset.inter_eq_right.2 hts
  refine ⟨fun y => if y ∈ t then c y else 0, fun y hy => by simp [hy], ?_, ?_, ?_, ?_⟩
  · simpa [ite_smul, sum_ite_mem, hst] using hc
  · simpa [sum_ite_mem, hst] using hc₀
  · exact ⟨y, hts hy, by simpa [hy] using hcy⟩
  · simpa [ite_mul, sum_ite_mem, hst] using hcω

/-- **Support reduction.** Nonnegative weights on a finite set can be replaced by weights with
affinely independent support that have the same total and the same weighted sum of points, and at
most the same weighted sum of heights. Each step moves along an affine dependence of the support
that does not raise the heights (`TauCeti.exists_affine_dependence_sum_mul_nonneg`) until a weight
vanishes (`TauCeti.exists_pos_sub_smul_nonneg_support_ssubset`). -/
theorem exists_affineIndependent_sum_mul_le (ω : E → 𝕜) (s : Finset E) {w : E → 𝕜}
    (hw₀ : 0 ≤ w) (hws : ∀ y ∉ s, w y = 0) :
    ∃ t ⊆ s, AffineIndependent 𝕜 ((↑) : t → E) ∧ ∃ v : E → 𝕜, 0 ≤ v ∧ (∀ y ∉ t, v y = 0) ∧
      ∑ y ∈ s, v y = ∑ y ∈ s, w y ∧ ∑ y ∈ s, v y • y = ∑ y ∈ s, w y • y ∧
      ∑ y ∈ s, v y * ω y ≤ ∑ y ∈ s, w y * ω y := by
  classical
  have hsupp {u : E → 𝕜} (hu : ∀ y ∉ s, u y = 0) :
      (s.filter (u · ≠ 0) : Set E) = Function.support u := by
    ext y
    simpa using fun h => by_contra fun hy => h (hu y hy)
  induction ht : s.filter (w · ≠ 0) using Finset.strongInduction generalizing w with
  | H t ih =>
  have hwt (y : E) : y ∈ t ↔ w y ≠ 0 := by
    rw [← ht, ← Finset.mem_coe, hsupp hws, Function.mem_support]
  have hts : t ⊆ s := ht ▸ filter_subset _ s
  by_cases hind : AffineIndependent 𝕜 ((↑) : t → E)
  · exact ⟨t, hts, hind, w, hw₀, fun y hy => by simpa [hwt] using hy, rfl, rfl, le_rfl⟩
  -- Moving along `-c` does not raise the height.
  obtain ⟨c, hct, hc, hc₀, hcne, hcω⟩ := exists_affine_dependence_sum_mul_nonneg ω hts hind
  have hcw (y : E) (hy : w y = 0) : c y = 0 := hct y (by simpa [hwt] using hy)
  have hcs (y : E) (hy : 0 < c y) : y ∈ s := by_contra fun h => hy.ne' (hcw y (hws y h))
  -- Move until a weight vanishes.
  obtain ⟨r, hr, hv₀, hlt⟩ := exists_pos_sub_smul_nonneg_support_ssubset hw₀
    (s.finite_toSet.subset hcs) hcw <| by
      obtain ⟨y, -, hy⟩ := exists_pos_of_sum_zero_of_exists_nonzero c hc₀ hcne
      exact ⟨y, hy⟩
  have hvs (y : E) (hy : y ∉ s) : (w - r • c) y = 0 := by simp [hws y hy, hcw y (hws y hy)]
  obtain ⟨t, hts, ht, v, hv, hvt, hv₁, hvx, hvω⟩ := ih (s.filter ((w - r • c) · ≠ 0))
    (by rwa [← ht, ← Finset.coe_ssubset, hsupp hws, hsupp hvs]) hv₀ hvs rfl
  refine ⟨t, hts, ht, v, hv, hvt, hv₁.trans ?_, hvx.trans ?_, hvω.trans ?_⟩
  · simp [← mul_sum, hc₀]
  · simp [sub_smul, mul_smul, ← smul_sum, hc]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc, sum_sub_distrib,
      ← mul_sum]
    linarith [mul_nonneg hr.le hcω]

/-- **Attainment.** Among the convex combinations of the points of a finite set that represent a
given point, some combination has the least mean height. The reduced combinations of
`TauCeti.exists_affineIndependent_sum_mul_le` attain only finitely many mean heights. -/
theorem exists_forall_sum_mul_le (hx : x ∈ convexHull 𝕜 (s : Set E)) (ω : E → 𝕜) :
    ∃ w : E → 𝕜, (0 ≤ w ∧ ∑ y ∈ s, w y = 1 ∧ ∑ y ∈ s, w y • y = x) ∧
      ∀ v : E → 𝕜, (∀ y ∈ s, 0 ≤ v y) → ∑ y ∈ s, v y = 1 → ∑ y ∈ s, v y • y = x →
        ∑ y ∈ s, w y * ω y ≤ ∑ y ∈ s, v y * ω y := by
  classical
  -- An affinely independent support determines the weights, so it determines the mean height.
  let Z (t : Finset E) : Set 𝕜 := {z | AffineIndependent 𝕜 ((↑) : t → E) ∧ ∃ v : E → 𝕜,
    (∀ y ∉ t, v y = 0) ∧ (0 ≤ v ∧ ∑ y ∈ s, v y = 1 ∧ ∑ y ∈ s, v y • y = x) ∧
      ∑ y ∈ s, v y * ω y = z}
  have hZ : (⋃ t ∈ s.powerset, Z t).Finite := by
    refine s.powerset.finite_toSet.biUnion fun t ht => Set.Subsingleton.finite ?_
    have hts : t ⊆ s := Finset.mem_powerset.1 (Finset.mem_coe.1 ht)
    rintro _ ⟨ht, v, hvt, ⟨-, hv, hvx⟩, rfl⟩ _ ⟨-, u, hut, ⟨-, hu, hux⟩, rfl⟩
    have h1 {f : E → 𝕜} (hf : ∀ y ∉ t, f y = 0) : ∑ y ∈ t, f y = ∑ y ∈ s, f y :=
      sum_subset hts fun y _ hy => hf y hy
    have h2 {f : E → 𝕜} (hf : ∀ y ∉ t, f y = 0) : ∑ y ∈ t, f y • y = ∑ y ∈ s, f y • y :=
      sum_subset hts fun y _ hy => by rw [hf y hy, zero_smul]
    have h := ht.eq_of_sum_eq_sum_subtype (w₁ := v) (w₂ := u)
      (by rw [h1 hvt, h1 hut, hv, hu]) (by rw [h2 hvt, h2 hut, hvx, hux])
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ t
    exacts [by rw [h y hy], by rw [hvt y hy, hut y hy]]
  -- Every combination is dominated by a reduced one, after extending its weights by zero.
  have hred (v : E → 𝕜) (hv₀ : ∀ y ∈ s, 0 ≤ v y) (hv : ∑ y ∈ s, v y = 1)
      (hvx : ∑ y ∈ s, v y • y = x) : ∃ z ∈ ⋃ t ∈ s.powerset, Z t, z ≤ ∑ y ∈ s, v y * ω y := by
    obtain ⟨t, hts, ht, u, hu₀, hut, hu, hux, huω⟩ :=
      exists_affineIndependent_sum_mul_le ω s (w := fun y => if y ∈ s then v y else 0)
        (fun y => by by_cases hy : y ∈ s <;> simp [hy, hv₀]) fun y hy => by simp [hy]
    refine ⟨_, Set.mem_biUnion (Finset.mem_powerset.2 hts) ⟨ht, u, hut, ⟨hu₀, ?_, ?_⟩, rfl⟩, ?_⟩
    · simpa [sum_ite_mem, hv] using hu
    · simpa [ite_smul, sum_ite_mem, hvx] using hux
    · simpa [ite_mul, sum_ite_mem] using huω
  obtain ⟨v, hv₀, hv, hvx⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨z₀, hz₀, -⟩ := hred v hv₀ hv hvx
  obtain ⟨z, hz, hmin⟩ := Set.exists_min_image _ id hZ ⟨z₀, hz₀⟩
  simp only [Set.mem_iUnion, exists_prop] at hz
  obtain ⟨t, -, -, w, -, hw, rfl⟩ := hz
  refine ⟨w, hw, fun v hv₀ hv hvx => ?_⟩
  obtain ⟨z, hz, hzv⟩ := hred v hv₀ hv hvx
  exact (hmin z hz).trans hzv

/-- **Dual certificate.** If `z` is at most the mean height of every convex combination of the
points of `s` that represents `x`, then some linear functional is positive on the upward direction
and nonnegative on the lifted points relative to `(x, z)`. This is Tucker's theorem of the
alternative, `TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos`. -/
theorem exists_dual_nonneg_of_forall_le {z : 𝕜}
    (hmin : ∀ v : E → 𝕜, (∀ y ∈ s, 0 ≤ v y) → ∑ y ∈ s, v y = 1 →
      ∑ y ∈ s, v y • y = x → z ≤ ∑ y ∈ s, v y * ω y) :
    ∃ f : Module.Dual 𝕜 (E × 𝕜), 0 < f (0, 1) ∧ ∀ y ∈ s, 0 ≤ f (y - x, ω y - z) := by
  classical
  obtain ⟨μ, f, hμ₀, hμ, hf, hpos⟩ :=
    exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := 𝕜)
      (fun i : Option s => i.elim ((0, 1) : E × 𝕜) fun y => ((y : E) - x, ω y - z))
  refine ⟨f, ?_, fun y hy => hf (some ⟨y, hy⟩)⟩
  -- It suffices that the upward direction does not occur in the relation `μ`.
  suffices hnone : μ none = 0 by simpa [hnone] using hpos none
  by_contra hne
  have hμpos : 0 < μ none := (hμ₀ none).lt_of_ne' hne
  obtain ⟨v, hv⟩ : ∃ v : E → 𝕜, ∀ y : s, μ (some y) = v y :=
    ⟨fun y => if hy : y ∈ s then μ (some ⟨y, hy⟩) else 0, fun y => by simp⟩
  have hv₀ (y : E) (hy : y ∈ s) : 0 ≤ v y := (hμ₀ (some ⟨y, hy⟩)).trans_eq (hv ⟨y, hy⟩)
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, hv,
    s.sum_coe_sort fun y => v y • ((y - x, ω y - z) : E × 𝕜)] at hμ
  have hμE : ∑ y ∈ s, v y • (y - x) = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hμ
  have hμω : μ none + ∑ y ∈ s, v y * (ω y - z) = 0 := by
    simpa [Prod.snd_sum] using congrArg Prod.snd hμ
  -- Otherwise the other weights have positive total and give a combination of height below `z`.
  have hm : 0 < ∑ y ∈ s, v y := by
    refine (sum_nonneg hv₀).lt_of_ne' fun h => hne ?_
    have h0 := (sum_eq_zero_iff_of_nonneg hv₀).1 h
    rwa [sum_eq_zero fun y hy => by rw [h0 y hy, zero_mul], add_zero] at hμω
  set m := ∑ y ∈ s, v y
  have := hmin (fun y => m⁻¹ * v y) (fun y hy => mul_nonneg (inv_nonneg.2 hm.le) (hv₀ y hy))
    (by rw [← mul_sum, inv_mul_cancel₀ hm.ne']) <| by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, sub_eq_zero] at hμE
      simp only [mul_smul, ← smul_sum]
      rw [hμE, inv_smul_smul₀ hm.ne']
  simp only [mul_assoc, ← mul_sum] at this
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hμω
  rw [← div_eq_inv_mul, le_div_iff₀ hm] at this
  linarith

/-- **Supporting affine function.** For a point `x` of the convex hull of a finite set `s`, some
affine function lies below the heights on `s` and agrees with them at points whose convex hull
contains `x`. It is the affine function whose graph passes through `(x, z)` for the least mean
height `z` (`TauCeti.exists_forall_sum_mul_le`) and is cut out by the dual certificate of
`TauCeti.exists_dual_nonneg_of_forall_le`. -/
theorem exists_affineMap_le_mem_convexHull (s : Finset E) (ω : E → 𝕜)
    (hx : x ∈ convexHull 𝕜 (s : Set E)) : ∃ g : E →ᵃ[𝕜] 𝕜, (∀ y ∈ s, g y ≤ ω y) ∧
      x ∈ convexHull 𝕜 {y | y ∈ s ∧ g y = ω y} := by
  obtain ⟨w, ⟨hw₀, hw, hwx⟩, hmin⟩ := exists_forall_sum_mul_le hx ω
  obtain ⟨f, hr, hf⟩ := exists_dual_nonneg_of_forall_le hmin
  set z := ∑ y ∈ s, w y * ω y
  have hsplit (u : E) (c : 𝕜) : f (u, c) = f (u, 0) + c * f (0, 1) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  -- Solve `f (y - x, g y - z) = 0` for an affine function `g`.
  let g : E →ᵃ[𝕜] 𝕜 := AffineMap.const 𝕜 E z - (f (0, 1))⁻¹ •
    (f ∘ₗ LinearMap.inl 𝕜 E 𝕜).toAffineMap.comp (AffineEquiv.vaddConst 𝕜 x).symm.toAffineMap
  have hg (y : E) : g y = z - (f (0, 1))⁻¹ * f (y - x, 0) := by simp [g]
  have hle (y : E) (hy : y ∈ s) : g y ≤ ω y := by
    have := mul_nonneg (inv_nonneg.2 hr.le) (hsplit _ _ ▸ hf y hy)
    rw [mul_add, mul_comm (ω y - z), inv_mul_cancel_left₀ hr.ne'] at this
    rw [hg]
    linarith
  -- The heights and `g` have the same mean for the optimal weights, so they agree on the support.
  refine ⟨g, hle, hwx ▸ sum_smul_mem_convexHull_of_sum_mul_le (fun y _ => hw₀ y) hw hle ?_⟩
  rw [hwx, hg, sub_self, ← Prod.zero_eq_mk, map_zero, mul_zero, sub_zero]

end TauCeti
