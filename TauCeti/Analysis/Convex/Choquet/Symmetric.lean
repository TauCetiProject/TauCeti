/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.Analysis.Convex.Choquet.Simplex
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Centrally symmetric Choquet simplices

A convex set with a centre of symmetry is a Choquet simplex (`TauCeti.IsChoquetSimplex`) only if it
lies on a line. In particular a closed ball of positive radius in a real seminormed space of
dimension at least two is not a Choquet simplex, whatever the seminorm. For the Euclidean plane this
is the disc, and for the plane with the maximum norm it is the square.

Convexity cannot be omitted: the union of two segments in the plane that cross at their common
midpoint is centrally symmetric, does not lie on a line, and satisfies the definition of a Choquet
simplex.

## Main results

* `TauCeti.IsChoquetSimplex.collinear_of_pointReflection`: a centrally symmetric convex Choquet
  simplex is collinear.
* `TauCeti.not_isChoquetSimplex_closedBall`: in a real seminormed space of dimension at least two
  no closed ball of positive radius is a Choquet simplex.
* `TauCeti.not_isChoquetSimplex_Icc_prod_Icc`: the unit square is not a Choquet simplex.

## References

* B. Simon, *Convexity: An Analytic Viewpoint*, Cambridge Tracts in Mathematics 187, Cambridge
  University Press, 2011, Chapter 11 (Choquet simplices).
-/

public section

open Set

namespace TauCeti

section Symmetric

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V} {c : V}

/-- If `K` is symmetric about `c`, then the cone over `K` is invariant under the reflection
`p ↦ 2 h(p) (c, 1) - p`, where `h` is the height. -/
private theorem reflect_mem_coneOver (hsymm : ∀ x ∈ K, Equiv.pointReflection c x ∈ K) {p : V × ℝ}
    (hp : p ∈ coneOver K) : (2 * p.2) • (c, (1 : ℝ)) - p ∈ coneOver K := by
  obtain ⟨t, ht, x, hx, rfl⟩ := mem_coneOver_iff.1 hp
  convert smul_mk_mem_coneOver (hsymm x hx) ht using 1
  ext
  · simp only [Prod.smul_mk, Prod.fst_sub, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
    module
  · simp only [Prod.smul_mk, Prod.snd_sub, smul_eq_mul]
    ring

/-- Let the simplex `K` be symmetric about `c`, and let `u ∈ K` be different from `c`. The elements
`(c, 1) ± (u - c, 0)` of the cone over `K` have the least upper bound `(1 + τ) (c, 1)` for some
`τ ∈ (0, 1]`. Its differences with the two elements are `τ (c, 1) ± (u - c, 0)`. -/
private theorem IsChoquetSimplex.exists_isLUB_reflect (h : IsChoquetSimplex K)
    (hsymm : ∀ x ∈ K, Equiv.pointReflection c x ∈ K) {u : V} (hu : u ∈ K) (huc : u ≠ c) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ • (c, (1 : ℝ)) + (u - c, 0) ∈ coneOver K ∧
      τ • (c, (1 : ℝ)) - (u - c, 0) ∈ coneOver K ∧
      ∀ d ∈ coneOver K, d - ((c, (1 : ℝ)) + (u - c, 0)) ∈ coneOver K →
        d - ((c, (1 : ℝ)) - (u - c, 0)) ∈ coneOver K →
        d - (1 + τ) • (c, (1 : ℝ)) ∈ coneOver K := by
  set e : V × ℝ := (c, 1)
  set w : V × ℝ := (u - c, 0)
  have ha : e + w ∈ coneOver K := by simpa [e, w] using hu
  have hb : e - w ∈ coneOver K := by
    convert reflect_mem_coneOver hsymm ha using 1
    simp only [e, w, Prod.snd_add]
    module
  obtain ⟨s, hs, hsa, hsb, hmin⟩ := isChoquetSimplex_iff.1 h _ ha _ hb
  -- The least upper bound is fixed by the reflection, hence a multiple of `e`.
  obtain ⟨σ, rfl⟩ : ∃ σ : ℝ, s = σ • e := by
    refine ⟨s.2, ?_⟩
    have h₀ := hmin _ (reflect_mem_coneOver hsymm hs)
      (by convert reflect_mem_coneOver hsymm hsb using 1; simp only [w, Prod.snd_sub]; module)
      (by convert reflect_mem_coneOver hsymm hsa using 1
          simp only [w, Prod.snd_sub, Prod.snd_add]
          module)
    have h₁ := eq_zero_of_mem_coneOver h₀ (by simp; ring)
    linear_combination (norm := module) (-(1 / 2 : ℝ)) • h₁
  have hσ₁ : 1 ≤ σ := by simpa [e, w] using snd_nonneg_of_mem_coneOver hsa
  have he : e ∈ coneOver K := by
    simpa [smul_smul, inv_mul_cancel₀ (one_pos.trans_le hσ₁).ne'] using
      smul_mem_coneOver hs (inv_nonneg.2 (zero_le_one.trans hσ₁))
  have hσ₂ : σ ≤ 2 := by
    have h₂ := hmin ((2 : ℝ) • e) (smul_mem_coneOver he zero_le_two)
      (by convert hb using 1; module) (by convert ha using 1; module)
    simpa [e] using snd_nonneg_of_mem_coneOver h₂
  have hσ : σ ≠ 1 := by
    rintro rfl
    have h₁ := congrArg Prod.fst (eq_zero_of_mem_coneOver hsa (by simp [e, w]))
    exact huc (by simpa [e, w, sub_eq_zero, eq_comm] using h₁)
  exact ⟨σ - 1, sub_pos.2 (hσ₁.lt_of_ne' hσ), by linarith, by convert hsb using 1; module,
    by convert hsa using 1; module, by simpa only [add_sub_cancel] using hmin⟩

/-- Let `P = τ (c, 1) + w` and `P' = τ (c, 1) - w`, where `w` has height `0`, and suppose that each
upper bound of `P` and `P'` in the cone is at least `2 τ (c, 1) = P + P'`. Then each element
`q ≤ P` of the cone is a multiple of `P`. -/
private theorem eq_smul_of_disjoint_reflect (hK : Convex ℝ K)
    (hsymm : ∀ x ∈ K, Equiv.pointReflection c x ∈ K) {τ : ℝ} {w q : V × ℝ} (hw : w.2 = 0)
    (hmin : ∀ d ∈ coneOver K, d - (τ • (c, (1 : ℝ)) + w) ∈ coneOver K →
      d - (τ • (c, (1 : ℝ)) - w) ∈ coneOver K → d - (2 * τ) • (c, (1 : ℝ)) ∈ coneOver K)
    (hq : q ∈ coneOver K) (hqP : τ • (c, (1 : ℝ)) + w - q ∈ coneOver K) :
    q = (q.2 / τ) • (τ • (c, (1 : ℝ)) + w) := by
  set e : V × ℝ := (c, 1)
  have hq₀ := snd_nonneg_of_mem_coneOver hq
  have hqτ : q.2 ≤ τ := by simpa [e, hw] using snd_nonneg_of_mem_coneOver hqP
  have hP : τ • e + w ∈ coneOver K := by simpa using hK.add_mem_coneOver hqP hq
  have hP' : τ • e - w ∈ coneOver K := by
    convert reflect_mem_coneOver hsymm hP using 1
    simp only [e, hw, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    module
  obtain ⟨r, hr⟩ : ∃ r, r = q.2 / τ := ⟨_, rfl⟩
  have hq₂ : q.2 = r * τ := by
    rw [hr, div_mul_cancel_of_imp fun h ↦ le_antisymm (h ▸ hqτ) hq₀]
  have hr₀ : 0 ≤ r := hr ▸ div_nonneg hq₀ (hq₀.trans hqτ)
  have hr₁ : r ≤ 1 := hr ▸ div_le_one_of_le₀ hqτ (hq₀.trans hqτ)
  have hrefl := reflect_mem_coneOver hsymm hq
  rw [hq₂] at hrefl
  -- `r P + (P - q) + P'` is an upper bound of `P` and `P'`.
  have hrP := smul_mem_coneOver hP hr₀
  have h₀ := hmin (r • (τ • e + w) + (τ • e + w - q) + (τ • e - w))
    (hK.add_mem_coneOver (hK.add_mem_coneOver hrP hqP) hP')
    (by convert hK.add_mem_coneOver hrefl (smul_mem_coneOver hP' (sub_nonneg.2 hr₁)) using 1
        module)
    (by convert hK.add_mem_coneOver hrP hqP using 1; module)
  have h₁ := eq_zero_of_mem_coneOver h₀ (by simp [e, hw, hq₂]; ring)
  rw [← hr]
  linear_combination (norm := module) -h₁

/-- A convex Choquet simplex that is symmetric about a point `c` lies on a line. -/
theorem IsChoquetSimplex.collinear_of_pointReflection (h : IsChoquetSimplex K) (hK : Convex ℝ K)
    (hsymm : ∀ x ∈ K, Equiv.pointReflection c x ∈ K) : Collinear ℝ K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact collinear_empty ℝ V
  have hc : c ∈ K := by
    simpa using hK.midpoint_mem hx (hsymm x hx)
  by_cases hall : ∀ u ∈ K, u = c
  · exact (collinear_singleton ℝ c).subset fun u hu ↦ mem_singleton_iff.2 (hall u hu)
  push Not at hall
  obtain ⟨u, hu, huc⟩ := hall
  obtain ⟨τ, hτ, hτ₁, hP, hP', hlub⟩ := h.exists_isLUB_reflect hsymm hu huc
  -- After subtraction of `(1 - τ) (c, 1)` the two elements have the sum as least upper bound.
  have hmin (d : V × ℝ) (hd : d ∈ coneOver K)
      (hd₁ : d - (τ • (c, (1 : ℝ)) + (u - c, 0)) ∈ coneOver K)
      (hd₂ : d - (τ • (c, (1 : ℝ)) - (u - c, 0)) ∈ coneOver K) :
      d - (2 * τ) • (c, (1 : ℝ)) ∈ coneOver K := by
    have hshift := smul_mem_coneOver (mk_one_mem_coneOver_iff.2 hc) (sub_nonneg.2 hτ₁)
    convert hlub _ (hK.add_mem_coneOver hd hshift) (by convert hd₁ using 1; module)
      (by convert hd₂ using 1; module) using 1
    module
  refine (collinear_iff_of_mem hc).2 ⟨u - c, fun v hv ↦ ?_⟩
  -- `τ (v, 1)` is at most the sum `2 τ (c, 1)` of the two disjoint elements.
  obtain ⟨q, hq, q', hq', hqP, hqP', hqq'⟩ := h.exists_decomposition hK hP hP'
    (smul_mem_coneOver (mk_one_mem_coneOver_iff.2 hv) hτ.le) (by
      convert smul_mem_coneOver (mk_one_mem_coneOver_iff.2 (hsymm v hv)) hτ.le using 1
      ext
      · simp only [Prod.smul_mk, Prod.fst_sub, Prod.fst_add, Equiv.pointReflection_apply,
          vsub_eq_sub, vadd_eq_add]
        module
      · simp only [Prod.smul_mk, Prod.snd_sub, Prod.snd_add, smul_eq_mul]
        ring)
  have h₁ := eq_smul_of_disjoint_reflect hK hsymm rfl hmin hq hqP
  have h₂ := eq_smul_of_disjoint_reflect (w := -(u - c, 0)) hK hsymm (by simp)
    (fun d hd hd₁ hd₂ ↦ hmin d hd (by simpa only [sub_neg_eq_add] using hd₂)
      (by simpa only [sub_eq_add_neg] using hd₁)) hq'
    (by simpa only [sub_eq_add_neg] using hqP')
  have hheight : q'.2 = τ - q.2 := by
    rw [eq_sub_iff_add_eq']
    simpa using congrArg Prod.snd hqq'
  rw [h₁, h₂, hheight] at hqq'
  have hv₁ : (q.2 / τ) • (τ • c + (u - c)) + ((τ - q.2) / τ) • (τ • c - (u - c)) = τ • v := by
    simpa only [Prod.smul_mk, Prod.fst_add, Prod.smul_fst, Prod.neg_mk, ← sub_eq_add_neg] using
      congrArg Prod.fst hqq'
  refine ⟨(2 * q.2 - τ) / τ ^ 2, ?_⟩
  rw [vadd_eq_add, ← inv_smul_smul₀ hτ.ne' v, ← hv₁]
  match_scalars <;> field_simp <;> ring

end Symmetric

section Ball

/-- In a real seminormed space of dimension at least two, a closed ball of positive radius is not a
Choquet simplex. This includes the closed discs in the Euclidean plane. -/
theorem not_isChoquetSimplex_closedBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.rank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    ¬ IsChoquetSimplex (Metric.closedBall c r) := by
  intro h
  have hcol := h.collinear_of_pointReflection (c := c) (convex_closedBall c r) fun x hx ↦ by
    simpa [Equiv.pointReflection_apply, dist_eq_norm, norm_sub_rev] using hx
  have hspan : vectorSpan ℝ (Metric.closedBall c r) = ⊤ := by
    refine Submodule.eq_top_of_nonempty_interior' _ ⟨0, mem_interior_iff_mem_nhds.2 ?_⟩
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 hr) fun x hx ↦ ?_
    simpa using vsub_mem_vectorSpan ℝ (s := Metric.closedBall c r) (p₁ := x + c) (p₂ := c)
      (by simpa [dist_eq_norm] using hx) (Metric.mem_closedBall_self hr.le)
  rw [collinear_iff_rank_le_one, hspan, rank_top] at hcol
  exact hcol.not_gt hE

/-- The unit square is not a Choquet simplex. -/
theorem not_isChoquetSimplex_Icc_prod_Icc :
    ¬ IsChoquetSimplex (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have h := not_isChoquetSimplex_closedBall (E := ℝ × ℝ) (by simp [one_add_one_eq_two])
    (1 / 2, 1 / 2) one_half_pos
  rwa [← closedBall_prod_same, Real.closedBall_eq_Icc, sub_self, add_halves] at h

end Ball

end TauCeti
