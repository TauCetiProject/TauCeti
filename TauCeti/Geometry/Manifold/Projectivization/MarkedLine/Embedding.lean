/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.MarkedLine.Evaluation
public import TauCeti.Topology.Algebra.Projectivization

/-!
# A marked line depends continuously on its marked points

A line of `ℙⁿ = ℙ 𝕜 (Fin (n + 1) → 𝕜)` with three marked points is a point `[A]` of the open subset
`TauCeti.markedLineSpace 𝕜 n` of `ℙ²ⁿ⁺¹`: the homogeneous coordinates of an injective linear map
`A : 𝕜² → 𝕜ⁿ⁺¹`, marked at the images of `0 = [0 : 1]`, `1 = [1 : 1]` and `∞ = [1 : 0]`. Its
evaluation `TauCeti.markedLineEval 𝕜 n` at the marked points is continuous and injective on the
space of marked lines (`TauCeti.contMDiffOn_markedLineEval`, `TauCeti.injOn_markedLineEval`). This
file proves that over `ℝ` or `ℂ` it is a topological embedding there
(`TauCeti.isEmbedding_domRestrict_markedLineEval`): a marked line depends continuously on its
three marked points, so the topology of the space of marked lines is the one induced from
`ℙⁿ × ℙⁿ × ℙⁿ`.

The proof is a compactness argument in `ℙ²ⁿ⁺¹`, which is compact over `ℝ` and `ℂ`
(`Projectivization.instCompactSpace`). Let marked lines `[A_i]` have marked points converging to
those of a marked line `[A]`, and let `[B]` be a cluster point of the `[A_i]` in `ℙ²ⁿ⁺¹`. Wherever
`B` does not vanish at a marked point `t`, the point `[B t]` depends continuously on `[B]`, so it
is the limit `[A t]` of the points `[A_i t]`.

* If `B` is injective, this holds at all three marked points, and `[B] = [A]` because a marked line
  is determined by its marked points.
* Otherwise the range of `B` is a line, so all nonzero values of `B` give the same point
  (`TauCeti.mk_eq_mk_of_not_injective`), and `B ≠ 0` vanishes at most at one of the three
  marked points, since any two of them span `𝕜²`. So two distinct marked points of `[A]` would
  agree, which they do not.

So `[A]` is the only cluster point, and the `[A_i]` converge to `[A]` by compactness.

## Main results

* `TauCeti.isEmbedding_domRestrict_markedLineEval`: the evaluation at the marked points is a
  topological embedding of the space of marked lines into `ℙⁿ × ℙⁿ × ℙⁿ`.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §10 (the
  three-pointed lines of projective space).
-/

public section

open Function Module Projectivization Set Filter Topology
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- A nonzero linear map on `K²` vanishes at no more than one of the three marked points
`[0 : 1]`, `[1 : 1]` and `[1 : 0]`, since any two of them span `K²`. -/
private theorem apply_ne_zero_pair_of_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : (Fin 2 → K) →ₗ[K] V} (hA : A ≠ 0) :
    (A (Pi.single 1 1) ≠ 0 ∧ A 1 ≠ 0) ∨ (A (Pi.single 1 1) ≠ 0 ∧ A (Pi.single 0 1) ≠ 0) ∨
      (A 1 ≠ 0 ∧ A (Pi.single 0 1) ≠ 0) := by
  have h1 : A 1 = A (Pi.single 0 1) + A (Pi.single 1 1) := by
    rw [← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  -- If two of the values vanish, then both columns of `A` vanish, and so does `A`.
  have hzero (h₀ : A (Pi.single 0 1) = 0) (h₁ : A (Pi.single 1 1) = 0) : False :=
    hA (LinearMap.pi_ext fun i x ↦ by
      have hx : (Pi.single i x : Fin 2 → K) = x • Pi.single i 1 := by
        ext j
        by_cases h : j = i <;> simp [h]
      rw [hx, map_smul]
      fin_cases i <;> simp [h₀, h₁])
  by_contra h
  simp only [not_or, not_and_or, not_not] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  by_cases ha : A (Pi.single 1 1) = 0
  · rcases h₃ with h₃ | h₃
    · exact hzero (by rwa [h1, ha, add_zero] at h₃) ha
    · exact hzero h₃ ha
  · have hc : A 1 = 0 := h₁.resolve_left ha
    have hb : A (Pi.single 0 1) = 0 := h₂.resolve_left ha
    exact ha (by rwa [h1, hb, zero_add] at hc)

/-- A point `[w]` of `ℙ²ⁿ⁺¹` whose homogeneous coordinates give, at each marked point where they do
not vanish, the marked point of a marked line `[v]` there, is `[v]`. If they are injective, `[w]` is
a marked line with the marked points of `[v]`. Otherwise all their nonzero values give one point,
and at least two of them do not vanish, so two distinct marked points of `[v]` would agree. -/
private theorem mk_eq_of_forall_mk_eq {v w : Fin (2 * n + 1 + 1) → 𝕜} (hv : v ≠ 0) (hw : w ≠ 0)
    (hx : mk 𝕜 v hv ∈ markedLineSpace 𝕜 n)
    (h₀ : ∀ ht, mk 𝕜 (markedLineCoords 𝕜 n w (Pi.single 1 1)) ht =
      mk 𝕜 (markedLineCoords 𝕜 n v (Pi.single 1 1)) (markedLineCoords_apply_ne_zero hx (by simp)))
    (h₁ : ∀ ht, mk 𝕜 (markedLineCoords 𝕜 n w 1) ht =
      mk 𝕜 (markedLineCoords 𝕜 n v 1) (markedLineCoords_apply_ne_zero hx one_ne_zero))
    (h₂ : ∀ ht, mk 𝕜 (markedLineCoords 𝕜 n w (Pi.single 0 1)) ht =
      mk 𝕜 (markedLineCoords 𝕜 n v (Pi.single 0 1)) (markedLineCoords_apply_ne_zero hx (by simp))) :
    mk 𝕜 w hw = mk 𝕜 v hv := by
  have hA := (mk_mem_markedLineSpace_iff hv).1 hx
  by_cases hB : Injective (markedLineCoords 𝕜 n w)
  · refine injOn_markedLineEval ((mk_mem_markedLineSpace_iff hw).2 hB) hx ?_
    have hnz {t : Fin 2 → 𝕜} (ht : t ≠ 0) := (map_ne_zero_iff _ hB).2 ht
    rw [markedLineEval_mk hw hB, markedLineEval_mk hv hA]
    simp only [map_mk]
    rw [h₀ (hnz (by simp)), h₁ (hnz one_ne_zero), h₂ (hnz (by simp))]
  -- The three marked points of `[v]` are pairwise distinct.
  have hne := (map_injective _ hA).comp (injective_markedPoints (K := 𝕜))
  have hB0 : markedLineCoords 𝕜 n w ≠ 0 := fun h ↦ hw (by
    simpa using congrArg (markedLineCoords 𝕜 n).symm h)
  have hrk {t t' : Fin 2 → 𝕜} (ht : markedLineCoords 𝕜 n w t ≠ 0)
      (ht' : markedLineCoords 𝕜 n w t' ≠ 0) :=
    mk_eq_mk_of_not_injective hB ht ht'
  exfalso
  rcases apply_ne_zero_pair_of_ne_zero hB0 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hne.ne (show (0 : Fin 3) ≠ 1 by decide) (by
      simpa [map_mk] using (h₀ ha).symm.trans ((hrk ha hb).trans (h₁ hb)))
  · exact hne.ne (show (0 : Fin 3) ≠ 2 by decide) (by
      simpa [map_mk] using (h₀ ha).symm.trans ((hrk ha hb).trans (h₂ hb)))
  · exact hne.ne (show (1 : Fin 3) ≠ 2 by decide) (by
      simpa [map_mk] using (h₁ ha).symm.trans ((hrk ha hb).trans (h₂ hb)))

/-- A cluster point `z` of a filter of marked lines, at which the value of the homogeneous
coordinates at `t` does not vanish, has as point `[z t]` the limit of the points at `t` of the
marked lines. -/
private theorem linearProjection_eq_of_mapClusterPt {t : Fin 2 → 𝕜}
    {l : Filter (markedLineSpace 𝕜 n)} {z : ℙ 𝕜 (Fin (2 * n + 1 + 1) → 𝕜)}
    {p : ℙ 𝕜 (Fin (n + 1) → 𝕜)} (hz : z ∈ linearProjectionDomain (markedLineValue n t))
    (hcl : MapClusterPt z l (↑))
    (hp : Tendsto (fun x : markedLineSpace 𝕜 n ↦ linearProjection (markedLineValue n t) x) l
      (𝓝 p)) :
    linearProjection (markedLineValue n t) z = p := by
  have hG := (markedLineValue (R := 𝕜) n t).continuous_of_finiteDimensional
  have hc : ContinuousAt (linearProjection (markedLineValue n t)) z :=
    (contMDiffOn_linearProjection (markedLineValue n t) 0).continuousOn.continuousAt
      ((isOpen_linearProjectionDomain hG).mem_nhds hz)
  exact eq_of_nhds_neBot ((hcl.continuousAt_comp hc).clusterPt.mono hp)

/-- **A marked line depends continuously on its marked points.** Over `ℝ` or `ℂ`, the evaluation
`TauCeti.markedLineEval 𝕜 n` of three-pointed lines at their marked points is a topological
embedding of the space of marked lines `TauCeti.markedLineSpace 𝕜 n` into `ℙⁿ × ℙⁿ × ℙⁿ`. -/
theorem isEmbedding_domRestrict_markedLineEval :
    IsEmbedding ((markedLineSpace 𝕜 n).domRestrict (markedLineEval 𝕜 n)) := by
  set F := (markedLineSpace 𝕜 n).domRestrict (markedLineEval 𝕜 n)
  have hF : Continuous F := (contMDiffOn_markedLineEval 0).continuousOn.domRestrict
  refine ⟨isInducing_iff_nhds.2 fun x ↦ le_antisymm (hF.tendsto x).le_comap ?_,
    injOn_markedLineEval.injective⟩
  -- Along the filter of marked lines whose marked points tend to those of `x`, every cluster
  -- point of the lines in the compact space `ℙ²ⁿ⁺¹` is `x`.
  rw [nhds_subtype, ← tendsto_iff_comap]
  set l := comap F (𝓝 (F x))
  have hl : Tendsto F l (𝓝 (F x)) := tendsto_comap
  refine tendsto_nhds_of_unique_mapClusterPt fun z hz ↦ ?_
  induction z using Projectivization.ind with | h w hw =>
  -- Homogeneous coordinates `v` of `x`.
  set v := (x : ℙ 𝕜 (Fin (2 * n + 1 + 1) → 𝕜)).rep
  have hv : v ≠ 0 := rep_ne_zero _
  have hxv : (x : ℙ 𝕜 (Fin (2 * n + 1 + 1) → 𝕜)) = mk 𝕜 v hv := (mk_rep _).symm
  have hx : mk 𝕜 v hv ∈ markedLineSpace 𝕜 n := hxv ▸ x.property
  -- Where the homogeneous coordinates of `[w]` do not vanish at a marked point `t`, the point
  -- there is that of `x`.
  have hpt {t : Fin 2 → 𝕜} (ht : markedLineCoords 𝕜 n w t ≠ 0) (ht₀ : t ≠ 0)
      (hp : Tendsto (fun y : markedLineSpace 𝕜 n ↦ linearProjection (markedLineValue n t)
        (y : ℙ 𝕜 (Fin (2 * n + 1 + 1) → 𝕜))) l
        (𝓝 (linearProjection (markedLineValue n t) (x : ℙ 𝕜 (Fin (2 * n + 1 + 1) → 𝕜))))) :
      mk 𝕜 (markedLineCoords 𝕜 n w t) ht =
        mk 𝕜 (markedLineCoords 𝕜 n v t) (markedLineCoords_apply_ne_zero hx ht₀) := by
    have hwt : markedLineValue n t w ≠ 0 := by rwa [markedLineValue_apply]
    have hvt : markedLineValue n t v ≠ 0 := by
      rw [markedLineValue_apply]
      exact markedLineCoords_apply_ne_zero hx ht₀
    have h := linearProjection_eq_of_mapClusterPt
      ((mk_mem_linearProjectionDomain_iff _ hw).2 hwt) hz hp
    rw [hxv, linearProjection_mk _ hw hwt, linearProjection_mk _ hv hvt] at h
    simpa only [markedLineValue_apply] using h
  have hl₀ := (continuous_fst.tendsto _).comp hl
  have hl₁ := (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hl)
  have hl₂ := (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hl)
  simp only [F, comp_def, domRestrict_apply, markedLineEval_def] at hl₀ hl₁ hl₂
  rw [hxv]
  exact mk_eq_of_forall_mk_eq hv hw hx (fun ht ↦ hpt ht (by simp) hl₀)
    (fun ht ↦ hpt ht one_ne_zero hl₁) (fun ht ↦ hpt ht (by simp) hl₂)

end TauCeti
