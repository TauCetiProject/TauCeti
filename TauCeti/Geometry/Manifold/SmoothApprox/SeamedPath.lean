/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothApprox.Basic
public import TauCeti.Topology.PathSpace.Seamed.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Fract
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import TauCeti.Topology.Homotopy.Path

/-!
# Smooth representatives of paths of seamed paths

Let `ψ` be a homeomorphism of a Hausdorff boundaryless manifold `M`, `C^n` with a `C^n` inverse,
and let `γ`, `γ₀` be `ψ`-seamed paths, `γ 1 = ψ (γ 0)` (`TauCeti.SeamedPath`), which are the
restrictions to `[0, 1]` of `C^n` maps `g g₀ : ℝ → M` with the seam relation
`g (t + 1) = ψ (g t)` for every `t`. This file shows that every path `P` of seamed paths from `γ`
to `γ₀` is homotopic, relative to its endpoints, to the path of seamed paths `s ↦ u (s, ·)` of a
`C^n` map `u : ℝ × ℝ → M` with `u (s, t + 1) = ψ (u (s, t))` for all `s` and `t`, `u (0, ·) = g`
and `u (1, ·) = g₀` (`TauCeti.exists_contMDiff_seamed_homotopic`). The target need not be compact.
It is the seamed form of `TauCeti.exists_contMDiff_periodic_homotopic`, for loops at a fixed base
point, which is the case `ψ = id` with a constant seam.

Unlike for loops at a base point, the seam point `P s 0` moves with `s`, along a curve `c` which is
only continuous. It is first replaced by a smooth curve `c'` homotopic to it relative to its ends
(`Path.exists_homotopic_contMDiff_extend`), through a homotopy `H` from `c` to `c'`. Then `P` is
replaced by a continuous map of the plane which is already smooth off a rectangle inside the unit
square, and satisfies the seam relation near the seam. Fix the collared smooth transition `ρ` of
`[0, 1]` (`TauCeti.collaredSmoothTransition`), which is `0` near `0` and `1` near `1`, and its
linear interpolation `τ_r = (1 - r) id + r ρ` with the identity
(`TauCeti.collaredSmoothTransitionLineMap`). Then:

* near the edge `s = 0` the map is `g ∘ τ_r`, with `r` rising smoothly from `0` to `1`;
* near the edge `s = 1` it is `g₀ ∘ τ_r`, with `r` falling smoothly from `1` to `0`;
* in between, at `v = 3 s - 1`, it is `P v ∘ ρ` for `t ∈ [1/4, 3/4]`; on `[0, 1/4]` it runs back
  along the track `a ↦ H (a, v)` from `c' v` to `c v`, resting at `c' v` near `t = 0`, and on
  `[3/4, 1]` it runs along the image of that track under `ψ`, resting at `ψ (c' v)` near `t = 1`.

Near the seam this map is `c' (3 s - 1)` and `ψ (c' (3 s - 1))`, so it is smooth there. Its class
is that of `P`: the tracks of `H` shrink to the points `c v` through the homotopy, and what remains
is a reparametrization of `P`. The relative Whitney approximation theorem
(`ContinuousMap.exists_contMDiff_homotopicRel_of_isCompact_closure_range`), applied on a strip
around the unit square, makes it smooth without changing it off the rectangle. The result is
periodized in `t` with the twist `ψ`, `u (s, t) = ψ^⌊t⌋ (G (s, fract t))`, which is smooth since
the map satisfies the seam relation near the seam (`ContMDiff.zpow_floor_comp_fract_snd`).

## Main results

* `TauCeti.exists_contMDiff_seamed_homotopic`: every path of seamed paths between `C^n` seamed
  curves is homotopic to the path of seamed paths of a `C^n` map of the plane with the seam
  relation.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Springer, 2013, Theorem 6.26
  (relative Whitney approximation).
-/

public section

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff unitInterval Topology Topology.Homotopy

namespace TauCeti

/-! ### Reparametrizations -/

section Reparam

/-- A smooth map of the line which is `0` up to `1/12` and `1` from `1/4` on. -/
private def seamRamp (s : ℝ) : ℝ :=
  collaredSmoothTransition (3 * s)

private theorem seamRamp_of_le {s : ℝ} (hs : s ≤ 1 / 12) : seamRamp s = 0 :=
  collaredSmoothTransition_eq_zero_of_le (by linarith)

private theorem seamRamp_of_ge {s : ℝ} (hs : 1 / 4 ≤ s) : seamRamp s = 1 :=
  collaredSmoothTransition_eq_one_of_ge (by linarith)

private theorem seamRamp_mem (s : ℝ) : seamRamp s ∈ Icc (0 : ℝ) 1 :=
  collaredSmoothTransition_mem _

private theorem contDiff_seamRamp {n : ℕ∞} : ContDiff ℝ n seamRamp :=
  (contDiff_collaredSmoothTransition (WithTop.coe_le_coe.2 le_top)).comp
    (contDiff_const.mul contDiff_id)

/-- The cut-off which is `1` up to `1/8` and `0` from `1/4` on, with values in `[0, 1]`. -/
private def seamCut (t : ℝ) : I :=
  projIcc 0 1 zero_le_one (2 - 8 * t)

private theorem seamCut_of_le {t : ℝ} (ht : t ≤ 1 / 8) : seamCut t = 1 :=
  projIcc_of_right_le _ (by linarith)

private theorem seamCut_of_ge {t : ℝ} (ht : 1 / 4 ≤ t) : seamCut t = 0 :=
  projIcc_of_le_left _ (by linarith)

private theorem continuous_seamCut : Continuous seamCut :=
  continuous_projIcc.comp (continuous_const.sub (continuous_const.mul continuous_id))

end Reparam

/-! ### Families of seamed paths -/

section Family

variable {M : Type*} [TopologicalSpace M] {ψ : M ≃ₜ M}

/-- The path of seamed paths `s ↦ F (s, ·)` from `γ` to `γ₀` of a jointly continuous map `F` of the
plane with the seam relation along `t = 0, 1`. -/
private def seamedPathOfMap {γ γ₀ : SeamedPath ψ} (F : ℝ × ℝ → M) (hF : Continuous F)
    (hseam : ∀ s, F (s, 1) = ψ (F (s, 0))) (h₀ : ∀ t : I, F (0, t) = γ.val t)
    (h₁ : ∀ t : I, F (1, t) = γ₀.val t) : Path γ γ₀ where
  toContinuousMap := SeamedPath.continuousFamily (fun q : I × I ↦ F (q.1, q.2))
    (hF.comp (continuous_subtypeVal.prodMap continuous_subtypeVal))
    (fun s ↦ by simpa using hseam s)
  source' := SeamedPath.ext fun t ↦ by simpa using h₀ t
  target' := SeamedPath.ext fun t ↦ by simpa using h₁ t

private theorem seamedPathOfMap_apply {γ γ₀ : SeamedPath ψ} (F : ℝ × ℝ → M) (hF : Continuous F)
    (hseam : ∀ s, F (s, 1) = ψ (F (s, 0))) (h₀ : ∀ t : I, F (0, t) = γ.val t)
    (h₁ : ∀ t : I, F (1, t) = γ₀.val t) (s t : I) :
    (seamedPathOfMap F hF hseam h₀ h₁ s).val t = F (s, t) :=
  SeamedPath.continuousFamily_apply _ _ _ s t

/-- Two paths of seamed paths are homotopic when a jointly continuous family `K (a, s)` of seamed
paths joins them, with ends `γ` and `γ₀` for every `a`. -/
private theorem homotopic_of_seamed_square {γ γ₀ : SeamedPath ψ} {p q : Path γ γ₀}
    (K : (I × I) × I → M) (hK : Continuous K) (hseam : ∀ x, K (x, 1) = ψ (K (x, 0)))
    (hp : ∀ s t, K ((0, s), t) = (p s).val t) (hq : ∀ s t, K ((1, s), t) = (q s).val t)
    (h₀ : ∀ a t, K ((a, 0), t) = γ.val t) (h₁ : ∀ a t, K ((a, 1), t) = γ₀.val t) :
    p.Homotopic q :=
  Path.homotopic_of_continuous_square (SeamedPath.continuousFamily K hK hseam)
    (SeamedPath.continuousFamily K hK hseam).continuous
    (fun s ↦ SeamedPath.ext fun t ↦ by simpa using hp s t)
    (fun s ↦ SeamedPath.ext fun t ↦ by simpa using hq s t)
    (fun a ↦ SeamedPath.ext fun t ↦ by simpa using h₀ a t)
    (fun a ↦ SeamedPath.ext fun t ↦ by simpa using h₁ a t)

end Family

/-! ### A model of the path of seamed paths which is smooth near the seam -/

section Model

variable {M : Type*} [TopologicalSpace M] {ψ : M ≃ₜ M} {γ γ₀ : SeamedPath ψ}

/-- The seam curve `s ↦ P s 0` of a path of seamed paths. -/
private def seamCurve (P : Path γ γ₀) : Path (γ.val 0) (γ₀.val 0) :=
  P.map (f := fun δ : SeamedPath ψ ↦ δ.val 0)
    ((continuous_eval_const 0).comp continuous_subtypeVal)

private theorem seamCurve_apply (P : Path γ γ₀) (s : I) : seamCurve P s = (P s).val 0 :=
  (rfl)

variable (P : Path γ γ₀) {c c' : Path (γ.val 0) (γ₀.val 0)}

/-- The middle part of the model at `v = 3 s - 1`, with the parameter `a` of the homotopy which
shrinks the tracks of `H`: back along the track `H (·, v)` on `[0, 1/4]`, `P v ∘ ρ` on
`[1/4, 3/4]`, and along the image of the track under `ψ` on `[3/4, 1]`. -/
private def seamMid (H : Path.Homotopy c c') (a : I) (v t : ℝ) : M :=
  if t ≤ 1 / 4 then H (a * seamCut t, projIcc 0 1 zero_le_one v)
  else if t ≤ 3 / 4 then (P (projIcc 0 1 zero_le_one v)).val (collaredSmoothTransitionUnit t)
  else ψ (H (a * seamCut (1 - t), projIcc 0 1 zero_le_one v))

/-- The model of the path of seamed paths `P`, for seamed extensions `g`, `g₀` of its ends:
`g ∘ τ_{r s}` for `s ≤ 1/3`, `g₀ ∘ τ_{r (1 - s)}` for `s > 2/3`, and in between the middle part
`seamMid` at `3 s - 1`. -/
private def seamModel (g g₀ : ℝ → M) (H : Path.Homotopy c c') (a : I) (z : ℝ × ℝ) :
    M :=
  if z.1 ≤ 1 / 3 then g (collaredSmoothTransitionLineMap (seamRamp z.1) z.2)
  else if z.1 ≤ 2 / 3 then seamMid P H a (3 * z.1 - 1) z.2
  else g₀ (collaredSmoothTransitionLineMap (seamRamp (1 - z.1)) z.2)

variable {P} {g g₀ : ℝ → M} {H : Path.Homotopy c c'}

private theorem seamModel_of_le {a : I} {z : ℝ × ℝ} (hz : z.1 ≤ 1 / 3) :
    seamModel P g g₀ H a z = g (collaredSmoothTransitionLineMap (seamRamp z.1) z.2) := by
  simp only [seamModel, hz, ↓reduceIte]

private theorem seamModel_of_mem {a : I} {z : ℝ × ℝ} (hz₁ : 1 / 3 < z.1) (hz₂ : z.1 ≤ 2 / 3) :
    seamModel P g g₀ H a z = seamMid P H a (3 * z.1 - 1) z.2 := by
  simp only [seamModel, hz₁.not_ge, hz₂, ↓reduceIte]

private theorem seamModel_of_gt {a : I} {z : ℝ × ℝ} (hz : 2 / 3 < z.1) :
    seamModel P g g₀ H a z = g₀ (collaredSmoothTransitionLineMap (seamRamp (1 - z.1)) z.2) := by
  simp only [seamModel, (by linarith : ¬z.1 ≤ 1 / 3), hz.not_ge, ↓reduceIte]

private theorem seamMid_of_le {a : I} {v t : ℝ} (ht : t ≤ 1 / 4) :
    seamMid P H a v t = H (a * seamCut t, projIcc 0 1 zero_le_one v) := by
  simp only [seamMid, ht, ↓reduceIte]

private theorem seamMid_of_ge {a : I} {v t : ℝ} (ht : 3 / 4 < t) :
    seamMid P H a v t = ψ (H (a * seamCut (1 - t), projIcc 0 1 zero_le_one v)) := by
  simp only [seamMid, (by linarith : ¬t ≤ 1 / 4), ht.not_ge, ↓reduceIte]

/-- Without shrinking, the middle part is `P v ∘ ρ`. -/
private theorem seamMid_zero (hc : ∀ s, c s = (P s).val 0) (v t : ℝ) :
    seamMid P H 0 v t = (P (projIcc 0 1 zero_le_one v)).val (collaredSmoothTransitionUnit t) := by
  rcases le_or_gt t (1 / 4) with ht | ht
  · rw [seamMid_of_le ht, zero_mul, H.apply_zero, collaredSmoothTransitionUnit_eq_zero_of_le ht]
    exact hc _
  rcases le_or_gt t (3 / 4) with ht' | ht'
  · simp only [seamMid, ht.not_ge, ht', ↓reduceIte]
  · rw [seamMid_of_ge ht', zero_mul, H.apply_zero,
      collaredSmoothTransitionUnit_eq_one_of_ge ht'.le, SeamedPath.apply_one]
    exact congrArg ψ (hc _)

/-- At the ends `v ≤ 0` and `v ≥ 1` the tracks of `H` are constant, so the middle part is the end
curve read through `ρ`. -/
private theorem seamMid_eq_of_projIcc {a : I} {v : ℝ} {δ : SeamedPath ψ}
    (hδ : P (projIcc 0 1 zero_le_one v) = δ)
    (hH : ∀ b, H (b, projIcc 0 1 zero_le_one v) = δ.val 0) (t : ℝ) :
    seamMid P H a v t = δ.val (collaredSmoothTransitionUnit t) := by
  rcases le_or_gt t (1 / 4) with ht | ht
  · rw [seamMid_of_le ht, hH, collaredSmoothTransitionUnit_eq_zero_of_le ht]
  rcases le_or_gt t (3 / 4) with ht' | ht'
  · simp only [seamMid, ht.not_ge, ht', ↓reduceIte, hδ]
  · rw [seamMid_of_ge ht', hH, collaredSmoothTransitionUnit_eq_one_of_ge ht'.le,
      SeamedPath.apply_one]

variable (hg : Continuous g) (hg₀ : Continuous g₀) (hgψ : ∀ t, g (t + 1) = ψ (g t))
  (hg₀ψ : ∀ t, g₀ (t + 1) = ψ (g₀ t)) (hγ : ∀ t : I, γ.val t = g t)
  (hγ₀ : ∀ t : I, γ₀.val t = g₀ t)

include hγ in
private theorem seamMid_zero_left {a : I} (t : ℝ) :
    seamMid P H a 0 t = g (collaredSmoothTransition t) := by
  have h0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
  rw [seamMid_eq_of_projIcc (δ := γ) (by rw [h0]; exact P.source)
    (fun b ↦ by rw [h0, H.source]),
    hγ, coe_collaredSmoothTransitionUnit_eq]

include hγ₀ in
private theorem seamMid_one_left {a : I} (t : ℝ) :
    seamMid P H a 1 t = g₀ (collaredSmoothTransition t) := by
  have h1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  rw [seamMid_eq_of_projIcc (δ := γ₀) (by rw [h1]; exact P.target)
    (fun b ↦ by rw [h1, H.target]), hγ₀, coe_collaredSmoothTransitionUnit_eq]

omit hγ in
/-- The middle part is jointly continuous in the shrinking parameter, `v` and `t`. -/
private theorem continuous_seamMid (hc : ∀ s, c s = (P s).val 0) :
    Continuous fun q : I × ℝ × ℝ ↦ seamMid P H q.1 q.2.1 q.2.2 := by
  have hp : Continuous fun q : I × ℝ × ℝ ↦ projIcc (0 : ℝ) 1 zero_le_one q.2.1 :=
    continuous_projIcc.comp (continuous_fst.comp continuous_snd)
  have ht : Continuous fun q : I × ℝ × ℝ ↦ q.2.2 := continuous_snd.comp continuous_snd
  have hH₁ : Continuous fun q : I × ℝ × ℝ ↦
      H (q.1 * seamCut q.2.2, projIcc 0 1 zero_le_one q.2.1) :=
    H.continuous.comp ((continuous_fst.mul (continuous_seamCut.comp ht)).prodMk hp)
  have hH₂ : Continuous fun q : I × ℝ × ℝ ↦
      ψ (H (q.1 * seamCut (1 - q.2.2), projIcc 0 1 zero_le_one q.2.1)) :=
    ψ.continuous.comp (H.continuous.comp
      ((continuous_fst.mul (continuous_seamCut.comp (continuous_const.sub ht))).prodMk hp))
  have hP : Continuous fun q : I × ℝ × ℝ ↦
      (P (projIcc 0 1 zero_le_one q.2.1)).val (collaredSmoothTransitionUnit q.2.2) :=
    continuous_eval.comp ((continuous_subtypeVal.comp (P.continuous.comp hp)).prodMk
      (continuous_collaredSmoothTransitionUnit.comp ht))
  unfold seamMid
  refine Continuous.if_le hH₁ (Continuous.if_le hP hH₂ ht continuous_const fun q hq ↦ ?_) ht
    continuous_const fun q hq ↦ ?_
  · rw [hq, collaredSmoothTransitionUnit_eq_one_of_ge le_rfl, SeamedPath.apply_one,
      seamCut_of_ge (by norm_num), mul_zero, H.apply_zero]
    exact congrArg ψ (hc _).symm
  · simp only [hq, (by norm_num : (1 : ℝ) / 4 ≤ 3 / 4), ↓reduceIte]
    rw [collaredSmoothTransitionUnit_eq_zero_of_le le_rfl, seamCut_of_ge le_rfl, mul_zero,
      H.apply_zero]
    exact hc _

include hg hg₀ hγ hγ₀ in
/-- The model is jointly continuous in the shrinking parameter and the point of the plane. -/
private theorem continuous_seamModel (hc : ∀ s, c s = (P s).val 0) :
    Continuous fun q : I × ℝ × ℝ ↦ seamModel P g g₀ H q.1 q.2 := by
  have hs : Continuous fun q : I × ℝ × ℝ ↦ q.2.1 := continuous_fst.comp continuous_snd
  have ht : Continuous fun q : I × ℝ × ℝ ↦ q.2.2 := continuous_snd.comp continuous_snd
  have hr₀ : Continuous fun q : I × ℝ × ℝ ↦
      collaredSmoothTransitionLineMap (seamRamp q.2.1) q.2.2 :=
    (contDiff_collaredSmoothTransitionLineMap_comp (n := 0) contDiff_seamRamp).continuous.comp
      (hs.prodMk ht)
  have hr₁ : Continuous fun q : I × ℝ × ℝ ↦
      collaredSmoothTransitionLineMap (seamRamp (1 - q.2.1)) q.2.2 :=
    (contDiff_collaredSmoothTransitionLineMap_comp (n := 0)
      (contDiff_seamRamp.comp (contDiff_const.sub contDiff_id))).continuous.comp (hs.prodMk ht)
  have hm : Continuous fun q : I × ℝ × ℝ ↦ seamMid P H q.1 (3 * q.2.1 - 1) q.2.2 :=
    (continuous_seamMid hc).comp
      (continuous_fst.prodMk (((continuous_const.mul hs).sub continuous_const).prodMk ht))
  unfold seamModel
  refine Continuous.if_le (hg.comp hr₀)
    (Continuous.if_le hm (hg₀.comp hr₁) hs continuous_const fun q hq ↦ ?_) hs continuous_const
    fun q hq ↦ ?_
  · rw [hq, (by norm_num : (3 : ℝ) * (2 / 3) - 1 = 1), seamMid_one_left hγ₀,
      (by norm_num : (1 : ℝ) - 2 / 3 = 1 / 3), seamRamp_of_ge (by norm_num),
      collaredSmoothTransitionLineMap_one_left]
  · simp only [hq, (by norm_num : (1 : ℝ) / 3 ≤ 2 / 3), ↓reduceIte]
    rw [(by norm_num : (3 : ℝ) * (1 / 3) - 1 = 0), seamMid_zero_left hγ,
      seamRamp_of_ge (by norm_num), collaredSmoothTransitionLineMap_one_left]

include hgψ hg₀ψ in
/-- The model satisfies the seam relation at `t = 0, 1` for every shrinking parameter. -/
private theorem seamModel_seam (a : I) (s : ℝ) :
    seamModel P g g₀ H a (s, 1) = ψ (seamModel P g g₀ H a (s, 0)) := by
  rcases le_or_gt s (1 / 3) with hs | hs
  · rw [seamModel_of_le hs, seamModel_of_le hs, collaredSmoothTransitionLineMap_one_right,
      collaredSmoothTransitionLineMap_zero_right, ← hgψ, zero_add]
  rcases le_or_gt s (2 / 3) with hs' | hs'
  · rw [seamModel_of_mem hs hs', seamModel_of_mem hs hs', seamMid_of_ge (by norm_num),
      seamMid_of_le (by norm_num), sub_self]
  · rw [seamModel_of_gt hs', seamModel_of_gt hs', collaredSmoothTransitionLineMap_one_right,
      collaredSmoothTransitionLineMap_zero_right, ← hg₀ψ, zero_add]

/-- Along `s = 0` the model is `g`. -/
private theorem seamModel_zero (a : I) (t : ℝ) : seamModel P g g₀ H a (0, t) = g t := by
  rw [seamModel_of_le (by norm_num), seamRamp_of_le (by norm_num),
    collaredSmoothTransitionLineMap_zero_left]

/-- Along `s = 1` the model is `g₀`. -/
private theorem seamModel_one (a : I) (t : ℝ) : seamModel P g g₀ H a (1, t) = g₀ t := by
  rw [seamModel_of_gt (by norm_num), sub_self, seamRamp_of_le (by norm_num),
    collaredSmoothTransitionLineMap_zero_left]

include hgψ hg₀ψ in
/-- Once the tracks are run in full, the model satisfies the seam relation near the seam. -/
private theorem seamModel_one_add_one (s : ℝ) {t : ℝ} (ht₀ : -1 / 8 ≤ t) (ht₁ : t ≤ 1 / 8) :
    seamModel P g g₀ H 1 (s, t + 1) = ψ (seamModel P g g₀ H 1 (s, t)) := by
  rcases le_or_gt s (1 / 3) with hs | hs
  · rw [seamModel_of_le hs, seamModel_of_le hs,
      collaredSmoothTransitionLineMap_add_one _ (by linarith) (by linarith), hgψ]
  rcases le_or_gt s (2 / 3) with hs' | hs'
  · rw [seamModel_of_mem hs hs', seamModel_of_mem hs hs', seamMid_of_ge (by linarith),
      seamMid_of_le (by linarith), one_mul, one_mul, seamCut_of_le (by linarith),
      seamCut_of_le ht₁]
  · rw [seamModel_of_gt hs', seamModel_of_gt hs',
      collaredSmoothTransitionLineMap_add_one _ (by linarith) (by linarith), hg₀ψ]

include hγ hγ₀ in
/-- Without shrinking, the model on the unit square is `P (3 s - 1)` read through `τ_{ρ s}`, for
the weight `ρ s = min (r s) (r (1 - s))`. -/
private theorem seamModel_zero_eq (hc : ∀ s, c s = (P s).val 0) (s t : I) :
    seamModel P g g₀ H 0 (s, t) = (P (projIcc 0 1 zero_le_one (3 * s - 1))).val
      (collaredSmoothTransitionLineMapUnit
        (projIcc 0 1 zero_le_one (min (seamRamp s) (seamRamp (1 - s)))) t) := by
  rcases le_or_gt (s : ℝ) (1 / 3) with hs | hs
  · have h : seamRamp s ≤ seamRamp (1 - s) :=
      (seamRamp_mem _).2.trans (seamRamp_of_ge (by linarith)).ge
    have h₀ : projIcc (0 : ℝ) 1 zero_le_one (3 * s - 1) = 0 :=
      projIcc_of_le_left _ (by linarith)
    rw [seamModel_of_le hs, min_eq_left h, h₀, P.source, hγ,
      coe_collaredSmoothTransitionLineMapUnit, projIcc_of_mem _ (seamRamp_mem s)]
  rcases le_or_gt (s : ℝ) (2 / 3) with hs' | hs'
  · have h₁ : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
    rw [seamModel_of_mem hs hs', seamRamp_of_ge (by linarith), seamRamp_of_ge (by linarith),
      min_self, h₁, collaredSmoothTransitionLineMapUnit_one_left, seamMid_zero hc]
  · have h : seamRamp (1 - s) ≤ seamRamp s :=
      (seamRamp_mem _).2.trans (seamRamp_of_ge (by linarith)).ge
    have h₁ : projIcc (0 : ℝ) 1 zero_le_one (3 * s - 1) = 1 :=
      projIcc_of_right_le _ (by linarith)
    rw [seamModel_of_gt hs', min_eq_right h, h₁, P.target, hγ₀,
      coe_collaredSmoothTransitionLineMapUnit, projIcc_of_mem _ (seamRamp_mem (1 - s))]

include hγ hγ₀ in
/-- Without shrinking, the model has the class of `P`: it is the image of the diagonal of the
square of seamed paths `(a, s) ↦ P (σ_a s) ∘ τ_{ρ_a s}`, whose edges `s = 0` and `s = 1` are `γ`
and `γ₀`. -/
private theorem homotopic_seamModel_zero (hc : ∀ s, c s = (P s).val 0)
    {p : Path γ γ₀} (hp : ∀ s t : I, (p s).val t = seamModel P g g₀ H 0 (s, t)) :
    P.Homotopic p := by
  -- The square `(a, s) ↦ P (σ_a s) ∘ τ_{ρ_a s}`, with `(ρ_a, σ_a)` interpolating linearly between
  -- `(0, s)` and the parameters `(min (r s) (r (1 - s)), 3 s - 1)` of the model.
  set σ' : I × I → ℝ := fun q ↦ (1 - q.1) * q.2 + q.1 * (3 * q.2 - 1)
  set ρ : I × I → I := fun q ↦
    projIcc 0 1 zero_le_one (q.1 * min (seamRamp q.2) (seamRamp (1 - q.2)))
  have hσ : Continuous σ' := by fun_prop
  have hρ : Continuous ρ := continuous_projIcc.comp
    ((continuous_subtypeVal.comp continuous_fst).mul
      ((contDiff_seamRamp (n := 0)).continuous.comp (continuous_subtypeVal.comp continuous_snd)
        |>.min ((contDiff_seamRamp (n := 0)).continuous.comp
          (continuous_const.sub (continuous_subtypeVal.comp continuous_snd)))))
  let K : (I × I) × I → M := fun x ↦
    (P (projIcc 0 1 zero_le_one (σ' x.1))).val (collaredSmoothTransitionLineMapUnit (ρ x.1) x.2)
  have hK : Continuous K := continuous_eval.comp
    ((continuous_subtypeVal.comp (P.continuous.comp (continuous_projIcc.comp
      (hσ.comp continuous_fst)))).prodMk
      (continuous_collaredSmoothTransitionLineMapUnit.comp
        ((hρ.comp continuous_fst).prodMk continuous_snd)))
  refine homotopic_of_seamed_square K hK (fun x ↦ ?_) (fun s t ↦ ?_) (fun s t ↦ ?_)
    (fun a t ↦ ?_) (fun a t ↦ ?_)
  · simp only [K, collaredSmoothTransitionLineMapUnit_one_right,
      collaredSmoothTransitionLineMapUnit_zero_right, SeamedPath.apply_one]
  · have h₁ : σ' (0, s) = s := by simp [σ']
    have h₂ : ρ (0, s) = 0 := by simp [ρ]
    simp only [K, h₁, h₂, collaredSmoothTransitionLineMapUnit_zero_left, projIcc_val]
  · have h₁ : σ' (1, s) = 3 * (s : ℝ) - 1 := by simp [σ']
    have h₂ : ρ (1, s) =
        projIcc 0 1 zero_le_one (min (seamRamp s) (seamRamp (1 - s))) := by simp [ρ]
    simp only [K, h₁, h₂]
    rw [hp, seamModel_zero_eq hγ hγ₀ hc]
  · have h₁ : σ' (a, 0) ≤ 0 := by
      simp only [σ', Icc.coe_zero, mul_zero, zero_add, zero_sub]
      nlinarith [a.property.1]
    have h₂ : ρ (a, 0) = 0 := by
      simp [ρ, seamRamp_of_le (by norm_num : (0 : ℝ) ≤ 1 / 12),
        seamRamp_of_ge (by norm_num : (1 / 4 : ℝ) ≤ 1)]
    have h₀ : projIcc (0 : ℝ) 1 zero_le_one (σ' (a, 0)) = 0 := projIcc_of_le_left _ h₁
    simp only [K, h₂, collaredSmoothTransitionLineMapUnit_zero_left, h₀, P.source]
  · have h₁ : 1 ≤ σ' (a, 1) := by
      simp only [σ', Icc.coe_one]
      nlinarith [a.property.1]
    have h₂ : ρ (a, 1) = 0 := by
      simp [ρ, seamRamp_of_le (by norm_num : (0 : ℝ) ≤ 1 / 12),
        seamRamp_of_ge (by norm_num : (1 / 4 : ℝ) ≤ 1)]
    have h₀ : projIcc (0 : ℝ) 1 zero_le_one (σ' (a, 1)) = 1 := projIcc_of_right_le _ h₁
    simp only [K, h₂, collaredSmoothTransitionLineMapUnit_zero_left, h₀, P.target]

include hgψ hg₀ψ hγ hγ₀ in
/-- Shrinking the tracks of `H` is a homotopy of the model through paths of seamed paths. -/
private theorem homotopic_seamModel (hc : ∀ s, c s = (P s).val 0) {p q : Path γ γ₀}
    (hp : ∀ s t : I, (p s).val t = seamModel P g g₀ H 0 (s, t))
    (hq : ∀ s t : I, (q s).val t = seamModel P g g₀ H 1 (s, t)) (hg : Continuous g)
    (hg₀ : Continuous g₀) : p.Homotopic q :=
  homotopic_of_seamed_square
    (fun x : (I × I) × I ↦ seamModel P g g₀ H x.1.1 ((x.1.2 : ℝ), (x.2 : ℝ)))
    ((continuous_seamModel hg hg₀ hγ hγ₀ hc).comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_subtypeVal.comp continuous_snd))))
    (fun x ↦ by simpa using seamModel_seam hgψ hg₀ψ x.1 x.2) (fun s t ↦ (hp s t).symm)
    (fun s t ↦ (hq s t).symm) (fun a t ↦ by simpa using (seamModel_zero a t).trans (hγ t).symm)
    (fun a t ↦ by simpa using (seamModel_one a t).trans (hγ₀ t).symm)

include hγ hγ₀ in
/-- Near the seam `t = 0` of the strip `1/4 < s < 3/4`, the model with full tracks is the smooth
seam curve `c'` at `3 s - 1`. -/
private theorem seamModel_one_eq_extend {z : ℝ × ℝ} (hz₁ : 1 / 4 < z.1) (hz₂ : z.1 < 3 / 4)
    (ht : z.2 ≤ 1 / 8) : seamModel P g g₀ H 1 z = c'.extend (3 * z.1 - 1) := by
  rcases le_or_gt z.1 (1 / 3) with hs | hs
  · rw [seamModel_of_le hs, seamRamp_of_ge hz₁.le, collaredSmoothTransitionLineMap_one_left,
      collaredSmoothTransition_eq_zero_of_le (by linarith), c'.extend_of_le_zero (by linarith),
      ← Icc.coe_zero, ← hγ]
  rcases le_or_gt z.1 (2 / 3) with hs' | hs'
  · rw [seamModel_of_mem hs hs', seamMid_of_le (by linarith), one_mul, seamCut_of_le ht,
      H.apply_one]
    rfl
  · rw [seamModel_of_gt hs', seamRamp_of_ge (by linarith), collaredSmoothTransitionLineMap_one_left,
      collaredSmoothTransition_eq_zero_of_le (by linarith), c'.extend_of_one_le (by linarith),
      ← Icc.coe_zero, ← hγ₀]

include hgψ hg₀ψ hγ hγ₀ in
/-- Near the seam `t = 1` of the strip `1/4 < s < 3/4`, the model with full tracks is the image
under `ψ` of the smooth seam curve `c'` at `3 s - 1`. -/
private theorem seamModel_one_eq_extend' {z : ℝ × ℝ} (hz₁ : 1 / 4 < z.1) (hz₂ : z.1 < 3 / 4)
    (ht : 7 / 8 ≤ z.2) : seamModel P g g₀ H 1 z = ψ (c'.extend (3 * z.1 - 1)) := by
  rcases le_or_gt z.1 (1 / 3) with hs | hs
  · rw [seamModel_of_le hs, seamRamp_of_ge hz₁.le, collaredSmoothTransitionLineMap_one_left,
      collaredSmoothTransition_eq_one_of_ge (by linarith), c'.extend_of_le_zero (by linarith),
      ← zero_add (1 : ℝ), hgψ, ← Icc.coe_zero, ← hγ]
  rcases le_or_gt z.1 (2 / 3) with hs' | hs'
  · rw [seamModel_of_mem hs hs', seamMid_of_ge (by linarith), one_mul,
      seamCut_of_le (by linarith), H.apply_one]
    rfl
  · rw [seamModel_of_gt hs', seamRamp_of_ge (by linarith), collaredSmoothTransitionLineMap_one_left,
      collaredSmoothTransition_eq_one_of_ge (by linarith), c'.extend_of_one_le (by linarith),
      ← zero_add (1 : ℝ), hg₀ψ, ← Icc.coe_zero, ← hγ₀]

omit hγ hγ₀ in
/-- The model takes its values in the images of `g`, `g₀`, the homotopy `H`, its image under `ψ`,
and the path `P`, once `t` is confined to `[-1/4, 5/4]`. -/
private theorem seamModel_mem {a : I} {z : ℝ × ℝ} (ht : z.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4)) :
    seamModel P g g₀ H a z ∈ g '' Icc (-1 / 4) (5 / 4) ∪ g₀ '' Icc (-1 / 4) (5 / 4) ∪
      range H ∪ ψ '' range H ∪ range fun q : I × I ↦ (P q.1).val q.2 := by
  rcases le_or_gt z.1 (1 / 3) with hs | hs
  · rw [seamModel_of_le hs]
    exact Or.inl (Or.inl (Or.inl (Or.inl (mem_image_of_mem _
      (collaredSmoothTransitionLineMap_mem_Icc (by norm_num) (by norm_num) (seamRamp_mem _) ht)))))
  rcases le_or_gt z.1 (2 / 3) with hs' | hs'
  · rw [seamModel_of_mem hs hs']
    rcases le_or_gt z.2 (1 / 4) with ht₁ | ht₁
    · rw [seamMid_of_le ht₁]
      exact Or.inl (Or.inl (Or.inr (mem_range_self _)))
    rcases le_or_gt z.2 (3 / 4) with ht₂ | ht₂
    · simp only [seamMid, ht₁.not_ge, ht₂, ↓reduceIte]
      exact Or.inr ⟨(_, _), rfl⟩
    · rw [seamMid_of_ge ht₂]
      exact Or.inl (Or.inr (mem_image_of_mem _ (mem_range_self _)))
  · rw [seamModel_of_gt hs']
    exact Or.inl (Or.inl (Or.inl (Or.inr (mem_image_of_mem _
      (collaredSmoothTransitionLineMap_mem_Icc (by norm_num) (by norm_num) (seamRamp_mem _) ht)))))

end Model

/-! ### Smooth representatives -/

section Smoothing

/-- The open set near which the model with full tracks is smooth: the strips `s < 1/3` and
`s > 2/3`, and the parts of the strip `1/4 < s < 3/4` near the seam. -/
private def seamSmoothSet : Set (ℝ × ℝ) :=
  {z | z.1 < 1 / 3} ∪ {z | 2 / 3 < z.1} ∪
    ({z | 1 / 4 < z.1} ∩ {z | z.1 < 3 / 4} ∩ ({z | z.2 < 1 / 8} ∪ {z | 7 / 8 < z.2}))

private theorem isOpen_seamSmoothSet : IsOpen seamSmoothSet :=
  ((isOpen_lt continuous_fst continuous_const).union
    (isOpen_lt continuous_const continuous_fst)).union
    (((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      ((isOpen_lt continuous_snd continuous_const).union
        (isOpen_lt continuous_const continuous_snd)))

/-- The closed set on which the smoothing keeps the values of the model: the complement of a
rectangle inside the unit square, within the strip `-1/5 ≤ t ≤ 6/5`. -/
private def seamFixedSet : Set (ℝ × ℝ) :=
  {z | z.2 ∈ Icc (-1 / 5 : ℝ) (6 / 5)} ∩ (Ioo (3 / 10 : ℝ) (7 / 10) ×ˢ Ioo (1 / 10 : ℝ) (9 / 10))ᶜ

private theorem isClosed_seamFixedSet : IsClosed seamFixedSet :=
  (isClosed_Icc.preimage continuous_snd).inter (isOpen_Ioo.prod isOpen_Ioo).isClosed_compl

private theorem mk_mem_seamFixedSet {s t : ℝ} (ht₀ : -1 / 5 ≤ t) (ht₁ : t ≤ 6 / 5)
    (h : s ≤ 3 / 10 ∨ 7 / 10 ≤ s ∨ t ≤ 1 / 10 ∨ 9 / 10 ≤ t) : (s, t) ∈ seamFixedSet := by
  refine ⟨⟨ht₀, ht₁⟩, ?_⟩
  rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
  rcases h with h | h | h | h <;> linarith

private theorem mk_zero_mem_seamFixedSet (s : ℝ) : (s, 0) ∈ seamFixedSet :=
  mk_mem_seamFixedSet (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl (by norm_num))))

private theorem mk_one_mem_seamFixedSet (s : ℝ) : (s, 1) ∈ seamFixedSet :=
  mk_mem_seamFixedSet (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inr (by norm_num))))

/-- The edges `s = 0` and `s = 1` of the unit square lie in the fixed set. -/
private theorem mk_mem_seamFixedSet_of_edge {s : ℝ} (hs : s = 0 ∨ s = 1) (t : unitInterval) :
    (s, (t : ℝ)) ∈ seamFixedSet :=
  mk_mem_seamFixedSet (by linarith [t.property.1]) (by linarith [t.property.2])
    (by rcases hs with rfl | rfl <;> norm_num)

private theorem seamFixedSet_subset :
    seamFixedSet ⊆ seamSmoothSet ∩ {z | -1 / 4 < z.2} ∩ {z | z.2 < 5 / 4} := by
  rintro z ⟨⟨ht₁, ht₂⟩, hz⟩
  refine ⟨⟨?_, by simp only [mem_ofPred_eq]; linarith⟩, by simp only [mem_ofPred_eq]; linarith⟩
  rcases lt_or_ge z.1 (1 / 3) with h₁ | h₁
  · exact Or.inl (Or.inl h₁)
  rcases lt_or_ge (2 / 3) z.1 with h₂ | h₂
  · exact Or.inl (Or.inr h₂)
  refine Or.inr ⟨⟨(by linarith : (1 / 4 : ℝ) < z.1), (by linarith : z.1 < 3 / 4)⟩, ?_⟩
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h
  exact hz ⟨⟨by linarith, by linarith⟩, ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- Clamping `t` to `[-1/4, 5/4]`. -/
private def seamClamp (t : ℝ) : ℝ :=
  max (-1 / 4) (min t (5 / 4))

private theorem seamClamp_mem (t : ℝ) : seamClamp t ∈ Icc (-1 / 4 : ℝ) (5 / 4) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private theorem seamClamp_of_mem {t : ℝ} (ht : t ∈ Icc (-1 / 4 : ℝ) (5 / 4)) : seamClamp t = t := by
  rw [seamClamp, min_eq_left ht.2, max_eq_right ht.1]

private theorem continuous_seamClamp : Continuous seamClamp :=
  continuous_const.max (continuous_id.min continuous_const)

variable {F G M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace G M] {ψ : M ≃ₜ M}
  {γ γ₀ : SeamedPath ψ} {P : Path γ γ₀} {c c' : Path (γ.val 0) (γ₀.val 0)} {H : Path.Homotopy c c'}
  {g g₀ : ℝ → M} {n : ℕ∞}

/-- The model with full tracks is `C^n` near every point of `seamSmoothSet`. -/
private theorem contMDiffAt_seamModel (hψ : ContMDiff J J n ψ) (hg : ContMDiff 𝓘(ℝ, ℝ) J n g)
    (hg₀ : ContMDiff 𝓘(ℝ, ℝ) J n g₀) (hgψ : ∀ t, g (t + 1) = ψ (g t))
    (hg₀ψ : ∀ t, g₀ (t + 1) = ψ (g₀ t)) (hγ : ∀ t : I, γ.val t = g t)
    (hγ₀ : ∀ t : I, γ₀.val t = g₀ t) (hc' : ContMDiff 𝓘(ℝ, ℝ) J n c'.extend) {z : ℝ × ℝ}
    (hz : z ∈ seamSmoothSet) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J n (seamModel P g g₀ H 1) z := by
  have hc'₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) J n fun w : ℝ × ℝ ↦ c'.extend (3 * w.1 - 1) :=
    hc'.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const).contMDiff
  rcases hz with (hz | hz) | ⟨⟨hz₁, hz₂⟩, hz | hz⟩
  · have h : seamModel P g g₀ H 1 =ᶠ[𝓝 z] fun w : ℝ × ℝ ↦
        g (collaredSmoothTransitionLineMap (seamRamp w.1) w.2) := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with w hw
      exact seamModel_of_le (le_of_lt hw)
    exact (hg.comp
      (contDiff_collaredSmoothTransitionLineMap_comp contDiff_seamRamp).contMDiff).contMDiffAt
      |>.congr_of_eventuallyEq h
  · have h : seamModel P g g₀ H 1 =ᶠ[𝓝 z] fun w : ℝ × ℝ ↦
        g₀ (collaredSmoothTransitionLineMap (seamRamp (1 - w.1)) w.2) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with w hw
      exact seamModel_of_gt hw
    exact (hg₀.comp (contDiff_collaredSmoothTransitionLineMap_comp
      (contDiff_seamRamp.comp (contDiff_const.sub contDiff_id))).contMDiff).contMDiffAt
      |>.congr_of_eventuallyEq h
  · have h : seamModel P g g₀ H 1 =ᶠ[𝓝 z] fun w : ℝ × ℝ ↦ c'.extend (3 * w.1 - 1) := by
      filter_upwards [(((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨⟨hz₁, hz₂⟩, hz⟩]
        with w ⟨⟨hw₁, hw₂⟩, hw⟩
      exact seamModel_one_eq_extend hγ hγ₀ hw₁ hw₂ (le_of_lt (lt_of_lt_of_le hw (by norm_num)))
    exact hc'₁.contMDiffAt.congr_of_eventuallyEq h
  · have h : seamModel P g g₀ H 1 =ᶠ[𝓝 z] fun w : ℝ × ℝ ↦ ψ (c'.extend (3 * w.1 - 1)) := by
      filter_upwards [(((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)).inter
        (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨⟨hz₁, hz₂⟩, hz⟩]
        with w ⟨⟨hw₁, hw₂⟩, hw⟩
      exact seamModel_one_eq_extend' hgψ hg₀ψ hγ hγ₀ hw₁ hw₂ (le_of_lt hw)
    exact (hψ.comp hc'₁).contMDiffAt.congr_of_eventuallyEq h

/-- **The twisted periodization of a smoothing of the model.** A `C^n` map `G` which agrees with
the model with full tracks on the fixed set satisfies the seam relation near the seam, so its
twisted periodization `u (s, t) = ψ^⌊t⌋ (G (s, fract t))` is `C^n`, satisfies the seam relation
everywhere, and agrees with `G` for `t ∈ [0, 1]`. -/
private theorem exists_seamTwist (hψ : ContMDiff J J n ψ) (hψ' : ContMDiff J J n ψ.symm)
    (hgψ : ∀ t, g (t + 1) = ψ (g t)) (hg₀ψ : ∀ t, g₀ (t + 1) = ψ (g₀ t)) {G : ℝ × ℝ → M}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) J n G)
    (hGm : ∀ z ∈ seamFixedSet, G z = seamModel P g g₀ H 1 z) :
    ∃ u : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) J n u ∧ (∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = ψ (u z)) ∧
      ∀ (s : ℝ) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → u (s, t) = G (s, t) := by
  have hGper (y : ℝ) {t : ℝ} (ht₀ : -(1 / 10) < t) (ht₁ : t < 0) :
      G (y, t + 1) = ψ (G (y, t)) := by
    rw [hGm _ (mk_mem_seamFixedSet (by linarith) (by linarith)
        (Or.inr (Or.inr (Or.inr (by linarith))))),
      hGm _ (mk_mem_seamFixedSet (by linarith) (by linarith)
        (Or.inr (Or.inr (Or.inl (by linarith))))),
      seamModel_one_add_one hgψ hg₀ψ y (by linarith) (by linarith)]
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) J n fun z : ℝ × ℝ ↦ (ψ ^ ⌊z.2⌋) (G (z.1, Int.fract z.2)) :=
    contMDiff_prod_modelWithCornersSelf_iff.1 <|
      ContMDiff.zpow_floor_comp_fract_snd hψ hψ' (contMDiff_prod_modelWithCornersSelf_iff.2 hG)
        (by norm_num : (0 : ℝ) < 1 / 10) fun y _ ht₀ ht₁ ↦ hGper y ht₀ ht₁
  have hu₁ (z : ℝ × ℝ) : (ψ ^ ⌊z.2 + 1⌋) (G (z.1, Int.fract (z.2 + 1))) =
      ψ ((ψ ^ ⌊z.2⌋) (G (z.1, Int.fract z.2))) := by
    rw [Int.floor_add_one, Int.fract_add_one, add_comm, zpow_one_add, Homeomorph.mul_apply]
  have huG (s : ℝ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
      (ψ ^ ⌊t⌋) (G (s, Int.fract t)) = G (s, t) := by
    rw [Int.floor_eq_zero_iff.2 ⟨ht₀, ht₁⟩, Int.fract_eq_self.2 ⟨ht₀, ht₁⟩, zpow_zero,
      Homeomorph.one_apply]
  refine ⟨_, hu, hu₁, fun s t ht ↦ ?_⟩
  rcases ht.2.lt_or_eq with ht₁ | rfl
  · exact huG s ht.1 ht₁
  · -- At `t = 1` both sides are the images under `ψ` of the values at `t = 0`.
    have h := hu₁ (s, 0)
    simp only [zero_add] at h
    rw [h, huG s le_rfl one_pos, hGm _ (mk_one_mem_seamFixedSet s),
      hGm _ (mk_zero_mem_seamFixedSet s), seamModel_seam hgψ hg₀ψ]

/-- The homotopy between the model and its smoothing, relative to the fixed set, is a homotopy of
paths of seamed paths. -/
private theorem homotopic_of_seamSmoothing (hgψ : ∀ t, g (t + 1) = ψ (g t))
    (hg₀ψ : ∀ t, g₀ (t + 1) = ψ (g₀ t)) (hγ : ∀ t : I, γ.val t = g t)
    (hγ₀ : ∀ t : I, γ₀.val t = g₀ t) {K : I × (ℝ × ℝ) → M} (hK : Continuous K)
    (hK₀ : ∀ s t : I, K (0, (s, t)) = seamModel P g g₀ H 1 (s, t))
    (hKS : ∀ a, ∀ z ∈ seamFixedSet, K (a, z) = seamModel P g g₀ H 1 z) {p q : Path γ γ₀}
    (hp : ∀ s t : I, (p s).val t = seamModel P g g₀ H 1 (s, t))
    (hq : ∀ s t : I, (q s).val t = K (1, (s, t))) : p.Homotopic q := by
  refine homotopic_of_seamed_square (fun x : (I × I) × I ↦ K (x.1.1, ((x.1.2 : ℝ), (x.2 : ℝ))))
    (hK.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_subtypeVal.comp continuous_snd)))) (fun x ↦ ?_)
    (fun s t ↦ (hK₀ s t).trans (hp s t).symm) (fun s t ↦ (hq s t).symm) (fun a t ↦ ?_)
    (fun a t ↦ ?_)
  · simp only [Icc.coe_one, Icc.coe_zero]
    rw [hKS _ _ (mk_one_mem_seamFixedSet _), hKS _ _ (mk_zero_mem_seamFixedSet _),
      seamModel_seam hgψ hg₀ψ]
  · rw [Icc.coe_zero, hKS _ _ (mk_mem_seamFixedSet_of_edge (Or.inl rfl) t), seamModel_zero, hγ]
  · rw [Icc.coe_one, hKS _ _ (mk_mem_seamFixedSet_of_edge (Or.inr rfl) t), seamModel_one, hγ₀]

variable [FiniteDimensional ℝ F] [IsManifold J ∞ M] [BoundarylessManifold J M] [T2Space M]

/-- **The smoothing of the model.** The model with full tracks is homotopic, relative to the fixed
set, to a `C^n` map: it is `C^n` near the fixed set, and once `t` is clamped to `[-1/4, 5/4]` its
image is relatively compact, so the relative Whitney approximation theorem applies. -/
private theorem exists_seamSmoothing (hψ : ContMDiff J J n ψ) (hg : ContMDiff 𝓘(ℝ, ℝ) J n g)
    (hg₀ : ContMDiff 𝓘(ℝ, ℝ) J n g₀) (hgψ : ∀ t, g (t + 1) = ψ (g t))
    (hg₀ψ : ∀ t, g₀ (t + 1) = ψ (g₀ t)) (hγ : ∀ t : I, γ.val t = g t)
    (hγ₀ : ∀ t : I, γ₀.val t = g₀ t) (hc : ∀ s, c s = (P s).val 0)
    (hc' : ContMDiff 𝓘(ℝ, ℝ) J n c'.extend) :
    ∃ K : I × (ℝ × ℝ) → M, Continuous K ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) J n (fun z ↦ K (1, z)) ∧
      (∀ s t : I, K (0, (s, t)) = seamModel P g g₀ H 1 (s, t)) ∧
      ∀ a, ∀ z ∈ seamFixedSet, K (a, z) = seamModel P g g₀ H 1 z := by
  have hm := continuous_seamModel (P := P) (H := H) hg.continuous hg₀.continuous hγ hγ₀ hc
  let f : C(ℝ × ℝ, M) := ⟨fun z ↦ seamModel P g g₀ H 1 (z.1, seamClamp z.2),
    hm.comp (continuous_const.prodMk (continuous_fst.prodMk (continuous_seamClamp.comp
      continuous_snd)))⟩
  have hf {z : ℝ × ℝ} (hz : z.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4)) : f z = seamModel P g g₀ H 1 z :=
    congrArg (fun t ↦ seamModel P g g₀ H 1 (z.1, t)) (seamClamp_of_mem hz)
  have hK : IsCompact (closure (range f)) := by
    have hIcc : IsCompact (Icc (-1 / 4 : ℝ) (5 / 4)) := isCompact_Icc
    have hHc : IsCompact (range H) := isCompact_range H.continuous
    have hPc : IsCompact (range fun q : I × I ↦ (P q.1).val q.2) := isCompact_range
      (continuous_eval.comp ((continuous_subtypeVal.comp (P.continuous.comp continuous_fst)).prodMk
        continuous_snd))
    refine ((((hIcc.image hg.continuous).union (hIcc.image hg₀.continuous)).union hHc).union
      (hHc.image ψ.continuous) |>.union hPc).closure_of_subset ?_
    rintro _ ⟨z, rfl⟩
    exact seamModel_mem (seamClamp_mem z.2)
  have hU : IsOpen (seamSmoothSet ∩ {z : ℝ × ℝ | -1 / 4 < z.2} ∩ {z | z.2 < 5 / 4}) :=
    (isOpen_seamSmoothSet.inter (isOpen_lt continuous_const continuous_snd)).inter
      (isOpen_lt continuous_snd continuous_const)
  have hfU : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J n f
      (seamSmoothSet ∩ {z : ℝ × ℝ | -1 / 4 < z.2} ∩ {z | z.2 < 5 / 4}) := by
    rintro z ⟨⟨hz, hz₁⟩, hz₂⟩
    have h : f =ᶠ[𝓝 z] seamModel P g g₀ H 1 := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz₁,
        (isOpen_lt continuous_snd continuous_const).mem_nhds hz₂] with w hw₁ hw₂
      exact hf ⟨le_of_lt hw₁, le_of_lt hw₂⟩
    exact ((contMDiffAt_seamModel hψ hg hg₀ hgψ hg₀ψ hγ hγ₀ hc' hz).congr_of_eventuallyEq
      h).contMDiffWithinAt
  obtain ⟨G, hG, ⟨R⟩⟩ := f.exists_contMDiff_homotopicRel_of_isCompact_closure_range
    (J := J) n hK isClosed_seamFixedSet (hU.mem_nhdsSet.2 seamFixedSet_subset) hfU
  have hS {z : ℝ × ℝ} (hz : z ∈ seamFixedSet) : z.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4) :=
    ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  refine ⟨fun x ↦ R x, R.continuous, by simpa using hG, fun s t ↦ ?_,
    fun a z hz ↦ (R.eq_fst a hz).trans (hf (hS hz))⟩
  exact (R.apply_zero _).trans (hf ⟨by linarith [t.property.1], by linarith [t.property.2]⟩)

/-- **Smooth representatives of paths of seamed paths.** Let `ψ` be a homeomorphism of a Hausdorff
boundaryless manifold, `C^n` with a `C^n` inverse, and let `γ` and `γ₀` be `ψ`-seamed paths, the
restrictions of `C^n` maps `g g₀ : ℝ → M` with the seam relation `g (t + 1) = ψ (g t)`. Every path
of seamed paths `P` from `γ` to `γ₀` is homotopic, relative to its endpoints, to the path of seamed
paths `s ↦ u (s, ·)` of a `C^n` map `u : ℝ × ℝ → M` with `u (s, t + 1) = ψ (u (s, t))` for all `s`
and `t`, `u (0, ·) = g` and `u (1, ·) = g₀`. -/
theorem exists_contMDiff_seamed_homotopic (hψ : ContMDiff J J n ψ)
    (hψ' : ContMDiff J J n ψ.symm) (hg : ContMDiff 𝓘(ℝ, ℝ) J n g)
    (hgψ : ∀ t, g (t + 1) = ψ (g t)) (hγ : ∀ t : I, γ.val t = g t)
    (hg₀ : ContMDiff 𝓘(ℝ, ℝ) J n g₀) (hg₀ψ : ∀ t, g₀ (t + 1) = ψ (g₀ t))
    (hγ₀ : ∀ t : I, γ₀.val t = g₀ t) (P : Path γ γ₀) :
    ∃ u : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) J n u ∧ (∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = ψ (u z)) ∧
      (∀ t, u (0, t) = g t) ∧ (∀ t, u (1, t) = g₀ t) ∧
      ∃ P' : Path γ γ₀, (∀ s t : I, (P' s).val t = u (s, t)) ∧ P'.Homotopic P := by
  -- Replace the seam curve by a smooth one, build the model and smooth it.
  obtain ⟨c', hcc', hc'⟩ := (seamCurve P).exists_homotopic_contMDiff_extend (J := J) n
  obtain ⟨H⟩ := hcc'
  have hc (s : I) : seamCurve P s = (P s).val 0 := seamCurve_apply P s
  obtain ⟨K, hK, hK₁, hK₀, hKS⟩ := exists_seamSmoothing hψ hg hg₀ hgψ hg₀ψ hγ hγ₀ hc hc' (H := H)
  -- Periodize the smoothing with the twist `ψ`.
  obtain ⟨u, hu, hu₁, huK⟩ := exists_seamTwist hψ hψ' hgψ hg₀ψ hK₁
    fun z hz ↦ (hKS 1 z hz)
  have hedge {s : ℝ} (hs : s = 0 ∨ s = 1) (t : I) : u (s, t) = seamModel P g g₀ H 1 (s, t) :=
    (huK s t.property).trans (hKS 1 _ (mk_mem_seamFixedSet_of_edge hs t))
  have hu₀ (t : ℝ) : u (0, t) = g t :=
    ψ.injective.eq_of_apply_add_one (g₁ := fun t ↦ u (0, t)) (fun t ↦ hu₁ (0, t)) hgψ
      (fun t ↦ (hedge (Or.inl rfl) t).trans (seamModel_zero 1 t)) t
  have hu₁' (t : ℝ) : u (1, t) = g₀ t :=
    ψ.injective.eq_of_apply_add_one (g₁ := fun t ↦ u (1, t)) (fun t ↦ hu₁ (1, t)) hg₀ψ
      (fun t ↦ (hedge (Or.inr rfl) t).trans (seamModel_one 1 t)) t
  -- The paths of seamed paths of the model without and with full tracks, and of `u`.
  have hm := continuous_seamModel (P := P) (H := H) hg.continuous hg₀.continuous hγ hγ₀ hc
  have hedge₀ (a t : I) : seamModel P g g₀ H a (0, t) = γ.val t :=
    (seamModel_zero a t).trans (hγ t).symm
  have hedge₁ (a t : I) : seamModel P g g₀ H a (1, t) = γ₀.val t :=
    (seamModel_one a t).trans (hγ₀ t).symm
  let P₀ : Path γ γ₀ := seamedPathOfMap (seamModel P g g₀ H 0)
    (hm.comp (continuous_const.prodMk continuous_id)) (seamModel_seam hgψ hg₀ψ 0) (hedge₀ 0)
    (hedge₁ 0)
  let P₁ : Path γ γ₀ := seamedPathOfMap (seamModel P g g₀ H 1)
    (hm.comp (continuous_const.prodMk continuous_id)) (seamModel_seam hgψ hg₀ψ 1) (hedge₀ 1)
    (hedge₁ 1)
  let P' : Path γ γ₀ := seamedPathOfMap u hu.continuous (fun s ↦ by simpa using hu₁ (s, 0))
    (fun t ↦ (hu₀ t).trans (hγ t).symm) (fun t ↦ (hu₁' t).trans (hγ₀ t).symm)
  have h₀ : P.Homotopic P₀ :=
    homotopic_seamModel_zero hγ hγ₀ hc fun s t ↦ seamedPathOfMap_apply _ _ _ _ _ s t
  have h₁ : P₀.Homotopic P₁ :=
    homotopic_seamModel hgψ hg₀ψ hγ hγ₀ hc (fun s t ↦ seamedPathOfMap_apply _ _ _ _ _ s t)
      (fun s t ↦ seamedPathOfMap_apply _ _ _ _ _ s t) hg.continuous hg₀.continuous
  have h₂ : P₁.Homotopic P' :=
    homotopic_of_seamSmoothing hgψ hg₀ψ hγ hγ₀ hK hK₀ hKS
      (fun s t ↦ seamedPathOfMap_apply _ _ _ _ _ s t)
      (fun s t ↦ (seamedPathOfMap_apply _ _ _ _ _ s t).trans (huK s t.property))
  exact ⟨u, hu, hu₁, hu₀, hu₁', P', fun s t ↦ seamedPathOfMap_apply _ _ _ _ _ s t,
    (h₀.trans (h₁.trans h₂)).symm⟩

end Smoothing

end TauCeti
