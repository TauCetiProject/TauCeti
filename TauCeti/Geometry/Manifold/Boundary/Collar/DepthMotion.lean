/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Local
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Family
import TauCeti.Geometry.Manifold.Instances.HalfLine

/-!
# Diffeotopies of a cylinder moving points along their depth segments

Let `B` be a manifold. A smooth real function `f ((τ, x), t)` whose slices `t ↦ f ((τ, x), t)`, at
the times `τ ∈ [0, 1]`, restrict to bijections of `[0, 1)`, with inverses the slices of a smooth
function `g ((τ, x), t)`, gives the diffeotopy
`(τ, (x, t)) ↦ (x, f ((τ, x), t))` of the cylinder `B × [0, 1)`, as soon as `f ((0, x), t) = t`
(`TauCeti.EuclideanHalfSpace.exists_diffeotopy_depth`). The time `τ` is a real parameter, so
smoothness of `f` and `g` is smoothness on the product `(ℝ × B) × ℝ`, which has no boundary when `B`
has none; the diffeotopy is read off at the times `τ ∈ [0, 1]` and the depths `t ∈ [0, 1)`.

These are the motions which reparametrize the depth of a smooth collar, by a function of the depth
alone in `TauCeti.SmoothCollar.exists_diffeotopy_final_apply_eq_shrink`, and by a function which
also depends on the boundary point in `TauCeti.SmoothCollar.exists_diffeotopy_final_apply_eq`.

## Main results

* `TauCeti.EuclideanHalfSpace.exists_diffeotopy_depth`: the diffeotopy given by `f` and `g`.
* `TauCeti.EuclideanHalfSpace.exists_diffeotopy_depth_of_deriv_pos`: the diffeotopy given by an `f`
  with positive derivative in `t` which is the identity away from `(-a, a)`, for some `a < 1`.
-/

public section

noncomputable section

open Function Set

open scoped Manifold ContDiff

namespace TauCeti.EuclideanHalfSpace

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] {k : WithTop ℕ∞}
  {f g : (ℝ × B) × ℝ → ℝ}

/-- The level-preserving map `(τ, x, t) ↦ (τ, x, f ((τ, x), t))` of `[0, 1] × (B × [0, 1))`, for a
real function `f` whose slices map `[0, 1)` into itself. -/
private def depthMotion (f : (ℝ × B) × ℝ → ℝ)
    (hf : ∀ (s : unitInterval) x, MapsTo (fun t ↦ f ((s, x), t)) (Ico 0 1) (Ico 0 1))
    (p : unitInterval × (B × normalIioOpens 1)) : unitInterval × (B × normalIioOpens 1) :=
  (p.1, p.2.1, ⟨normalRay (f ((p.1, p.2.1), (p.2.2 : EuclideanHalfSpace 1).val 0)), by
    have h := hf p.1 p.2.1
      ⟨(p.2.2 : EuclideanHalfSpace 1).property, mem_normalIioOpens.1 p.2.2.property⟩
    rw [mem_normalIioOpens, normalRay_coe_apply_of_nonneg h.1]
    exact h.2⟩)

omit [TopologicalSpace B] in
private theorem coe_depthMotion_snd_snd
    (hf : ∀ (s : unitInterval) x, MapsTo (fun t ↦ f ((s, x), t)) (Ico 0 1) (Ico 0 1))
    (p : unitInterval × (B × normalIioOpens 1)) :
    ((depthMotion f hf p).2.2 : EuclideanHalfSpace 1).val 0 =
      f ((p.1, p.2.1), (p.2.2 : EuclideanHalfSpace 1).val 0) :=
  normalRay_coe_apply_of_nonneg (hf _ _
    ⟨(p.2.2 : EuclideanHalfSpace 1).property, mem_normalIioOpens.1 p.2.2.property⟩).1

private theorem contMDiff_depthMotion
    (hfd : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ) k f)
    (hf : ∀ (s : unitInterval) x, MapsTo (fun t ↦ f ((s, x), t)) (Ico 0 1) (Ico 0 1)) :
    ContMDiff ((𝓡∂ 1).prod (I.prod (𝓡∂ 1))) ((𝓡∂ 1).prod (I.prod (𝓡∂ 1))) k
      (depthMotion f hf) := by
  have hdepth : ContMDiff ((𝓡∂ 1).prod (I.prod (𝓡∂ 1))) 𝓘(ℝ) k
      fun p : unitInterval × (B × normalIioOpens 1) ↦ (p.2.2 : EuclideanHalfSpace 1).val 0 :=
    contMDiff_val_zero.comp (contMDiff_subtypeVal.comp contMDiff_snd.snd)
  have hray := (hfd.comp (((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk
    contMDiff_snd.fst).prodMk hdepth)).normalRay fun p ↦ (hf p.1 p.2.1
      ⟨(p.2.2 : EuclideanHalfSpace 1).property, mem_normalIioOpens.1 p.2.2.property⟩).1
  exact contMDiff_fst.prodMk (contMDiff_snd.fst.prodMk
    ((ContMDiff.subtypeVal_comp_iff (normalIioOpens 1) _).1 hray))

omit [TopologicalSpace B] in
private theorem depthMotion_depthMotion
    (hf : ∀ (s : unitInterval) x, MapsTo (fun t ↦ f ((s, x), t)) (Ico 0 1) (Ico 0 1))
    (hg : ∀ (s : unitInterval) x, MapsTo (fun t ↦ g ((s, x), t)) (Ico 0 1) (Ico 0 1))
    (hfg : ∀ (s : unitInterval) x, RightInvOn (fun t ↦ g ((s, x), t)) (fun t ↦ f ((s, x), t))
      (Ico 0 1)) (p : unitInterval × (B × normalIioOpens 1)) :
    depthMotion f hf (depthMotion g hg p) = p :=
  Prod.ext rfl <| Prod.ext rfl <| normalIioOpens_ext <| by
    rw [coe_depthMotion_snd_snd, coe_depthMotion_snd_snd]
    exact hfg _ _ ⟨(p.2.2 : EuclideanHalfSpace 1).property, mem_normalIioOpens.1 p.2.2.property⟩

/-- **Moving points of a cylinder along their depth segments.** Let `f ((τ, x), t)` and
`g ((τ, x), t)` be `C^k` functions on `(ℝ × B) × ℝ` whose slices in `t`, at the times
`τ ∈ [0, 1]`, map `[0, 1)` into itself and are inverse to each other there, and let
`f ((0, x), t) = t` for `t ∈ [0, 1)`. Then there is a diffeotopy of
`B × [0, 1)` which at time `τ` keeps the base point `x` of a point `(x, t)` and changes its depth
to `f ((τ, x), t)`. -/
theorem exists_diffeotopy_depth (hfd : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ) k f)
    (hgd : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ) k g)
    (hf : ∀ (s : unitInterval) x, MapsTo (fun t ↦ f ((s, x), t)) (Ico 0 1) (Ico 0 1))
    (hg : ∀ (s : unitInterval) x, MapsTo (fun t ↦ g ((s, x), t)) (Ico 0 1) (Ico 0 1))
    (hgf : ∀ (s : unitInterval) x, InvOn (fun t ↦ g ((s, x), t)) (fun t ↦ f ((s, x), t))
      (Ico 0 1) (Ico 0 1))
    (hf0 : ∀ x, ∀ t ∈ Ico (0 : ℝ) 1, f ((0, x), t) = t) :
    ∃ Λ : Diffeotopy (I.prod (𝓡∂ 1)) k (B × normalIioOpens 1), ∀ τ p,
      (Λ (τ, p)).1 = p.1 ∧ ((Λ (τ, p)).2 : EuclideanHalfSpace 1).val 0 =
        f ((τ, p.1), (p.2 : EuclideanHalfSpace 1).val 0) := by
  let Ψ : (unitInterval × (B × normalIioOpens 1)) ≃ₘ^k⟮(𝓡∂ 1).prod (I.prod (𝓡∂ 1)),
      (𝓡∂ 1).prod (I.prod (𝓡∂ 1))⟯ unitInterval × (B × normalIioOpens 1) :=
    { toFun := depthMotion f hf
      invFun := depthMotion g hg
      left_inv := depthMotion_depthMotion _ _ fun s x ↦ (hgf s x).1
      right_inv := depthMotion_depthMotion _ _ fun s x ↦ (hgf s x).2
      contMDiff_toFun := contMDiff_depthMotion hfd hf
      contMDiff_invFun := contMDiff_depthMotion hgd hg }
  exact ⟨⟨Ψ, fun _ ↦ rfl, fun p ↦ Prod.ext rfl (normalIioOpens_ext
    ((coe_depthMotion_snd_snd hf (0, p)).trans
      (hf0 _ _ ⟨(p.2 : EuclideanHalfSpace 1).property, mem_normalIioOpens.1 p.2.property⟩)))⟩,
    fun τ p ↦ ⟨rfl, coe_depthMotion_snd_snd hf (τ, p)⟩⟩

/-- **A family of increasing depth changes gives a diffeotopy of the cylinder.** Let `B` be a
boundaryless manifold and let `f ((τ, x), t)` be a `C^k` function on `(ℝ × B) × ℝ`, `1 ≤ k`, whose
slices in `t` have positive derivative, vanish at `0` and are the identity where `a ≤ |t|`, for some
`a < 1`, and let `f ((0, x), t) = t` for `t ∈ [0, 1)`. Then there is a diffeotopy of `B × [0, 1)`
which at time `τ` keeps the base point `x` of a point `(x, t)` and changes its depth to
`f ((τ, x), t)`. -/
theorem exists_diffeotopy_depth_of_deriv_pos [CompleteSpace E] [IsManifold I k B]
    [BoundarylessManifold I B] (hk : 1 ≤ k)
    (hf : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ) k f)
    (hd : ∀ z t, 0 < deriv (fun t ↦ f (z, t)) t) (hz : ∀ z, f (z, 0) = 0) {a : ℝ} (ha : a < 1)
    (hfa : ∀ z t, a ≤ |t| → f (z, t) = t) (hf0 : ∀ x, ∀ t ∈ Ico (0 : ℝ) 1, f ((0, x), t) = t) :
    ∃ Λ : Diffeotopy (I.prod (𝓡∂ 1)) k (B × normalIioOpens 1), ∀ τ p,
      (Λ (τ, p)).1 = p.1 ∧ ((Λ (τ, p)).2 : EuclideanHalfSpace 1).val 0 =
        f ((τ, p.1), (p.2 : EuclideanHalfSpace 1).val 0) := by
  have hmono (z : ℝ × B) : StrictMono fun t ↦ f (z, t) := strictMono_of_deriv_pos (hd z)
  have hsurj (z : ℝ × B) : Surjective fun t ↦ f (z, t) := by
    refine Continuous.surjective (hf.continuous.comp (.prodMk_right z)) ?_ ?_
    · exact Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop a).mono
        fun t ht ↦ (hfa z t (ht.trans (le_abs_self t))).symm)
    · exact Filter.tendsto_id.congr' ((Filter.eventually_le_atBot (-a)).mono
        fun t ht ↦ (hfa z t ((le_neg_of_le_neg ht).trans (neg_le_abs t))).symm)
  have h1 (z : ℝ × B) : f (z, 1) = 1 := hfa z 1 (by simpa using ha.le)
  -- The family is a diffeomorphism of `(ℝ × B) × ℝ` over `ℝ × B`, by the inverse function theorem.
  have hloc := isLocalDiffeomorph_fst_prodMk hf hk fun q ↦ by
    have h := (differentiableAt_of_deriv_ne_zero (hd q.1 q.2).ne').hasDerivAt
    rw [mfderiv_eq_fderiv, (h.hasFDerivAt_equiv (hd q.1 q.2).ne').fderiv]
    simp only [ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv, ContinuousLinearMap.isInvertible_equiv]
  have hbij : Bijective fun q : (ℝ × B) × ℝ ↦ (q.1, f q) := by
    refine ⟨fun q r h ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      obtain ⟨z, t⟩ := q
      obtain rfl : z = r.1 := h₁
      exact Prod.ext rfl ((hmono _).injective h₂)
    · obtain ⟨t, ht⟩ := hsurj q.1 q.2
      exact ⟨(q.1, t), Prod.ext rfl ht⟩
  let Ψ := hloc.diffeomorphOfBijective hbij
  have hΨ (q) : (((Ψ.symm q).1, f (Ψ.symm q)) : (ℝ × B) × ℝ) = q :=
    (congrFun (hloc.coe_diffeomorphOfBijective hbij) _).symm.trans (Ψ.apply_symm_apply q)
  have hfg (z : ℝ × B) (t : ℝ) : f (z, (Ψ.symm (z, t)).2) = t := by
    have h₁ : (Ψ.symm (z, t)).1 = z := congrArg Prod.fst (hΨ (z, t))
    have h₂ : f (Ψ.symm (z, t)) = t := congrArg Prod.snd (hΨ (z, t))
    rwa [← Prod.mk.eta (p := Ψ.symm (z, t)), h₁] at h₂
  have hgf (z : ℝ × B) (t : ℝ) : (Ψ.symm (z, f (z, t))).2 = t := (hmono z).injective (hfg z _)
  refine exists_diffeotopy_depth hf (contMDiff_snd.comp Ψ.symm.contMDiff)
    (fun s x t ht ↦ ?_) (fun s x t ht ↦ ?_)
    (fun s x ↦ ⟨fun t _ ↦ hgf (s, x) t, fun t _ ↦ hfg (s, x) t⟩) hf0
  · exact ⟨(hz (s, x)).symm.trans_le ((hmono _).monotone ht.1), (hmono _ ht.2).trans_eq (h1 _)⟩
  · refine ⟨(hmono (s, x)).le_iff_le.1 ?_, (hmono (s, x)).lt_iff_lt.1 ?_⟩
    · simpa only [comp_apply, hfg, hz] using ht.1
    · simpa only [comp_apply, hfg, h1] using ht.2

end TauCeti.EuclideanHalfSpace
