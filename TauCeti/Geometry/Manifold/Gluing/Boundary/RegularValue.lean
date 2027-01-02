/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Boundary.Basic
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Gluing maps and regular values along a boundary

Let `M ∪_e N` be glued from two manifolds along a diffeomorphism `e` of their boundaries. Continuous
maps on `M` and `N` which agree along the seam define a continuous map on `M ∪_e N`
(`TauCeti.BoundaryPushout.desc`). If they are smooth on `M` and `N`, and on the two
collars they are the two halves of one smooth map `g` on `∂M × (-1, 1)`, then the glued map is
smooth, and a value is regular for it if it is regular for the two maps at interior points and for
`g` at the points of the seam (`TauCeti.BoundaryPushout.exists_contMDiff_isRegularValue`).
-/

public section

open CategoryTheory Limits Function Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti

namespace BoundaryPushout

variable {n : ℕ} {k : ℕ∞ω} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]

/-- The continuous map on the glued space defined by continuous maps on the two pieces which agree
along the seam. -/
noncomputable def desc {Y : Type*} [TopologicalSpace Y]
    (e : ↥((𝓡∂ (n + 1)).boundary M) ≃ₜ ↥((𝓡∂ (n + 1)).boundary N)) (f₁ : C(M, Y)) (f₂ : C(N, Y))
    (h : ∀ x : ↥((𝓡∂ (n + 1)).boundary M), f₁ x = f₂ (e x)) : C(BoundaryPushout e, Y) :=
  (IsPushout.of_hasPushout (seamInl M) (seamInr e)).continuousMapDesc f₁ f₂ fun x ↦ by
    rw [seamInl_apply, seamInr_apply]
    exact h x

section desc

variable {Y : Type*} [TopologicalSpace Y]
  (e : ↥((𝓡∂ (n + 1)).boundary M) ≃ₜ ↥((𝓡∂ (n + 1)).boundary N)) (f₁ : C(M, Y)) (f₂ : C(N, Y))
  (h : ∀ x : ↥((𝓡∂ (n + 1)).boundary M), f₁ x = f₂ (e x))

/-- The glued map on the first piece. -/
@[simp] theorem desc_inl (x : M) :
    desc e f₁ f₂ h (pushout.inl (seamInl M) (seamInr e) x) = f₁ x :=
  (IsPushout.of_hasPushout (seamInl M) (seamInr e)).continuousMapDesc_inl f₁ f₂ _ x

/-- The glued map on the second piece. -/
@[simp] theorem desc_inr (y : N) :
    desc e f₁ f₂ h (pushout.inr (seamInl M) (seamInr e) y) = f₂ y :=
  (IsPushout.of_hasPushout (seamInl M) (seamInr e)).continuousMapDesc_inr f₁ f₂ _ y

end desc

variable [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N]
  (c : SmoothCollar n k M) (d : SmoothCollar n k N)
  (e : ↥((𝓡∂ (n + 1)).boundary M) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary N))
  {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- **Glue two smooth maps along a boundary.** The maps `f₁` on `M` and `f₂` on `N` are, on the
collars `c` and `d`, the two halves of one smooth map `g` on `∂M × (-1, 1)`. The glued map is
smooth, and it has the regular value `r` if `r` is regular for `f₁` and `f₂` at interior points and
for `g` at the points of depth zero. -/
theorem exists_contMDiff_isRegularValue (hk : k ≠ 0) {f₁ : M → Y} {f₂ : N → Y}
    {g : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth → Y} (hf₁ : ContMDiff (𝓡∂ (n + 1)) J k f₁)
    (hf₂ : ContMDiff (𝓡∂ (n + 1)) J k f₂) (hg : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) J k g)
    (h₁ : ∀ x (t : signedDepth), 0 ≤ (t : ℝ) → f₁ (c (x, depthPos t)) = g (x, t))
    (h₂ : ∀ x (t : signedDepth), (t : ℝ) ≤ 0 → f₂ (d (e x, depthNeg t)) = g (x, t)) {r : Y}
    (hr₁ : ∀ x ∈ (𝓡∂ (n + 1)).interior M, f₁ x = r → IsRegularPoint (𝓡∂ (n + 1)) J f₁ x)
    (hr₂ : ∀ y ∈ (𝓡∂ (n + 1)).interior N, f₂ y = r → IsRegularPoint (𝓡∂ (n + 1)) J f₂ y)
    (hr : ∀ x (t : signedDepth), (t : ℝ) = 0 → g (x, t) = r →
      IsRegularPoint ((𝓡 n).prod 𝓘(ℝ)) J g (x, t)) :
    letI := chartedSpace c d e
    ∃ f : BoundaryPushout e.toHomeomorph → Y, ContMDiff (𝓡 (n + 1)) J k f ∧
      (∀ x, f (pushout.inl (seamInl M) (seamInr e.toHomeomorph) x) = f₁ x) ∧
      (∀ y, f (pushout.inr (seamInl M) (seamInr e.toHomeomorph) y) = f₂ y) ∧
      IsRegularValue (𝓡 (n + 1)) J f r := by
  let := chartedSpace c d e
  let z : signedDepth := ⟨0, by simp⟩
  have h12 (x : ↥((𝓡∂ (n + 1)).boundary M)) : f₁ x = f₂ (e x) := by
    have h := (h₁ x z le_rfl).trans (h₂ x z le_rfl).symm
    rwa [depthPos_of_nonpos le_rfl, depthNeg_of_nonneg le_rfl, c.apply_zero, d.apply_zero] at h
  let f := desc e.toHomeomorph ⟨f₁, hf₁.continuous⟩ ⟨f₂, hf₂.continuous⟩ h12
  have hl (x) : f (pushout.inl (seamInl M) (seamInr e.toHomeomorph) x) = f₁ x := desc_inl ..
  have hr' (y) : f (pushout.inr (seamInl M) (seamInr e.toHomeomorph) y) = f₂ y := desc_inr ..
  have hs : f ∘ seamCollar c d e = g := funext fun ⟨x, t⟩ ↦ by
    rcases le_total 0 (t : ℝ) with ht | ht
    · exact (congrArg f (seamCollar_eq_inl_depthPos c d e ht)).trans ((hl _).trans (h₁ x t ht))
    · exact (congrArg f (seamCollar_eq_inr_depthNeg c d e ht)).trans ((hr' _).trans (h₂ x t ht))
  have hl' : f ∘ ((𝓡∂ (n + 1)).interior M).domRestrict
      (pushout.inl (seamInl M) (seamInr e.toHomeomorph)) = f₁ ∘ Subtype.val :=
    funext fun x ↦ hl x
  have hr'' : f ∘ ((𝓡∂ (n + 1)).interior N).domRestrict
      (pushout.inr (seamInl M) (seamInr e.toHomeomorph)) = f₂ ∘ Subtype.val :=
    funext fun y ↦ hr' y
  have hiM := (𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (M := M) (n := k)
  have hiN := (𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (M := N) (n := k)
  refine ⟨f, (contMDiff_iff c d e).2 ⟨hl' ▸ hf₁.comp hiM.contMDiff, hr'' ▸ hf₂.comp hiN.contMDiff,
    hs ▸ hg⟩, hl, hr', isRegularValue_iff.2 fun p hp ↦ ?_⟩
  induction p with
  | hl x =>
    by_cases hx : x ∈ (𝓡∂ (n + 1)).interior M
    · refine ((isLocalDiffeomorph_inl_interior c d e ⟨x, hx⟩).isRegularPoint_comp_iff hk).1 ?_
      rw [hl', (hiM ⟨x, hx⟩).isRegularPoint_comp_iff hk]
      exact hr₁ x hx ((hl x).symm.trans hp)
    · rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hx
      have hz : seamCollar c d e (⟨x, hx⟩, z) =
          pushout.inl (seamInl M) (seamInr e.toHomeomorph) x := by
        rw [seamCollar_eq_inl_depthPos c d e (p := (⟨x, hx⟩, z)) le_rfl, depthPos_of_nonpos le_rfl,
          c.apply_zero]
      rw [← hz, ← (isLocalDiffeomorph_seamCollar c d e _).isRegularPoint_comp_iff hk, hs]
      exact hr _ z rfl ((congrFun hs _).symm.trans ((congrArg f hz).trans hp))
  | hr y =>
    by_cases hy : y ∈ (𝓡∂ (n + 1)).interior N
    · refine ((isLocalDiffeomorph_inr_interior c d e ⟨y, hy⟩).isRegularPoint_comp_iff hk).1 ?_
      rw [hr'', (hiN ⟨y, hy⟩).isRegularPoint_comp_iff hk]
      exact hr₂ y hy ((hr' y).symm.trans hp)
    · rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hy
      have hz : seamCollar c d e (e.symm ⟨y, hy⟩, z) =
          pushout.inr (seamInl M) (seamInr e.toHomeomorph) y := by
        rw [seamCollar_eq_inr_depthNeg c d e (p := (e.symm ⟨y, hy⟩, z)) le_rfl,
          depthNeg_of_nonneg le_rfl, d.apply_zero, e.apply_symm_apply]
      rw [← hz, ← (isLocalDiffeomorph_seamCollar c d e _).isRegularPoint_comp_iff hk, hs]
      exact hr _ z rfl ((congrFun hs _).symm.trans ((congrArg f hz).trans hp))

end BoundaryPushout

end TauCeti
