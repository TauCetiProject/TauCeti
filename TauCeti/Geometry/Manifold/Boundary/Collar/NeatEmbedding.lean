/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.GlobalDepth
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Neat embeddings of collared manifolds

Let `M` be a compact manifold with boundary and `c : ∂M × [0, 1) → M` a smooth collar
(`TauCeti.SmoothCollar`). A map `Φ : M → V × ℝ` into a normed space times a line is a *neat
embedding along `c`* (`TauCeti.SmoothCollar.IsNeatEmbedding`) if it is a smooth closed embedding
with injective differential, its last coordinate is the global depth
`TauCeti.SmoothCollar.globalDepth` of `c`, so that `Φ` sends exactly `∂M` to `V × {0}` and the
rest of `M` to `V × (0, ∞)`, and it is *orthogonal along the collar*: near the boundary,
`Φ (c (y, t)) = (Φ₁ y, t)`, where `Φ₁ y` is the first coordinate of `Φ y`.

Every embedding `ψ` of the boundary into a Euclidean space extends, after adding coordinates, to a
neat embedding equal to `y ↦ ((ψ y, 0), 0)` on `∂M`
(`TauCeti.SmoothCollar.exists_isNeatEmbedding_extend`). The construction, `neatMap`, is
`x ↦ ((β x • ψ (r x), (1 - β x) • g x), ρ x)`, where `ρ` is the global depth, `r` the collar
retraction, `β` a cut-off of the depth equal to `1` up to depth `1 / 8` and to `0` from depth
`1 / 4` on, and `g` a Whitney embedding of `M`. In particular every compact manifold with a
smooth collar has a neat embedding into a Euclidean space
(`TauCeti.SmoothCollar.exists_isNeatEmbedding`).

## Main definitions

* `TauCeti.SmoothCollar.IsNeatEmbedding`: a neat embedding along a collar.
* `TauCeti.SmoothCollar.neatCutoff`: the cut-off profile `β`.
* `TauCeti.SmoothCollar.neatMap`: the neat embedding built from embeddings of `∂M` and `M`.

## Main results

* `TauCeti.SmoothCollar.isNeatEmbedding_neatMap`: `neatMap` is a neat embedding.
* `TauCeti.SmoothCollar.exists_isNeatEmbedding_extend`: an embedding of the boundary extends to
  a neat embedding.
* `TauCeti.SmoothCollar.exists_isNeatEmbedding`: a neat embedding into a Euclidean space exists.
-/

public section

noncomputable section

open Function Set Topology Filter

open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "B" => ModelWithCorners.boundary (I := 𝓡∂ (n + 1)) M

namespace EuclideanHalfSpace

/-- The depth coordinate `t ↦ t` of `[0, 1)` has injective differential. -/
theorem injective_mvfderiv_normalIioOpens (t : normalIioOpens 1) :
    Injective
      (mvfderiv (𝓡∂ 1) (fun s : normalIioOpens 1 ↦ (s : EuclideanHalfSpace 1).val 0) t) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hL : Injective L := fun a b hab ↦ by
    ext i
    rw [Subsingleton.elim i 0]
    exact hab
  have hval := (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 1) (n := 1)
    (U := normalIioOpens 1) t)
  have hfun : (fun s : normalIioOpens 1 ↦ (s : EuclideanHalfSpace 1).val 0) =
      (L ∘ (𝓡∂ 1)) ∘ Subtype.val := rfl
  rw [hfun, mvfderiv_comp t ((L.contMDiff.comp (𝓡∂ 1).contMDiff).mdifferentiableAt one_ne_zero)
    (hval.mdifferentiableAt one_ne_zero)]
  intro v w h
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    L.mvfderiv_comp_modelWithCorners_apply, L.mvfderiv_comp_modelWithCorners_apply] at h
  exact (hval.isInvertible_mfderiv one_ne_zero).injective (hL h)

end EuclideanHalfSpace

namespace SmoothCollar

variable {k : WithTop ℕ∞} (c : SmoothCollar n k M)

/-- **A neat embedding along a collar.** A map `Φ : M → V × ℝ` is a neat embedding along the
smooth collar `c` if it is a smooth closed embedding with injective differential, its last
coordinate is the global depth of `c`, and it is orthogonal along the collar: for some `ε > 0`,
`Φ (c (y, t)) = (Φ₁ y, t)` for `t < ε`, where `Φ₁ y` is the first coordinate of `Φ y`. -/
structure IsNeatEmbedding (Φ : M → V × ℝ) : Prop where
  contMDiff : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, V × ℝ) k Φ
  isClosedEmbedding : IsClosedEmbedding Φ
  injective_mfderiv (x : M) : Injective (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, V × ℝ) Φ x)
  snd_apply (x : M) : (Φ x).2 = c.globalDepth x
  apply_collar : ∃ ε > 0, ∀ p : ↥B × normalIioOpens 1, (p.2 : EuclideanHalfSpace 1).val 0 < ε →
    Φ (c p) = ((Φ p.1).1, (p.2 : EuclideanHalfSpace 1).val 0)

namespace IsNeatEmbedding

variable {c} {Φ : M → V × ℝ}

/-- A neat embedding sends exactly the boundary to `V × {0}`. -/
theorem snd_eq_zero_iff (hΦ : c.IsNeatEmbedding Φ) {x : M} : (Φ x).2 = 0 ↔ x ∈ B := by
  rw [hΦ.snd_apply, c.globalDepth_eq_zero_iff]

/-- A neat embedding takes values in `V × [0, ∞)`. -/
theorem snd_nonneg (hΦ : c.IsNeatEmbedding Φ) (x : M) : 0 ≤ (Φ x).2 := by
  rw [hΦ.snd_apply]
  exact c.globalDepth_nonneg x

end IsNeatEmbedding

/-! ### The cut-off -/

/-- The cut-off profile of a neat embedding: `t ↦ 1 - σ(8 t - 1)` for the smooth transition
function `σ`. It is `1` on `(-∞, 1 / 8]`, `0` on `[1 / 4, ∞)`, and takes values in `[0, 1]`. -/
def neatCutoff (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (8 * t - 1)

/-- The defining formula of `neatCutoff`. -/
theorem neatCutoff_def (t : ℝ) : neatCutoff t = 1 - Real.smoothTransition (8 * t - 1) :=
  (rfl)

/-- The cut-off is nonnegative. -/
theorem neatCutoff_nonneg (t : ℝ) : 0 ≤ neatCutoff t := by
  rw [neatCutoff, sub_nonneg]
  exact Real.smoothTransition.le_one _

/-- The cut-off is at most `1`. -/
theorem neatCutoff_le_one (t : ℝ) : neatCutoff t ≤ 1 := by
  rw [neatCutoff, sub_le_self_iff]
  exact Real.smoothTransition.nonneg _

/-- The cut-off is `1` exactly on `(-∞, 1 / 8]`. -/
theorem neatCutoff_eq_one_iff {t : ℝ} : neatCutoff t = 1 ↔ t ≤ 1 / 8 := by
  rw [neatCutoff, sub_eq_self, Real.smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

/-- The cut-off is `0` on `[1 / 4, ∞)`. -/
theorem neatCutoff_eq_zero_of_ge {t : ℝ} (ht : 1 / 4 ≤ t) : neatCutoff t = 0 := by
  rw [neatCutoff, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The cut-off is smooth. -/
theorem contDiff_neatCutoff : ContDiff ℝ ∞ neatCutoff := by
  unfold neatCutoff
  fun_prop (disch := exact Real.smoothTransition.contDiff)

/-! ### The construction -/

open Classical in
/-- The boundary part `β • (ψ ∘ r)` of the neat map: `neatCutoff t • ψ y` at `c (y, t)`, and `0`
off the image of the collar. -/
def neatBoundaryPart (ψ : ↥B → V) (x : M) : V :=
  if h : x ∈ c.opensRange then neatCutoff (c.depth ⟨x, h⟩) • ψ (c.retraction ⟨x, h⟩) else 0

/-- The neat map `x ↦ ((β x • ψ (r x), (1 - β x) • g x), ρ x)` built from maps `ψ` of the boundary
and `g` of `M`, where `ρ` is the global depth and `β = neatCutoff ∘ ρ`. -/
def neatMap (ψ : ↥B → V) (g : M → W) (x : M) : (V × W) × ℝ :=
  ((c.neatBoundaryPart ψ x, (1 - neatCutoff (c.globalDepth x)) • g x), c.globalDepth x)

/-- The defining formula of `neatBoundaryPart`. -/
theorem neatBoundaryPart_def [∀ x, Decidable (x ∈ c.opensRange)] (ψ : ↥B → V) (x : M) :
    c.neatBoundaryPart ψ x =
      if h : x ∈ c.opensRange then neatCutoff (c.depth ⟨x, h⟩) • ψ (c.retraction ⟨x, h⟩)
      else 0 := by
  rw [neatBoundaryPart]
  congr

/-- The defining formula of `neatMap`. -/
theorem neatMap_def (ψ : ↥B → V) (g : M → W) (x : M) :
    c.neatMap ψ g x =
      ((c.neatBoundaryPart ψ x, (1 - neatCutoff (c.globalDepth x)) • g x), c.globalDepth x) :=
  (rfl)

/-- The last coordinate of the neat map is the global depth. -/
@[simp]
theorem neatMap_snd (ψ : ↥B → V) (g : M → W) (x : M) :
    (c.neatMap ψ g x).2 = c.globalDepth x :=
  (rfl)

/-- On the boundary the neat map is `y ↦ ((ψ y, 0), 0)`. -/
theorem neatMap_boundary (ψ : ↥B → V) (g : M → W) (y : ↥B) :
    c.neatMap ψ g y = ((ψ y, 0), 0) := by
  have h : (y : M) ∈ c.opensRange := c.mem_opensRange.2 ⟨_, c.apply_zero y⟩
  have h0 : c.globalDepth y = 0 := c.globalDepth_eq_zero_iff.2 y.property
  have hd : c.depth ⟨y, h⟩ = 0 := (c.depth_eq_zero_iff _).2 y.property
  have h1 : neatCutoff 0 = 1 := neatCutoff_eq_one_iff.2 (by norm_num)
  simp [neatMap, neatBoundaryPart, h, h0, hd, h1]

/-- The boundary part at `c (y, t)` is `neatCutoff t • ψ y`. -/
@[simp]
theorem neatBoundaryPart_apply (ψ : ↥B → V) (p : ↥B × normalIioOpens 1) :
    c.neatBoundaryPart ψ (c p) = neatCutoff ((p.2 : EuclideanHalfSpace 1).val 0) • ψ p.1 := by
  simp [neatBoundaryPart, c.apply_mem_opensRange p]

/-- The cut-off of the global depth at `c (y, t)` is the cut-off of `t`. -/
theorem neatCutoff_globalDepth_apply (p : ↥B × normalIioOpens 1) :
    neatCutoff (c.globalDepth (c p)) = neatCutoff ((p.2 : EuclideanHalfSpace 1).val 0) := by
  rw [globalDepth_apply]
  rcases le_or_gt ((p.2 : EuclideanHalfSpace 1).val 0) (1 / 4) with h | h
  · rw [depthProfile_eq_self_of_le h]
  · rw [neatCutoff_eq_zero_of_ge h.le,
      neatCutoff_eq_zero_of_ge (le_depthProfile (by norm_num) h.le)]

/-- Where the cut-off of the global depth is `1`, the point is `c (y, t)` with `t ≤ 1 / 8`. -/
theorem exists_apply_eq_of_neatCutoff_globalDepth_eq_one {x : M}
    (hx : neatCutoff (c.globalDepth x) = 1) :
    ∃ p : ↥B × normalIioOpens 1, c p = x ∧ (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 8 := by
  have h8 := neatCutoff_eq_one_iff.1 hx
  by_cases h : x ∈ c.opensRange
  · obtain ⟨p, rfl⟩ := c.mem_opensRange.1 h
    refine ⟨p, rfl, ?_⟩
    rw [globalDepth_apply] at h8
    rcases le_or_gt ((p.2 : EuclideanHalfSpace 1).val 0) (1 / 4) with h' | h'
    · rwa [depthProfile_eq_self_of_le h'] at h8
    · linarith [le_depthProfile (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) h'.le]
  · rw [c.globalDepth_eq_half_of_notMem h] at h8
    norm_num at h8

/-- Off the part of the collar of depth at most `1 / 4`, the boundary part vanishes. -/
theorem neatBoundaryPart_eq_zero (ψ : ↥B → V) {x : M}
    (hx : x ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 4}) :
    c.neatBoundaryPart ψ x = 0 := by
  by_cases h : x ∈ c.opensRange
  · obtain ⟨p, rfl⟩ := c.mem_opensRange.1 h
    rw [neatBoundaryPart_apply, neatCutoff_eq_zero_of_ge (not_le.1 fun hp ↦ hx ⟨p, hp, rfl⟩).le,
      zero_smul]
  · simp [neatBoundaryPart, h]

/-- The neat map is injective. -/
theorem injective_neatMap {ψ : ↥B → V} {g : M → W} (hψi : Injective ψ) (hgi : Injective g) :
    Injective (c.neatMap ψ g) := by
  intro x x' h
  simp only [neatMap, Prod.mk.injEq] at h
  obtain ⟨⟨hA, hG⟩, hρ⟩ := h
  rw [hρ] at hG
  by_cases hb : neatCutoff (c.globalDepth x') = 1
  · -- Both points lie in the collar at the same depth `t ≤ 1 / 8`, over the same boundary point.
    obtain ⟨p, rfl, hp⟩ := c.exists_apply_eq_of_neatCutoff_globalDepth_eq_one (hρ ▸ hb)
    obtain ⟨p', rfl, hp'⟩ := c.exists_apply_eq_of_neatCutoff_globalDepth_eq_one hb
    rw [globalDepth_apply_of_le _ _ (hp.trans (by norm_num)),
      globalDepth_apply_of_le _ _ (hp'.trans (by norm_num))] at hρ
    rw [neatBoundaryPart_apply, neatBoundaryPart_apply, hρ,
      neatCutoff_eq_one_iff.2 hp', one_smul, one_smul] at hA
    have h2 : p.2 = p'.2 := Subtype.ext (by
      rw [← normalRay_normalCoord (p.2 : EuclideanHalfSpace 1),
        ← normalRay_normalCoord (p'.2 : EuclideanHalfSpace 1), hρ])
    rw [Prod.ext (hψi hA) h2]
  · exact hgi (smul_right_injective W (sub_ne_zero.2 (Ne.symm hb)) hG)

/-- The neat map is orthogonal along the collar: `c (y, t) ↦ ((ψ y, 0), t)` for `t ≤ 1 / 8`. -/
theorem neatMap_apply_of_le (ψ : ↥B → V) (g : M → W) (p : ↥B × normalIioOpens 1)
    (hp : (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 8) :
    c.neatMap ψ g (c p) = ((ψ p.1, 0), (p.2 : EuclideanHalfSpace 1).val 0) := by
  have h1 : neatCutoff ((p.2 : EuclideanHalfSpace 1).val 0) = 1 := neatCutoff_eq_one_iff.2 hp
  simp only [neatMap, neatBoundaryPart_apply, h1, one_smul,
    sub_self, zero_smul, globalDepth_apply_of_le _ _ (hp.trans (by norm_num))]

section Boundary

variable [T2Space M] [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)]

/-- The boundary part is smooth. -/
theorem contMDiff_neatBoundaryPart (hk : k ≤ ∞) {ψ : ↥B → V}
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, V) k ψ) : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, V) k (c.neatBoundaryPart ψ) :=
  c.contMDiff_of_contMDiff_opensRange (c.isClosed_image_depth_le (t := 1 / 4) (by norm_num))
    (image_subset_iff.2 fun p _ ↦ c.apply_mem_opensRange p)
    (fun y ↦ (((contDiff_neatCutoff.of_le hk).contMDiff.comp c.contMDiff_depth).smul
      (hψ.comp c.contMDiff_retraction) y).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [neatBoundaryPart, y.property]))
    fun _ hx ↦ c.neatBoundaryPart_eq_zero ψ hx

/-- The neat map is smooth. -/
theorem contMDiff_neatMap (hk : k ≤ ∞) {ψ : ↥B → V} {g : M → W}
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, V) k ψ) (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, W) k g) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, (V × W) × ℝ) k (c.neatMap ψ g) :=
  ((c.contMDiff_neatBoundaryPart hk hψ).prodMk_space
    ((contMDiff_const.sub ((contDiff_neatCutoff.of_le hk).contMDiff.comp
      (c.contMDiff_globalDepth hk))).smul hg)).prodMk_space (c.contMDiff_globalDepth hk)

open ContinuousLinearMap in
/-- **The neat map is an immersion near the boundary.** At `c (y, t)` with `t ≤ 1 / 8`, a tangent
vector along which both the boundary part and the global depth have zero derivative vanishes: in
collar coordinates these two maps are `(y, t) ↦ ψ y` and `(y, t) ↦ t`. -/
theorem eq_zero_of_mvfderiv_neatBoundaryPart_eq_zero (hk : k ≤ ∞) (hk0 : k ≠ 0) {ψ : ↥B → V}
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, V) k ψ) (hψd : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) ψ y))
    {p : ↥B × normalIioOpens 1} (hp : (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 8)
    {v : TangentSpace (𝓡∂ (n + 1)) (c p)}
    (hAv : mvfderiv (𝓡∂ (n + 1)) (c.neatBoundaryPart ψ) (c p) v = 0)
    (hρv : mvfderiv (𝓡∂ (n + 1)) c.globalDepth (c p) v = 0) : v = 0 := by
  set ρ := c.globalDepth
  set A := c.neatBoundaryPart ψ
  have hρ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k ρ := c.contMDiff_globalDepth hk
  have hA : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, V) k A := c.contMDiff_neatBoundaryPart hk hψ
  have hcut : ∀ t, DifferentiableAt ℝ neatCutoff t :=
    fun t ↦ contDiff_neatCutoff.differentiable (by simp) t
  have hc := c.isLocalDiffeomorph p
  have hcd : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c p :=
    hc.mdifferentiableAt hk0
  obtain ⟨w, rfl⟩ : ∃ w, mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c p w = v :=
    ⟨(hc.mfderivToContinuousLinearEquiv hk0).symm v,
      (hc.mfderivToContinuousLinearEquiv hk0).apply_symm_apply v⟩
  let τ : ↥B × normalIioOpens 1 → ℝ := fun q ↦ (q.2 : EuclideanHalfSpace 1).val 0
  have hτ : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ τ :=
    contMDiff_val_zero.comp (contMDiff_subtypeVal.comp contMDiff_snd)
  -- Near `p`, the global depth along the collar is the depth `τ`.
  have hρτ : ρ ∘ c =ᶠ[𝓝 p] τ := by
    filter_upwards [hτ.continuous.continuousAt.eventually_lt continuousAt_const
      (show τ p < 1 / 4 by linarith)] with q hq
    exact c.globalDepth_apply_of_le q hq.le
  have hτw : mvfderiv ((𝓡 n).prod (𝓡∂ 1)) τ p w = 0 := by
    rw [← hρτ.mvfderiv_eq, mvfderiv_comp p (hρ.mdifferentiableAt hk0) hcd]
    exact hρv
  have hAw : mvfderiv ((𝓡 n).prod (𝓡∂ 1)) (fun q ↦ neatCutoff (τ q) • ψ q.1) p w = 0 := by
    rw [show (fun q ↦ neatCutoff (τ q) • ψ q.1) = A ∘ c from
      funext fun q ↦ (c.neatBoundaryPart_apply ψ q).symm,
      mvfderiv_comp p (hA.mdifferentiableAt hk0) hcd]
    exact hAv
  have hψ1 : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, V) (fun q ↦ ψ q.1) p :=
    (hψ.comp contMDiff_fst).mdifferentiableAt hk0
  have hcτ : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ) (fun q ↦ neatCutoff (τ q)) p :=
    (contDiff_neatCutoff.contMDiff.comp hτ).mdifferentiableAt (by simp)
  rw [mvfderiv_fun_smul hcτ hψ1, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ← comp_def neatCutoff τ, mvfderiv_scalar_comp (hτ.mdifferentiableAt (by simp)) (hcut _),
    smul_apply, hτw, smul_zero, zero_smul, add_zero, neatCutoff_eq_one_iff.2 hp, one_smul,
    hψ1.mvfderiv_prod_eq_add_apply] at hAw
  rw [(hτ.mdifferentiableAt (by simp)).mvfderiv_prod_eq_add_apply] at hτw
  -- The slices of `ψ ∘ fst` along `[0, 1)` and of `τ` along `∂M` are constant.
  simp only [τ, mvfderiv_const] at hAw hτw
  -- `mvfderiv_const` gives `0` as a map out of the tangent space, which `zero_apply` sees only
  -- after unfolding `TangentSpace`.
  erw [zero_apply, add_zero] at hAw
  erw [zero_apply, zero_add] at hτw
  have hw1 := (injective_iff_map_eq_zero _).1 (hψd p.1) _
    ((congrArg (NormedSpace.fromTangentSpace (ψ p.1)).symm hAw).trans (map_zero _))
  have hw2 := (injective_iff_map_eq_zero _).1
    (EuclideanHalfSpace.injective_mvfderiv_normalIioOpens p.2) _ hτw
  obtain rfl : w = 0 := Prod.ext hw1 hw2
  exact map_zero _

open ContinuousLinearMap in
/-- The neat map has injective differential. -/
theorem injective_mfderiv_neatMap (hk : k ≤ ∞) (hk0 : k ≠ 0) {ψ : ↥B → V} {g : M → W}
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, V) k ψ) (hψd : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) ψ y))
    (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, W) k g)
    (hgd : ∀ x, Injective (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, W) g x)) (x : M) :
    Injective (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, (V × W) × ℝ) (c.neatMap ψ g) x) := by
  set ρ := c.globalDepth
  set A := c.neatBoundaryPart ψ
  have hρ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k ρ := c.contMDiff_globalDepth hk
  have hA : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, V) k A := c.contMDiff_neatBoundaryPart hk hψ
  have hβ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k fun z ↦ neatCutoff (ρ z) :=
    (contDiff_neatCutoff.of_le hk).contMDiff.comp hρ
  have hβ' : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k fun z ↦ 1 - neatCutoff (ρ z) :=
    contMDiff_const.sub hβ
  have hcut : ∀ t, DifferentiableAt ℝ neatCutoff t :=
    fun t ↦ contDiff_neatCutoff.differentiable (by simp) t
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  -- Read the kernel condition componentwise, in the vector-valued derivative.
  have hv' : mvfderiv (𝓡∂ (n + 1))
      (fun z ↦ ((A z, (1 - neatCutoff (ρ z)) • g z), ρ z)) x v = 0 := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
    exact (congrArg _ hv).trans (map_zero _)
  have hG : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, W) (fun z ↦ (1 - neatCutoff (ρ z)) • g z) x :=
    (hβ'.smul hg).mdifferentiableAt hk0
  rw [((hA.mdifferentiableAt hk0).prodMk_space hG).mvfderiv_prodMk_apply
      (hρ.mdifferentiableAt hk0), (hA.mdifferentiableAt hk0).mvfderiv_prodMk_apply hG] at hv'
  simp only [Prod.mk_eq_zero] at hv'
  obtain ⟨⟨hAv, hGv⟩, hρv⟩ := hv'
  -- The derivative of the coefficient `1 - β` along `v` vanishes with that of `ρ`.
  have hβv : mvfderiv (𝓡∂ (n + 1)) (fun z ↦ 1 - neatCutoff (ρ z)) x v = 0 := by
    rw [mvfderiv_fun_sub mdifferentiableAt_const (hβ.mdifferentiableAt hk0),
      mvfderiv_const, zero_sub, neg_apply, ← comp_def neatCutoff ρ,
      mvfderiv_scalar_comp (hρ.mdifferentiableAt hk0) (hcut _), smul_apply, hρv,
      smul_zero, neg_zero]
  rw [mvfderiv_fun_smul (hβ'.mdifferentiableAt hk0) (hg.mdifferentiableAt hk0),
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hβv, zero_smul,
    add_zero] at hGv
  by_cases hb : neatCutoff (ρ x) = 1
  · -- In the collar at depth `t ≤ 1 / 8`.
    obtain ⟨p, rfl, hp⟩ := c.exists_apply_eq_of_neatCutoff_globalDepth_eq_one hb
    exact c.eq_zero_of_mvfderiv_neatBoundaryPart_eq_zero hk hk0 hψ hψd hp hAv hρv
  · -- Away from the collar core, `g` is an immersion and its coefficient `1 - β` is nonzero.
    rw [smul_eq_zero] at hGv
    refine (injective_iff_map_eq_zero _).1 (hgd x) _ ?_
    rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
      hGv.resolve_left (sub_ne_zero.2 (Ne.symm hb)), map_zero]

end Boundary

variable [T2Space M] [CompactSpace M]

/-- **The neat map is a neat embedding**, when `ψ` is an embedding of the boundary and `g` an
embedding of `M`, both smooth with injective differentials. -/
theorem isNeatEmbedding_neatMap (hk : k ≤ ∞) (hk0 : k ≠ 0) {ψ : ↥B → V} {g : M → W}
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, V) k ψ) (hψi : Injective ψ)
    (hψd : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) ψ y))
    (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, W) k g) (hgi : Injective g)
    (hgd : ∀ x, Injective (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, W) g x)) :
    c.IsNeatEmbedding (c.neatMap ψ g) where
  contMDiff := c.contMDiff_neatMap hk hψ hg
  isClosedEmbedding := (c.contMDiff_neatMap hk hψ hg).continuous.isClosedEmbedding
    (c.injective_neatMap hψi hgi)
  injective_mfderiv := c.injective_mfderiv_neatMap hk hk0 hψ hψd hg hgd
  snd_apply _ := rfl
  apply_collar := ⟨1 / 8, by norm_num, fun p hp ↦ by
    rw [c.neatMap_apply_of_le ψ g p hp.le, c.neatMap_boundary]⟩

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]

attribute [local instance] isManifold_boundary in
/-- **Extension of an embedding of the boundary to a neat embedding.** A smooth embedding `ψ` of
the boundary into a Euclidean space, with injective differential, is the restriction to `∂M` of a
neat embedding of `M` into a larger Euclidean space, after adding coordinates. -/
theorem exists_isNeatEmbedding_extend (hk : k ≤ ∞) (hk0 : k ≠ 0) {d : ℕ}
    {ψ : ↥B → EuclideanSpace ℝ (Fin d)}
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) k ψ) (hψi : Injective ψ)
    (hψd : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ψ y)) :
    ∃ (m : ℕ) (Φ : M → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) × ℝ),
      c.IsNeatEmbedding Φ ∧ ∀ y : ↥B, Φ y = ((ψ y, 0), 0) := by
  obtain ⟨m, g, hg, hge, hgd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ (n + 1)) (M := M)
  exact ⟨m, c.neatMap ψ g,
    c.isNeatEmbedding_neatMap hk hk0 hψ hψi hψd (hg.of_le hk) hge.injective hgd,
    c.neatMap_boundary ψ g⟩

attribute [local instance] isManifold_boundary in
/-- **Neat embeddings exist.** A compact manifold with a smooth collar has a neat embedding into
a Euclidean space. -/
theorem exists_isNeatEmbedding (hk : k ≤ ∞) (hk0 : k ≠ 0) :
    ∃ (d m : ℕ) (Φ : M → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) × ℝ),
      c.IsNeatEmbedding Φ := by
  obtain ⟨d, ψ, hψ, hψe, hψd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := ↥B)
  obtain ⟨m, Φ, hΦ, -⟩ := c.exists_isNeatEmbedding_extend hk hk0 (hψ.of_le hk) hψe.injective hψd
  exact ⟨d, m, Φ, hΦ⟩

end SmoothCollar

end TauCeti
