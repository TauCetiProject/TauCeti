/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Manifold.Boundary.Collar.GlobalDepth
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Neat embeddings of collared manifolds

Let `M` be a manifold with boundary and `c : ∂M × [0, 1) → M` a `C^k` collar
(`TauCeti.SmoothCollar`), `1 ≤ k ≤ ∞`. A map `Φ : M → V × ℝ` into a normed space times a line is
a *neat embedding along `c`* (`TauCeti.SmoothCollar.IsNeatEmbedding`) if it is a `C^k` closed
embedding with injective differential, its last coordinate is the global depth
`TauCeti.SmoothCollar.globalDepth` of `c`, so that `Φ` sends exactly `∂M` to `V × {0}` and the
rest of `M` to `V × (0, ∞)`, and it is *orthogonal along the collar*: for some `ε > 0`,
`Φ (c (y, t)) = (Φ₁ y, t)` for `t < ε`, where `Φ₁ y` is the first coordinate of `Φ y`.

The candidate `neatMap ψ g` is built from a map `ψ` of the boundary and a map `g` of `M`. With `ρ`
the global depth and `β = neatCutoff ∘ ρ`, a cut-off equal to `1` up to depth `1 / 8` and to `0`
from depth `1 / 4` on, it is `x ↦ ((A x, (1 - β x) • g x), ρ x)`, where the boundary part `A` is
`c (y, t) ↦ β (c (y, t)) • ψ y` on the image of the collar and `0` elsewhere. When `M` is compact,
`ψ` and `g` are `C^k` embeddings with injective differentials, `neatMap ψ g` is a neat embedding
(`TauCeti.SmoothCollar.isNeatEmbedding_neatMap`).

Mathlib's Whitney embedding theorem `exists_embedding_euclidean_of_compact` supplies `g`, so a
prescribed `C^k` embedding `ψ` of the boundary of a compact Hausdorff smooth manifold into
`ℝ^d`, with injective differential, extends to a neat embedding equal to `y ↦ ((ψ y, 0), 0)` on
`∂M` (`TauCeti.SmoothCollar.exists_isNeatEmbedding_extend`). Applied to the boundary as well, it
supplies `ψ`, so every such manifold has a neat embedding into `ℝ^N × ℝ`
(`TauCeti.SmoothCollar.exists_isNeatEmbedding`).

## Main definitions

* `TauCeti.SmoothCollar.IsNeatEmbedding`: a neat embedding along a collar.
* `TauCeti.SmoothCollar.neatCutoff`: the cut-off profile `β`.
* `TauCeti.SmoothCollar.neatMap`: the candidate neat embedding built from maps of `∂M` and `M`.

## Main results

* `TauCeti.SmoothCollar.IsNeatEmbedding.fst_prodMk_globalDepth`,
  `TauCeti.SmoothCollar.IsNeatEmbedding.contMDiff_globalDepth`: a neat embedding is its tangential
  coordinate paired with the global depth, which is therefore `C^k`.
* `TauCeti.SmoothCollar.IsNeatEmbedding.map_fst_continuousLinearEquiv`: neatness is preserved by
  a linear isomorphism of the first factor.
* `TauCeti.SmoothCollar.isNeatEmbedding_neatMap`: built from embeddings with injective
  differentials, `neatMap` is a neat embedding of a compact manifold.
* `TauCeti.SmoothCollar.exists_isNeatEmbedding_extend`: an embedding of the boundary extends to
  a neat embedding.
* `TauCeti.SmoothCollar.exists_isNeatEmbedding`: a neat embedding into `ℝ^N × ℝ` exists.
-/

public section

noncomputable section

open Function Set Topology Filter

open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "B" => ModelWithCorners.boundary (I := 𝓡∂ (n + 1)) M

namespace SmoothCollar

variable {k : WithTop ℕ∞} (c : SmoothCollar n k M)

/-- **A neat embedding along a collar.** A map `Φ : M → V × ℝ` is a neat embedding along the
`C^k` collar `c` if it is a `C^k` closed embedding with injective differential, its last
coordinate is the global depth of `c`, and it is orthogonal along the collar: for some `ε > 0`,
`Φ (c (y, t)) = (Φ₁ y, t)` for `t < ε`, where `Φ₁ y` is the first coordinate of `Φ y`. -/
structure IsNeatEmbedding (Φ : M → V × ℝ) : Prop where
  contMDiff : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, V × ℝ) k Φ
  isClosedEmbedding : IsClosedEmbedding Φ
  mfderiv_injective (x : M) : Injective (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, V × ℝ) Φ x)
  snd_apply (x : M) : (Φ x).2 = c.globalDepth x
  exists_apply_collar_eq : ∃ ε > 0, ∀ p : ↥B × normalIioOpens 1,
    (p.2 : EuclideanHalfSpace 1).val 0 < ε →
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

/-- A neat embedding is its tangential coordinate paired with the global depth. -/
theorem fst_prodMk_globalDepth (hΦ : c.IsNeatEmbedding Φ) :
    (fun x ↦ ((Φ x).1, c.globalDepth x)) = Φ :=
  funext fun x ↦ Prod.ext rfl (hΦ.snd_apply x).symm

/-- The global depth is `C^k` when there is a neat embedding, as its last coordinate. -/
theorem contMDiff_globalDepth (hΦ : c.IsNeatEmbedding Φ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k c.globalDepth :=
  funext hΦ.snd_apply ▸ contDiff_snd.contMDiff.comp hΦ.contMDiff

/-- **Changing the tangential coordinates.** Following a neat embedding by a linear isomorphism of
the first factor gives a neat embedding. -/
theorem map_fst_continuousLinearEquiv (hΦ : c.IsNeatEmbedding Φ) (e : V ≃L[ℝ] V') :
    c.IsNeatEmbedding fun x ↦ (e (Φ x).1, (Φ x).2) := by
  let L : (V × ℝ) ≃L[ℝ] (V' × ℝ) := e.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hL : (fun x ↦ (e (Φ x).1, (Φ x).2)) = (L : (V × ℝ) →L[ℝ] (V' × ℝ)) ∘ Φ := by
    ext x <;> simp [L]
  obtain ⟨ε, hε, hcol⟩ := hΦ.exists_apply_collar_eq
  rw [hL]
  refine ⟨(L : (V × ℝ) →L[ℝ] (V' × ℝ)).contMDiff.comp hΦ.contMDiff,
    L.toHomeomorph.isClosedEmbedding.comp hΦ.isClosedEmbedding, fun x ↦ ?_, hΦ.snd_apply,
    ⟨ε, hε, fun p hp ↦ ?_⟩⟩
  · by_cases hd : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, V × ℝ) Φ x
    · rw [mfderiv_comp x (L : (V × ℝ) →L[ℝ] (V' × ℝ)).mdifferentiableAt hd,
        ContinuousLinearMap.mfderiv_eq]
      exact L.injective.comp (hΦ.mfderiv_injective x)
    · -- Otherwise the differential of `Φ` at `x` is `0` and injective, so the tangent space is
      -- trivial.
      have h₀ := hΦ.mfderiv_injective x
      rw [mfderiv_zero_of_not_mdifferentiableAt hd] at h₀
      have : Subsingleton (TangentSpace (𝓡∂ (n + 1)) x) := ⟨fun v w ↦ h₀ rfl⟩
      exact injective_of_subsingleton _
  · simp [hcol p hp, L]

end IsNeatEmbedding

/-! ### The cut-off -/

/-- The cut-off profile of a neat embedding: the neck cut-off `t ↦ σ(2 - 8 t)` for the smooth
transition function `σ`. It is `1` exactly on `(-∞, 1 / 8]`, `0` exactly on `[1 / 4, ∞)`, and takes
values in `[0, 1]`. -/
def neatCutoff (t : ℝ) : ℝ :=
  neckCutoff (-8) (t - 1 / 8)

/-- The defining formula of `neatCutoff`. -/
theorem neatCutoff_def (t : ℝ) : neatCutoff t = neckCutoff (-8) (t - 1 / 8) :=
  (rfl)

/-- The cut-off is nonnegative. -/
theorem neatCutoff_nonneg (t : ℝ) : 0 ≤ neatCutoff t :=
  neckCutoff_nonneg _ _

/-- The cut-off is at most `1`. -/
theorem neatCutoff_le_one (t : ℝ) : neatCutoff t ≤ 1 :=
  neckCutoff_le_one _ _

/-- The cut-off is `1` exactly on `(-∞, 1 / 8]`. -/
@[simp]
theorem neatCutoff_eq_one_iff {t : ℝ} : neatCutoff t = 1 ↔ t ≤ 1 / 8 := by
  rw [neatCutoff, neckCutoff_def, Real.smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

/-- The cut-off is `0` exactly on `[1 / 4, ∞)`. -/
@[simp]
theorem neatCutoff_eq_zero_iff {t : ℝ} : neatCutoff t = 0 ↔ 1 / 4 ≤ t := by
  rw [neatCutoff, neckCutoff_def, Real.smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

/-- The cut-off is smooth. -/
theorem contDiff_neatCutoff : ContDiff ℝ ∞ neatCutoff :=
  (contDiff_neckCutoff (-8) (n := ⊤)).comp (contDiff_id.sub contDiff_const)

/-- The cut-off does not see the cut-off profile of the global depth, which is the identity up to
`1 / 4` and at least `1 / 4` beyond. -/
@[simp]
theorem neatCutoff_depthProfile (t : ℝ) : neatCutoff (depthProfile t) = neatCutoff t := by
  rcases le_or_gt t (1 / 4) with h | h
  · rw [depthProfile_eq_self_of_le h]
  · rw [neatCutoff_eq_zero_iff.2 h.le,
      neatCutoff_eq_zero_iff.2 (le_depthProfile (by norm_num) h.le)]

/-! ### The construction -/

/-- The boundary part of the neat map: `c (y, t) ↦ neatCutoff t • ψ y` on the image of the collar,
extended by `0`. -/
def neatBoundaryPart (ψ : ↥B → V) : M → V :=
  Subtype.val.extend (fun x : c.opensRange ↦ neatCutoff (c.depth x) • ψ (c.retraction x)) 0

/-- The defining formula of `neatBoundaryPart`. -/
theorem neatBoundaryPart_def (ψ : ↥B → V) :
    c.neatBoundaryPart ψ =
      Subtype.val.extend (fun x : c.opensRange ↦ neatCutoff (c.depth x) • ψ (c.retraction x)) 0 :=
  (rfl)

/-- The candidate neat map `x ↦ ((A x, (1 - β x) • g x), ρ x)` built from maps `ψ` of the boundary
and `g` of `M`, where `ρ` is the global depth, `β = neatCutoff ∘ ρ` and `A = neatBoundaryPart ψ`. -/
def neatMap (ψ : ↥B → V) (g : M → W) (x : M) : (V × W) × ℝ :=
  ((c.neatBoundaryPart ψ x, (1 - neatCutoff (c.globalDepth x)) • g x), c.globalDepth x)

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

/-- On the image of the collar, the boundary part is `neatCutoff (depth) • ψ (retraction)`. -/
theorem neatBoundaryPart_apply_coe (ψ : ↥B → V) (x : c.opensRange) :
    c.neatBoundaryPart ψ x = neatCutoff (c.depth x) • ψ (c.retraction x) :=
  Subtype.val_injective.extend_apply _ _ x

/-- The boundary part at `c (y, t)` is `neatCutoff t • ψ y`. -/
@[simp]
theorem neatBoundaryPart_apply (ψ : ↥B → V) (p : ↥B × normalIioOpens 1) :
    c.neatBoundaryPart ψ (c p) = neatCutoff ((p.2 : EuclideanHalfSpace 1).val 0) • ψ p.1 := by
  rw [← c.depth_apply p, ← c.retraction_apply p]
  exact c.neatBoundaryPart_apply_coe ψ ⟨c p, c.apply_mem_opensRange p⟩

/-- The cut-off of the global depth at `c (y, t)` is the cut-off of `t`. -/
theorem neatCutoff_globalDepth_apply (p : ↥B × normalIioOpens 1) :
    neatCutoff (c.globalDepth (c p)) = neatCutoff ((p.2 : EuclideanHalfSpace 1).val 0) := by
  rw [globalDepth_apply, neatCutoff_depthProfile]

/-- Where the cut-off of the global depth is `1`, the point is `c (y, t)` with `t ≤ 1 / 8`. -/
private theorem exists_apply_eq_of_neatCutoff_globalDepth_eq_one {x : M}
    (hx : neatCutoff (c.globalDepth x) = 1) :
    ∃ p : ↥B × normalIioOpens 1, c p = x ∧ (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 8 := by
  by_cases h : x ∈ c.opensRange
  · obtain ⟨p, rfl⟩ := c.mem_opensRange.1 h
    rw [neatCutoff_globalDepth_apply] at hx
    exact ⟨p, rfl, neatCutoff_eq_one_iff.1 hx⟩
  · rw [c.globalDepth_eq_half_of_notMem h, neatCutoff_eq_one_iff] at hx
    norm_num at hx

/-- Off the part of the collar of depth at most `1 / 4`, the boundary part vanishes. -/
theorem neatBoundaryPart_eq_zero (ψ : ↥B → V) {x : M}
    (hx : x ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 4}) :
    c.neatBoundaryPart ψ x = 0 := by
  by_cases h : x ∈ c.opensRange
  · obtain ⟨p, rfl⟩ := c.mem_opensRange.1 h
    rw [neatBoundaryPart_apply, neatCutoff_eq_zero_iff.2 (not_le.1 fun hp ↦ hx ⟨p, hp, rfl⟩).le,
      zero_smul]
  · rw [neatBoundaryPart_def, extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ h (hy ▸ y.property),
      Pi.zero_apply]

/-- The neat map is orthogonal along the collar: `c (y, t) ↦ ((ψ y, 0), t)` for `t ≤ 1 / 8`. -/
theorem neatMap_apply_of_le (ψ : ↥B → V) (g : M → W) (p : ↥B × normalIioOpens 1)
    (hp : (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 8) :
    c.neatMap ψ g (c p) = ((ψ p.1, 0), (p.2 : EuclideanHalfSpace 1).val 0) := by
  have h1 : neatCutoff ((p.2 : EuclideanHalfSpace 1).val 0) = 1 := neatCutoff_eq_one_iff.2 hp
  simp only [neatMap_def, neatBoundaryPart_apply, h1, one_smul,
    sub_self, zero_smul, globalDepth_apply_of_le _ _ (hp.trans (by norm_num))]

/-- On the boundary the neat map is `y ↦ ((ψ y, 0), 0)`. -/
@[simp]
theorem neatMap_boundary (ψ : ↥B → V) (g : M → W) (y : ↥B) :
    c.neatMap ψ g y = ((ψ y, 0), 0) := by
  have h0 : ((normalIioOpensZero one_pos : normalIioOpens 1) : EuclideanHalfSpace 1).val 0 = 0 := by
    simp [coe_normalIioOpensZero]
  have h := c.neatMap_apply_of_le ψ g (y, normalIioOpensZero one_pos) (by rw [h0]; norm_num)
  rwa [c.apply_zero, h0] at h

/-- The neat map is injective when `ψ` and `g` are. -/
theorem neatMap_injective {ψ : ↥B → V} {g : M → W} (hψi : Injective ψ) (hgi : Injective g) :
    Injective (c.neatMap ψ g) := by
  intro x x' h
  simp only [neatMap_def, Prod.mk.injEq] at h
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
    have h2 : p.2 = p'.2 := (homeomorphNormalIioOpens 1).injective <| Subtype.ext <| by
      rw [coe_homeomorphNormalIioOpens, coe_homeomorphNormalIioOpens, hρ]
    rw [Prod.ext (hψi hA) h2]
  · exact hgi (smul_right_injective W (sub_ne_zero.2 (Ne.symm hb)) hG)

section Boundary

variable [T2Space M] [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)]

/-- The boundary part is `C^k` when `ψ` is, for a compact boundary and Hausdorff `M`. -/
theorem contMDiff_neatBoundaryPart (hk : k ≤ ∞) {ψ : ↥B → V}
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, V) k ψ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, V) k (c.neatBoundaryPart ψ) := by
  refine ContMDiff.of_comp_subtypeVal_of_eqOn_compl (U := c.opensRange)
    (c.isClosed_image_depth_le (t := 1 / 4) (by norm_num))
    (image_subset_iff.2 fun p _ ↦ c.apply_mem_opensRange p) ?_
    fun _ hx ↦ c.neatBoundaryPart_eq_zero ψ hx
  simp only [neatBoundaryPart_apply_coe]
  exact ((contDiff_neatCutoff.of_le hk).contMDiff.comp c.contMDiff_depth).smul
    (hψ.comp c.contMDiff_retraction)

/-- The neat map is `C^k` when `ψ` and `g` are, for a compact boundary and Hausdorff `M`. -/
theorem contMDiff_neatMap (hk : k ≤ ∞) {ψ : ↥B → V} {g : M → W}
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, V) k ψ) (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, W) k g) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, (V × W) × ℝ) k (c.neatMap ψ g) :=
  ((c.contMDiff_neatBoundaryPart hk hψ).prodMk_space
    ((contMDiff_const.sub ((contDiff_neatCutoff.of_le hk).contMDiff.comp
      (c.contMDiff_globalDepth hk))).smul hg)).prodMk_space (c.contMDiff_globalDepth hk)

open ContinuousLinearMap in
/-- **The common kernel at the collar core.** At `c (y, t)` with `t ≤ 1 / 8`, a tangent vector
killed by the derivatives of both the boundary part and the global depth vanishes, when `ψ` has
injective differential: in collar coordinates these two maps are `(y, t) ↦ ψ y` and
`(y, t) ↦ t`. -/
private theorem eq_zero_of_mvfderiv_eq_zero_of_le (hk : k ≤ ∞) (hk0 : k ≠ 0) {ψ : ↥B → V}
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, V) k ψ) (hψd : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) ψ y))
    {p : ↥B × normalIioOpens 1} (hp : (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 8)
    {v : TangentSpace (𝓡∂ (n + 1)) (c p)}
    (hAv : mvfderiv (𝓡∂ (n + 1)) (c.neatBoundaryPart ψ) (c p) v = 0)
    (hρv : mvfderiv (𝓡∂ (n + 1)) c.globalDepth (c p) v = 0) : v = 0 := by
  have hρ := c.contMDiff_globalDepth hk
  have hA := c.contMDiff_neatBoundaryPart hk hψ
  have hc := c.isLocalDiffeomorph p
  have hcd := hc.mdifferentiableAt hk0
  obtain ⟨w, rfl⟩ : ∃ w, mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c p w = v :=
    ⟨_, hc.mfderiv_mfderivToContinuousLinearEquiv_symm_apply hk0 v⟩
  -- The depth coordinate of `[0, 1)`.
  let τ : normalIioOpens 1 → ℝ := fun s ↦ (s : EuclideanHalfSpace 1).val 0
  have hτ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ τ := contMDiff_val_zero.comp contMDiff_subtypeVal
  have hτs : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ (τ ∘ Prod.snd : ↥B × normalIioOpens 1 → ℝ) :=
    hτ.comp contMDiff_snd
  have hτp : τ p.2 < 1 / 4 := lt_of_le_of_lt hp (by norm_num)
  -- Near `p`, the global depth along the collar is the depth.
  have hρτ : c.globalDepth ∘ c =ᶠ[𝓝 p] τ ∘ Prod.snd := by
    filter_upwards [hτs.continuous.continuousAt.eventually_lt continuousAt_const hτp] with q hq
    exact c.globalDepth_apply_of_le q hq.le
  have hτw : mvfderiv (𝓡∂ 1) τ p.2 w.2 = 0 := by
    rw [← mvfderiv_comp_snd_apply, ← hρτ.mvfderiv_eq,
      mvfderiv_comp p (hρ.mdifferentiableAt hk0) hcd]
    exact hρv
  -- In collar coordinates the boundary part is `(y, t) ↦ neatCutoff t • ψ y`, with weight `1`
  -- at `p` and a weight derivative killed by `w`.
  have hAc : c.neatBoundaryPart ψ ∘ c = fun q ↦ neatCutoff ((τ ∘ Prod.snd) q) • (ψ ∘ Prod.fst) q :=
    funext fun q ↦ c.neatBoundaryPart_apply ψ q
  have hAw := mvfderiv_fun_smul_apply_of_mvfderiv_eq_zero
    (contDiff_neatCutoff.differentiable (by simp) _) (hτs.mdifferentiableAt (by simp))
    ((hψ.comp contMDiff_fst).mdifferentiableAt hk0)
    (show mvfderiv _ (τ ∘ Prod.snd) p w = 0 by rw [mvfderiv_comp_snd_apply]; exact hτw)
  have hβp : neatCutoff ((τ ∘ Prod.snd) p) = 1 := neatCutoff_eq_one_iff.2 hp
  rw [← hAc, mvfderiv_comp p (hA.mdifferentiableAt hk0) hcd, ContinuousLinearMap.comp_apply, hAv,
    hβp, one_smul, mvfderiv_comp_fst_apply] at hAw
  have hw1 := (injective_iff_map_eq_zero _).1 (hψd p.1) _
    ((congrArg (NormedSpace.fromTangentSpace (ψ p.1)).symm hAw.symm).trans (map_zero _))
  have hw2 := (injective_iff_map_eq_zero _).1
    (EuclideanHalfSpace.mvfderiv_val_zero_normalIioOpens_injective p.2) _ hτw
  have hw : w = 0 := Prod.ext hw1 hw2
  rw [hw, map_zero]

open ContinuousLinearMap in
/-- The neat map has injective differential when `ψ` and `g` have, for a compact boundary and
Hausdorff `M`. -/
theorem mfderiv_neatMap_injective (hk : k ≤ ∞) (hk0 : k ≠ 0) {ψ : ↥B → V} {g : M → W}
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, V) k ψ) (hψd : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) ψ y))
    (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, W) k g)
    (hgd : ∀ x, Injective (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, W) g x)) (x : M) :
    Injective (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, (V × W) × ℝ) (c.neatMap ψ g) x) := by
  have hρ := c.contMDiff_globalDepth hk
  have hA := c.contMDiff_neatBoundaryPart hk hψ
  have hβ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k fun z ↦ 1 - neatCutoff (c.globalDepth z) :=
    contMDiff_const.sub ((contDiff_neatCutoff.of_le hk).contMDiff.comp hρ)
  have hG : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, W)
      (fun z ↦ (1 - neatCutoff (c.globalDepth z)) • g z) x :=
    (hβ.smul hg).mdifferentiableAt hk0
  have hΦ : c.neatMap ψ g = fun z ↦
      ((c.neatBoundaryPart ψ z, (1 - neatCutoff (c.globalDepth z)) • g z), c.globalDepth z) :=
    funext (c.neatMap_def ψ g)
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  -- Read the kernel condition componentwise, in the vector-valued derivative.
  have hv' : mvfderiv (𝓡∂ (n + 1)) (c.neatMap ψ g) x v = 0 := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
    exact (congrArg _ hv).trans (map_zero _)
  rw [hΦ, ((hA.mdifferentiableAt hk0).prodMk_space hG).mvfderiv_prodMk_apply
      (hρ.mdifferentiableAt hk0), (hA.mdifferentiableAt hk0).mvfderiv_prodMk_apply hG] at hv'
  simp only [Prod.mk_eq_zero] at hv'
  obtain ⟨⟨hAv, hGv⟩, hρv⟩ := hv'
  -- The weight `1 - β` has derivative killed by `v`, since that of `ρ` is.
  have hGv' : (1 - neatCutoff (c.globalDepth x)) • mvfderiv (𝓡∂ (n + 1)) g x v = 0 :=
    (mvfderiv_fun_smul_apply_of_mvfderiv_eq_zero (φ := fun t ↦ 1 - neatCutoff t)
      ((differentiableAt_const _).sub (contDiff_neatCutoff.differentiable (by simp) _))
      (hρ.mdifferentiableAt hk0) (hg.mdifferentiableAt hk0) hρv).symm.trans hGv
  by_cases hb : neatCutoff (c.globalDepth x) = 1
  · -- In the collar at depth `t ≤ 1 / 8`.
    obtain ⟨p, rfl, hp⟩ := c.exists_apply_eq_of_neatCutoff_globalDepth_eq_one hb
    exact c.eq_zero_of_mvfderiv_eq_zero_of_le hk hk0 hψ hψd hp hAv hρv
  · -- Away from the collar core, `g` is an immersion and its weight `1 - β` is nonzero.
    rw [smul_eq_zero] at hGv'
    refine (injective_iff_map_eq_zero _).1 (hgd x) _ ?_
    rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
      hGv'.resolve_left (sub_ne_zero.2 (Ne.symm hb)), map_zero]

end Boundary

/-- **The neat map is a neat embedding** of a compact manifold, when `ψ` is a `C^k` embedding of
the boundary and `g` a `C^k` embedding of `M`, both with injective differentials. -/
theorem isNeatEmbedding_neatMap [CompactSpace M] (hk : k ≤ ∞) (hk0 : k ≠ 0) {ψ : ↥B → V}
    {g : M → W} (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, V) k ψ) (hψi : Injective ψ)
    (hψd : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) ψ y))
    (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, W) k g) (hgi : Injective g)
    (hgd : ∀ x, Injective (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, W) g x)) :
    c.IsNeatEmbedding (c.neatMap ψ g) :=
  -- `M` is Hausdorff, as it injects continuously into a normed space.
  haveI : T2Space M := T2Space.of_injective_continuous hgi hg.continuous
  { contMDiff := c.contMDiff_neatMap hk hψ hg
    isClosedEmbedding := (c.contMDiff_neatMap hk hψ hg).continuous.isClosedEmbedding
      (c.neatMap_injective hψi hgi)
    mfderiv_injective := c.mfderiv_neatMap_injective hk hk0 hψ hψd hg hgd
    snd_apply _ := rfl
    exists_apply_collar_eq := ⟨1 / 8, by norm_num, fun p hp ↦ by
      rw [c.neatMap_apply_of_le ψ g p hp.le, c.neatMap_boundary]⟩ }

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ (n + 1)) ∞ M]

attribute [local instance] isManifold_boundary in
/-- **Extension of an embedding of the boundary to a neat embedding.** On a compact Hausdorff
smooth manifold with a `C^k` collar, `1 ≤ k ≤ ∞`, a `C^k` embedding `ψ` of the boundary into
`ℝ^d` with injective differential is the restriction to `∂M` of a neat embedding of `M` into
`(ℝ^d × ℝ^m) × ℝ`: the neat embedding is `y ↦ ((ψ y, 0), 0)` on `∂M`. -/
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
/-- **Neat embeddings exist.** A compact Hausdorff smooth manifold with a `C^k` collar,
`1 ≤ k ≤ ∞`, has a neat embedding into `ℝ^N × ℝ`. -/
theorem exists_isNeatEmbedding (hk : k ≤ ∞) (hk0 : k ≠ 0) :
    ∃ (N : ℕ) (Φ : M → EuclideanSpace ℝ (Fin N) × ℝ), c.IsNeatEmbedding Φ := by
  obtain ⟨d, ψ, hψ, hψe, hψd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := ↥B)
  obtain ⟨m, Φ, hΦ, -⟩ := c.exists_isNeatEmbedding_extend hk hk0 (hψ.of_le hk) hψe.injective hψd
  exact ⟨d + m, _, hΦ.map_fst_continuousLinearEquiv EuclideanSpace.finAddEquivProd.symm⟩

end SmoothCollar

end TauCeti
