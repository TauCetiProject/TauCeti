/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Geometry.Manifold.ModelWithCorners.LinearEquiv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The Euclidean product model and product charts

The product model `I.prod J` of a product of manifolds `M × N` lives on `E × E'`, which carries
the sup norm, so it has no inner product even when `E` and `E'` have one. The Euclidean product
model `I.prodWithLp J` (`ModelWithCorners.prodWithLp`) reads the same charts on the Euclidean
product `WithLp 2 (E × E')`: it is `I.prod J` followed by the identification
`E × E' ≃ WithLp 2 (E × E')`, and Mathlib's `ContinuousLinearEquiv.toTransContinuousLinearEquiv`
is the identity diffeomorphism between the two models.

Charts `c` of `M` and `d` of `N` give the chart `c.prodWithLp d` of `M × N` with values in
`WithLp 2 (E × E')` (`OpenPartialHomeomorph.prodWithLp`), smooth with smooth inverse for the
Euclidean product model when `c` and `d` are (`OpenPartialHomeomorph.contMDiffOn_prodWithLp`,
`OpenPartialHomeomorph.contMDiffOn_prodWithLp_symm`). A covector `ζ` at `(x, y)` for this model is
a linear form on `WithLp 2 (E × E')`, with restrictions `ζ ∘ ι₁` to `T_x M` and `ζ ∘ ι₂` to `T_y N`
along the inclusions `ι₁ = WithLp.inlL2 ℝ E E'` and `ι₂ = WithLp.inrL2 ℝ E E'`. Read in the chart
`c.prodWithLp d` through the inner product, `ζ` is the pair of the readings of `ζ ∘ ι₁` in `c` and
of `ζ ∘ ι₂` in `d` (`OpenPartialHomeomorph.toDual_symm_comp_mfderiv_prodWithLp_symm`).

## Main declarations

* `ModelWithCorners.prodWithLp`: the Euclidean product model on `WithLp 2 (E × E')`.
* `OpenPartialHomeomorph.prodWithLp`: the product of two charts, with values in the Euclidean
  product.
* `OpenPartialHomeomorph.contMDiffOn_prodWithLp`,
  `OpenPartialHomeomorph.contMDiffOn_prodWithLp_symm`: the product chart and its inverse are
  smooth for the Euclidean product model.
* `OpenPartialHomeomorph.toDual_symm_comp_mfderiv_prodWithLp_symm`: covectors read in a product
  chart.
* `TauCeti.fstWithLp`, `TauCeti.sndWithLp`: the projections of `M × N`, as smooth maps for the
  Euclidean product model.
* `TauCeti.diagonalWithLp`: the diagonal `x ↦ (x, x)`, as a smooth map into `M × M` with the
  Euclidean product model; its derivative is `v ↦ (v, v)` (`TauCeti.mfderiv_diagonalWithLp_apply`).
-/

public section

noncomputable section

open Set WithLp InnerProductSpace
open scoped ContDiff Manifold

/-- The **Euclidean product model** of `M × N`: the product model `I.prod J`, read on the
Euclidean product `WithLp 2 (E × E')` instead of `E × E'` through the identification
`E × E' ≃ WithLp 2 (E × E')`. Unlike `E × E'`, its model space is an inner product space when `E`
and `E'` are. -/
abbrev ModelWithCorners.prodWithLp {𝕜 E H E' H' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
    (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 E' H') :
    ModelWithCorners 𝕜 (WithLp 2 (E × E')) (ModelProd H H') :=
  (I.prod J).transContinuousLinearEquiv (prodContinuousLinearEquiv 2 𝕜 E E').symm

namespace OpenPartialHomeomorph

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The product `(x, y) ↦ (c x, d y)` of a chart `c` of `M` and a chart `d` of `N`, a chart of
`M × N` with values in the Euclidean product `WithLp 2 (E × E')`. -/
def prodWithLp (c : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N E') :
    OpenPartialHomeomorph (M × N) (WithLp 2 (E × E')) :=
  (c.prod d).transHomeomorph (homeomorphProd 2 E E').symm

variable (c : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N E')

@[simp]
theorem prodWithLp_source : (c.prodWithLp d).source = c.source ×ˢ d.source := by
  simp [prodWithLp]

theorem prodWithLp_target : (c.prodWithLp d).target = ofLp ⁻¹' (c.target ×ˢ d.target) :=
  (rfl)

@[simp]
theorem prodWithLp_apply (q : M × N) : c.prodWithLp d q = toLp 2 (c q.1, d q.2) :=
  (rfl)

@[simp]
theorem prodWithLp_symm_apply (z : WithLp 2 (E × E')) :
    (c.prodWithLp d).symm z = (c.symm z.fst, d.symm z.snd) :=
  (rfl)

/-- The identification `WithLp 2 (E × E') ≃ E × E'` maps the target of `c.prodWithLp d` into the
product of the targets of `c` and `d`. -/
theorem mapsTo_prodWithLp_target :
    MapsTo (prodContinuousLinearEquiv 2 𝕜 E E') (c.prodWithLp d).target
      (c.target ×ˢ d.target) := fun z hz ↦ by
  simpa [prodWithLp_target] using hz

variable {c d} {n : ℕ∞ω}

/-- The product of two `C^n` charts is `C^n` for the Euclidean product model. -/
theorem contMDiffOn_prodWithLp (hc : ContMDiffOn I 𝓘(𝕜, E) n c c.source)
    (hd : ContMDiffOn J 𝓘(𝕜, E') n d d.source) :
    ContMDiffOn (I.prodWithLp J) 𝓘(𝕜, WithLp 2 (E × E')) n (c.prodWithLp d)
      (c.prodWithLp d).source := by
  rw [ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_left, prodWithLp_source]
  have h : ContMDiffOn (I.prod J) 𝓘(𝕜, E × E') n (fun q : M × N ↦ (c q.1, d q.2))
      (c.source ×ˢ d.source) :=
    (hc.comp (contMDiffOn_fst (s := c.source ×ˢ d.source)) fun _ hq ↦ hq.1).prodMk_space
      (hd.comp (contMDiffOn_snd (s := c.source ×ˢ d.source)) fun _ hq ↦ hq.2)
  exact ((prodContinuousLinearEquiv 2 𝕜 E E').symm.contDiff.contMDiff.comp_contMDiffOn h).congr
    fun q _ ↦ by simp

/-- The inverse of the product of two charts with `C^n` inverses is `C^n` for the Euclidean product
model. -/
theorem contMDiffOn_prodWithLp_symm (hcs : ContMDiffOn 𝓘(𝕜, E) I n c.symm c.target)
    (hds : ContMDiffOn 𝓘(𝕜, E') J n d.symm d.target) :
    ContMDiffOn 𝓘(𝕜, WithLp 2 (E × E')) (I.prodWithLp J) n (c.prodWithLp d).symm
      (c.prodWithLp d).target := by
  rw [ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right, prodWithLp_target]
  have h₁ : ContMDiffOn 𝓘(𝕜, WithLp 2 (E × E')) I n (fun z : WithLp 2 (E × E') ↦ c.symm z.fst)
      (ofLp ⁻¹' (c.target ×ˢ d.target)) :=
    hcs.comp (fstL 2 𝕜 E E').contDiff.contMDiff.contMDiffOn fun _ hz ↦ hz.1
  have h₂ : ContMDiffOn 𝓘(𝕜, WithLp 2 (E × E')) J n (fun z : WithLp 2 (E × E') ↦ d.symm z.snd)
      (ofLp ⁻¹' (c.target ×ˢ d.target)) :=
    hds.comp (sndL 2 𝕜 E E').contDiff.contMDiff.contMDiffOn fun _ hz ↦ hz.2
  exact (h₁.prodMk h₂).congr fun z _ ↦ prodWithLp_symm_apply c d z

end General

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {c : OpenPartialHomeomorph M E} {d : OpenPartialHomeomorph N E'}

/-- **Covectors read in a product chart.** In the product `c.prodWithLp d` of two charts with
smooth inverses, a covector `ζ` at `q = (x, y)` for the Euclidean product model is read as the pair
of the readings, in `c` and in `d`, of its restrictions `ζ ∘ ι₁` to `T_x M` and `ζ ∘ ι₂` to
`T_y N`. -/
theorem toDual_symm_comp_mfderiv_prodWithLp_symm [CompleteSpace E] [CompleteSpace E']
    (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
    (hds : ContMDiffOn 𝓘(ℝ, E') J ∞ d.symm d.target) {q : M × N}
    (hq : q ∈ (c.prodWithLp d).source) (ζ : TangentSpace (I.prodWithLp J) q →L[ℝ] ℝ) :
    (toDual ℝ (WithLp 2 (E × E'))).symm (ζ ∘L mfderiv 𝓘(ℝ, WithLp 2 (E × E')) (I.prodWithLp J)
        (c.prodWithLp d).symm (c.prodWithLp d q)) =
      toLp 2
        ((toDual ℝ E).symm ((ζ ∘L inlL2 ℝ E E') ∘L mfderiv 𝓘(ℝ, E) I c.symm (c q.1)),
          (toDual ℝ E').symm ((ζ ∘L inrL2 ℝ E E') ∘L mfderiv 𝓘(ℝ, E') J d.symm (d q.2))) := by
  rw [prodWithLp_source] at hq
  have hc : MDifferentiableAt 𝓘(ℝ, E) I c.symm (c q.1) :=
    (hcs.contMDiffAt (c.open_target.mem_nhds (c.map_source hq.1))).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt 𝓘(ℝ, E') J d.symm (d q.2) :=
    (hds.contMDiffAt (d.open_target.mem_nhds (d.map_source hq.2))).mdifferentiableAt (by simp)
  have hfst : fstL 2 ℝ E E' (c.prodWithLp d q) = c q.1 := by simp
  have hsnd : sndL 2 ℝ E E' (c.prodWithLp d q) = d q.2 := by simp
  -- The inverse chart is `z ↦ (c⁻¹ z.1, d⁻¹ z.2)`; differentiate it componentwise.
  rw [ModelWithCorners.mfderiv_transContinuousLinearEquiv_right,
    show ⇑(c.prodWithLp d).symm = fun z ↦ ((c.symm ∘ fstL 2 ℝ E E') z, (d.symm ∘ sndL 2 ℝ E E') z)
      from funext (prodWithLp_symm_apply c d),
    mfderiv_prodMk ((hfst ▸ hc).comp _ (fstL 2 ℝ E E').mdifferentiableAt)
      ((hsnd ▸ hd).comp _ (sndL 2 ℝ E E').mdifferentiableAt),
    mfderiv_comp _ (hfst ▸ hc) (fstL 2 ℝ E E').mdifferentiableAt,
    mfderiv_comp _ (hsnd ▸ hd) (sndL 2 ℝ E E').mdifferentiableAt,
    ContinuousLinearMap.mfderiv_eq, ContinuousLinearMap.mfderiv_eq, hfst, hsnd]
  -- Both sides apply `ζ` to vectors of `WithLp 2 (E × E')`, the tangent space at every point for
  -- the Euclidean product model; `ζ'` is `ζ` with this domain.
  let ζ' : WithLp 2 (E × E') →L[ℝ] ℝ := ζ
  have key (a : E) (b : E') : ζ' ((prodContinuousLinearEquiv 2 ℝ E E').symm (a, b)) =
      ζ' (inlL2 ℝ E E' a) + ζ' (inrL2 ℝ E E' b) := by
    rw [inlL2_apply, inrL2_apply, ← map_add, prodContinuousLinearEquiv_symm_apply, ← toLp_add,
      Prod.mk_add_mk, add_zero, zero_add]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [toDual_symm_apply, prod_inner_apply, ofLp_toLp, toDual_symm_apply, toDual_symm_apply]
  exact key _ _

end OpenPartialHomeomorph

namespace TauCeti

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M]

/-- The **diagonal** `x ↦ (x, x)` of `M`, as a smooth map into `M × M` with the Euclidean product
model `I.prodWithLp I`: the diagonal embedding `TauCeti.SmoothEmbedding.diagonal`, whose model is
`I.prod I`, followed by the identity of `M × M` from the model `I.prod I` to `I.prodWithLp I`. The
pullback of scalar distributions along it is defined on the readings in the preferred charts of
`I.prodWithLp I`, whose model space is an inner product space when `E` is. -/
@[expose] def diagonalWithLp : C^∞⟮I, M; I.prodWithLp I, M × M⟯ :=
  ⟨fun x ↦ (x, x), ((prodContinuousLinearEquiv 2 𝕜 E E).symm.toTransContinuousLinearEquiv
    (I.prod I) (M × M) (n := ∞)).contMDiff.comp (contMDiff_id.prodMk contMDiff_id)⟩

variable {I M}

@[simp]
theorem diagonalWithLp_apply (x : M) : diagonalWithLp I M x = (x, x) :=
  (rfl)

/-- The derivative of the diagonal `x ↦ (x, x)` sends a tangent vector `v` to `(v, v)`. -/
@[simp]
theorem mfderiv_diagonalWithLp_apply (x : M) (v : TangentSpace I x) :
    mfderiv I (I.prodWithLp I) (diagonalWithLp I M) x v = toLp 2 (v, v) := by
  have hid : MDifferentiableAt I I (id : M → M) x := mdifferentiableAt_id
  -- `Δ` is `x ↦ (id x, id x)` for the model `I.prod I`, read in the Euclidean product model.
  rw [show ⇑(diagonalWithLp I M) = fun y ↦ (id y, id y) from rfl,
    ModelWithCorners.mfderiv_transContinuousLinearEquiv_right, mfderiv_prodMk hid hid, mfderiv_id]
  -- What is left is `(prodContinuousLinearEquiv 2 𝕜 E E).symm (v, v) = toLp 2 (v, v)`. The goal
  -- mixes `TangentSpace I x` with `E`, so it is not type-correct at reducible transparency and
  -- `rw`/`simp` with `ContinuousLinearMap.comp_apply` and `prodContinuousLinearEquiv_symm_apply`
  -- cannot match it; it holds by unfolding.
  rfl

section Projections

variable {𝕜 E H E' H' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (M : Type*)
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] (J : ModelWithCorners 𝕜 E' H') (N : Type*) [TopologicalSpace N]
  [ChartedSpace H' N]

/-- The first projection `M × N → M`, as a smooth map for the Euclidean product model
`I.prodWithLp J` of `M × N`. -/
@[expose] def fstWithLp : C^∞⟮I.prodWithLp J, M × N; I, M⟯ :=
  ⟨Prod.fst, (prodContinuousLinearEquiv 2 𝕜 E E').symm.contMDiff_transContinuousLinearEquiv_left.2
    contMDiff_fst⟩

/-- The second projection `M × N → N`, as a smooth map for the Euclidean product model
`I.prodWithLp J` of `M × N`. -/
@[expose] def sndWithLp : C^∞⟮I.prodWithLp J, M × N; J, N⟯ :=
  ⟨Prod.snd, (prodContinuousLinearEquiv 2 𝕜 E E').symm.contMDiff_transContinuousLinearEquiv_left.2
    contMDiff_snd⟩

variable {I M J N}

@[simp]
theorem fstWithLp_apply (p : M × N) : fstWithLp I M J N p = p.1 :=
  (rfl)

@[simp]
theorem sndWithLp_apply (p : M × N) : sndWithLp I M J N p = p.2 :=
  (rfl)

end Projections

end TauCeti
