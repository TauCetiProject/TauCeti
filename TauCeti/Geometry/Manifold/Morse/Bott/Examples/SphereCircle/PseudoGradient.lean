/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereCircle.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.PseudoGradient.Descent
public import TauCeti.Geometry.Manifold.Morse.Bott.PseudoGradient.Prod
public import TauCeti.Geometry.Manifold.Morse.Bott.PseudoGradient.Smul
public import TauCeti.Geometry.Manifold.Morse.Bott.Transversality
import TauCeti.Geometry.Manifold.Morse.Bott.Lemma
public import TauCeti.Geometry.Manifold.IsManifold.Prod
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Prod.Gradient
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Riemannian
import TauCeti.Geometry.Manifold.Morse.Sphere.StandardMetric
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

/-!
# Adapted pseudo-gradients of `z + ε cos θ` on a mapping torus of `S² × S¹`

Let `E` be a three-dimensional real inner product space with unit sphere `S²`, `u` a unit vector,
`v` a vector orthogonal to `u`, `S¹` the unit circle of `ℂ` and `ε > 0`. The function
`h (p, w) = ⟪p, u⟫ + ε Re w` on `S² × S¹` (`TauCeti.sphereCircleHeight u ε`) is invariant under
`τ (p, w) = (ρ p, conj w)`, with `ρ` the reflection across `v^⊥`, and induces the Morse–Bott
function `f [t, p, w] = ⟪p, u⟫ + ε Re w` (`TauCeti.sphereCircleTorusHeight`) on the oriented
mapping torus `X` of `τ`, with the four critical circles `(N, 0)`, `(N, π)`, `(S, 0)` and `(S, π)`
(`TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereCircle.Basic`). This file treats the metric
`dt² + g₂ + g₁` built from metrics on the two factors which are invariant under `τ` and standard in
Morse coordinates near the critical points: the negative gradient of `f` is a pseudo-gradient
adapted to `f` in the Morse–Bott sense (`TauCeti.IsBottAdaptedPseudoGradient`), that is, linear in
Morse–Bott charts near the critical circles, the unstable manifold of the circle `(N, π)` stays at
`θ = π`, and the unstable and stable manifolds of distinct critical circles meet transversally, the
hypothesis under which `TauCeti.Geometry.Manifold.Morse.Bott.Transversality` makes the trajectory
spaces between critical circles embedded submanifolds.

* **Descended pseudo-gradients.** Let `X₂` be a pseudo-gradient on `S²` adapted to `⟪·, u⟫` and
  `X₁` one on `S¹` adapted to `Re w`, in the Morse–Bott sense. The field `(0, X₂, X₁)` on the cover
  `ℝ × S² × S¹` is adapted to the pullback `h ∘ snd` of `f`: `X₁` is adapted to `ε Re w`
  (`TauCeti.IsBottAdaptedPseudoGradient.smul`), the product field `(X₂, X₁)` to the separated sum
  `h` (`TauCeti.IsBottAdaptedPseudoGradient.prod`), and `(0, X₂, X₁)` to `h ∘ snd`
  (`TauCeti.IsBottAdaptedPseudoGradient.comp_snd`). The quotient map `ℝ × S² × S¹ → X` is a
  surjective local diffeomorphism, so a field on `X` related to `(0, X₂, X₁)` is adapted to `f`
  (`TauCeti.isBottAdaptedPseudoGradient_sphereCircleTorusHeight`, by
  `TauCeti.IsBottAdaptedPseudoGradient.descend`). Its Morse–Bott charts are those of the product
  of the Morse charts of `⟪·, u⟫` and `ε Re w`, times the coordinate `t` along the critical circles.
* **`θ = π`.** The function `[t, p, w] ↦ Re w` does not increase along such a field, since it does
  not increase along `X₁`, and it is minimal at `w = -1`. So a trajectory coming from a point
  `[t, p, -1]` keeps `w = -1`: the unstable set of `[t, p, -1]` lies in `θ = π`
  (`TauCeti.exists_mk_neg_one_eq_of_mem_unstableSet_sphereCircleTorusHeight`). In particular the
  unstable manifold of the critical circle `C = (N, π)` of the points `[t, u, -1]` lies in `θ = π`.
* **Transversality.** Similarly `[t, p, w] ↦ ⟪p, u⟫` does not increase along such a field, so a
  trajectory from `[t, (p, w)]` to `[t', (p', w')]` has `⟪p', u⟫ ≤ ⟪p, u⟫` and `Re w' ≤ Re w`
  (`TauCeti.sphereHeight_le_and_sphereHeight_le_of_mem_unstableSet_of_mem_stableSet`). Of two
  distinct critical circles `C` and `D`, either `C` is the maximum circle `(N, 0)`, whose unstable
  manifold has the full dimension `4` since the Morse index of `-f` vanishes there, or `D` is the
  minimum circle `(S, π)`, whose stable manifold has the full dimension `4`, or there is no
  trajectory from `C` to `D` at all. In each case the unstable manifold of `C` and the stable
  manifold of `D` meet transversally
  (`TauCeti.span_mtangentConeAt_sup_eq_top_sphereCircleTorusHeight`). In particular there is no
  trajectory from `(N, π)` to `(S, 0)`, although their Morse indices `2` and `1` leave room for a
  trajectory space of dimension `2 - 1 + 1 - 1 = 1`: the field is a product field, which a generic
  pseudo-gradient is not.
* **The metric.** If `g₂` is a metric on `S²` whose negative gradient of `⟪·, u⟫` is adapted, and
  `g₁` one on `S¹` whose negative gradient of `ε Re w` is adapted to `Re w`, then for a metric on
  `X` for which the quotient map is a local isometry from `dt² + g₂ + g₁`, the negative gradient of
  `f` is the image of `(0, -grad ⟪·, u⟫, -grad (ε Re w))`
  (`TauCeti.SmoothMappingTorus.mfderiv_uncurry_mk_mgradient`), so it is adapted to `f`
  (`TauCeti.isBottAdaptedPseudoGradient_neg_mgradient_sphereCircleTorusHeight`) and its unstable
  sets of points at `θ = π` stay at `θ = π`
  (`TauCeti.exists_mk_neg_one_eq_of_mem_unstableSet_neg_mgradient_sphereCircleTorusHeight`).
* **Existence.** Such metrics exist
  (`TauCeti.exists_contMDiffRiemannianMetric_isBottAdaptedPseudoGradient_sphereCircleTorusHeight`).
  Take for `g₂` a metric invariant under the linear isometries fixing `u`, among them the rotations
  about the axis `ℝ u` and the reflection `ρ`, and Euclidean in Morse charts of `⟪·, u⟫` near the
  poles
  (`TauCeti.exists_invariant_contMDiffRiemannianMetric_isAdaptedPseudoGradient_sphereHeight`),
  and for `g₁` the multiple `ε g₀` of such a metric `g₀` on `S¹` for `Re w`, invariant under
  conjugation. The negative gradient of `ε Re w` for `ε g₀` is that of `Re w` for `g₀`, which is
  adapted. Then `τ` is an isometry of `g₂ + ε g₀`, so `dt² + g₂ + ε g₀` descends to `X`
  (`TauCeti.SmoothMappingTorus.productMetric`).

The Morse–Bott API is stated for manifolds modelled on a normed space `F` with the model `𝓘(ℝ, F)`.
The mapping torus is charted on Mathlib's product model `𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))`, with
values in `ModelProd ℝ (ModelProd ℝ² ℝ¹)`; the same charts, with values in `ℝ × (ℝ² × ℝ¹)`, make
it a manifold for the model `𝓘(ℝ, ℝ × (ℝ² × ℝ¹))` (`TauCeti.sphereCircleTorusChartedSpace` and
`TauCeti.isManifold_sphereCircleTorusChartedSpace`, local instances here), and likewise for the
cover `ℝ × S² × S¹` (`TauCeti.chartedSpaceProd`).

## Main results

* `TauCeti.isBottAdaptedPseudoGradient_sphereCircleTorusHeight`: a field on `X` related to
  `(0, X₂, X₁)` is adapted to `f` in the Morse–Bott sense.
* `TauCeti.exists_mk_neg_one_eq_of_mem_unstableSet_sphereCircleTorusHeight`: for such a field,
  the unstable set of a point `[t, p, -1]` lies in `θ = π`.
* `TauCeti.sphereHeight_le_and_sphereHeight_le_of_mem_unstableSet_of_mem_stableSet`: its
  trajectories descend in both factors.
* `TauCeti.span_mtangentConeAt_sup_eq_top_sphereCircleTorusHeight`: the unstable and stable
  manifolds of distinct critical circles meet transversally.
* `TauCeti.isBottAdaptedPseudoGradient_neg_mgradient_sphereCircleTorusHeight`,
  `TauCeti.exists_mk_neg_one_eq_of_mem_unstableSet_neg_mgradient_sphereCircleTorusHeight`,
  `TauCeti.span_mtangentConeAt_sup_eq_top_neg_mgradient_sphereCircleTorusHeight`: the negative
  gradient of `f` for `dt² + g₂ + g₁` has these properties.
* `TauCeti.exists_contMDiffRiemannianMetric_isBottAdaptedPseudoGradient_sphereCircleTorusHeight`:
  such a metric exists, descended from `dt² + g₂ + ε g₀` with `g₂` and `g₀` invariant under the
  linear isometries fixing `u` and `1` and with adapted negative gradients of the heights.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (orientations of Morse–Bott trajectory spaces).
-/

public section

noncomputable section

open Bundle Filter Function Metric Module Set Topology
open scoped Manifold ContDiff RealInnerProductSpace TauCeti

namespace TauCeti

open _root_.TauCeti.Manifold

attribute [local instance] finrank_real_complex_fact'

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "𝓜" => ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod (𝓡 2) (𝓡 1))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2 + 1)]
  {v : E} {u : sphere (0 : E) 1} {ε : ℝ}

/-- A space of dimension `2 + 1` is finite-dimensional, so its unit sphere is compact. -/
local instance instFiniteDimensionalSphereCirclePseudoGradient : FiniteDimensional ℝ E :=
  .of_fact_finrank_eq_succ 2

attribute [local instance] sphereCircleTorusChartedSpace isManifold_sphereCircleTorusChartedSpace
attribute [local instance low] chartedSpaceProd
attribute [local instance] isManifold_chartedSpaceProd

/-! ### Descended pseudo-gradients -/

variable {X₂ : (p : sphere (0 : E) 1) → TangentSpace (𝓡 2) p}
  {X₁ : (w : sphere (0 : ℂ) 1) → TangentSpace (𝓡 1) w}
  {X : (z : SmoothMappingTorus (sphereCircleReflection v)) → TangentSpace 𝓜 z}

/-- **Descended pseudo-gradients are adapted in the Morse–Bott sense.** Let `X₂` be a
pseudo-gradient on `S²` adapted to the height `⟪·, u⟫` and `X₁` one on `S¹` adapted to the height
`Re w`, both in the Morse–Bott sense, and let `X` be a vector field on the mapping torus of `τ`
which the quotient map `ℝ × S² × S¹ → X` relates to the field `(0, X₂, X₁)`. Then `X` is adapted to
`f [t, p, w] = ⟪p, u⟫ + ε Re w` in the Morse–Bott sense, for every `ε > 0`. -/
theorem isBottAdaptedPseudoGradient_sphereCircleTorusHeight (huv : ⟪v, (u : E)⟫ = 0) (hε : 0 < ε)
    (h₂ : IsBottAdaptedPseudoGradient (sphereHeight u) X₂)
    (h₁ : IsBottAdaptedPseudoGradient (sphereHeight (1 : sphere (0 : ℂ) 1)) X₁)
    (hX : ∀ z, mfderiv 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) z
      (prodVectorField 0 (prodVectorField X₂ X₁) z) =
        X (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v)) z)) :
    IsBottAdaptedPseudoGradient (sphereCircleTorusHeight huv ε) X := by
  -- The field `(0, X₂, X₁)` on the cover is adapted to the pullback of `f`.
  have hf : sphereCircleTorusHeight huv ε ∘ uncurry (SmoothMappingTorus.mk _) =
      (sphereHeight u ∘ Prod.fst + (ε • sphereHeight (1 : sphere (0 : ℂ) 1)) ∘ Prod.snd) ∘
        Prod.snd := by
    rw [sphereCircleTorusHeight_eq_liftOfInvariant,
      SmoothMappingTorus.liftOfInvariant_comp_uncurry_mk, sphereCircleHeight_eq_add]
  have hY := ((congrArg (IsBottAdaptedPseudoGradient · _) hf).mpr
    ((h₂.prod (h₁.smul hε)).comp_snd (E := ℝ) (M := ℝ)))
  have hp : IsLocalDiffeomorph 𝓘(ℝ, ℝ × (E₂ × E₁)) 𝓘(ℝ, ℝ × (E₂ × E₁)) ∞
      (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) := by
    have h := SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk (n := ∞) (sphereCircleReflection v)
    rw [modelWithCornersSelf_real_prod_euclideanSpace_prod]
    exact h
  refine hY.descend hp (SmoothMappingTorus.uncurry_mk_surjective _) fun z ↦ ?_
  rw [modelWithCornersSelf_real_prod_euclideanSpace_prod, ← hX z]
  congr 1
  -- The two product fields differ only in the charts of the product used to state them.
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [prodVectorField_fst, prodVectorField_snd]
  · exact prodVectorField_fst _ _ z
  · exact (congrArg Prod.fst (prodVectorField_snd _ _ z)).trans (prodVectorField_fst _ _ z.2)
  · exact (congrArg Prod.snd (prodVectorField_snd _ _ z)).trans (prodVectorField_snd _ _ z.2)

/-! ### Functions which do not increase along the trajectories -/

/-- **A function which does not increase along `(X₂, X₁)` does not increase along a descended
field.** Let `g` be a function on `S² × S¹` invariant under `τ` with `dg (X₂, X₁) ≤ 0`. If `X` is
related to `(0, X₂, X₁)`, the function `[t, x] ↦ g x` it induces on the mapping torus does not
increase along `X`. -/
private theorem mvfderiv_liftOfInvariant_apply_nonpos
    {g : sphere (0 : E) 1 × sphere (0 : ℂ) 1 → ℝ} (hg : ∀ x, g (sphereCircleReflection v x) = g x)
    (hgX : ∀ x, mvfderiv ((𝓡 2).prod (𝓡 1)) g x (prodVectorField X₂ X₁ x) ≤ 0)
    (hX : ∀ z, mfderiv 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) z
      (prodVectorField 0 (prodVectorField X₂ X₁) z) =
        X (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v)) z))
    (z : SmoothMappingTorus (sphereCircleReflection v)) :
    mvfderiv 𝓜 (SmoothMappingTorus.liftOfInvariant _ g hg) z (X z) ≤ 0 := by
  obtain ⟨y, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective (sphereCircleReflection v) z
  have hd := (SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk (n := ∞)
    (sphereCircleReflection v) y).mvfderiv_comp (by simp)
    (SmoothMappingTorus.liftOfInvariant _ g hg)
  rw [← hX y, ← ContinuousLinearMap.comp_apply, ← hd,
    SmoothMappingTorus.liftOfInvariant_comp_uncurry_mk, mvfderiv_comp_snd_apply,
    prodVectorField_snd]
  exact hgX y.2

/-- Under the hypotheses of `mvfderiv_liftOfInvariant_apply_nonpos`, for `g` of class `C¹`, the
function induced by `g` is antitone along the trajectories of `X`. -/
private theorem antitone_liftOfInvariant_flow
    {g : sphere (0 : E) 1 × sphere (0 : ℂ) 1 → ℝ} (hg : ∀ x, g (sphereCircleReflection v x) = g x)
    (hgc : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ) 1 g)
    (hgX : ∀ x, mvfderiv ((𝓡 2).prod (𝓡 1)) g x (prodVectorField X₂ X₁ x) ≤ 0)
    (hX : ∀ z, mfderiv 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) z
      (prodVectorField 0 (prodVectorField X₂ X₁) z) =
        X (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v)) z))
    {F : SmoothMappingTorus (sphereCircleReflection v) → ℝ} (hXb : IsBottAdaptedPseudoGradient F X)
    (z : SmoothMappingTorus (sphereCircleReflection v)) :
    Antitone (SmoothMappingTorus.liftOfInvariant _ g hg ∘ fun σ ↦ hXb.flow σ z) := by
  have hG : ContMDiff 𝓜 𝓘(ℝ) 1 (SmoothMappingTorus.liftOfInvariant _ g hg) :=
    SmoothMappingTorus.contMDiff_liftOfInvariant _ (by simp) _ hgc
  refine (hXb.isMIntegralCurve_flow z).antitone_comp (fun σ ↦ ?_) fun σ ↦ ?_
  · rw [modelWithCornersSelf_real_prod_euclideanSpace_prod]
    exact hG.mdifferentiableAt one_ne_zero
  · have h := mvfderiv_liftOfInvariant_apply_nonpos hg hgX hX (hXb.flow σ z)
    rw [modelWithCornersSelf_real_prod_euclideanSpace_prod]
    exact h

/-- Under the hypotheses of `antitone_liftOfInvariant_flow`, if a trajectory of `X` comes from
`[t, a]` and goes to `[t', b]`, then `g b ≤ g a`. -/
private theorem le_of_mem_unstableSet_of_mem_stableSet
    {g : sphere (0 : E) 1 × sphere (0 : ℂ) 1 → ℝ} (hg : ∀ x, g (sphereCircleReflection v x) = g x)
    (hgc : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ) 1 g)
    (hgX : ∀ x, mvfderiv ((𝓡 2).prod (𝓡 1)) g x (prodVectorField X₂ X₁ x) ≤ 0)
    (hX : ∀ z, mfderiv 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) z
      (prodVectorField 0 (prodVectorField X₂ X₁) z) =
        X (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v)) z))
    {F : SmoothMappingTorus (sphereCircleReflection v) → ℝ} (hXb : IsBottAdaptedPseudoGradient F X)
    {t t' : ℝ} {a b : sphere (0 : E) 1 × sphere (0 : ℂ) 1}
    {z : SmoothMappingTorus (sphereCircleReflection v)}
    (hza : z ∈ hXb.flow.unstableSet (SmoothMappingTorus.mk _ t a))
    (hzb : z ∈ hXb.flow.stableSet (SmoothMappingTorus.mk _ t' b)) :
    g b ≤ g a := by
  have hanti := antitone_liftOfInvariant_flow hg hgc hgX hX hXb z
  have hG := SmoothMappingTorus.continuous_liftOfInvariant _ hg hgc.continuous
  have hb := Flow.le_of_mem_stableSet_of_antitone hzb hG.continuousAt hanti
  have ha := Flow.le_of_mem_unstableSet_of_antitone hza hG.continuousAt hanti
  simpa only [SmoothMappingTorus.liftOfInvariant_mk] using hb.trans ha

/-- The circle height `Re w` does not increase along `(X₂, X₁)` when `X₁` is adapted to it. -/
private theorem mvfderiv_sphereHeight_one_snd_apply_nonpos
    (h₁ : IsBottAdaptedPseudoGradient (sphereHeight (1 : sphere (0 : ℂ) 1)) X₁)
    (x : sphere (0 : E) 1 × sphere (0 : ℂ) 1) :
    mvfderiv ((𝓡 2).prod (𝓡 1)) (sphereHeight (1 : sphere (0 : ℂ) 1) ∘ Prod.snd) x
      (prodVectorField X₂ X₁ x) ≤ 0 := by
  rw [mvfderiv_comp_snd_apply]
  have e : (prodVectorField X₂ X₁ x).2 = X₁ x.2 := prodVectorField_snd _ _ _
  rw [e]
  exact h₁.mvfderiv_apply_nonpos _

/-- The sphere height `⟪p, u⟫` does not increase along `(X₂, X₁)` when `X₂` is adapted to it. -/
private theorem mvfderiv_sphereHeight_fst_apply_nonpos
    (h₂ : IsBottAdaptedPseudoGradient (sphereHeight u) X₂)
    (x : sphere (0 : E) 1 × sphere (0 : ℂ) 1) :
    mvfderiv ((𝓡 2).prod (𝓡 1)) (sphereHeight u ∘ Prod.fst) x (prodVectorField X₂ X₁ x) ≤ 0 := by
  rw [mvfderiv_comp_fst_apply]
  have e : (prodVectorField X₂ X₁ x).1 = X₂ x.1 := prodVectorField_fst _ _ _
  rw [e]
  exact h₂.mvfderiv_apply_nonpos _

/-- **A trajectory descends in both factors.** Let `X` be a pseudo-gradient on the mapping torus of
`τ`, adapted to `f [t, p, w] = ⟪p, u⟫ + ε Re w` in the Morse–Bott sense, which is related to
`(0, X₂, X₁)` for pseudo-gradients `X₂` on `S²` adapted to `⟪·, u⟫` and `X₁` on `S¹` adapted to
`Re w`. If a trajectory of `X` comes from `[t, (p, w)]` and goes to `[t', (p', w')]`, then
`⟪p', u⟫ ≤ ⟪p, u⟫` and `Re w' ≤ Re w`. -/
theorem sphereHeight_le_and_sphereHeight_le_of_mem_unstableSet_of_mem_stableSet
    (huv : ⟪v, (u : E)⟫ = 0)
    (h₂ : IsBottAdaptedPseudoGradient (sphereHeight u) X₂)
    (h₁ : IsBottAdaptedPseudoGradient (sphereHeight (1 : sphere (0 : ℂ) 1)) X₁)
    (hX : ∀ z, mfderiv 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) z
      (prodVectorField 0 (prodVectorField X₂ X₁) z) =
        X (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v)) z))
    (hXb : IsBottAdaptedPseudoGradient (sphereCircleTorusHeight huv ε) X) {t t' : ℝ}
    {a b : sphere (0 : E) 1 × sphere (0 : ℂ) 1} {z : SmoothMappingTorus (sphereCircleReflection v)}
    (hza : z ∈ hXb.flow.unstableSet (SmoothMappingTorus.mk _ t a))
    (hzb : z ∈ hXb.flow.stableSet (SmoothMappingTorus.mk _ t' b)) :
    sphereHeight u b.1 ≤ sphereHeight u a.1 ∧
      sphereHeight (1 : sphere (0 : ℂ) 1) b.2 ≤ sphereHeight 1 a.2 :=
  ⟨le_of_mem_unstableSet_of_mem_stableSet (sphereHeight_fst_sphereCircleReflection huv)
      ((contMDiff_sphereHeight u).comp contMDiff_fst) (mvfderiv_sphereHeight_fst_apply_nonpos h₂)
      hX hXb hza hzb,
    le_of_mem_unstableSet_of_mem_stableSet sphereHeight_one_snd_sphereCircleReflection
      ((contMDiff_sphereHeight 1).comp contMDiff_snd)
      (mvfderiv_sphereHeight_one_snd_apply_nonpos h₁) hX hXb hza hzb⟩

/-! ### The circle coordinate along the trajectories -/

/-- **The unstable manifold of a point with `θ = π` stays at `θ = π`.** Let `X` be a pseudo-gradient
on the mapping torus of `τ`, adapted to `f [t, p, w] = ⟪p, u⟫ + ε Re w` in the Morse–Bott sense,
which is related to `(0, X₂, X₁)` for a pseudo-gradient `X₁` on `S¹` adapted to `Re w`. Every point
of the unstable set of a point `[t, p, -1]` is of the form `[t', p', -1]`: along the trajectories
`Re w` does not increase, and it is minimal at `w = -1`. In particular the unstable manifold of the
critical circle `C = (N, π)` of the points `[t, u, -1]` lies in `θ = π`. -/
theorem exists_mk_neg_one_eq_of_mem_unstableSet_sphereCircleTorusHeight
    (huv : ⟪v, (u : E)⟫ = 0)
    (h₁ : IsBottAdaptedPseudoGradient (sphereHeight (1 : sphere (0 : ℂ) 1)) X₁)
    (hX : ∀ z, mfderiv 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) z
      (prodVectorField 0 (prodVectorField X₂ X₁) z) =
        X (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v)) z))
    (hXb : IsBottAdaptedPseudoGradient (sphereCircleTorusHeight huv ε) X) {t : ℝ}
    {p : sphere (0 : E) 1} {z : SmoothMappingTorus (sphereCircleReflection v)}
    (hz : z ∈ hXb.flow.unstableSet (SmoothMappingTorus.mk _ t (p, -1))) :
    ∃ (t' : ℝ) (p' : sphere (0 : E) 1), SmoothMappingTorus.mk _ t' (p', -1) = z := by
  set G := SmoothMappingTorus.liftOfInvariant (sphereCircleReflection v) _
    (sphereHeight_one_snd_sphereCircleReflection (v := v))
  have hG : ContMDiff 𝓜 𝓘(ℝ) ∞ G :=
    SmoothMappingTorus.contMDiff_liftOfInvariant _ (by simp) _
      ((contMDiff_sphereHeight (n := 1) (1 : sphere (0 : ℂ) 1)).comp contMDiff_snd)
  -- `Re w` does not increase along the trajectory of `z`.
  have hanti : Antitone (G ∘ fun σ ↦ hXb.flow σ z) :=
    antitone_liftOfInvariant_flow _ ((contMDiff_sphereHeight 1).comp contMDiff_snd)
      (mvfderiv_sphereHeight_one_snd_apply_nonpos h₁) hX hXb z
  -- So its value at `z` is at most its value `-1` at `[t, p, -1]`.
  have hle : G z ≤ G (SmoothMappingTorus.mk _ t (p, -1)) :=
    Flow.le_of_mem_unstableSet_of_antitone hz hG.continuous.continuousAt hanti
  obtain ⟨⟨t', p', w⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective _ z
  simp only [G, uncurry_apply_pair, SmoothMappingTorus.liftOfInvariant_mk, comp_apply] at hle
  rw [show sphereHeight (1 : sphere (0 : ℂ) 1) (-1) = -1 from sphereHeight_neg_self 1] at hle
  have hw : w = -1 := sphereHeight_eq_neg_one_iff.1 (hle.antisymm (neg_one_le_sphereHeight _ _))
  exact ⟨t', p', by rw [hw, uncurry_apply_pair]⟩

/-! ### Transversality of the unstable and stable manifolds -/

/-- The function `f` is constant on each critical circle `t ↦ [t, x]`, with the value of
`(p, w) ↦ ⟪p, u⟫ + ε Re w` at `x`. -/
private theorem sphereCircleTorusHeight_eq_of_mem_range (huv : ⟪v, (u : E)⟫ = 0) (hε : ε ≠ 0)
    (x : criticalPoints ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε))
    {p : SmoothMappingTorus (sphereCircleReflection v)}
    (hp : p ∈ range (sphereCircleCriticalCircle huv hε x)) :
    sphereCircleTorusHeight huv ε p = sphereCircleHeight u ε x := by
  obtain ⟨s, rfl⟩ := hp
  induction s using QuotientAddGroup.induction_on with | H t => ?_
  rw [sphereCircleCriticalCircle_coe, sphereCircleTorusHeight_mk]

/-- Every critical point of `f` close enough to a critical circle lies on it. -/
private theorem eventually_mem_range_sphereCircleCriticalCircle (huv : ⟪v, (u : E)⟫ = 0)
    (hε : ε ≠ 0) (x : criticalPoints ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε))
    {p : SmoothMappingTorus (sphereCircleReflection v)}
    (hp : p ∈ range (sphereCircleCriticalCircle huv hε x)) :
    ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, ℝ × (E₂ × E₁)) 𝓘(ℝ) (sphereCircleTorusHeight huv ε) q = 0 →
      q ∈ range (sphereCircleCriticalCircle huv hε x) := by
  obtain ⟨s, rfl⟩ := hp
  have hi := (isMorseBottFamily_sphereCircleTorusHeight huv hε).isNondegenerateCriticalSubmanifold x
  filter_upwards [hi.eventually_mem_range_of_mem_criticalPoints (by simp) s] with q hq hd
  rw [modelWithCornersSelf_real_prod_euclideanSpace_prod] at hd
  exact hq (mem_criticalPoints_iff_mfderiv_eq_zero.2 hd)

/-- The Morse index of `-f` along the maximum circle `(N, 0)` is `0`: the index `3` of `f` there,
the index of `-f` and the dimension `1` of the circle add up to the dimension `4` of the mapping
torus. -/
private theorem manifoldMorseIndex_neg_sphereCircleTorusHeight_eq_zero (huv : ⟪v, (u : E)⟫ = 0)
    (hε : 0 < ε) {x : criticalPoints ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε)}
    (hx : (x : sphere (0 : E) 1 × sphere (0 : ℂ) 1) = (u, 1)) (s : AddCircle ((1 : ℕ) : ℝ)) :
    manifoldMorseIndex 𝓘(ℝ, ℝ × (E₂ × E₁)) (-sphereCircleTorusHeight huv ε)
      (sphereCircleCriticalCircle huv hε.ne' x s) = 0 := by
  have hi :=
    (isMorseBottFamily_sphereCircleTorusHeight huv hε.ne').isNondegenerateCriticalSubmanifold x
  have hsum := hi.manifoldMorseIndex_add_manifoldMorseIndex_neg_add_finrank (by simp) s
  have hidx : manifoldMorseIndex 𝓜 (sphereCircleTorusHeight huv ε)
      (sphereCircleCriticalCircle huv hε.ne' x s) = 3 := by
    induction s using QuotientAddGroup.induction_on with | H t => ?_
    rw [sphereCircleCriticalCircle_coe, hx]
    exact manifoldMorseIndex_sphereCircleTorusHeight_self_one huv hε t
  rw [hidx, Module.finrank_self, Module.finrank_prod, Module.finrank_prod,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Module.finrank_self] at hsum
  rw [modelWithCornersSelf_real_prod_euclideanSpace_prod]
  omega

/-- The Morse index of `f` along the minimum circle `(S, π)` is `0`. -/
private theorem manifoldMorseIndex_sphereCircleTorusHeight_eq_zero (huv : ⟪v, (u : E)⟫ = 0)
    (hε : 0 < ε) {x : criticalPoints ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε)}
    (hx : (x : sphere (0 : E) 1 × sphere (0 : ℂ) 1) = (-u, -1)) (s : AddCircle ((1 : ℕ) : ℝ)) :
    manifoldMorseIndex 𝓘(ℝ, ℝ × (E₂ × E₁)) (sphereCircleTorusHeight huv ε)
      (sphereCircleCriticalCircle huv hε.ne' x s) = 0 := by
  induction s using QuotientAddGroup.induction_on with | H t => ?_
  rw [sphereCircleCriticalCircle_coe, hx, modelWithCornersSelf_real_prod_euclideanSpace_prod]
  exact manifoldMorseIndex_sphereCircleTorusHeight_neg_self_neg_one huv hε t

omit [Fact (finrank ℝ E = 2 + 1)] in
/-- Among the four critical points `(±u, ±1)` of `(p, w) ↦ ⟪p, u⟫ + ε Re w`, if `b` lies below `a`
in both heights, then `a = b`, or `a` is the maximum `(u, 1)`, or `b` is the minimum `(-u, -1)`. -/
private theorem eq_or_eq_or_eq_of_sphereHeight_le {a b : sphere (0 : E) 1 × sphere (0 : ℂ) 1}
    (ha : (a.1 = u ∨ a.1 = -u) ∧ (a.2 = 1 ∨ a.2 = -1))
    (hb : (b.1 = u ∨ b.1 = -u) ∧ (b.2 = 1 ∨ b.2 = -1))
    (h₁ : sphereHeight u b.1 ≤ sphereHeight u a.1)
    (h₂ : sphereHeight (1 : sphere (0 : ℂ) 1) b.2 ≤ sphereHeight 1 a.2) :
    a = b ∨ a = (u, 1) ∨ b = (-u, -1) := by
  obtain ⟨p, w⟩ := a
  obtain ⟨q, w'⟩ := b
  obtain ⟨hp | hp, hw | hw⟩ := ha <;> obtain ⟨hq | hq, hw' | hw'⟩ := hb <;>
    simp only at hp hw hq hw' h₁ h₂ <;>
    first
    | (left; rw [hp, hw, hq, hw']; done)
    | (right; left; rw [hp, hw]; done)
    | (right; right; rw [hq, hw']; done)
    | (exfalso
       simp only [hp, hw, hq, hw', sphereHeight_self, sphereHeight_neg_self] at h₁ h₂
       linarith)

/-- **The critical circles meet transversally.** Let `X` be a pseudo-gradient on the mapping torus
of `τ`, adapted to `f [t, p, w] = ⟪p, u⟫ + ε Re w` in the Morse–Bott sense, which is related to
`(0, X₂, X₁)` for pseudo-gradients `X₂` on `S²` adapted to `⟪·, u⟫` and `X₁` on `S¹` adapted to
`Re w`, in the Morse–Bott sense. Then for any two distinct critical circles `C` and `D` of `f`, the
unstable manifold of `C` and the stable manifold of `D` meet transversally: at each of their common
points their tangent spaces span the tangent space of the mapping torus. -/
theorem span_mtangentConeAt_sup_eq_top_sphereCircleTorusHeight (huv : ⟪v, (u : E)⟫ = 0)
    (hε : 0 < ε)
    (h₂ : IsBottAdaptedPseudoGradient (sphereHeight u) X₂)
    (h₁ : IsBottAdaptedPseudoGradient (sphereHeight (1 : sphere (0 : ℂ) 1)) X₁)
    (hX : ∀ z, mfderiv 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) z
      (prodVectorField 0 (prodVectorField X₂ X₁) z) =
        X (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v)) z))
    (hXb : IsBottAdaptedPseudoGradient (sphereCircleTorusHeight huv ε) X)
    {x y : criticalPoints ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε)} (hxy : x ≠ y)
    {z : SmoothMappingTorus (sphereCircleReflection v)}
    (hz : z ∈ (⋃ p ∈ range (sphereCircleCriticalCircle huv hε.ne' x), hXb.flow.unstableSet p) ∩
      ⋃ q ∈ range (sphereCircleCriticalCircle huv hε.ne' y), hXb.flow.stableSet q) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, ℝ × (E₂ × E₁))
        (⋃ p ∈ range (sphereCircleCriticalCircle huv hε.ne' x), hXb.flow.unstableSet p) z) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, ℝ × (E₂ × E₁))
        (⋃ q ∈ range (sphereCircleCriticalCircle huv hε.ne' y), hXb.flow.stableSet q) z) = ⊤ := by
  obtain ⟨_, ⟨s, rfl⟩, hzp⟩ := mem_iUnion₂.1 hz.1
  obtain ⟨_, ⟨s', rfl⟩, hzq⟩ := mem_iUnion₂.1 hz.2
  -- The unstable manifold of the maximum circle has the full dimension `4`.
  by_cases ha : (x : sphere (0 : E) 1 × sphere (0 : ℂ) 1) = (u, 1)
  · have hdim := hXb.finrank_span_mtangentConeAt_biUnion_unstableSet_add_manifoldMorseIndex_neg
      (fun _ ↦ sphereCircleTorusHeight_eq_of_mem_range huv hε.ne' x)
      (fun _ ↦ eventually_mem_range_sphereCircleCriticalCircle huv hε.ne' x) (mem_range_self s)
      hzp
    rw [manifoldMorseIndex_neg_sphereCircleTorusHeight_eq_zero huv hε ha, add_zero] at hdim
    rw [Submodule.eq_top_of_finrank_eq hdim, top_sup_eq]
  -- The stable manifold of the minimum circle has the full dimension `4`.
  by_cases hb : (y : sphere (0 : E) 1 × sphere (0 : ℂ) 1) = (-u, -1)
  · have hdim := hXb.finrank_span_mtangentConeAt_biUnion_stableSet_add_manifoldMorseIndex
      (fun _ ↦ sphereCircleTorusHeight_eq_of_mem_range huv hε.ne' y)
      (fun _ ↦ eventually_mem_range_sphereCircleCriticalCircle huv hε.ne' y) (mem_range_self s')
      hzq
    rw [manifoldMorseIndex_sphereCircleTorusHeight_eq_zero huv hε hb, add_zero] at hdim
    rw [Submodule.eq_top_of_finrank_eq hdim, sup_top_eq]
  -- Otherwise there is no trajectory from `x` to `y`.
  exfalso
  induction s using QuotientAddGroup.induction_on with | H t => ?_
  induction s' using QuotientAddGroup.induction_on with | H t' => ?_
  rw [sphereCircleCriticalCircle_coe] at hzp hzq
  obtain ⟨hle₁, hle₂⟩ :=
    sphereHeight_le_and_sphereHeight_le_of_mem_unstableSet_of_mem_stableSet huv h₂ h₁ hX hXb hzp hzq
  rcases eq_or_eq_or_eq_of_sphereHeight_le
      ((mem_criticalPoints_sphereCircleHeight_iff u hε.ne' _).1 x.property)
      ((mem_criticalPoints_sphereCircleHeight_iff u hε.ne' _).1 y.property) hle₁ hle₂ with h | h | h
  exacts [hxy (Subtype.ext h), ha h, hb h]

/-! ### The negative gradient of a metric `dt² + g₂ + g₁` -/

/-- **The gradient of `f` is the image of that of `h`.** For a metric on the mapping torus of `τ`
for which the quotient map `ℝ × S² × S¹ → X` is a local isometry from `dt² + g₂ + g₁`, the quotient
map relates the field `(0, -grad ⟪·, u⟫, -grad (ε Re w))` to the negative gradient of
`f [t, p, w] = ⟪p, u⟫ + ε Re w`. -/
private theorem mfderiv_uncurry_mk_prodVectorField_neg_mgradient (huv : ⟪v, (u : E)⟫ = 0)
    (g₂ : RiemannianMetric (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p))
    (g₁ : RiemannianMetric (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w))
    [RiemannianBundle (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦ TangentSpace 𝓜 z)]
    (hY : letI : RiemannianBundle (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p) := ⟨g₂⟩
      letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) := ⟨g₁⟩
      IsLocalRiemannianIsometry 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))))
    (z : ℝ × (sphere (0 : E) 1 × sphere (0 : ℂ) 1)) :
    letI : RiemannianBundle (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p) := ⟨g₂⟩
    letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) := ⟨g₁⟩
    mfderiv 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) z
        (prodVectorField 0 (prodVectorField (-mgradient (𝓡 2) (sphereHeight u))
          (-mgradient (𝓡 1) (ε • sphereHeight (1 : sphere (0 : ℂ) 1)))) z) =
      (-mgradient 𝓜 (sphereCircleTorusHeight huv ε))
        (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v)) z) := by
  let : RiemannianBundle (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p) := ⟨g₂⟩
  let : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) := ⟨g₁⟩
  obtain ⟨t, x⟩ := z
  -- The gradient of `f` at `[t, x]` is the image of `(0, grad h x)`, and the gradient of the
  -- separated sum `h` is the pair of the gradients of its summands.
  have hgrad := SmoothMappingTorus.mfderiv_uncurry_mk_mgradient
    (sphereCircleHeight_sphereCircleReflection huv ε) hY
    (contMDiff_sphereCircleHeight (m := 1) u ε) t x
  rw [← sphereCircleTorusHeight_eq_liftOfInvariant huv ε] at hgrad
  rw [sphereCircleHeight_eq_add, mgradient_comp_fst_add_comp_snd
    ((contMDiff_sphereHeight (m := 1) u).mdifferentiable one_ne_zero)
    (((contMDiff_sphereHeight (n := 1) (m := 1) (1 : sphere (0 : ℂ) 1)).const_smul
      ε).mdifferentiable one_ne_zero)] at hgrad
  rw [uncurry_apply_pair, Pi.neg_apply, ← hgrad]
  refine Eq.trans ?_ (map_neg (mfderiv 𝓜 𝓜
    (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) (t, x)) _)
  congr 1
  apply (tangentSpaceProdEquiv (t, x)).injective
  rw [tangentSpaceProdEquiv_prodVectorField, map_neg, ContinuousLinearEquiv.apply_symm_apply,
    prodVectorField_neg]
  simp

/-- **The negative gradient of `dt² + g₂ + g₁` is adapted in the Morse–Bott sense.** Let `g₂` be a
metric on `S²` whose negative gradient of the height `⟪·, u⟫` is adapted to it, and `g₁` a metric
on `S¹` whose negative gradient of `ε Re w` is adapted to `Re w`, both in the Morse–Bott sense, as
for metrics which are Euclidean in Morse coordinates of `⟪·, u⟫` and of `ε Re w` near their critical
points. For a metric on the mapping torus of `τ` for which the quotient map `ℝ × S² × S¹ → X` is a
local isometry from `dt² + g₂ + g₁`, the negative gradient of `f [t, p, w] = ⟪p, u⟫ + ε Re w` is
adapted to `f` in the Morse–Bott sense. -/
theorem isBottAdaptedPseudoGradient_neg_mgradient_sphereCircleTorusHeight
    (huv : ⟪v, (u : E)⟫ = 0) (hε : 0 < ε)
    (g₂ : RiemannianMetric (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p))
    (g₁ : RiemannianMetric (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w))
    [RiemannianBundle (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦ TangentSpace 𝓜 z)]
    (h₂ : letI : RiemannianBundle (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p) := ⟨g₂⟩
      IsBottAdaptedPseudoGradient (sphereHeight u) (-mgradient (𝓡 2) (sphereHeight u)))
    (h₁ : letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) := ⟨g₁⟩
      IsBottAdaptedPseudoGradient (sphereHeight (1 : sphere (0 : ℂ) 1))
        (-mgradient (𝓡 1) (ε • sphereHeight (1 : sphere (0 : ℂ) 1))))
    (hY : letI : RiemannianBundle (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p) := ⟨g₂⟩
      letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) := ⟨g₁⟩
      IsLocalRiemannianIsometry 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v)))) :
    IsBottAdaptedPseudoGradient (sphereCircleTorusHeight huv ε)
      (-mgradient 𝓜 (sphereCircleTorusHeight huv ε)) :=
  isBottAdaptedPseudoGradient_sphereCircleTorusHeight huv hε h₂ h₁
    (mfderiv_uncurry_mk_prodVectorField_neg_mgradient huv g₂ g₁ hY)

/-- **The unstable manifold of a point with `θ = π` for `dt² + g₂ + g₁` stays at `θ = π`.** Let `g₁`
be a metric on `S¹` whose negative gradient of `ε Re w` is adapted to `Re w` in the Morse–Bott
sense. For a metric on the mapping torus of `τ` for which the quotient map `ℝ × S² × S¹ → X` is a
local isometry from `dt² + g₂ + g₁`, and whose negative gradient of
`f [t, p, w] = ⟪p, u⟫ + ε Re w` is adapted to `f`, every point of the unstable set of a point
`[t, p, -1]` for its flow is of the form `[t', p', -1]`. -/
theorem exists_mk_neg_one_eq_of_mem_unstableSet_neg_mgradient_sphereCircleTorusHeight
    (huv : ⟪v, (u : E)⟫ = 0)
    (g₂ : RiemannianMetric (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p))
    (g₁ : RiemannianMetric (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w))
    [RiemannianBundle (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦ TangentSpace 𝓜 z)]
    (h₁ : letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) := ⟨g₁⟩
      IsBottAdaptedPseudoGradient (sphereHeight (1 : sphere (0 : ℂ) 1))
        (-mgradient (𝓡 1) (ε • sphereHeight (1 : sphere (0 : ℂ) 1))))
    (hY : letI : RiemannianBundle (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p) := ⟨g₂⟩
      letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) := ⟨g₁⟩
      IsLocalRiemannianIsometry 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))))
    (hX : IsBottAdaptedPseudoGradient (sphereCircleTorusHeight huv ε)
      (-mgradient 𝓜 (sphereCircleTorusHeight huv ε)))
    {t : ℝ} {p : sphere (0 : E) 1} {z : SmoothMappingTorus (sphereCircleReflection v)}
    (hz : z ∈ hX.flow.unstableSet (SmoothMappingTorus.mk _ t (p, -1))) :
    ∃ (t' : ℝ) (p' : sphere (0 : E) 1), SmoothMappingTorus.mk _ t' (p', -1) = z :=
  exists_mk_neg_one_eq_of_mem_unstableSet_sphereCircleTorusHeight huv h₁
    (mfderiv_uncurry_mk_prodVectorField_neg_mgradient huv g₂ g₁ hY) hX hz

/-- **The critical circles meet transversally for `dt² + g₂ + g₁`.** Let `g₂` be a metric on `S²`
whose negative gradient of the height `⟪·, u⟫` is adapted to it, and `g₁` a metric on `S¹` whose
negative gradient of `ε Re w` is adapted to `Re w`, both in the Morse–Bott sense. For a metric on
the mapping torus of `τ` for which the quotient map `ℝ × S² × S¹ → X` is a local isometry from
`dt² + g₂ + g₁`, and whose negative gradient of `f [t, p, w] = ⟪p, u⟫ + ε Re w` is adapted to `f`,
the unstable manifold of each critical circle of `f` meets the stable manifold of each other one
transversally. -/
theorem span_mtangentConeAt_sup_eq_top_neg_mgradient_sphereCircleTorusHeight
    (huv : ⟪v, (u : E)⟫ = 0) (hε : 0 < ε)
    (g₂ : RiemannianMetric (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p))
    (g₁ : RiemannianMetric (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w))
    [RiemannianBundle (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦ TangentSpace 𝓜 z)]
    (h₂ : letI : RiemannianBundle (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p) := ⟨g₂⟩
      IsBottAdaptedPseudoGradient (sphereHeight u) (-mgradient (𝓡 2) (sphereHeight u)))
    (h₁ : letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) := ⟨g₁⟩
      IsBottAdaptedPseudoGradient (sphereHeight (1 : sphere (0 : ℂ) 1))
        (-mgradient (𝓡 1) (ε • sphereHeight (1 : sphere (0 : ℂ) 1))))
    (hY : letI : RiemannianBundle (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p) := ⟨g₂⟩
      letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) := ⟨g₁⟩
      IsLocalRiemannianIsometry 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))))
    (hX : IsBottAdaptedPseudoGradient (sphereCircleTorusHeight huv ε)
      (-mgradient 𝓜 (sphereCircleTorusHeight huv ε)))
    {x y : criticalPoints ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε)} (hxy : x ≠ y)
    {z : SmoothMappingTorus (sphereCircleReflection v)}
    (hz : z ∈ (⋃ p ∈ range (sphereCircleCriticalCircle huv hε.ne' x), hX.flow.unstableSet p) ∩
      ⋃ q ∈ range (sphereCircleCriticalCircle huv hε.ne' y), hX.flow.stableSet q) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, ℝ × (E₂ × E₁))
        (⋃ p ∈ range (sphereCircleCriticalCircle huv hε.ne' x), hX.flow.unstableSet p) z) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, ℝ × (E₂ × E₁))
        (⋃ q ∈ range (sphereCircleCriticalCircle huv hε.ne' y), hX.flow.stableSet q) z) = ⊤ :=
  span_mtangentConeAt_sup_eq_top_sphereCircleTorusHeight huv hε h₂ h₁
    (mfderiv_uncurry_mk_prodVectorField_neg_mgradient huv g₂ g₁ hY) hX hxy hz

/-! ### Existence of the metric -/

/-- **The metric `dt² + g₂ + g₁` descends.** If `g₂` is a metric on `S²` invariant under the
reflection `ρ` across `v^⊥` and `g₁` a metric on `S¹` invariant under conjugation, then `τ` is an
isometry of `g₂ + g₁`, so there is a metric on the mapping torus of `τ` for which the quotient map
`ℝ × S² × S¹ → X` is a local isometry from `dt² + g₂ + g₁`
(`TauCeti.SmoothMappingTorus.productMetric`). -/
private theorem exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_uncurry_mk
    (g₂ : ContMDiffRiemannianMetric (𝓡 2) ∞ E₂ (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p))
    (hg₂ : ∀ x (a b : TangentSpace (𝓡 2) x),
      g₂.inner ((ℝ ∙ v)ᗮ.reflection.unitSphereEquiv x)
          (mfderiv (𝓡 2) (𝓡 2) (ℝ ∙ v)ᗮ.reflection.unitSphereEquiv x a)
          (mfderiv (𝓡 2) (𝓡 2) (ℝ ∙ v)ᗮ.reflection.unitSphereEquiv x b) = g₂.inner x a b)
    (g₁ : ContMDiffRiemannianMetric (𝓡 1) ∞ E₁ (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w))
    (hg₁ : ∀ x (a b : TangentSpace (𝓡 1) x),
      g₁.inner (Complex.conjLIE.unitSphereEquiv x)
          (mfderiv (𝓡 1) (𝓡 1) Complex.conjLIE.unitSphereEquiv x a)
          (mfderiv (𝓡 1) (𝓡 1) Complex.conjLIE.unitSphereEquiv x b) = g₁.inner x a b) :
    letI : RiemannianBundle (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p) :=
      ⟨g₂.toRiemannianMetric⟩
    letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) :=
      ⟨g₁.toRiemannianMetric⟩
    ∃ g : ContMDiffRiemannianMetric 𝓜 ∞ (ℝ × (E₂ × E₁))
        (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦ TangentSpace 𝓜 z),
      letI : RiemannianBundle
          (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦ TangentSpace 𝓜 z) :=
        ⟨g.toRiemannianMetric⟩
      IsLocalRiemannianIsometry 𝓜 𝓜
        (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) := by
  let : RiemannianBundle (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p) :=
    ⟨g₂.toRiemannianMetric⟩
  let : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) :=
    ⟨g₁.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 2) ∞ E₂
      (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p) := ⟨⟨g₂.inner, g₂.contMDiff, g₂.inner_eq⟩⟩
  have : IsContMDiffRiemannianBundle (𝓡 1) ∞ E₁
      (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) := ⟨⟨g₁.inner, g₁.contMDiff, g₁.inner_eq⟩⟩
  let Φ₂ : Isom (𝓡 2) (sphere (0 : E) 1) :=
    { toDiffeomorph := (ℝ ∙ v)ᗮ.reflection.unitSphereDiffeomorph ∞
      inner_mfderiv' x a b := by
        rw [g₂.inner_eq, g₂.inner_eq, LinearIsometryEquiv.coe_unitSphereDiffeomorph]
        exact hg₂ x a b }
  let Φ₁ : Isom (𝓡 1) (sphere (0 : ℂ) 1) :=
    { toDiffeomorph := Complex.conjLIE.unitSphereDiffeomorph ∞
      inner_mfderiv' x a b := by
        rw [g₁.inner_eq, g₁.inner_eq, LinearIsometryEquiv.coe_unitSphereDiffeomorph]
        exact hg₁ x a b }
  have hΦ : (Φ₂.prodCongr Φ₁).toDiffeomorph = sphereCircleReflection v :=
    Diffeomorph.ext fun x ↦ by
      simp [Φ₂, Φ₁, coe_sphereCircleReflection, LinearIsometryEquiv.coe_unitSphereDiffeomorph]
  rw [← hΦ]
  exact ⟨_, SmoothMappingTorus.isLocalRiemannianIsometry_uncurry_mk (Φ₂.prodCongr Φ₁)⟩

/-- **A metric `dt² + g₂ + ε g₀` with adapted negative gradient.** For `ε > 0` there are
* a smooth metric `g₂` on `S²` invariant under the linear isometries fixing `u`, among them the
  rotations about the axis `ℝ u` and the reflection `ρ`, whose negative gradient of `⟪·, u⟫` is an
  adapted pseudo-gradient, as for a metric Euclidean in Morse charts near the poles;
* a smooth metric `g₀` on `S¹` invariant under the linear isometries fixing `1`, among them
  conjugation, whose negative gradient of `Re w` is an adapted pseudo-gradient (both as in
  `TauCeti.exists_invariant_contMDiffRiemannianMetric_isAdaptedPseudoGradient_sphereHeight`);
* a smooth metric `g` on the mapping torus of `τ` for which the quotient map `ℝ × S² × S¹ → X` is
  a local isometry from `dt² + g₂ + ε g₀`, that is, the descended product metric,

such that the negative gradient of `f [t, p, w] = ⟪p, u⟫ + ε Re w` for `g` is adapted to `f` in
the Morse–Bott sense, the unstable set of every point `[t, p, -1]` for its flow lies in `θ = π`, and
the unstable manifold of each critical circle of `f` meets the stable manifold of each other one
transversally. The negative gradient of `ε Re w` for `ε g₀` is that of `Re w` for `g₀`. -/
theorem exists_contMDiffRiemannianMetric_isBottAdaptedPseudoGradient_sphereCircleTorusHeight
    (huv : ⟪v, (u : E)⟫ = 0) (hε : 0 < ε) :
    ∃ (g₂ : ContMDiffRiemannianMetric (𝓡 2) ∞ E₂
        (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p))
      (g₀ : ContMDiffRiemannianMetric (𝓡 1) ∞ E₁
        (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w))
      (g : ContMDiffRiemannianMetric 𝓜 ∞ (ℝ × (E₂ × E₁))
        (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦ TangentSpace 𝓜 z)),
      (∀ σ : E ≃ₗᵢ[ℝ] E, σ u = u → ∀ x (a b : TangentSpace (𝓡 2) x),
        g₂.inner (σ.unitSphereEquiv x) (mfderiv (𝓡 2) (𝓡 2) σ.unitSphereEquiv x a)
          (mfderiv (𝓡 2) (𝓡 2) σ.unitSphereEquiv x b) = g₂.inner x a b) ∧
      (∀ σ : ℂ ≃ₗᵢ[ℝ] ℂ, σ 1 = 1 → ∀ x (a b : TangentSpace (𝓡 1) x),
        g₀.inner (σ.unitSphereEquiv x) (mfderiv (𝓡 1) (𝓡 1) σ.unitSphereEquiv x a)
          (mfderiv (𝓡 1) (𝓡 1) σ.unitSphereEquiv x b) = g₀.inner x a b) ∧
      (letI : RiemannianBundle (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p) :=
        ⟨g₂.toRiemannianMetric⟩
      IsAdaptedPseudoGradient (sphereHeight u) fun p ↦ -mgradient (𝓡 2) (sphereHeight u) p) ∧
      (letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) :=
        ⟨g₀.toRiemannianMetric⟩
      IsAdaptedPseudoGradient (sphereHeight (1 : sphere (0 : ℂ) 1))
        fun w ↦ -mgradient (𝓡 1) (sphereHeight (1 : sphere (0 : ℂ) 1)) w) ∧
      letI : RiemannianBundle (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) p) :=
        ⟨g₂.toRiemannianMetric⟩
      letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) :=
        ⟨(g₀.rescale (fun _ ↦ ε) contMDiff_const fun _ ↦ hε).toRiemannianMetric⟩
      letI : RiemannianBundle
          (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦ TangentSpace 𝓜 z) :=
        ⟨g.toRiemannianMetric⟩
      IsLocalRiemannianIsometry 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) ∧
      ∃ hX : IsBottAdaptedPseudoGradient (sphereCircleTorusHeight huv ε)
          (-mgradient 𝓜 (sphereCircleTorusHeight huv ε)),
        (∀ (t : ℝ) (p : sphere (0 : E) 1) (z : SmoothMappingTorus (sphereCircleReflection v)),
          z ∈ hX.flow.unstableSet (SmoothMappingTorus.mk _ t (p, -1)) →
            ∃ (t' : ℝ) (p' : sphere (0 : E) 1), SmoothMappingTorus.mk _ t' (p', -1) = z) ∧
        ∀ x y : criticalPoints ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε), x ≠ y →
          ∀ z ∈ (⋃ p ∈ range (sphereCircleCriticalCircle huv hε.ne' x), hX.flow.unstableSet p) ∩
              ⋃ q ∈ range (sphereCircleCriticalCircle huv hε.ne' y), hX.flow.stableSet q,
            Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, ℝ × (E₂ × E₁))
                (⋃ p ∈ range (sphereCircleCriticalCircle huv hε.ne' x), hX.flow.unstableSet p) z) ⊔
              Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, ℝ × (E₂ × E₁))
                (⋃ q ∈ range (sphereCircleCriticalCircle huv hε.ne' y), hX.flow.stableSet q) z) =
                ⊤ := by
  obtain ⟨g₂, hiso₂, h₂⟩ :=
    exists_invariant_contMDiffRiemannianMetric_isAdaptedPseudoGradient_sphereHeight (n := 2) u
  obtain ⟨g₀, hiso₀, h₀⟩ :=
    exists_invariant_contMDiffRiemannianMetric_isAdaptedPseudoGradient_sphereHeight (n := 1)
      (1 : sphere (0 : ℂ) 1)
  set g₁ := g₀.rescale (fun _ ↦ ε) contMDiff_const fun _ ↦ hε
  -- The gradient of `ε Re w` for `ε g₀` is the gradient of `Re w` for `g₀`.
  have hgrad₁ : (letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) :=
        ⟨g₁.toRiemannianMetric⟩
      mgradient (𝓡 1) (ε • sphereHeight (1 : sphere (0 : ℂ) 1))) =
      (letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) :=
        ⟨g₀.toRiemannianMetric⟩
      mgradient (𝓡 1) (sphereHeight (1 : sphere (0 : ℂ) 1))) := by
    funext w
    rw [ContMDiffRiemannianMetric.mgradient_rescale_const g₀ hε]
    let : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) :=
      ⟨g₀.toRiemannianMetric⟩
    rw [mgradient_smul, Pi.smul_apply, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  have h₁ : letI : RiemannianBundle (fun w : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) w) :=
        ⟨g₁.toRiemannianMetric⟩
      IsBottAdaptedPseudoGradient (sphereHeight (1 : sphere (0 : ℂ) 1))
        (-mgradient (𝓡 1) (ε • sphereHeight (1 : sphere (0 : ℂ) 1))) := by
    rw [hgrad₁]
    exact h₀.isBottAdaptedPseudoGradient
  -- `τ` is an isometry of `g₂ + ε g₀`, so `dt² + g₂ + ε g₀` descends to the mapping torus.
  obtain ⟨g, hg⟩ := exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_uncurry_mk g₂
    (hiso₂ _ (reflection_orthogonal_singleton_eq_self_iff.2 huv)) g₁ fun x a b ↦ by
      rw [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.rescale_inner,
        hiso₀ _ (by simp) x a b]
  refine ⟨g₂, g₀, g, hiso₂, hiso₀, h₂, h₀, hg, ?_⟩
  let : RiemannianBundle
      (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦ TangentSpace 𝓜 z) :=
    ⟨g.toRiemannianMetric⟩
  have hX := isBottAdaptedPseudoGradient_neg_mgradient_sphereCircleTorusHeight huv hε
    g₂.toRiemannianMetric g₁.toRiemannianMetric h₂.isBottAdaptedPseudoGradient h₁ hg
  exact ⟨hX, fun t p z hz ↦
    exists_mk_neg_one_eq_of_mem_unstableSet_neg_mgradient_sphereCircleTorusHeight huv
      g₂.toRiemannianMetric g₁.toRiemannianMetric h₁ hg hX hz, fun x y hxy z hz ↦
    span_mtangentConeAt_sup_eq_top_neg_mgradient_sphereCircleTorusHeight huv hε
      g₂.toRiemannianMetric g₁.toRiemannianMetric h₂.isBottAdaptedPseudoGradient h₁ hg hX hxy hz⟩

end TauCeti
