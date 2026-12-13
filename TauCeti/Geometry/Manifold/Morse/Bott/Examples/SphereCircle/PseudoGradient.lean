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
public import TauCeti.Geometry.Manifold.IsManifold.Prod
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
Morse–Bott charts near the critical circles, and the unstable manifold of the circle `(N, π)` stays
at `θ = π`. The transversality of the unstable and stable manifolds of the critical circles is not
treated here.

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
it a manifold for the model `𝓘(ℝ, ℝ × (ℝ² × ℝ¹))` (local instances here), and likewise for the
cover `ℝ × S² × S¹` (`TauCeti.chartedSpaceProd`).

## Main results

* `TauCeti.isBottAdaptedPseudoGradient_sphereCircleTorusHeight`: a field on `X` related to
  `(0, X₂, X₁)` is adapted to `f` in the Morse–Bott sense.
* `TauCeti.exists_mk_neg_one_eq_of_mem_unstableSet_sphereCircleTorusHeight`: for such a field,
  the unstable set of a point `[t, p, -1]` lies in `θ = π`.
* `TauCeti.isBottAdaptedPseudoGradient_neg_mgradient_sphereCircleTorusHeight`,
  `TauCeti.exists_mk_neg_one_eq_of_mem_unstableSet_neg_mgradient_sphereCircleTorusHeight`: the
  negative gradient of `f` for `dt² + g₂ + g₁` has both properties.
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

/-! ### Charts with values in a normed space -/

/-- The charts of the mapping torus of `τ`, with values in `ℝ × (ℝ² × ℝ¹)` rather than in Mathlib's
type synonym `ModelProd ℝ (ModelProd ℝ² ℝ¹)`, so that the Morse–Bott API, which is stated for
models `𝓘(ℝ, F)`, applies. -/
local instance instChartedSpaceSphereCircleTorus (v : E) :
    ChartedSpace (ℝ × (E₂ × E₁)) (SmoothMappingTorus (sphereCircleReflection v)) :=
  inferInstanceAs
    (ChartedSpace (ModelProd ℝ (ModelProd E₂ E₁)) (SmoothMappingTorus (sphereCircleReflection v)))

attribute [local instance low] chartedSpaceProd
attribute [local instance] isManifold_chartedSpaceProd

/-- The model `𝓘(ℝ, ℝ × (ℝ² × ℝ¹))` is Mathlib's product model of the mapping torus. -/
private theorem modelWithCornersSelf_eq_prod : 𝓘(ℝ, ℝ × (E₂ × E₁)) = 𝓜 := by
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]

/-- The charts of the mapping torus with values in `ℝ × (ℝ² × ℝ¹)` form a smooth atlas. -/
local instance instIsManifoldSphereCircleTorus (v : E) :
    IsManifold 𝓘(ℝ, ℝ × (E₂ × E₁)) ∞ (SmoothMappingTorus (sphereCircleReflection v)) := by
  have h : IsManifold 𝓜 ∞ (SmoothMappingTorus (sphereCircleReflection v)) := inferInstance
  rw [modelWithCornersSelf_eq_prod]
  exact h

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
    rw [modelWithCornersSelf_eq_prod]
    exact h
  refine hY.descend hp (SmoothMappingTorus.uncurry_mk_surjective _) fun z ↦ ?_
  rw [modelWithCornersSelf_eq_prod, ← hX z]
  congr 1
  -- The two product fields differ only in the charts of the product used to state them.
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [prodVectorField_fst, prodVectorField_snd]
  · exact prodVectorField_fst _ _ z
  · exact (congrArg Prod.fst (prodVectorField_snd _ _ z)).trans (prodVectorField_fst _ _ z.2)
  · exact (congrArg Prod.snd (prodVectorField_snd _ _ z)).trans (prodVectorField_snd _ _ z.2)

/-! ### The circle coordinate along the trajectories -/

/-- **The circle height does not increase along a descended field.** If `X` is related to
`(0, X₂, X₁)` for a pseudo-gradient `X₁` on `S¹` adapted to `Re w`, the function `[t, p, w] ↦ Re w`
does not increase along `X`. -/
private theorem mvfderiv_liftOfInvariant_sphereHeight_one_apply_nonpos
    (h₁ : IsBottAdaptedPseudoGradient (sphereHeight (1 : sphere (0 : ℂ) 1)) X₁)
    (hX : ∀ z, mfderiv 𝓜 𝓜 (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) z
      (prodVectorField 0 (prodVectorField X₂ X₁) z) =
        X (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v)) z))
    (z : SmoothMappingTorus (sphereCircleReflection v)) :
    mvfderiv 𝓜 (SmoothMappingTorus.liftOfInvariant _ _ sphereHeight_one_snd_sphereCircleReflection)
      z (X z) ≤ 0 := by
  obtain ⟨y, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective (sphereCircleReflection v) z
  have hd := (SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk (n := ∞)
    (sphereCircleReflection v) y).mvfderiv_comp (by simp)
    (SmoothMappingTorus.liftOfInvariant _ _ sphereHeight_one_snd_sphereCircleReflection)
  rw [← hX y, ← ContinuousLinearMap.comp_apply, ← hd,
    SmoothMappingTorus.liftOfInvariant_comp_uncurry_mk, mvfderiv_comp_snd_apply,
    prodVectorField_snd]
  refine (mvfderiv_comp_snd_apply _ _ _).trans_le ?_
  have e : (prodVectorField X₂ X₁ y.2).2 = X₁ y.2.2 := prodVectorField_snd _ _ _
  rw [e]
  exact h₁.mvfderiv_apply_nonpos _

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
  -- `Re w` does not increase along the trajectory of `z`, read in the charts of the Bott flow.
  have hanti : Antitone (G ∘ fun σ ↦ hXb.flow σ z) := by
    refine (hXb.isMIntegralCurve_flow z).antitone_comp (fun σ ↦ ?_) fun σ ↦ ?_
    · rw [modelWithCornersSelf_eq_prod]
      exact hG.mdifferentiableAt (by simp)
    · have h := mvfderiv_liftOfInvariant_sphereHeight_one_apply_nonpos h₁ hX (hXb.flow σ z)
      rw [modelWithCornersSelf_eq_prod]
      exact h
  -- Its limit at `-∞` is the value `-1` at `[t, p, -1]`, so its value at `z` is at most `-1`.
  have hlim : Tendsto (G ∘ fun σ ↦ hXb.flow σ z) atBot
      (𝓝 (G (SmoothMappingTorus.mk _ t (p, -1)))) :=
    (hG.continuous.tendsto _).comp (Flow.mem_unstableSet.1 hz)
  have hle : G z ≤ G (SmoothMappingTorus.mk _ t (p, -1)) := by
    refine ge_of_tendsto hlim (eventually_atBot.2 ⟨0, fun σ hσ ↦ ?_⟩)
    have h := hanti hσ
    simpa only [comp_apply, Flow.map_zero_apply] using h
  obtain ⟨⟨t', p', w⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective _ z
  simp only [G, uncurry_apply_pair, SmoothMappingTorus.liftOfInvariant_mk, comp_apply] at hle
  rw [show sphereHeight (1 : sphere (0 : ℂ) 1) (-1) = -1 from sphereHeight_neg_self 1] at hle
  have hw : w = -1 := sphereHeight_eq_neg_one_iff.1 (hle.antisymm (neg_one_le_sphereHeight _ _))
  exact ⟨t', p', by rw [hw, uncurry_apply_pair]⟩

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
the Morse–Bott sense and the unstable set of every point `[t, p, -1]` for its flow lies in
`θ = π`. The negative gradient of `ε Re w` for `ε g₀` is that of `Re w` for `g₀`. -/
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
        ∀ (t : ℝ) (p : sphere (0 : E) 1) (z : SmoothMappingTorus (sphereCircleReflection v)),
          z ∈ hX.flow.unstableSet (SmoothMappingTorus.mk _ t (p, -1)) →
            ∃ (t' : ℝ) (p' : sphere (0 : E) 1), SmoothMappingTorus.mk _ t' (p', -1) = z := by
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
      g₂.toRiemannianMetric g₁.toRiemannianMetric h₁ hg hX hz⟩

end TauCeti
