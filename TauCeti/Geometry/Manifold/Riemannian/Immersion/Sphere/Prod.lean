/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.TwoSided
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Sphere.TangentBundle

/-!
# Products of two spheres in a sphere

Let `E` and `F` be Euclidean spaces of dimensions `p + 1` and `q + 1`, and let `a² + b² = 1` with
`a, b ≠ 0`. The map `(x, y) ↦ (a x, b y)` embeds `S^p × S^q` in the unit sphere of `E × F`, with
image `S^p(|a|) × S^q(|b|)`. It is a hypersurface, with unit normal `ν(x, y) = (b x, -a y)`. In the
direction `ν` its shape operator is `-b/a` on the first factor and `a/b` on the second, so

* `|A|² = p (b/a)² + q (a/b)²`;
* it is minimal exactly when `p b² = q a²`, that is, for `p + q > 0`, when `a² = p/(p+q)` and
  `b² = q/(p+q)`, and then `|A|² = p + q`.

The minimal ones with `p, q ≥ 1` are the products
`S^p(√(p/(p+q))) × S^q(√(q/(p+q))) ⊂ S^(p+q+1)`, the links of the cones `C_{p,q}`. The case
`p = q = 1` is the Clifford torus and the case `p = q = 3` is the link of the Simons cone.

The product `S^p × S^q` carries the metric induced by the embedding, the product
`a² g_{S^p} + b² g_{S^q}` of the round metrics of radii `|a|` and `|b|`
(`Bundle.ContMDiffRiemannianMetric.prodTangentSpace` of two `TauCeti.sphereRoundMetricOfRadius`),
installed locally in each statement.

## Main declarations

* `TauCeti.Manifold.sphereProdMap`: the map `(x, y) ↦ (a x, b y)` into the unit sphere.
* `TauCeti.Manifold.sphereProdEmbedding`: it is a smooth embedding.
* `TauCeti.Manifold.inner_mfderiv_sphereProdMap`: the product of the round metrics of radii `|a|`
  and `|b|` is the metric induced by the embedding.
* `TauCeti.Manifold.finrank_orthogonalNormalSpace_sphereProdMap`: it is a hypersurface.
* `TauCeti.Manifold.contMDiff_sphereProdNormal`,
  `TauCeti.Manifold.isTwoSidedHypersurface_sphereProdMap`: the unit normal field is smooth, so the
  hypersurface is two-sided.
* `TauCeti.Manifold.immersionShapeOperatorAt_sphereProdMap`: the shape operator.
* `TauCeti.Manifold.immersionSecondFundamentalFormNormSq_sphereProdMap`: the formula for `|A|²`.
* `TauCeti.Manifold.isMinimalImmersion_sphereProdMap_iff`: minimality is `p b² = q a²`.
* `TauCeti.Manifold.exists_minimal_radii`: such `a, b > 0` exist for `p, q ≥ 1`.
* `TauCeti.Manifold.immersionSecondFundamentalFormNormSq_sphereProdMap_of_minimal`: `|A|² = p + q`
  in the minimal case.

## References

* J. Simons, *Minimal varieties in riemannian manifolds*, Ann. of Math. (2) 88 (1968), 62–105.
* L. Simon, *A Liouville-type theorem for stable minimal hypersurfaces*, Ars Inveniendi Analytica
  (2021), Paper No. 5, §3.
-/

public section

noncomputable section

open Bundle CovariantDerivative Metric Module Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b : ℝ}

local notation "SE" => sphere (0 : E) 1
local notation "SF" => sphere (0 : F) 1
local notation "W" => WithLp 2 (E × F)
local notation "SW" => sphere (0 : W) 1

/-! ### The embedding -/

/-- The map `(x, y) ↦ (a x, b y)` from the product of the unit spheres of `E` and `F` to the unit
sphere of the Euclidean product `E × F`, for `a² + b² = 1`. -/
def sphereProdMap (hab : a ^ 2 + b ^ 2 = 1) (z : SE × SF) : SW :=
  ⟨WithLp.toLp 2 (a • (z.1 : E), b • (z.2 : F)), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_smul, hab]⟩

@[simp]
theorem coe_sphereProdMap (hab : a ^ 2 + b ^ 2 = 1) (z : SE × SF) :
    (sphereProdMap hab z : W) = WithLp.toLp 2 (a • (z.1 : E), b • (z.2 : F)) := (rfl)

theorem sphereProdMap_injective (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (sphereProdMap (E := E) (F := F) hab) := by
  intro z w h
  have h' := congrArg (fun u : SW ↦ WithLp.ofLp (u : W)) h
  simp only [coe_sphereProdMap, Prod.mk.injEq, smul_right_inj ha, smul_right_inj hb,
    Subtype.coe_inj] at h'
  exact Prod.ext h'.1 h'.2

/-- The image of `(x, y) ↦ (a x, b y)` consists of the unit vectors `(u, v)` with `‖u‖ = |a|` and
`‖v‖ = |b|`. -/
theorem mem_range_sphereProdMap_iff (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) {u : SW} :
    u ∈ range (sphereProdMap (E := E) (F := F) hab) ↔
      ‖(u : W).fst‖ = |a| ∧ ‖(u : W).snd‖ = |b| := by
  constructor
  · rintro ⟨z, rfl⟩
    simp [norm_smul]
  · rintro ⟨h₁, h₂⟩
    refine ⟨(⟨a⁻¹ • (u : W).fst, ?_⟩, ⟨b⁻¹ • (u : W).snd, ?_⟩), Subtype.ext ?_⟩
    · simp [norm_smul, h₁, ha]
    · simp [norm_smul, h₂, hb]
    · rw [coe_sphereProdMap, smul_inv_smul₀ ha, smul_inv_smul₀ hb]
      exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

variable {p q : ℕ} [Fact (finrank ℝ E = p + 1)] [Fact (finrank ℝ F = q + 1)]

local notation "Ipq" => ModelWithCorners.prod (𝓡 p) (𝓡 q)
local notation "ιE" => (((↑) : SE → E))
local notation "ιF" => (((↑) : SF → F))
/-- The product `a² g_{S^p} + b² g_{S^q}` of the round metrics of radii `|a|` and `|b|`. -/
local notation "gProd" ha:max hb:max =>
  ContMDiffRiemannianMetric.prodTangentSpace (sphereRoundMetricOfRadius _ (Iff.mpr abs_pos ha))
    (sphereRoundMetricOfRadius _ (Iff.mpr abs_pos hb))

/-- The differential of `(x, y) ↦ (c x, d y)` on a product of unit spheres. -/
private theorem mvfderiv_toLp_smul_prod (c d : ℝ) (z : SE × SF) (v : TangentSpace Ipq z) :
    mvfderiv Ipq (fun z : SE × SF ↦ WithLp.toLp 2 (c • (z.1 : E), d • (z.2 : F))) z v =
      WithLp.toLp 2 (c • mvfderiv (𝓡 p) ιE z.1 (tangentSpaceProdEquiv z v).1,
        d • mvfderiv (𝓡 q) ιF z.2 (tangentSpaceProdEquiv z v).2) := by
  have h₁ : MDifferentiableAt Ipq 𝓘(ℝ, E) (ιE ∘ Prod.fst) z :=
    (((contMDiff_coe_sphere (m := 1)).comp contMDiff_fst).mdifferentiable one_ne_zero) z
  have h₂ : MDifferentiableAt Ipq 𝓘(ℝ, F) (ιF ∘ Prod.snd) z :=
    (((contMDiff_coe_sphere (m := 1)).comp contMDiff_snd).mdifferentiable one_ne_zero) z
  let L : E × F →L[ℝ] W := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap ∘L
    (c • ContinuousLinearMap.id ℝ E).prodMap (d • ContinuousLinearMap.id ℝ F)
  have hL : (fun z : SE × SF ↦ WithLp.toLp 2 (c • (z.1 : E), d • (z.2 : F))) =
      L ∘ fun z ↦ ((ιE ∘ Prod.fst) z, (ιF ∘ Prod.snd) z) := by
    ext1 z
    simp [L]
  rw [hL, L.mvfderiv_comp_apply (h₁.prodMk_space h₂), h₁.mvfderiv_prodMk_apply h₂,
    mvfderiv_comp_fst_apply, mvfderiv_comp_snd_apply, tangentSpaceProdEquiv_apply]
  simp [L]

private theorem contMDiff_toLp_smul_prod {k : ℕ∞ω} (c d : ℝ) :
    ContMDiff Ipq 𝓘(ℝ, W) k
      (fun z : SE × SF ↦ WithLp.toLp 2 (c • (z.1 : E), d • (z.2 : F))) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.contDiff.contMDiff.comp
    ((contDiff_const_smul c).contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_fst)
      |>.prodMk_space
        ((contDiff_const_smul d).contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_snd)))

/-- Read in `E × F`, the map `(x, y) ↦ (a x, b y)` is the ambient formula. -/
private theorem coe_comp_sphereProdMap (hab : a ^ 2 + b ^ 2 = 1) :
    ((↑) : SW → W) ∘ sphereProdMap hab =
      fun z : SE × SF ↦ WithLp.toLp 2 (a • (z.1 : E), b • (z.2 : F)) :=
  funext (coe_sphereProdMap hab)

private theorem contMDiff_coe_comp_sphereProdMap {k : ℕ∞ω} (hab : a ^ 2 + b ^ 2 = 1) :
    ContMDiff Ipq 𝓘(ℝ, W) k (((↑) : SW → W) ∘ sphereProdMap hab) := by
  rw [coe_comp_sphereProdMap]
  exact contMDiff_toLp_smul_prod a b

/-- The differential of `(x, y) ↦ (a x, b y)`, read in `E × F`, is `(v, w) ↦ (a v, b w)`. -/
@[simp]
theorem mvfderiv_coe_comp_sphereProdMap (hab : a ^ 2 + b ^ 2 = 1) (z : SE × SF)
    (v : TangentSpace Ipq z) :
    mvfderiv Ipq (((↑) : SW → W) ∘ sphereProdMap hab) z v =
      WithLp.toLp 2 (a • mvfderiv (𝓡 p) ιE z.1 (tangentSpaceProdEquiv z v).1,
        b • mvfderiv (𝓡 q) ιF z.2 (tangentSpaceProdEquiv z v).2) := by
  rw [coe_comp_sphereProdMap]
  exact mvfderiv_toLp_smul_prod a b z v

/-- The metric induced on tangent vectors by `(x, y) ↦ (a x, b y)` is `a² g_{S^p} + b² g_{S^q}`. -/
theorem inner_mvfderiv_coe_comp_sphereProdMap (hab : a ^ 2 + b ^ 2 = 1) (z : SE × SF)
    (v w : TangentSpace Ipq z) :
    ⟪mvfderiv Ipq (((↑) : SW → W) ∘ sphereProdMap hab) z v,
        mvfderiv Ipq (((↑) : SW → W) ∘ sphereProdMap hab) z w⟫_ℝ =
      a ^ 2 * ⟪(tangentSpaceProdEquiv z v).1, (tangentSpaceProdEquiv z w).1⟫_ℝ +
        b ^ 2 * ⟪(tangentSpaceProdEquiv z v).2, (tangentSpaceProdEquiv z w).2⟫_ℝ := by
  rw [mvfderiv_coe_comp_sphereProdMap, mvfderiv_coe_comp_sphereProdMap, WithLp.prod_inner_apply,
    inner_tangentSpace_sphere, inner_tangentSpace_sphere]
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

variable {n : ℕ} [Fact (finrank ℝ (WithLp 2 (E × F)) = n + 1)]

theorem contMDiff_sphereProdMap {k : ℕ∞ω} (hab : a ^ 2 + b ^ 2 = 1) :
    ContMDiff Ipq (𝓡 n) k (sphereProdMap (E := E) (F := F) hab) :=
  -- `codRestrict_sphere` returns `fun z ↦ ⟨↑(sphereProdMap hab z), _⟩`, which is
  -- `sphereProdMap hab` by structure eta.
  (contMDiff_coe_comp_sphereProdMap hab).codRestrict_sphere fun z ↦ (sphereProdMap hab z).property

/-- The embedding `(x, y) ↦ (a x, b y)` is isometric for the product
`a² g_{S^p} + b² g_{S^q}` of the round metrics of radii `|a|` and `|b|`: that product is the
induced metric. -/
theorem inner_mfderiv_sphereProdMap (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (z : SE × SF) (v w : TangentSpace Ipq z) :
    ⟪mfderiv Ipq (𝓡 n) (sphereProdMap hab) z v, mfderiv Ipq (𝓡 n) (sphereProdMap hab) z w⟫_ℝ =
      (gProd ha hb).inner z v w := by
  rw [inner_mfderiv_sphere ((contMDiff_sphereProdMap hab).mdifferentiable one_ne_zero z),
    ContMDiffRiemannianMetric.prodTangentSpace_inner, sphereRoundMetricOfRadius_inner,
    sphereRoundMetricOfRadius_inner, sq_abs, sq_abs]
  exact inner_mvfderiv_coe_comp_sphereProdMap hab z v w

theorem mfderiv_sphereProdMap_injective (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (z : SE × SF) : Function.Injective (mfderiv Ipq (𝓡 n) (sphereProdMap hab) z) := by
  let : RiemannianBundle (fun z : SE × SF ↦ TangentSpace Ipq z) :=
    ⟨(gProd ha hb).toRiemannianMetric⟩
  exact injective_mfderiv_of_inner_mfderiv fun v ↦ by
    rw [inner_mfderiv_sphereProdMap hab ha hb, ContMDiffRiemannianMetric.inner_riemannianBundle]

/-- **The product of spheres `S^p(|a|) × S^q(|b|)` in the unit sphere**, for `a² + b² = 1`: the
smooth embedding `(x, y) ↦ (a x, b y)` of `S^p × S^q`. -/
def sphereProdEmbedding (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    SmoothEmbedding Ipq (𝓡 n) ∞ (SE × SF) SW :=
  .ofIsSmoothEmbedding (sphereProdMap hab) <| by
    have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ p
    have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ q
    have hs : ContMDiff Ipq (𝓡 n) ∞ (sphereProdMap (E := E) (F := F) hab) :=
      contMDiff_sphereProdMap hab
    exact ⟨hs.isImmersion_of_injective_mfderiv (by simp)
      (mfderiv_sphereProdMap_injective hab ha hb),
      (hs.continuous.isClosedEmbedding (sphereProdMap_injective hab ha hb)).isEmbedding⟩

@[simp]
theorem coe_sphereProdEmbedding (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    ⇑(sphereProdEmbedding (E := E) (F := F) (p := p) (q := q) (n := n) hab ha hb) =
      sphereProdMap hab :=
  SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

/-! ### The unit normal and the shape operator -/

/-- The unit normal `ν(x, y) = (b x, -a y)` of the product of spheres `S^p(|a|) × S^q(|b|)` in the
unit sphere. -/
def sphereProdNormal (hab : a ^ 2 + b ^ 2 = 1) (z : SE × SF) :
    TangentSpace (𝓡 n) (sphereProdMap hab z) :=
  sphereTangentProj (sphereProdMap hab z) (WithLp.toLp 2 (b • (z.1 : E), -a • (z.2 : F)))

private theorem inner_sphereProdMap_normal (hab : a ^ 2 + b ^ 2 = 1) (z : SE × SF) :
    ⟪(sphereProdMap hab z : W), WithLp.toLp 2 (b • (z.1 : E), -a • (z.2 : F))⟫_ℝ = 0 := by
  rw [coe_sphereProdMap, WithLp.prod_inner_apply]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere]
  ring

/-- The unit normal of a product of spheres, read in `E × F`, is `(b x, -a y)`. -/
@[simp]
theorem mvfderiv_coe_sphereProdNormal (hab : a ^ 2 + b ^ 2 = 1) (z : SE × SF) :
    mvfderiv (𝓡 n) ((↑) : SW → W) (sphereProdMap hab z) (sphereProdNormal hab z) =
      WithLp.toLp 2 (b • (z.1 : E), -a • (z.2 : F)) :=
  mvfderiv_subtypeVal_sphereTangentProj_of_inner_eq_zero (inner_sphereProdMap_normal hab z)

/-- The normal field `TauCeti.Manifold.sphereProdNormal` has length `1`. The high priority makes
`simp` use this before `TauCeti.norm_tangentSpace_sphere`, which rewrites the norm of every tangent
vector to the sphere. -/
@[simp high]
theorem norm_sphereProdNormal (hab : a ^ 2 + b ^ 2 = 1) (z : SE × SF) :
    ‖sphereProdNormal (n := n) hab z‖ = 1 := by
  rw [norm_tangentSpace_sphere, mvfderiv_coe_sphereProdNormal, ← sq_eq_sq₀ (norm_nonneg _)
    zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
  simp [norm_smul, add_comm (b ^ 2), hab]

private theorem inner_mvfderiv_sphereProdMap_normal (hab : a ^ 2 + b ^ 2 = 1) (z : SE × SF)
    (v : TangentSpace Ipq z) :
    ⟪mvfderiv Ipq (((↑) : SW → W) ∘ sphereProdMap hab) z v,
      WithLp.toLp 2 (b • (z.1 : E), -a • (z.2 : F))⟫_ℝ = 0 := by
  rw [mvfderiv_coe_comp_sphereProdMap, WithLp.prod_inner_apply]
  simp only [real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm, inner_coe_mvfderiv_subtypeVal_sphere, real_inner_comm,
    inner_coe_mvfderiv_subtypeVal_sphere]
  ring

theorem sphereProdNormal_mem_orthogonalNormalSpace (hab : a ^ 2 + b ^ 2 = 1) (z : SE × SF) :
    sphereProdNormal hab z ∈ orthogonalNormalSpace Ipq (𝓡 n) (sphereProdMap hab) z := by
  refine mem_orthogonalNormalSpace_iff.2 fun u ↦ ?_
  have hi : ContMDiff (𝓡 n) 𝓘(ℝ, W) 1 ((↑) : SW → W) := contMDiff_coe_sphere
  rw [inner_tangentSpace_sphere, mvfderiv_coe_sphereProdNormal, ← ContinuousLinearMap.comp_apply,
    ← mvfderiv_comp z (hi.mdifferentiable one_ne_zero _)
      ((contMDiff_sphereProdMap hab).mdifferentiable one_ne_zero z)]
  exact inner_mvfderiv_sphereProdMap_normal hab z u

/-- The unit normal field `ν(x, y) = (b x, -a y)` along `(x, y) ↦ (a x, b y)` is smooth. -/
theorem contMDiff_sphereProdNormal {k : ℕ∞ω} (hab : a ^ 2 + b ^ 2 = 1) :
    ContMDiff Ipq (𝓡 n).tangent k
      (fun z : SE × SF ↦ (⟨sphereProdMap hab z, sphereProdNormal hab z⟩ :
        TangentBundle (𝓡 n) SW)) :=
  contMDiff_sphereTangentProj (contMDiff_sphereProdMap hab) (contMDiff_toLp_smul_prod b (-a))

/-- A product of spheres in the unit sphere is two-sided: `TauCeti.Manifold.sphereProdNormal` is a
smooth unit normal field. -/
theorem isTwoSidedHypersurface_sphereProdMap {k : ℕ∞ω} (hab : a ^ 2 + b ^ 2 = 1) :
    IsTwoSidedHypersurface Ipq (𝓡 n) k (sphereProdMap (E := E) (F := F) hab) :=
  isTwoSidedHypersurface_iff.2 ⟨sphereProdNormal hab, contMDiff_sphereProdNormal hab, fun z ↦
    ⟨norm_sphereProdNormal hab z, sphereProdNormal_mem_orthogonalNormalSpace hab z⟩⟩

/-- **A product of spheres is a hypersurface of the unit sphere**: its normal space has
dimension `1`. -/
theorem finrank_orthogonalNormalSpace_sphereProdMap (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0)
    (hb : b ≠ 0) (z : SE × SF) :
    finrank ℝ (orthogonalNormalSpace Ipq (𝓡 n) (sphereProdMap hab) z) = 1 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ p
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ q
  have hn : finrank ℝ W = n + 1 := Fact.out
  rw [WithLp.finrank_prod, (Fact.out : finrank ℝ E = p + 1),
    (Fact.out : finrank ℝ F = q + 1)] at hn
  refine finrank_orthogonalNormalSpace_eq_one (mfderiv_sphereProdMap_injective hab ha hb z) ?_
  simp only [finrank_prod, finrank_euclideanSpace_fin]
  omega

/-- The second fundamental form of a product of spheres in the direction of its unit normal
`ν = (b x, -a y)`: `⟪B(v, w), ν⟫ = -a b ⟪v₁, w₁⟫ + a b ⟪v₂, w₂⟫`, for the round metrics of the
factors. -/
theorem inner_immersionSecondFundamentalFormAt_sphereProdMap (hab : a ^ 2 + b ^ 2 = 1)
    (z : SE × SF) (v w : TangentSpace Ipq z) :
    ⟪immersionSecondFundamentalFormAt (I := Ipq) (leviCivitaConnection (𝓡 n) SW)
        (sphereProdMap hab) z v w, sphereProdNormal hab z⟫_ℝ =
      -(a * b) * ⟪(tangentSpaceProdEquiv z v).1, (tangentSpaceProdEquiv z w).1⟫_ℝ +
        a * b * ⟪(tangentSpaceProdEquiv z v).2, (tangentSpaceProdEquiv z w).2⟫_ℝ := by
  rw [inner_tangentSpace_sphere, mvfderiv_coe_sphereProdNormal]
  have hf : ContMDiff Ipq (𝓡 n) 2 (sphereProdMap (E := E) (F := F) hab) :=
    contMDiff_sphereProdMap hab
  have hN : ContMDiff Ipq 𝓘(ℝ, W) 1
      (fun z : SE × SF ↦ WithLp.toLp 2 (b • (z.1 : E), -a • (z.2 : F))) :=
    contMDiff_toLp_smul_prod b (-a)
  refine (inner_mvfderiv_immersionSecondFundamentalFormAt_sphere (hf z)
    (hN.mdifferentiable one_ne_zero z) (.of_forall (inner_sphereProdMap_normal hab))
    (.of_forall (inner_mvfderiv_sphereProdMap_normal hab)) v w).trans ?_
  rw [mvfderiv_toLp_smul_prod, mvfderiv_coe_comp_sphereProdMap, WithLp.prod_inner_apply,
    inner_tangentSpace_sphere, inner_tangentSpace_sphere]
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

/-- **The shape operator of a product of spheres** in the direction `ν = (b x, -a y)`: it is
multiplication by `-b/a` on the tangent space of the first factor and by `a/b` on that of the
second. So the principal curvatures are `-b/a`, with multiplicity `p`, and `a/b`, with multiplicity
`q`. -/
theorem immersionShapeOperatorAt_sphereProdMap (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (z : SE × SF) :
    letI : RiemannianBundle (fun z : SE × SF ↦ TangentSpace Ipq z) :=
      ⟨(gProd ha hb).toRiemannianMetric⟩
    immersionShapeOperatorAt (I := Ipq) (leviCivitaConnection (𝓡 n) SW) (sphereProdMap hab) z
        (sphereProdNormal hab z) =
      (tangentSpaceProdEquiv (I := 𝓡 p) (J := 𝓡 q) z).symm.toLinearEquiv.conj
        ((-(b / a) • LinearMap.id).prodMap ((a / b) • LinearMap.id)) := by
  let : RiemannianBundle (fun z : SE × SF ↦ TangentSpace Ipq z) :=
    ⟨(gProd ha hb).toRiemannianMetric⟩
  refine ((eq_immersionShapeOperatorAt_iff _ _).2 fun v w ↦ ?_).symm
  rw [inner_immersionSecondFundamentalFormAt_sphereProdMap]
  rw [ContMDiffRiemannianMetric.inner_riemannianBundle (gProd ha hb),
    ContMDiffRiemannianMetric.prodTangentSpace_inner, sphereRoundMetricOfRadius_inner,
    sphereRoundMetricOfRadius_inner, sq_abs, sq_abs]
  have hS : tangentSpaceProdEquiv z
      ((tangentSpaceProdEquiv (I := 𝓡 p) (J := 𝓡 q) z).symm.toLinearEquiv.conj
        ((-(b / a) • LinearMap.id).prodMap ((a / b) • LinearMap.id)) v) =
      (-(b / a) • (tangentSpaceProdEquiv z v).1, (a / b) • (tangentSpaceProdEquiv z v).2) := by
    simp only [LinearEquiv.conj_apply_apply, ← ContinuousLinearEquiv.toLinearEquiv_symm,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.apply_symm_apply, LinearMap.prodMap_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
  have h₁ : a ^ 2 * -(b / a) = -(a * b) := by field_simp
  have h₂ : b ^ 2 * (a / b) = a * b := by field_simp
  rw [hS, real_inner_smul_left, real_inner_smul_left, ← mul_assoc, ← mul_assoc, h₁, h₂]

private theorem trace_conj_prodMap (z : SE × SF) (c d : ℝ) :
    LinearMap.trace ℝ _ ((tangentSpaceProdEquiv (I := 𝓡 p) (J := 𝓡 q) z).symm.toLinearEquiv.conj
      ((c • LinearMap.id).prodMap (d • LinearMap.id))) = p * c + q * d := by
  simp only [LinearMap.trace_conj', LinearMap.trace_prodMap', map_smul, LinearMap.trace_id,
    finrank_tangentSpace, finrank_euclideanSpace_fin, smul_eq_mul]
  ring

/-- **The squared norm of the second fundamental form of a product of spheres** is constant:
`|A|² = p (b/a)² + q (a/b)²` for `S^p(|a|) × S^q(|b|)` in the unit sphere. -/
theorem immersionSecondFundamentalFormNormSq_sphereProdMap (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0)
    (hb : b ≠ 0) (z : SE × SF) :
    letI : RiemannianBundle (fun z : SE × SF ↦ TangentSpace Ipq z) :=
      ⟨(gProd ha hb).toRiemannianMetric⟩
    immersionSecondFundamentalFormNormSq (I := Ipq) (leviCivitaConnection (𝓡 n) SW)
        (sphereProdMap hab) z =
      p * (b / a) ^ 2 + q * (a / b) ^ 2 := by
  let : RiemannianBundle (fun z : SE × SF ↦ TangentSpace Ipq z) :=
    ⟨(gProd ha hb).toRiemannianMetric⟩
  rw [immersionSecondFundamentalFormNormSq_eq_trace_mul_self
    ((isTorsionFree_iff_torsion_eq_zero _).2
      (isLeviCivitaConnection_leviCivitaConnection (𝓡 n)).torsion)
    (finrank_orthogonalNormalSpace_sphereProdMap hab ha hb z)
    (sphereProdNormal_mem_orthogonalNormalSpace hab z) (norm_sphereProdNormal hab z),
    immersionShapeOperatorAt_sphereProdMap hab ha hb z]
  simp only [Module.End.mul_eq_comp, ← LinearEquiv.conj_comp, LinearMap.prodMap_comp,
    LinearMap.smul_comp, LinearMap.id_comp, smul_smul, trace_conj_prodMap]
  ring

/-- **The mean curvature vector of a product of spheres**, averaged over the dimension `p + q`, is
`(q (a/b) - p (b/a)) / (p + q)` times the unit normal `(b x, -a y)`. -/
theorem immersionMeanCurvatureVector_sphereProdMap (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0)
    (hb : b ≠ 0) (z : SE × SF) :
    letI : RiemannianBundle (fun z : SE × SF ↦ TangentSpace Ipq z) :=
      ⟨(gProd ha hb).toRiemannianMetric⟩
    immersionMeanCurvatureVector (I := Ipq) (leviCivitaConnection (𝓡 n) SW) (sphereProdMap hab) z =
      ((q * (a / b) - p * (b / a)) / (p + q)) • sphereProdNormal hab z := by
  let : RiemannianBundle (fun z : SE × SF ↦ TangentSpace Ipq z) :=
    ⟨(gProd ha hb).toRiemannianMetric⟩
  rw [immersionMeanCurvatureVector_eq_trace_div_smul
    (finrank_orthogonalNormalSpace_sphereProdMap hab ha hb z)
    (sphereProdNormal_mem_orthogonalNormalSpace hab z) (norm_sphereProdNormal hab z),
    immersionShapeOperatorAt_sphereProdMap hab ha hb z, trace_conj_prodMap, finrank_prod,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Nat.cast_add]
  congr 2
  ring

/-! ### Minimality -/

/-- **The minimal radii exist.** For `p, q ≥ 1` there are `a, b > 0` with `a² + b² = 1` and
`p b² = q a²`, namely `a = √(p/(p+q))` and `b = √(q/(p+q))`: these are the radii of the minimal
product `S^p(a) × S^q(b)`. -/
theorem exists_minimal_radii {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = 1 ∧ p * b ^ 2 = q * a ^ 2 := by
  refine ⟨√(p / (p + q)), √(q / (p + q)), by positivity, by positivity, ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring

/-- **The product of spheres `S^p(|a|) × S^q(|b|)` is minimal in the unit sphere exactly when
`p b² = q a²`.** -/
theorem isMinimalImmersion_sphereProdMap_iff (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    letI : RiemannianBundle (fun z : SE × SF ↦ TangentSpace Ipq z) :=
      ⟨(gProd ha hb).toRiemannianMetric⟩
    IsMinimalImmersion Ipq (leviCivitaConnection (𝓡 n) SW) (sphereProdMap hab) ↔
      p * b ^ 2 = q * a ^ 2 := by
  let : RiemannianBundle (fun z : SE × SF ↦ TangentSpace Ipq z) :=
    ⟨(gProd ha hb).toRiemannianMetric⟩
  have hH (z : SE × SF) : immersionMeanCurvatureVector (I := Ipq) (leviCivitaConnection (𝓡 n) SW)
      (sphereProdMap hab) z = 0 ↔ p * b ^ 2 = q * a ^ 2 := by
    have hν : sphereProdNormal (n := n) hab z ≠ 0 := by
      simp [← norm_ne_zero_iff]
    rw [immersionMeanCurvatureVector_sphereProdMap hab ha hb z, smul_eq_zero_iff_left hν,
      div_eq_zero_iff]
    have hpq : ((p : ℝ) + q = 0) → p * b ^ 2 = q * a ^ 2 := fun h ↦ by
      have hp : (p : ℝ) = 0 := by linarith [p.cast_nonneg (α := ℝ), q.cast_nonneg (α := ℝ)]
      have hq : (q : ℝ) = 0 := by linarith
      simp [hp, hq]
    have key : (q : ℝ) * (a / b) - p * (b / a) = 0 ↔ p * b ^ 2 = q * a ^ 2 := by
      rw [sub_eq_zero]
      field_simp
      constructor <;> intro h <;> linarith
    rw [key]
    exact ⟨fun h ↦ h.elim id hpq, Or.inl⟩
  constructor
  · intro h
    have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ p
    have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ q
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = p + 1)
    have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ F = q + 1)
    obtain ⟨x⟩ := NormedSpace.sphere_nonempty_rclike ℝ (E := E) zero_le_one
    obtain ⟨y⟩ := NormedSpace.sphere_nonempty_rclike ℝ (E := F) zero_le_one
    exact (hH (x, y)).1 (h.meanCurvatureVector_eq_zero _)
  · refine fun h ↦ ⟨isLeviCivitaConnection_leviCivitaConnection (𝓡 n),
      contMDiff_sphereProdMap hab, fun z v w ↦ ?_, fun z ↦ (hH z).2 h⟩
    rw [inner_mfderiv_sphereProdMap hab ha hb,
      ContMDiffRiemannianMetric.inner_riemannianBundle (gProd ha hb)]

/-- **A minimal product of spheres has `|A|² = p + q`**, its dimension. -/
theorem immersionSecondFundamentalFormNormSq_sphereProdMap_of_minimal (hab : a ^ 2 + b ^ 2 = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hmin : p * b ^ 2 = q * a ^ 2) (z : SE × SF) :
    letI : RiemannianBundle (fun z : SE × SF ↦ TangentSpace Ipq z) :=
      ⟨(gProd ha hb).toRiemannianMetric⟩
    immersionSecondFundamentalFormNormSq (I := Ipq) (leviCivitaConnection (𝓡 n) SW)
        (sphereProdMap hab) z = p + q := by
  refine (immersionSecondFundamentalFormNormSq_sphereProdMap hab ha hb z).trans ?_
  have h₁ : p * (b / a) ^ 2 = q := by field_simp; linarith
  have h₂ : q * (a / b) ^ 2 = p := by field_simp; linarith
  rw [h₁, h₂, add_comm]

end TauCeti.Manifold
