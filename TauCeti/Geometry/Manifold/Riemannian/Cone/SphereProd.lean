/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.JacobiForm.AmbientStability
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Sphere.Prod
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Lp.ProdLp.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Cone.JacobiForm.ConstantSecondFundamentalFormNormSq
import TauCeti.Geometry.Manifold.Riemannian.Cone.Minimal

/-!
# Stability of the cones over products of spheres

For `p, q ≥ 1` the minimal product of spheres
`S^p(√(p/(p+q))) × S^q(√(q/(p+q))) ⊂ S^(p+q+1)` has `|A|² = p + q`, so the least eigenvalue of
`-Δ - |A|²` on it is `-(p + q)`. The cone over it, `C_{p,q} = {q ‖x‖² = p ‖ξ‖²}`, is a minimal
hypersurface of `ℝ^(p+1) × ℝ^(q+1)` of dimension `p + q + 1` with an isolated singularity at the
origin, and the cone criterion compares `p + q` with `((p + q - 1)/2)²`. Hence `C_{p,q}` is stable
exactly when `p + q ≥ 6`, and it is then strictly stable with weight `|X|`.

The Simons cone `C_{3,3} = {‖x‖ = ‖ξ‖} ⊂ ℝ⁴ × ℝ⁴` is strictly stable, since `-6 + 25/4 > 0`. The
cone over the Clifford torus, `C_{1,1} ⊂ ℝ² × ℝ²`, is not stable.

The cone is parametrized by `(r, x, y) ↦ r (a x, b y)` for `r > 0` and unit vectors `x`, `y`, with
`a² + b² = 1` and `p b² = q a²`. Such `a` and `b` exist by
`TauCeti.Manifold.exists_minimal_radii`.

## Main results

* `TauCeti.Manifold.Cone.range_parametrization_sphereProdMap`: the cone is
  `{z ≠ 0 | b² ‖x‖² = a² ‖ξ‖²}`.
* `TauCeti.Manifold.Cone.range_parametrization_sphereProdMap_self`: for equal radii it is
  `{z ≠ 0 | ‖x‖ = ‖ξ‖}`.
* `TauCeti.Manifold.Cone.isMinimalImmersion_parametrization_sphereProdMap_iff`: the cone is minimal
  exactly when `p b² = q a²`.
* `TauCeti.Manifold.Cone.isAmbientStable_parametrization_sphereProdMap_iff`: a minimal one is
  stable exactly when `6 ≤ p + q`.
* `TauCeti.Manifold.Cone.isAmbientStrictlyStable_parametrization_sphereProdMap_iff`: a minimal one
  is strictly stable with weight `|X|` exactly when `6 ≤ p + q`.
* `TauCeti.Manifold.Cone.isAmbientStrictlyStable_simonsCone`: the Simons cone is strictly stable.
* `TauCeti.Manifold.Cone.not_isAmbientStable_cliffordCone`: the cone over the Clifford torus is not
  stable.

## References

* J. Simons, *Minimal varieties in riemannian manifolds*, Ann. of Math. (2) 88 (1968), 62–105.
* L. Simon, *A Liouville-type theorem for stable minimal hypersurfaces*, Ars Inveniendi Analytica
  (2021), Paper No. 5, §3.
-/

public section

open Bundle CovariantDerivative MeasureTheory Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold.Cone

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b : ℝ}

local notation "SE" => sphere (0 : E) 1
local notation "SF" => sphere (0 : F) 1
local notation "W" => WithLp 2 (E × F)
local notation "incl" => ((↑) : sphere (0 : W) 1 → W)
local notation "∇₀" => leviCivitaConnection 𝓘(ℝ, W) W
/-- The metric `a² g_{S^p} + b² g_{S^q}` of the link: the product of the round metrics of radii
`|a|` and `|b|`, which is the metric induced by `TauCeti.Manifold.sphereProdMap`. -/
local notation "gProd" ha:max hb:max =>
  ContMDiffRiemannianMetric.prodTangentSpace (sphereRoundMetricOfRadius _ (Iff.mpr abs_pos ha))
    (sphereRoundMetricOfRadius _ (Iff.mpr abs_pos hb))

/-! ### The cone as a subset of `E × F` -/

/-- **The equation of the cone over a product of spheres.** The cone over `S^p(|a|) × S^q(|b|)`,
without its vertex, is `{(x, ξ) ≠ 0 | b² ‖x‖² = a² ‖ξ‖²}`. For the minimal radii this is
`{q ‖x‖² = p ‖ξ‖²}`. -/
theorem range_parametrization_sphereProdMap (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    range (parametrization (incl ∘ sphereProdMap (E := E) (F := F) hab)) =
      {z : W | z ≠ 0 ∧ b ^ 2 * ‖z.fst‖ ^ 2 = a ^ 2 * ‖z.snd‖ ^ 2} := by
  ext z
  simp only [mem_range, mem_ofPred_eq, parametrization_def, Function.comp_apply]
  constructor
  · rintro ⟨⟨r, w⟩, rfl⟩
    refine ⟨smul_ne_zero (coe_radiusDomain_pos r).ne' (ne_zero_of_mem_unit_sphere _), ?_⟩
    simp only [WithLp.smul_fst, WithLp.smul_snd, coe_sphereProdMap, WithLp.toLp_fst,
      WithLp.toLp_snd, norm_smul, norm_eq_of_mem_sphere, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  · rintro ⟨hz, h⟩
    obtain ⟨⟨r, u⟩, rfl, -⟩ := exists_parametrization_coe_sphere_eq hz
    simp only [parametrization_def, WithLp.smul_fst, WithLp.smul_snd, norm_smul, mul_pow] at h
    have hu := sq_norm_fst_add_sq_norm_snd_eq_one u
    have h' : b ^ 2 * ‖(u : W).fst‖ ^ 2 = a ^ 2 * ‖(u : W).snd‖ ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (coe_radiusDomain_pos r).ne'))
        (by linear_combination h)
    obtain ⟨w, rfl⟩ := (mem_range_sphereProdMap_iff hab ha hb (u := u)).2
      ⟨by
        rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
        linear_combination (-‖(u : W).fst‖ ^ 2) * hab + h' + a ^ 2 * hu, by
        rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
        linear_combination (-‖(u : W).snd‖ ^ 2) * hab - h' + b ^ 2 * hu⟩
    exact ⟨(r, w), by rw [parametrization_def]⟩

section Stability

variable {p q : ℕ} [Fact (finrank ℝ E = p + 1)] [Fact (finrank ℝ F = q + 1)]

local notation "Ipq" => ModelWithCorners.prod (𝓡 p) (𝓡 q)
local notation "Icone" => ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod (𝓡 p) (𝓡 q))

/-- `E × F` has dimension `p + q + 2`, so its unit sphere is modelled on `𝓡 (p + q + 1)`. -/
private theorem fact_finrank_prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    Fact (finrank ℝ W = p + q + 1 + 1) := ⟨by
  rw [WithLp.finrank_prod, (Fact.out : finrank ℝ E = p + 1), (Fact.out : finrank ℝ F = q + 1)]
  ring⟩

/-- **The cone over a product of spheres `S^p(|a|) × S^q(|b|)` is minimal exactly when
`p b² = q a²`.** -/
theorem isMinimalImmersion_parametrization_sphereProdMap_iff [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    letI : RiemannianBundle (fun z : radiusDomain × (SE × SF) ↦ TangentSpace Icone z) :=
      ⟨(gProd ha hb).cone.toRiemannianMetric⟩
    IsMinimalImmersion Icone ∇₀ (parametrization (incl ∘ sphereProdMap hab)) ↔
      p * b ^ 2 = q * a ^ 2 :=
  have := fact_finrank_prod (E := E) (F := F) (p := p) (q := q)
  (isMinimalImmersion_parametrization_sphere_iff (n := p + q + 1)
    (gProd ha hb)).trans
    (isMinimalImmersion_sphereProdMap_iff hab ha hb)

variable [MeasurableSpace (sphere (0 : E) 1 × sphere (0 : F) 1)]
  [BorelSpace (sphere (0 : E) 1 × sphere (0 : F) 1)]

/-- The comparison of `|A|² = p + q` with the Hardy constant of a cone of dimension `p + q + 1`. -/
private theorem add_two_le_sq_iff {m : ℕ} :
    (((m + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℝ) / 2) ^ 2 ↔ 6 ≤ m + 2) ∧
      (((m + 2 : ℕ) : ℝ) < ((m + 1 : ℝ) / 2) ^ 2 ↔ 6 ≤ m + 2) := by
  have h₁ (h : 6 ≤ m + 2) : ((m + 2 : ℕ) : ℝ) < ((m + 1 : ℝ) / 2) ^ 2 := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
    push_cast
    nlinarith
  have h₂ (h : ((m + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℝ) / 2) ^ 2) : 6 ≤ m + 2 := by
    by_contra! hm
    have : (m : ℝ) ≤ 3 := by exact_mod_cast (by omega : m ≤ 3)
    push_cast at h
    nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  exact ⟨⟨h₂, fun h ↦ (h₁ h).le⟩, ⟨fun h ↦ h₂ h.le, h₁⟩⟩

/-- Stability and strict stability of the cone over a minimal product of spheres. -/
private theorem ambientStable_parametrization_sphereProdMap_iff [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F]
    (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) (hmin : p * b ^ 2 = q * a ^ 2)
    (hp : p ≠ 0) :
    letI : RiemannianBundle (fun z : radiusDomain × (SE × SF) ↦ TangentSpace Icone z) :=
      ⟨(gProd ha hb).cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle
        (ℝ × (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
        (fun z : radiusDomain × (SE × SF) ↦ TangentSpace Icone z) :=
      instIsContinuousRiemannianBundle
        (gProd ha hb).cone.toContinuousRiemannianMetric
    let μ := riemannianVolume Icone (radiusDomain × (SE × SF))
    let χ := parametrization (incl ∘ sphereProdMap hab)
    (IsAmbientStable (I := Icone) ∇₀ χ μ ↔ 6 ≤ p + q) ∧
      (IsAmbientStrictlyStable (I := Icone) ∇₀ χ μ ambientRadialWeight ↔ 6 ≤ p + q) := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp [hp, hb] at hmin
  obtain ⟨m, hm⟩ : ∃ m, p + q = m + 2 := ⟨p + q - 2, by omega⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = p + 1)
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ F = q + 1)
  have := NormedSpace.sphere_nonempty_rclike ℝ (E := E) zero_le_one
  have := NormedSpace.sphere_nonempty_rclike ℝ (E := F) zero_le_one
  have := fact_finrank_prod (E := E) (F := F) (p := p) (q := q)
  let f : SmoothEmbedding Ipq (𝓡 (p + q + 1)) ∞ (SE × SF) (sphere (0 : W) 1) :=
    sphereProdEmbedding hab ha hb
  have hf : ⇑f = sphereProdMap hab := coe_sphereProdEmbedding hab ha hb
  clear_value f
  have h := ambientStable_iff_of_linkSecondFundamentalFormNormSq_eq (gProd ha hb) f
    (m := m) (by rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hm])
    (c := p + q)
  rw [hf] at h
  have h' := h (immersionSecondFundamentalFormNormSq_sphereProdMap_of_minimal hab ha hb hmin)
  rw [← Nat.cast_add, hm] at h'
  rw [hm]
  exact ⟨h'.1.trans add_two_le_sq_iff.1, h'.2.trans add_two_le_sq_iff.2⟩

/-- **Stability of the cones `C_{p,q}`.** The cone over a minimal product of spheres
`S^p(|a|) × S^q(|b|)` with `p ≠ 0` is stable exactly when `p + q ≥ 6`. -/
theorem isAmbientStable_parametrization_sphereProdMap_iff [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F]
    (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) (hmin : p * b ^ 2 = q * a ^ 2)
    (hp : p ≠ 0) :
    letI : RiemannianBundle (fun z : radiusDomain × (SE × SF) ↦ TangentSpace Icone z) :=
      ⟨(gProd ha hb).cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle
        (ℝ × (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
        (fun z : radiusDomain × (SE × SF) ↦ TangentSpace Icone z) :=
      instIsContinuousRiemannianBundle
        (gProd ha hb).cone.toContinuousRiemannianMetric
    IsAmbientStable (I := Icone) ∇₀ (parametrization (incl ∘ sphereProdMap hab))
      (riemannianVolume Icone (radiusDomain × (SE × SF))) ↔ 6 ≤ p + q :=
  (ambientStable_parametrization_sphereProdMap_iff hab ha hb hmin hp).1

/-- **Strict stability of the cones `C_{p,q}`.** The cone over a minimal product of spheres
`S^p(|a|) × S^q(|b|)` with `p ≠ 0` is strictly stable with weight `|X|` exactly when
`p + q ≥ 6`, that is, exactly when it is stable. -/
theorem isAmbientStrictlyStable_parametrization_sphereProdMap_iff [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F]
    (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) (hmin : p * b ^ 2 = q * a ^ 2)
    (hp : p ≠ 0) :
    letI : RiemannianBundle (fun z : radiusDomain × (SE × SF) ↦ TangentSpace Icone z) :=
      ⟨(gProd ha hb).cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle
        (ℝ × (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
        (fun z : radiusDomain × (SE × SF) ↦ TangentSpace Icone z) :=
      instIsContinuousRiemannianBundle
        (gProd ha hb).cone.toContinuousRiemannianMetric
    IsAmbientStrictlyStable (I := Icone) ∇₀ (parametrization (incl ∘ sphereProdMap hab))
      (riemannianVolume Icone (radiusDomain × (SE × SF))) ambientRadialWeight ↔ 6 ≤ p + q :=
  (ambientStable_parametrization_sphereProdMap_iff hab ha hb hmin hp).2

end Stability

/-! ### The Simons cone and the cone over the Clifford torus -/

local notation "ISimons" => ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod (𝓡 3) (𝓡 3))
local notation "IClifford" => ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod (𝓡 1) (𝓡 1))

/-- **The cone over a product of spheres of equal radii is `{‖x‖ = ‖ξ‖}`**, without its vertex:
here `a² = 1/2`, and `E` and `F` are arbitrary. For `E = F = ℝ⁴` it is the Simons cone, and for
`E = F = ℝ²` the cone over the Clifford torus. -/
theorem range_parametrization_sphereProdMap_self (hab : a ^ 2 + a ^ 2 = 1) :
    range (parametrization (incl ∘ sphereProdMap (E := E) (F := F) hab)) =
      {z : W | z ≠ 0 ∧ ‖z.fst‖ = ‖z.snd‖} := by
  have ha : a ≠ 0 := by
    rintro rfl
    norm_num at hab
  rw [range_parametrization_sphereProdMap hab ha ha]
  ext z
  simp only [mem_ofPred_eq, mul_right_inj' (pow_ne_zero 2 ha),
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- **The Simons cone `{‖x‖ = ‖ξ‖} ⊂ ℝ⁴ × ℝ⁴` is strictly stable** with weight `|X|`. It is the
cone over `S³(a) × S³(a)` with `a² = 1/2`; the criterion reads `-6 + 25/4 > 0`. -/
theorem isAmbientStrictlyStable_simonsCone [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [Fact (finrank ℝ E = 3 + 1)] [Fact (finrank ℝ F = 3 + 1)]
    [MeasurableSpace (sphere (0 : E) 1 × sphere (0 : F) 1)]
    [BorelSpace (sphere (0 : E) 1 × sphere (0 : F) 1)] (hab : a ^ 2 + a ^ 2 = 1) (ha : a ≠ 0) :
    letI : RiemannianBundle (fun z : radiusDomain × (SE × SF) ↦ TangentSpace ISimons z) :=
      ⟨(gProd ha ha).cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle
        (ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
        (fun z : radiusDomain × (SE × SF) ↦ TangentSpace ISimons z) :=
      instIsContinuousRiemannianBundle
        (gProd ha ha).cone.toContinuousRiemannianMetric
    IsAmbientStrictlyStable (I := ISimons) ∇₀
      (parametrization (incl ∘ sphereProdMap hab))
      (riemannianVolume ISimons (radiusDomain × (SE × SF))) ambientRadialWeight := by
  exact (isAmbientStrictlyStable_parametrization_sphereProdMap_iff hab ha ha rfl
    three_ne_zero).2 le_rfl

/-- **The cone over the Clifford torus is not stable**: it is the cone `{‖x‖ = ‖ξ‖} ⊂ ℝ² × ℝ²`
over `S¹(a) × S¹(a)` with `a² = 1/2`. -/
theorem not_isAmbientStable_cliffordCone [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [Fact (finrank ℝ E = 1 + 1)] [Fact (finrank ℝ F = 1 + 1)]
    [MeasurableSpace (sphere (0 : E) 1 × sphere (0 : F) 1)]
    [BorelSpace (sphere (0 : E) 1 × sphere (0 : F) 1)] (hab : a ^ 2 + a ^ 2 = 1) (ha : a ≠ 0) :
    letI : RiemannianBundle (fun z : radiusDomain × (SE × SF) ↦ TangentSpace IClifford z) :=
      ⟨(gProd ha ha).cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle
        (ℝ × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
        (fun z : radiusDomain × (SE × SF) ↦ TangentSpace IClifford z) :=
      instIsContinuousRiemannianBundle
        (gProd ha ha).cone.toContinuousRiemannianMetric
    ¬ IsAmbientStable (I := IClifford) ∇₀ (parametrization (incl ∘ sphereProdMap hab))
      (riemannianVolume IClifford (radiusDomain × (SE × SF))) := by
  rw [isAmbientStable_parametrization_sphereProdMap_iff hab ha ha rfl one_ne_zero]
  norm_num

end TauCeti.Manifold.Cone
