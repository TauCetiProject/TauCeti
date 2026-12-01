/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.Geometry.Manifold.Morse.Bott.NormalSubbundle
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.CharacteristicMap
public import TauCeti.Topology.VectorBundle.Section
public import TauCeti.Topology.VectorBundle.Smul
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv

/-!
# Changing the fibre metric of the characteristic map of a negative disc bundle

Let `i : S → M` be a nondegenerate critical submanifold of a function `f`, and let `g` and `g'` be
two fibre metrics on its normal bundle `ν`. Each metric splits `ν` into a negative and a positive
normal bundle, and the negative disc bundles `D_ε(g) ⊆ ν⁻_g` and `D_ε(g') ⊆ ν⁻_{g'}`, the vectors
with `-½ Hessₛ (v, v) ≤ ε`, are different sets. A Morse–Bott normal form `Θ` of `f` along `i`,
with `f (Θ v) = c + ½ Hessₛ (v, v)`, attaches both of them across the level `c`, through the
characteristic maps `(D_ε(g), S_ε(g)) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` and
`(D_ε(g'), S_ε(g')) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})`
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap`). This file compares
them.

Write `P'` for the projection of `ν` onto `ν⁻_{g'}` along `ν⁺_{g'}`. Since `ν⁻_{g'}` and `ν⁺_{g'}`
are orthogonal for the normal Hessian, which is nonnegative on `ν⁺_{g'}`, projecting does not raise
the normal Hessian. So the **negative rescaling**
`ρ v = √(Hessₛ (v, v) / Hessₛ (P' v, P' v)) • P' v`
(`IsNondegenerateCriticalSubmanifold.negativeNormalRescale`) of a vector `v` of `ν⁻_g` lies in
`ν⁻_{g'}` and has the normal Hessian of `v`
(`IsNondegenerateCriticalSubmanifold.normalHessian_negativeNormalRescale`). It is a map of pairs
`(D_ε(g), S_ε(g)) ⟶ (D_ε(g'), S_ε(g'))`
(`IsNondegenerateCriticalSubmanifold.negativeDiscMetricChange`), the identity when `g' = g`
(`IsNondegenerateCriticalSubmanifold.negativeDiscMetricChange_self`).

* **The characteristic maps.** Over a compact submanifold, for every small `ε > 0`, the
  characteristic map of `Θ` for `g` is homotopic, as a map of pairs, to the metric change followed
  by the characteristic map of `Θ` for `g'`
  (`IsNondegenerateCriticalSubmanifold.exists_homotopy_negativeDiscCharacteristicMap_metricChange`),
  so the two induce the same maps on relative singular homology and cohomology
  (`TopPair.Homotopy.congr_singularHomologyMap`). The homotopy is `Θ` applied to the vectors
  `(1 - t + t r) • P' v + (1 - t) • (v - P' v)`, `r = √(Hessₛ (v, v) / Hessₛ (P' v, P' v))`,
  which run from `v` to `ρ v`. Their normal Hessian never exceeds that of `v`: it is
  `Hessₛ (v, v) + 2 t (1 - t) r (1 - r) Hessₛ (P' v, P' v)` when `Hessₛ (v, v) ≤ 0`. So `f` stays
  below `c` on `D_ε(g)` and below `c - ε` on `S_ε(g)` along the homotopy.
* **The Thom pairs.** Read in the Thom pairs `(ν⁻, ν⁻₀)`, the metric change is homotopic to the
  fibrewise isomorphism `P' : ν⁻_g ≅ ν⁻_{g'}`
  (`IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquiv`), through the positive multiples
  `(1 - t + t r) • P' v`, which do not vanish on `S_ε(g)`
  (`nonempty_homotopy_negativeDiscMetricChange_thomPairMapOfFiberwise`, in the namespace
  `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`).

Together, the identifications of the homology across the level with the homology of the Thom pairs
of the negative normal bundles, through the characteristic maps of a normal form for the metrics
`g` and `g'`, differ by the map of Thom pairs of the fibrewise isomorphism `P'`. The twisted Thom
isomorphism is natural along such maps
(`thomPairSingularHomologyIsoTwistedHomology_thomPairMapOfFiberwise`, in the namespace
`TauCeti.VectorBundleOrientationCover`), so these comparisons are the topological input for
comparing, for two fibre metrics, the identifications of the homology across a Morse–Bott level
with the twisted homology of the critical submanifold.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Remark 3.3 and Lemma 3.6.
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Limits Module Set Topology
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

section Linear

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0)
  [I.Boundaryless] [IsManifold I 2 M] [FiniteDimensional ℝ E]
  (h : i.IsNondegenerateCriticalSubmanifold f)
  (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn) {s : S}

/-- The factor `√(Hessₛ (v, v) / Hessₛ (P⁻ v, P⁻ v))` of the negative rescaling, where `P⁻` is the
projection onto the negative normal space of `g` along the positive one. -/
private def rescaleFactor (v : i.isImmersion.NormalSpace s hn) : ℝ :=
  √(h.normalHessian hn s v v /
    h.normalHessian hn s (h.negativeNormalProjection hn g s v)
      (h.negativeNormalProjection hn g s v))

/-- The **negative rescaling** of a normal vector `v` relative to a fibre metric `g`: its
component `P⁻ v` in the negative normal space of `g`, along the positive one, multiplied by
`√(Hessₛ (v, v) / Hessₛ (P⁻ v, P⁻ v))`. For `v` in the negative normal space of any fibre metric
it lies in the negative normal space of `g` and has the normal Hessian of `v`
(`normalHessian_negativeNormalRescale`), so it carries the negative disc and sphere bundles of that
metric to those of `g`. -/
def negativeNormalRescale (s : S) (v : i.isImmersion.NormalSpace s hn) :
    i.isImmersion.NormalSpace s hn :=
  h.rescaleFactor hn g v • h.negativeNormalProjection hn g s v

theorem negativeNormalRescale_def (v : i.isImmersion.NormalSpace s hn) :
    h.negativeNormalRescale hn g s v =
      √(h.normalHessian hn s v v /
          h.normalHessian hn s (h.negativeNormalProjection hn g s v)
            (h.negativeNormalProjection hn g s v)) •
        h.negativeNormalProjection hn g s v :=
  (rfl)

variable {h g}

/-- The negative rescaling relative to `g` lies in the negative normal space of `g`. -/
@[simp]
theorem negativeNormalRescale_mem (v : i.isImmersion.NormalSpace s hn) :
    h.negativeNormalRescale hn g s v ∈ h.negativeNormalSpace hn g s :=
  Submodule.smul_mem _ _ (h.negativeNormalProjection_apply_mem hn g v)

@[simp]
theorem negativeNormalRescale_zero : h.negativeNormalRescale hn g s 0 = 0 := by
  simp [negativeNormalRescale]

/-- The normal Hessian splits along the negative and positive normal spaces of `g` for every
combination of the two components of a normal vector. -/
private theorem normalHessian_smul_negativeNormalProjection_add_smul (a b : ℝ)
    (v : i.isImmersion.NormalSpace s hn) :
    h.normalHessian hn s
        (a • h.negativeNormalProjection hn g s v + b • (v - h.negativeNormalProjection hn g s v))
        (a • h.negativeNormalProjection hn g s v + b • (v - h.negativeNormalProjection hn g s v)) =
      a ^ 2 * h.normalHessian hn s (h.negativeNormalProjection hn g s v)
          (h.negativeNormalProjection hn g s v) +
        b ^ 2 * h.normalHessian hn s (v - h.negativeNormalProjection hn g s v)
          (v - h.negativeNormalProjection hn g s v) := by
  set p := h.negativeNormalProjection hn g s v
  have h₁ : h.normalHessian hn s p (v - p) = 0 :=
    h.normalHessian_eq_zero_of_mem_negativeNormalSpace hn g
      (h.negativeNormalProjection_apply_mem hn g v)
      (h.sub_negativeNormalProjection_apply_mem hn g v)
  have h₂ : h.normalHessian hn s (v - p) p = 0 := by
    rw [(h.isSymm_normalHessian hn s).eq]
    exact h₁
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h₁, h₂]
  ring

private theorem rescaleFactor_nonneg (v : i.isImmersion.NormalSpace s hn) :
    0 ≤ h.rescaleFactor hn g v :=
  Real.sqrt_nonneg _

/-- The factor of the negative rescaling is at most `1`, since projecting onto the negative normal
space does not raise the normal Hessian. -/
private theorem rescaleFactor_le_one (v : i.isImmersion.NormalSpace s hn) :
    h.rescaleFactor hn g v ≤ 1 := by
  rw [rescaleFactor, Real.sqrt_le_one]
  have hle := h.normalHessian_negativeNormalProjection_apply_self_le hn g v
  have hnp := h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g
    (h.negativeNormalProjection_apply_mem hn g v)
  rcases hnp.lt_or_eq with hneg | hzero
  · rw [div_le_one_of_neg hneg]
    exact hle
  · rw [hzero, div_zero]
    exact zero_le_one

/-- For `Hessₛ (v, v) ≤ 0`, the square of the factor of the negative rescaling times
`Hessₛ (P⁻ v, P⁻ v)` is `Hessₛ (v, v)`. -/
private theorem rescaleFactor_sq_mul {v : i.isImmersion.NormalSpace s hn}
    (hv : h.normalHessian hn s v v ≤ 0) :
    h.rescaleFactor hn g v ^ 2 *
        h.normalHessian hn s (h.negativeNormalProjection hn g s v)
          (h.negativeNormalProjection hn g s v) =
      h.normalHessian hn s v v := by
  have hle := h.normalHessian_negativeNormalProjection_apply_self_le hn g v
  rcases eq_or_ne (h.normalHessian hn s (h.negativeNormalProjection hn g s v)
    (h.negativeNormalProjection hn g s v)) 0 with h0 | h0
  · -- The negative component has normal Hessian `0`, so the positive one carries all of `v`'s,
    -- which is then both nonnegative and nonpositive.
    have := h.normalHessian_apply_eq_normalHessian_negativeNormalProjection_add hn g v v
    rw [h0, mul_zero]
    linarith [h.normalHessian_apply_self_nonneg_of_mem_positiveNormalSpace hn g
      (h.sub_negativeNormalProjection_apply_mem hn g v)]
  · rw [rescaleFactor, Real.sq_sqrt (div_nonneg_of_nonpos hv (hle.trans hv)),
      div_mul_cancel₀ _ h0]

/-- **The negative rescaling keeps the normal Hessian of a negative normal vector.** For `v` in
the negative normal space of any fibre metric `g₀`, the negative rescaling of `v` relative to `g`
has the normal Hessian of `v`. -/
theorem normalHessian_negativeNormalRescale
    {g₀ : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn}
    {v : i.isImmersion.NormalSpace s hn} (hv : v ∈ h.negativeNormalSpace hn g₀ s) :
    h.normalHessian hn s (h.negativeNormalRescale hn g s v) (h.negativeNormalRescale hn g s v) =
      h.normalHessian hn s v v := by
  have := normalHessian_smul_negativeNormalProjection_add_smul (h := h) (g := g) hn
    (h.rescaleFactor hn g v) 0 v
  rw [zero_smul, add_zero] at this
  rw [negativeNormalRescale, this, zero_pow two_ne_zero, zero_mul, add_zero,
    rescaleFactor_sq_mul hn
      (h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g₀ hv)]

/-- For a vector of the negative normal space of `g` itself, the negative rescaling relative to `g`
is the identity. -/
theorem negativeNormalRescale_of_mem {v : i.isImmersion.NormalSpace s hn}
    (hv : v ∈ h.negativeNormalSpace hn g s) : h.negativeNormalRescale hn g s v = v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact negativeNormalRescale_zero hn
  rw [negativeNormalRescale_def, h.negativeNormalProjection_apply_of_mem hn g hv,
    div_self (h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn g hv hv0).ne,
    Real.sqrt_one, one_smul]

/-- The negative component of a vector with negative normal Hessian, scaled by `1 - t + t r` for
`t ∈ [0, 1]`, `r` the factor of the negative rescaling, does not vanish. -/
private theorem rescaleFactor_smul_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {v : i.isImmersion.NormalSpace s hn} (hv : h.normalHessian hn s v v < 0) :
    ((1 - t) + t * h.rescaleFactor hn g v) • h.negativeNormalProjection hn g s v ≠ 0 := by
  have hPv : h.normalHessian hn s (h.negativeNormalProjection hn g s v)
      (h.negativeNormalProjection hn g s v) < 0 :=
    (h.normalHessian_negativeNormalProjection_apply_self_le hn g v).trans_lt hv
  have hP0 : h.negativeNormalProjection hn g s v ≠ 0 := fun h0 ↦ by simp [h0] at hPv
  have hr : 0 < h.rescaleFactor hn g v := Real.sqrt_pos.2 (div_pos_of_neg_of_neg hv hPv)
  refine smul_ne_zero (ne_of_gt ?_) hP0
  obtain ⟨h0, h1⟩ := ht
  rcases h1.lt_or_eq with h1 | h1
  · nlinarith [mul_nonneg h0 hr.le]
  · rw [h1]
    linarith

variable (h g) in
/-- The vectors `(1 - t + t r) • P⁻ v + (1 - t) • (v - P⁻ v)` along which a normal vector `v` is
deformed to its negative rescaling relative to `g`, where `r` is the factor of the rescaling. -/
private def rescalePath (t : ℝ) (v : i.isImmersion.NormalSpace s hn) :
    i.isImmersion.NormalSpace s hn :=
  ((1 - t) + t * h.rescaleFactor hn g v) • h.negativeNormalProjection hn g s v +
    (1 - t) • (v - h.negativeNormalProjection hn g s v)

private theorem rescalePath_zero (v : i.isImmersion.NormalSpace s hn) :
    h.rescalePath hn g 0 v = v := by
  simp [rescalePath]

private theorem rescalePath_one (v : i.isImmersion.NormalSpace s hn) :
    h.rescalePath hn g 1 v = h.negativeNormalRescale hn g s v := by
  simp [rescalePath, negativeNormalRescale]

private theorem rescalePath_zero_right (t : ℝ) :
    h.rescalePath hn g t (0 : i.isImmersion.NormalSpace s hn) = 0 := by
  simp [rescalePath]

/-- **The deformation to the negative rescaling does not raise the normal Hessian.** -/
private theorem normalHessian_rescalePath_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (v : i.isImmersion.NormalSpace s hn) :
    h.normalHessian hn s (h.rescalePath hn g t v) (h.rescalePath hn g t v) ≤
      h.normalHessian hn s v v := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have hsplit := h.normalHessian_apply_eq_normalHessian_negativeNormalProjection_add hn g v v
  rw [rescalePath, normalHessian_smul_negativeNormalProjection_add_smul]
  set r := h.rescaleFactor hn g v
  set B := h.normalHessian hn s (h.negativeNormalProjection hn g s v)
    (h.negativeNormalProjection hn g s v)
  set Q := h.normalHessian hn s (v - h.negativeNormalProjection hn g s v)
    (v - h.negativeNormalProjection hn g s v)
  have hB : B ≤ 0 := h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g
    (h.negativeNormalProjection_apply_mem hn g v)
  have hr₀ : 0 ≤ r := rescaleFactor_nonneg hn v
  have hr₁ : r ≤ 1 := rescaleFactor_le_one hn v
  rw [hsplit]
  rcases le_or_gt (B + Q) 0 with hv | hv
  · -- Writing `B + Q = r² B`, the difference is `2 t (1 - t) r (1 - r) B ≤ 0`.
    have hr2 : r ^ 2 * B = B + Q := (rescaleFactor_sq_mul hn (hsplit ▸ hv)).trans hsplit
    have hprod : 0 ≤ t * (1 - t) * r * (1 - r) :=
      mul_nonneg (mul_nonneg (mul_nonneg ht₀ (sub_nonneg.2 ht₁)) hr₀) (sub_nonneg.2 hr₁)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hprod hB]
  · -- If `Hessₛ (v, v) > 0`, the factor vanishes and the path scales `v` by `1 - t`.
    have hr : r = 0 := Real.sqrt_eq_zero'.2 (div_nonpos_of_nonneg_of_nonpos (hsplit ▸ hv).le hB)
    rw [hr, mul_zero, add_zero]
    have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith
    nlinarith

/-- Along the deformation of a normal vector `x` to its negative rescaling relative to `g`, a map
`Θ` in the Morse–Bott normal form `f (Θ y) = c + ½ Hessₛ (y, y)` on `O` keeps `f` at most
`c + ½ Hessₛ (x, x)`, as long as the deformation stays in `O`. -/
private theorem apply_rescalePath_le {P : Type*}
    {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)} {c : ℝ}
    (hΘf : ∀ x ∈ O, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hxO : (⟨x.proj, h.rescalePath hn g t x.snd⟩ :
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈ O) :
    f (Θ ⟨x.proj, h.rescalePath hn g t x.snd⟩) ≤
      c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd := by
  rw [hΘf _ hxO]
  have := normalHessian_rescalePath_le (h := h) (g := g) hn ht x.snd
  dsimp only
  linarith

end Linear

section Topology

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- The negative component of a normal vector relative to a smooth fibre metric, scaled by
`1 - t + t r` with `r` the factor of the negative rescaling, is continuous on `[0, 1]` times the
total space of the normal bundle. The factor `r` jumps where the negative component vanishes, but
`1 - t + t r` lies in `[0, 1]`. -/
private theorem continuous_rescaleFactor_smul (h : i.IsNondegenerateCriticalSubmanifold f)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    Continuous fun p : unitInterval × TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) p.2.proj
        (((1 - p.1 : ℝ) + p.1 * h.rescaleFactor hn g.toRiemannianMetric p.2.snd) •
          h.negativeNormalProjection hn g.toRiemannianMetric p.2.proj p.2.snd) := by
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  set Pm := h.negativeNormalProjection hn g.toRiemannianMetric
  set X := unitInterval × TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn)
  have hP : Continuous fun p : X ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) p.2.proj
        (Pm p.2.proj p.2.snd) :=
    (contMDiff_negativeNormalProjection hn h (k := ∞) (by simp)
      (fun s ↦ (hf s).of_le (by simp)) hdim g).continuous.comp continuous_snd
  have hH : Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      h.normalHessian hn v.proj v.snd v.snd :=
    (h.contMDiff_normalHessian_apply_self hn (k := ∞) (by simp)
      (fun s ↦ (hf s).of_le (by simp)) hdim).continuous
  refine hP.smul_totalSpace_of_norm_le (C := 1) (fun p ↦ ?_) fun p hp ↦ ?_
  · have hr₀ := rescaleFactor_nonneg (h := h) (g := g.toRiemannianMetric) hn p.2.snd
    have hr₁ := rescaleFactor_le_one (h := h) (g := g.toRiemannianMetric) hn p.2.snd
    obtain ⟨ht₀, ht₁⟩ := p.1.property
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  · -- Where the negative component is nonzero, its normal Hessian is negative, so the factor is
    -- continuous.
    have hneg := h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn g.toRiemannianMetric
      (h.negativeNormalProjection_apply_mem hn _ p.2.snd) hp
    have hc : ContinuousAt (fun q : X ↦ h.normalHessian hn q.2.proj q.2.snd q.2.snd /
        h.normalHessian hn q.2.proj (Pm q.2.proj q.2.snd) (Pm q.2.proj q.2.snd)) p :=
      ((hH.comp continuous_snd).continuousAt).div ((hH.comp hP).continuousAt) hneg.ne
    exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).continuousAt).add
      ((continuous_subtypeVal.comp continuous_fst).continuousAt.mul hc.sqrt)

/-- The deformation of normal vectors to their negative rescalings relative to a smooth fibre
metric is continuous on `[0, 1]` times the total space of the normal bundle. -/
private theorem continuous_rescalePath (h : i.IsNondegenerateCriticalSubmanifold f)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    Continuous fun p : unitInterval × TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) p.2.proj
        (h.rescalePath hn g.toRiemannianMetric p.1 p.2.snd) := by
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  set Pm := h.negativeNormalProjection hn g.toRiemannianMetric
  set X := unitInterval × TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn)
  have hP : Continuous fun p : X ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) p.2.proj
        (Pm p.2.proj p.2.snd) :=
    (contMDiff_negativeNormalProjection hn h (k := ∞) (by simp)
      (fun s ↦ (hf s).of_le (by simp)) hdim g).continuous.comp continuous_snd
  -- The positive component, rescaled by `1 - t`.
  have h₂ : Continuous fun p : X ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) p.2.proj
        ((1 - p.1 : ℝ) • (p.2.snd - Pm p.2.proj p.2.snd)) :=
    (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul_totalSpace
      ((continuous_snd : Continuous fun p : X ↦ p.2).sub_totalSpace ℝ hP)
  exact (continuous_rescaleFactor_smul hn h hf hdim g).add_totalSpace ℝ h₂

/-- Over an open neighbourhood `O` of the zero section, the normal vectors whose whole
deformation to their negative rescaling relative to a smooth fibre metric stays in `O` form an
open neighbourhood of the zero section, since `[0, 1]` is compact. -/
private theorem exists_isOpen_forall_rescalePath_mem (h : i.IsNondegenerateCriticalSubmanifold f)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim; IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∃ W : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn), IsOpen W ∧
      (∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ W) ∧
      ∀ v ∈ W, ∀ t : unitInterval,
        (⟨v.proj, h.rescalePath hn g.toRiemannianMetric t v.snd⟩ :
          TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈ O := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  set K : unitInterval × TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) := fun p ↦
    TotalSpace.mk' P p.2.proj (h.rescalePath hn g.toRiemannianMetric p.1 p.2.snd)
  have hKc : Continuous K := continuous_rescalePath hn h hf hdim g
  refine ⟨(Prod.snd '' (K ⁻¹' O)ᶜ)ᶜ,
    (isClosedMap_snd_of_compactSpace _ (hO.preimage hKc).isClosed_compl).isOpen_compl,
    fun s ⟨p, hp, hps⟩ ↦ hp ?_, fun v hv t ↦ by_contra fun hvt ↦ hv ⟨(t, v), hvt, rfl⟩⟩
  obtain ⟨t, w⟩ := p
  obtain rfl : w = zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s := hps
  simpa [K, zeroSection, rescalePath_zero_right] using hzO s

/-- The negative rescaling relative to a smooth fibre metric is continuous on the total space of
the normal bundle. -/
private theorem continuous_negativeNormalRescale (h : i.IsNondegenerateCriticalSubmanifold f)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj
        (h.negativeNormalRescale hn g.toRiemannianMetric v.proj v.snd) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  refine ((continuous_rescalePath hn h hf hdim g).comp
    (continuous_const.prodMk continuous_id : Continuous fun v ↦ ((1 : unitInterval), v))).congr
    fun v ↦ ?_
  simp only [comp_apply, Icc.coe_one, rescalePath_one]

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ S] in
/-- The negative rescaling of a vector of the negative normal space of one fibre metric `g`,
relative to a second fibre metric `g'`, has the same negative normal gauge. -/
private theorem negativeNormalGauge_negativeNormalRescale
    (h : i.IsNondegenerateCriticalSubmanifold f)
    {g g' : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn} {F' : Type*} {ε : ℝ}
    (v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s) :
    h.negativeNormalGauge hn g' F' ε
        ⟨v.proj, ⟨h.negativeNormalRescale hn g' v.proj v.snd, negativeNormalRescale_mem hn _⟩⟩ =
      h.negativeNormalGauge hn g F' ε v := by
  simp only [IsCriticalSubmanifold.negativeNormalGauge_apply]
  rw [normalHessian_negativeNormalRescale hn v.snd.property]

/-- The negative rescaling relative to `g'` is continuous from the total space of the negative
normal spaces of `g` to that of the negative normal spaces of `g'`, both with the topology of a
subspace of the normal bundle. -/
private theorem continuous_negativeNormalRescale_subbundle
    (h : i.IsNondegenerateCriticalSubmanifold f) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g'.toRiemannianMetric)
    Continuous fun v : TotalSpace F' (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
      (⟨v.proj, ⟨h.negativeNormalRescale hn g'.toRiemannianMetric v.proj v.snd,
        negativeNormalRescale_mem hn _⟩⟩ :
          TotalSpace F' fun s ↦ h.negativeNormalSpace hn g'.toRiemannianMetric s) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g'.toRiemannianMetric)
  rw [(isEmbedding_totalSpace_subbundle P F'
    (h.negativeNormalSpace hn g'.toRiemannianMetric)).continuous_iff]
  exact (continuous_negativeNormalRescale hn h hf hdim g').comp
    (isEmbedding_totalSpace_subbundle P F'
      (h.negativeNormalSpace hn g.toRiemannianMetric)).continuous

/-- **The metric change of the negative disc-sphere pair.** Let `i` be a nondegenerate critical
submanifold of `f`, with `f` smooth along it, and let `g` and `g'` be smooth fibre metrics on its
normal bundle. Give the negative normal spaces of both metrics the topology of a subspace of the
normal bundle. For every `ε`, the negative rescaling relative to `g'`
(`negativeNormalRescale`), which carries a vector `v` of the negative normal space of `g` to the
vector `√(Hessₛ (v, v) / Hessₛ (P' v, P' v)) • P' v` of the negative normal space of `g'`, `P'` the
projection along the positive normal space of `g'`, is a map of pairs
`(D_ε(g), S_ε(g)) ⟶ (D_ε(g'), S_ε(g'))` between the disc-sphere pairs of the gauges
`IsCriticalSubmanifold.negativeNormalGauge`, since it keeps the normal Hessian
(`normalHessian_negativeNormalRescale`). -/
def negativeDiscMetricChange (h : i.IsNondegenerateCriticalSubmanifold f)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*)
    (ε : ℝ) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g'.toRiemannianMetric)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F' ε) ⟶
      gaugeDiscSpherePair (h.negativeNormalGauge hn g'.toRiemannianMetric F' ε) :=
  letI := i.normalSpaceFiberBundle hn hdim
  letI := i.normalSpaceVectorBundle hn hdim
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g'.toRiemannianMetric)
  have hmem (v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε)) :
      (⟨v.val.proj, ⟨h.negativeNormalRescale hn g'.toRiemannianMetric v.val.proj v.val.snd,
        negativeNormalRescale_mem hn _⟩⟩ :
          TotalSpace F' fun s ↦ h.negativeNormalSpace hn g'.toRiemannianMetric s) ∈
        gaugeDiscBundle (h.negativeNormalGauge hn g'.toRiemannianMetric F' ε) := by
    rw [mem_gaugeDiscBundle, negativeNormalGauge_negativeNormalRescale]
    exact mem_gaugeDiscBundle.1 v.property
  TopPair.ofInclusionMap _ _
    ⟨fun v ↦ ⟨_, hmem v⟩,
      ((continuous_negativeNormalRescale_subbundle hn h hf hdim g g' F').comp
        continuous_subtypeVal).subtype_mk hmem⟩
    fun v hv ↦ by
      rw [mem_gaugeSphereBundle]
      exact (negativeNormalGauge_negativeNormalRescale hn h _).trans (mem_gaugeSphereBundle.1 hv)

@[simp]
theorem coe_negativeDiscMetricChange_fst_apply (h : i.IsNondegenerateCriticalSubmanifold f)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*)
    (ε : ℝ) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g'.toRiemannianMetric)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε),
      (TopPair.Hom.fst (h.negativeDiscMetricChange hn hf hdim g g' F' ε) v).val =
        ⟨v.val.proj, ⟨h.negativeNormalRescale hn g'.toRiemannianMetric v.val.proj v.val.snd,
          negativeNormalRescale_mem hn _⟩⟩ := by
  simp [negativeDiscMetricChange]

@[simp]
theorem coe_negativeDiscMetricChange_snd_apply (h : i.IsNondegenerateCriticalSubmanifold f)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*)
    (ε : ℝ) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g'.toRiemannianMetric)
    ∀ v : gaugeSphereBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε),
      (TopPair.Hom.snd (h.negativeDiscMetricChange hn hf hdim g g' F' ε) v).val =
        ⟨v.val.proj, ⟨h.negativeNormalRescale hn g'.toRiemannianMetric v.val.proj v.val.snd,
          negativeNormalRescale_mem hn _⟩⟩ := by
  simp [negativeDiscMetricChange]

/-- For a single fibre metric the metric change of the negative disc-sphere pair is the
identity. -/
@[simp]
theorem negativeDiscMetricChange_self (h : i.IsNondegenerateCriticalSubmanifold f)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*)
    (ε : ℝ) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    h.negativeDiscMetricChange hn hf hdim g g F' ε = 𝟙 _ := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ Subtype.ext ?_)
  obtain ⟨⟨s, w⟩, hw⟩ := v
  rw [coe_negativeDiscMetricChange_fst_apply]
  exact congrArg (TotalSpace.mk s) (Subtype.ext (negativeNormalRescale_of_mem hn w.property))

/-- The negative components relative to `g'` of the vectors of the negative normal bundle of `g`,
scaled by `1 - t + t r` with `r` the factor of the negative rescaling, form a continuous map from
`[0, 1]` times the total space of the negative normal spaces of `g` to that of `g'`, both with the
topology of a subspace of the normal bundle. -/
private theorem continuous_rescaleFactor_smul_subbundle (h : i.IsNondegenerateCriticalSubmanifold f)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g'.toRiemannianMetric)
    Continuous fun p : unitInterval ×
        TotalSpace F' (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
      (⟨p.2.proj, ⟨((1 - p.1 : ℝ) + p.1 * h.rescaleFactor hn g'.toRiemannianMetric
          (p.2.snd : i.isImmersion.NormalSpace p.2.proj hn)) •
          h.negativeNormalProjection hn g'.toRiemannianMetric p.2.proj p.2.snd,
        Submodule.smul_mem _ _ (h.negativeNormalProjection_apply_mem hn _ _)⟩⟩ :
          TotalSpace F' fun s ↦ h.negativeNormalSpace hn g'.toRiemannianMetric s) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g'.toRiemannianMetric)
  rw [(isEmbedding_totalSpace_subbundle P F'
    (h.negativeNormalSpace hn g'.toRiemannianMetric)).continuous_iff]
  exact (continuous_rescaleFactor_smul hn h hf hdim g').comp (continuous_fst.prodMk
    ((isEmbedding_totalSpace_subbundle P F'
      (h.negativeNormalSpace hn g.toRiemannianMetric)).continuous.comp continuous_snd))

/-- Two maps of pairs from the negative disc-sphere pair of `g` to the Thom pair of the negative
normal bundle of `g'`, one the negative rescaling relative to `g'` and the other the projection
`P'` along the positive normal spaces of `g'`, are homotopic through the positive multiples of
`P'`. -/
private theorem nonempty_homotopy_of_fst_apply_eq (h : i.IsNondegenerateCriticalSubmanifold f)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*)
    {ε : ℝ} (hε : 0 < ε) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g'.toRiemannianMetric)
    ∀ A B : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F' ε) ⟶
      thomPair F' (fun s ↦ h.negativeNormalSpace hn g'.toRiemannianMetric s),
      (∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε),
        TopPair.Hom.fst A v =
          ⟨v.val.proj, ⟨h.negativeNormalRescale hn g'.toRiemannianMetric v.val.proj v.val.snd,
            negativeNormalRescale_mem hn _⟩⟩) →
      (∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε),
        TopPair.Hom.fst B v =
          ⟨v.val.proj, ⟨h.negativeNormalProjection hn g'.toRiemannianMetric v.val.proj v.val.snd,
            h.negativeNormalProjection_apply_mem hn _ _⟩⟩) →
      Nonempty (TopPair.Homotopy A B) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g'.toRiemannianMetric)
  set ρ := h.negativeNormalGauge hn g.toRiemannianMetric F' ε
  intro A B hAv hBv
  -- Precompose with the identification of `(D_ρ, S_ρ)` with a pair of the form `(X, B)`, whose
  -- maps of pairs to the Thom pair are those induced by their maps of ambient spaces.
  set e := TopPair.ofSubsetPreimageValIso
    (X := TopCat.of (TotalSpace F' fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s))
    (gaugeSphereBundle_subset_gaugeDiscBundle ρ)
  have he (C : _ ⟶ thomPair F' (fun s ↦ h.negativeNormalSpace hn g'.toRiemannianMetric s))
      (v : gaugeDiscBundle ρ) : (TopPair.Hom.fst (e.hom ≫ C)).hom v = TopPair.Hom.fst C v := by
    -- `erw`: a point of `gaugeDiscBundle ρ` is a point of the ambient space of the pair only up to
    -- unfolding `TopPair.ofInclusion`, which `rw` does not see through.
    erw [TopPair.Hom.fst_comp, CategoryTheory.comp_apply,
      TopPair.ofSubsetPreimageValIso_hom_fst_apply]
  let F : ContinuousMap.Homotopy (TopPair.Hom.fst (e.hom ≫ A)).hom
      (TopPair.Hom.fst (e.hom ≫ B)).hom :=
    { toFun := fun p ↦ ⟨p.2.val.proj, ⟨((1 - unitInterval.symm p.1 : ℝ) +
          unitInterval.symm p.1 * h.rescaleFactor hn g'.toRiemannianMetric
            (p.2.val.snd : i.isImmersion.NormalSpace p.2.val.proj hn)) •
          h.negativeNormalProjection hn g'.toRiemannianMetric p.2.val.proj p.2.val.snd,
        Submodule.smul_mem _ _ (h.negativeNormalProjection_apply_mem hn _ _)⟩⟩
      continuous_toFun := (continuous_rescaleFactor_smul_subbundle hn h hf hdim g g' F').comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd))
      map_zero_left := fun v ↦ by
        refine Eq.trans ?_ ((he A v).trans (hAv v)).symm
        simp only [negativeNormalRescale, unitInterval.symm_zero, Icc.coe_one, sub_self,
          zero_add, one_mul]
        -- The two sides differ only in the type through which `v` is seen.
        rfl
      map_one_left := fun v ↦ by
        refine Eq.trans ?_ ((he B v).trans (hBv v)).symm
        simp only [unitInterval.symm_one, Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul]
        -- The two sides differ only in the type through which `v` is seen.
        rfl }
  -- On the sphere bundle the factor is positive and the projection is nonzero.
  have H := TopPair.ofSubsetHomotopy (B := Subtype.val ⁻¹' gaugeSphereBundle ρ)
    (B' := zeroSectionCompl F' fun s ↦ h.negativeNormalSpace hn g'.toRiemannianMetric s) F
    fun t v hv ↦ (mem_zeroSectionCompl (F := F')
      (E := fun s ↦ h.negativeNormalSpace hn g'.toRiemannianMetric s)).2 fun h0 ↦ by
        have hS := (IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge hn hε
          (P := P)).1 (mem_preimage.1 hv)
        rw [IsCriticalSubmanifold.mem_negativeSphereBundle] at hS
        exact rescaleFactor_smul_ne_zero hn (unitInterval.symm t).property (by linarith [hS.2])
          (congrArg Subtype.val h0)
  have H' : TopPair.Homotopy (e.hom ≫ A) (e.hom ≫ B) :=
    cast (by congr 1 <;> exact TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _)) H
  have H'' := H'.comp (TopPair.Homotopy.refl e.inv)
  rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at H''
  exact ⟨H''⟩

/-- **The metric change of the negative disc-sphere pair in the Thom pairs.** Let `i` be a
nondegenerate critical submanifold of `f` of constant Morse index, with `f` smooth along it, and let
`g` and `g'` be smooth fibre metrics on its normal bundle. Give the negative normal spaces of both
metrics the topology of a subspace of the normal bundle, and let `ε > 0`. Then the metric change
`(D_ε(g), S_ε(g)) ⟶ (D_ε(g'), S_ε(g'))` (`negativeDiscMetricChange`), followed by the inclusion
into the Thom pair `(ν⁻_{g'}, ν⁻_{g'} ∖ 0)`, is homotopic as a map of pairs to the inclusion of
`(D_ε(g), S_ε(g))` into the Thom pair `(ν⁻_g, ν⁻_g ∖ 0)` followed by the map of Thom pairs of the
fibrewise isomorphism `ν⁻_g ≅ ν⁻_{g'}` given by projecting along the positive normal spaces of
`g'` (`negativeNormalSpaceEquiv`). The homotopy runs through positive multiples of the projection,
which do not vanish on `S_ε(g)`. -/
theorem nonempty_homotopy_negativeDiscMetricChange_thomPairMapOfFiberwise
    (h : i.IsNondegenerateCriticalSubmanifold f) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hr : ∀ s, manifoldMorseIndex I f (i s) = r) (F' : Type*) {ε : ℝ} (hε : 0 < ε) :
    haveI : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
    haveI : IsManifold J (∞ + 1) S := .of_le (n := ∞) (by simp)
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g'.toRiemannianMetric)
    Nonempty (TopPair.Homotopy
      (h.negativeDiscMetricChange hn hf hdim g g' F' ε ≫
        gaugeDiscSpherePairMap (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
          h.toIsCriticalSubmanifold g'.toRiemannianMetric (by simp) (fun s ↦ (hf s).of_le (by simp))
          hdim hε))
      (gaugeDiscSpherePairMap (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
          h.toIsCriticalSubmanifold g.toRiemannianMetric (by simp) (fun s ↦ (hf s).of_le (by simp))
          hdim hε) ≫
        thomPairMapOfFiberwise (g := ContinuousMap.id S)
          (φ := fun s ↦ (h.negativeNormalSpaceEquiv hn g.toRiemannianMetric
            g'.toRiemannianMetric s).toContinuousLinearEquiv)
          (h.continuous_negativeNormalSpaceEquiv hn (k := ∞) (by simp)
            (fun s ↦ (hf s).of_le (by simp)) hdim g' g hr))) := by
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := .of_le (n := ∞) (by simp)
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g'.toRiemannianMetric)
  -- `erw`: a point of `gaugeDiscBundle` is a point of the ambient space of the pair only up to
  -- unfolding `TopPair.ofInclusion`, which `rw` does not see through.
  refine nonempty_homotopy_of_fst_apply_eq hn h hf hdim g g' F' hε _ _ (fun v ↦ ?_) (fun v ↦ ?_)
  · erw [TopPair.Hom.fst_comp, CategoryTheory.comp_apply, gaugeDiscSpherePairMap_fst_apply]
    exact coe_negativeDiscMetricChange_fst_apply hn h hf hdim g g' F' ε v
  · erw [TopPair.Hom.fst_comp, CategoryTheory.comp_apply, gaugeDiscSpherePairMap_fst_apply,
      thomPairMapOfFiberwise_fst_apply]
    refine injective_totalSpace_subbundle P F' (h.negativeNormalSpace hn g'.toRiemannianMetric) ?_
    simp only [TotalSpace.mk.injEq]
    exact ⟨rfl, heq_of_eq (h.coe_negativeNormalSpaceEquiv_apply hn g.toRiemannianMetric
      g'.toRiemannianMetric v.val.snd)⟩

/-- Two maps of pairs `(D_ε(g), S_ε(g)) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})`, given on the disc bundle by
a map `Θ` and by `Θ` after the negative rescaling relative to `g'`, are homotopic as soon as `Θ` is
continuous and in the Morse–Bott normal form on a set `O` containing the deformation of the vectors
of `D_ε(g)` to their negative rescalings. -/
private theorem nonempty_homotopy_of_forall_mem (h : i.IsNondegenerateCriticalSubmanifold f)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*)
    {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hΘ : ContinuousOn Θ O) {c : ℝ}
    (hΘf : ∀ x ∈ O, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) {ε : ℝ}
    (hε : 0 < ε)
    (hDO : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ v ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε, ∀ t : unitInterval,
        (⟨v.proj, h.rescalePath hn g'.toRiemannianMetric t v.snd⟩ :
          TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈ O) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∀ A B : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F' ε) ⟶
        sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
      (∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε),
        (TopPair.Hom.fst A v).val = Θ ⟨v.val.proj, v.val.snd⟩) →
      (∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε),
        (TopPair.Hom.fst B v).val =
          Θ ⟨v.val.proj, h.negativeNormalRescale hn g'.toRiemannianMetric v.val.proj v.val.snd⟩) →
      Nonempty (TopPair.Homotopy A B) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  set ρ := h.negativeNormalGauge hn g.toRiemannianMetric F' ε
  intro A B hA hB
  -- `K t v` deforms `v`, read in the normal bundle, to its negative rescaling relative to `g'`.
  set K : unitInterval × gaugeDiscBundle ρ → TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn :=
    fun p ↦ ⟨p.2.val.proj, h.rescalePath hn g'.toRiemannianMetric p.1 p.2.val.snd⟩ with hK
  have hKO (p : unitInterval × gaugeDiscBundle ρ) : K p ∈ O :=
    hDO _ ((IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 p.2.property) p.1
  -- Along the deformation the normal Hessian, hence `f ∘ Θ`, does not increase.
  have hfK (p : unitInterval × gaugeDiscBundle ρ) :
      f (Θ (K p)) ≤ c + 2⁻¹ * h.normalHessian hn p.2.val.proj p.2.val.snd p.2.val.snd :=
    apply_rescalePath_le (x := ⟨p.2.val.proj, p.2.val.snd⟩) hn hΘf p.1.property (hKO p)
  let F : ContinuousMap.Homotopy (TopPair.Hom.fst A).hom (TopPair.Hom.fst B).hom :=
    { toFun := fun p ↦ ⟨Θ (K p), (hfK p).trans (by
        linarith [h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn _
          p.2.val.snd.property])⟩
      continuous_toFun := (hΘ.comp_continuous ((continuous_rescalePath hn h hf hdim g').comp
          (continuous_fst.prodMk ((isEmbedding_totalSpace_subbundle P F'
            (h.negativeNormalSpace hn g.toRiemannianMetric)).continuous.comp
              (continuous_subtypeVal.comp continuous_snd)))) hKO).subtype_mk _
      map_zero_left := fun v ↦ Subtype.ext ((congrArg Θ (by simp [hK, rescalePath_zero])).trans
        (hA v).symm)
      map_one_left := fun v ↦ Subtype.ext ((congrArg Θ (by simp [hK, rescalePath_one])).trans
        (hB v).symm) }
  refine ⟨cast ?_ (TopPair.ofInclusionHomotopy (hst := gaugeSphereBundle_subset_gaugeDiscBundle ρ)
    (hst' := sublevel_mono f (show c - ε ≤ c + ε by linarith)) F fun t v hv ↦ ?_)⟩
  · congr 1 <;> exact TopPair.hom_ext_of_fst _
      ((TopPair.ofInclusionMap_fst _ _).trans (TopCat.ofHom_hom _))
  · -- On the sphere bundle `-½ Hessₛ (v, v) = ε`, so the deformation stays in `{f ≤ c - ε}`.
    have hS := (IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge hn hε (P := P)).1 hv
    rw [IsCriticalSubmanifold.mem_negativeSphereBundle] at hS
    exact (hfK (t, v)).trans (by linarith [hS.2])

variable [T2Space S] [CompactSpace S]

/-- **Changing the fibre metric of the characteristic map of a negative disc bundle.** Let `i` be a
compact nondegenerate critical submanifold of a smooth function `f` on a boundaryless manifold, and
let `g` and `g'` be smooth fibre metrics on its normal bundle. Let `Θ` be a map from the total space
of the normal bundle to `M`, continuous on an open neighbourhood `O` of the zero section, which puts
`f` in the Morse–Bott normal form `f (Θ x) = c + ½ Hessₛ (x, x)` on `O`.

Then there is a `δ > 0` such that for every `0 < ε ≤ δ` the negative disc bundles `D_ε(g)` and
`D_ε(g')` lie in `O`, and the characteristic map `(D_ε(g), S_ε(g)) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})`
of `Θ` for `g` is homotopic, as a map of pairs, to the metric change
`(D_ε(g), S_ε(g)) ⟶ (D_ε(g'), S_ε(g'))` (`negativeDiscMetricChange`) followed by the
characteristic map of `Θ` for `g'`. -/
theorem exists_homotopy_negativeDiscCharacteristicMap_metricChange
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*)
    {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)} (hO : IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : ContinuousOn Θ O) {c : ℝ}
    (hΘf : ∀ x ∈ O, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g'.toRiemannianMetric)
    ∃ δ > 0, ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∃ (hD : h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆ O)
        (hD' : h.negativeDiscBundle hn P g'.toRiemannianMetric ε ⊆ O),
        Nonempty (TopPair.Homotopy
          (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F' hε (hΘ.mono hD)
            fun x hx ↦ hΘf x (hD hx))
          (h.negativeDiscMetricChange hn (fun s ↦ hfs (i s)) hdim g g' F' ε ≫
            h.negativeDiscCharacteristicMap hn g'.toRiemannianMetric F' hε (hΘ.mono hD')
              fun x hx ↦ hΘf x (hD' hx))) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  -- The vectors of `W` keep their whole deformation to the negative rescaling relative to `g'` in
  -- `O`, and small negative disc bundles of `g` lie in `W`, those of `g'` in `O`.
  obtain ⟨W, hWo, hzW, hWK⟩ :=
    exists_isOpen_forall_rescalePath_mem hn h (fun s ↦ hfs (i s)) hdim g' hO hzO
  obtain ⟨δ₁, hδ₁, hδ₁W⟩ := h.exists_pos_negativeDiscBundle_subset hn hfs hdim g hWo hzW
  obtain ⟨δ₂, hδ₂, hδ₂O⟩ := h.exists_pos_negativeDiscBundle_subset hn hfs hdim g' hO hzO
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hεδ ↦ ?_⟩
  have hDW : h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆ W :=
    (h.negativeDiscBundle_mono hn P _ (hεδ.trans (min_le_left _ _))).trans hδ₁W
  have hD : h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆ O := fun v hv ↦ by
    simpa [rescalePath_zero] using hWK v (hDW hv) 0
  have hD' : h.negativeDiscBundle hn P g'.toRiemannianMetric ε ⊆ O :=
    (h.negativeDiscBundle_mono hn P _ (hεδ.trans (min_le_right _ _))).trans hδ₂O
  refine ⟨hD, hD', nonempty_homotopy_of_forall_mem hn h (fun s ↦ hfs (i s)) hdim g g' F' hΘ hΘf hε
    (fun v hv ↦ hWK v (hDW hv)) _ _
    (IsCriticalSubmanifold.coe_negativeDiscCharacteristicMap_fst_apply hn _ _ F' hε _ _)
    fun v ↦ ?_⟩
  -- `erw`: a point of `gaugeDiscBundle` is a point of the ambient space of the pair only up to
  -- unfolding `TopPair.ofInclusion`, which `rw` does not see through.
  erw [TopPair.Hom.fst_comp, CategoryTheory.comp_apply,
    IsCriticalSubmanifold.coe_negativeDiscCharacteristicMap_fst_apply]
  exact congrArg (fun w : TotalSpace F' (fun s ↦ h.negativeNormalSpace hn g'.toRiemannianMetric s) ↦
    Θ ⟨w.proj, w.snd⟩) (coe_negativeDiscMetricChange_fst_apply hn h _ hdim g g' F' ε v)

end Topology

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
