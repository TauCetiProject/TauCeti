/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.DiscBundle
import TauCeti.Topology.VectorBundle.Section
import TauCeti.Topology.VectorBundle.Smul

/-!
# Deforming a map of the negative disc bundle to a self-map of it

Let `i : S → M` be a compact Morse–Bott submanifold of a smooth function `f`, with a smooth fibre
metric `g` on its normal bundle `ν`, negative and positive normal bundles `ν⁻` and `ν⁺` relative to
`g`, and normal Hessian `Hessₛ`. Let `Θ` be a map from an open neighbourhood `O` of the zero section
of `ν` to `M` which puts `f` in the Morse–Bott normal form `f (Θ v) = c + ½ Hessₛ (v, v)` on `O`.
Crossing the level `c` attaches through `Θ` the negative disc bundle `D_ε`, along the negative
sphere bundle `S_ε`. Comparing two normal forms of the same submanifold leads to `Θ` composed with
a map `T` of the normal bundle which does not change the normal Hessian, such as the linearization
along the fibres of the transition between them. Such a `T` need not preserve `ν⁻`, so `Θ ∘ T` is
not yet `Θ` composed with a self-map of the disc-sphere pair `(D_ε, S_ε)`.

This file deforms it into one, the linear stages of Milnor's comparison of the cells of two Morse
charts, carried out over the whole critical submanifold. Let `T` be a map of the total space of `ν`
which is continuous near the zero section, keeps the zero section in the zero section and does not
raise the normal Hessian of negative normal vectors: `Hessₛ (T v, T v) ≤ Hessₛ (v, v)` for
`v ∈ ν⁻`. Write `w = T v` and `P⁻ w` for the component of `w` in `ν⁻` along `ν⁺`.

1. Contracting the positive component, `t ↦ P⁻ w + (1 - t) (w - P⁻ w)` deforms `w` to `P⁻ w`. The
   two components are orthogonal for the normal Hessian, which is nonnegative on `ν⁺`, so the
   normal Hessian only decreases along the way.
2. Rescaling the negative component, `t ↦ ((1 - t) + t ρ) P⁻ w` with
   `ρ = √(Hessₛ (v, v) / Hessₛ (P⁻ w, P⁻ w))`, deforms `P⁻ w` to the rescaled negative component
   `R v` (`IsNondegenerateCriticalSubmanifold.negativeComponentRescale`). Since
   `Hessₛ (P⁻ w, P⁻ w) ≤ Hessₛ (v, v) ≤ 0`, the factor `ρ` lies in `[0, 1]` and the normal Hessian
   stays at most `Hessₛ (v, v)`.

For small `ε` the two stages give a homotopy from `Θ ∘ T` to `Θ ∘ R` on `D_ε` along which `f` stays
at most `c + ½ Hessₛ (v, v)`
(`IsNondegenerateCriticalSubmanifold.exists_homotopy_comp_negativeComponentRescale`). So it keeps
`S_ε` in the sublevel `{f ≤ c - ε}` and `D_ε` in `{f ≤ c}`. The rescaled negative component `R v`
lies in `ν⁻` and has the normal Hessian of `v`
(`IsNondegenerateCriticalSubmanifold.normalHessian_negativeComponentRescale`), so `R` carries `D_ε`
into `D_ε` and `S_ε` into `S_ε`, and it is continuous wherever `T` is
(`IsNondegenerateCriticalSubmanifold.continuousOn_negativeComponentRescale`). Hence, as maps of
pairs `(D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})`, `Θ ∘ T` is homotopic to `Θ` composed with the
self-map `R` of `(D_ε, S_ε)`. At each nonzero `v ∈ ν⁻`, `R v` is a positive multiple of `P⁻ (T v)`
(`IsNondegenerateCriticalSubmanifold.negativeComponentRescale_def`).

For an isolated critical point the stages are those of `HasFDerivAt.exists_negativeDisc_homotopy`,
which deforms the negative block further to its polar factor. Here the radial rescaling replaces the
polar deformation: it uses only the normal Hessian, needs no inner product on `ν⁻` varying
continuously with the base point, and ends at a self-map of `(D_ε, S_ε)`.

## Main definitions

* `IsNondegenerateCriticalSubmanifold.negativeComponentRescale`: the negative component of `T v`,
  rescaled to the normal Hessian of `v`.

## Main results

* `IsNondegenerateCriticalSubmanifold.normalHessian_negativeComponentRescale`: it has the normal
  Hessian of `v`.
* `IsNondegenerateCriticalSubmanifold.mapsTo_negativeComponentRescale_negativeDiscBundle` and
  `IsNondegenerateCriticalSubmanifold.mapsTo_negativeComponentRescale_negativeSphereBundle`: it maps
  `D_ε` and `S_ε` into themselves.
* `IsNondegenerateCriticalSubmanifold.continuousOn_negativeComponentRescale`: it is continuous
  wherever `T` is.
* `IsNondegenerateCriticalSubmanifold.exists_homotopy_comp_negativeComponentRescale`: on small
  negative disc bundles, `Θ ∘ T` is homotopic to `Θ ∘ R` through maps along which `f` stays at most
  `c + ½ Hessₛ (v, v)`.

All of these are in the namespace `TauCeti.SmoothEmbedding`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Remark 3.3 and Lemma 3.6.
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle Set Topology
open scoped ContDiff Manifold

/-- For `p ≤ q ≤ 0` the rescaling factor `√(q / p)` lies in `[0, 1]`. -/
private theorem sqrt_div_le_one_of_le_of_nonpos {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 0) :
    √(q / p) ≤ 1 := by
  rcases (hpq.trans hq).lt_or_eq with hp | hp
  · exact Real.sqrt_le_one.2 ((div_le_one_of_neg hp).2 hpq)
  · simp [hp]

/-- Along the rescaling `t ↦ (1 - t) + t √(q / p)` of a vector with quadratic value `p ≤ q ≤ 0`,
the quadratic value stays at most `q`. -/
private theorem sq_mul_le_of_le_of_nonpos {p q t : ℝ} (hpq : p ≤ q) (hq : q ≤ 0)
    (ht₁ : t ≤ 1) : ((1 - t) + t * √(q / p)) ^ 2 * p ≤ q := by
  rcases (hpq.trans hq).lt_or_eq with hp | hp
  · have hqp : 0 ≤ q / p := div_nonneg_of_nonpos hq hp.le
    have hρ := Real.sqrt_nonneg (q / p)
    have hρ₁ := sqrt_div_le_one_of_le_of_nonpos hpq hq
    have hlam : √(q / p) ≤ (1 - t) + t * √(q / p) := by nlinarith
    have hsq : q / p ≤ ((1 - t) + t * √(q / p)) ^ 2 :=
      (Real.sq_sqrt hqp).symm.le.trans (pow_le_pow_left₀ hρ hlam 2)
    calc ((1 - t) + t * √(q / p)) ^ 2 * p ≤ q / p * p := mul_le_mul_of_nonpos_right hsq hp.le
      _ = q := div_mul_cancel₀ q hp.ne
  · subst hp
    rw [mul_zero]
    exact hpq

namespace TauCeti.SmoothEmbedding

section Rescale

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {E' H' S : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S]
  [ChartedSpace H' S] {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0)
  {P : Type*}

namespace IsNondegenerateCriticalSubmanifold

variable (h : i.IsNondegenerateCriticalSubmanifold f)
  (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn)

/-- The **rescaled negative component** of a map `T` of the normal bundle of a Morse–Bott
submanifold at a normal vector `v`: the component `P⁻ (T v)` of `T v` in the negative normal space
along the positive one, relative to the fibre metric `g`, multiplied by
`√(Hessₛ (v, v) / Hessₛ (P⁻ (T v), P⁻ (T v)))`. When `v` is a negative normal vector and `T` does
not raise its normal Hessian, this is a vector of the negative normal space with the normal Hessian
of `v` (`IsNondegenerateCriticalSubmanifold.normalHessian_negativeComponentRescale`), so it maps
the negative disc and sphere bundles into themselves. -/
def negativeComponentRescale
    (T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)
    (v : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :
    TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn :=
  ⟨(T v).proj, √(h.normalHessian hn v.proj v.snd v.snd /
      h.normalHessian hn (T v).proj (h.negativeNormalProjection hn g (T v).proj (T v).snd)
        (h.negativeNormalProjection hn g (T v).proj (T v).snd)) •
    h.negativeNormalProjection hn g (T v).proj (T v).snd⟩

variable (T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
  TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)
  (v : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)

@[simp]
theorem negativeComponentRescale_proj : (h.negativeComponentRescale hn g T v).proj = (T v).proj :=
  (rfl)

theorem negativeComponentRescale_def :
    h.negativeComponentRescale hn g T v =
      ⟨(T v).proj, √(h.normalHessian hn v.proj v.snd v.snd /
          h.normalHessian hn (T v).proj (h.negativeNormalProjection hn g (T v).proj (T v).snd)
            (h.negativeNormalProjection hn g (T v).proj (T v).snd)) •
        h.negativeNormalProjection hn g (T v).proj (T v).snd⟩ :=
  (rfl)

/-- The rescaled negative component is a negative normal vector. -/
@[simp]
theorem negativeComponentRescale_snd_mem :
    (h.negativeComponentRescale hn g T v).snd ∈
      h.negativeNormalSpace hn g (h.negativeComponentRescale hn g T v).proj := by
  rw [negativeComponentRescale_def]
  exact Submodule.smul_mem _ _ (h.negativeNormalProjection_apply_mem hn g _)

/-- The normal Hessian of the negative component of a normal vector is at most that of the
vector: the components are orthogonal for the normal Hessian, which is nonnegative on the positive
normal space. -/
private theorem negativeNormalProjection_normalHessian_le {s : S}
    (w : i.isImmersion.NormalSpace s hn) :
    h.normalHessian hn s (h.negativeNormalProjection hn g s w)
      (h.negativeNormalProjection hn g s w) ≤ h.normalHessian hn s w w := by
  rw [h.normalHessian_apply_eq_normalHessian_negativeNormalProjection_add hn g w w]
  linarith [h.normalHessian_apply_self_nonneg_of_mem_positiveNormalSpace hn g
    (h.sub_negativeNormalProjection_apply_mem hn g w)]

/-- **The rescaled negative component has the normal Hessian of `v`.** If `v` is a negative normal
vector and `Hessₛ (T v, T v) ≤ Hessₛ (v, v)`, then the rescaled negative component of `T` at `v` has
normal Hessian `Hessₛ (v, v)`. -/
theorem normalHessian_negativeComponentRescale (hv : v.snd ∈ h.negativeNormalSpace hn g v.proj)
    (hTv : h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
      h.normalHessian hn v.proj v.snd v.snd) :
    h.normalHessian hn (h.negativeComponentRescale hn g T v).proj
        (h.negativeComponentRescale hn g T v).snd (h.negativeComponentRescale hn g T v).snd =
      h.normalHessian hn v.proj v.snd v.snd := by
  have hu := h.negativeNormalProjection_normalHessian_le hn g (T v).snd
  have hq := h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g hv
  rw [negativeComponentRescale_def]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
  rcases (h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g
    (h.negativeNormalProjection_apply_mem hn g (T v).snd)).lt_or_eq with hp | hp
  · rw [← sq, Real.sq_sqrt (div_nonneg_of_nonpos hq hp.le), div_mul_cancel₀ _ hp.ne]
  · rw [hp]
    linarith

/-- The scale `(1 - t) + t √(Hessₛ (v, v) / Hessₛ (P⁻ (T v), P⁻ (T v)))` of the second stage lies
in `[0, 1]`, for a negative normal vector `v` whose normal Hessian `T` does not raise. -/
private theorem scale_mem_Icc (hv : v.snd ∈ h.negativeNormalSpace hn g v.proj)
    (hTv : h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
      h.normalHessian hn v.proj v.snd v.snd)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - t + t * √(h.normalHessian hn v.proj v.snd v.snd /
      h.normalHessian hn (T v).proj (h.negativeNormalProjection hn g (T v).proj (T v).snd)
        (h.negativeNormalProjection hn g (T v).proj (T v).snd)) ∈ Icc (0 : ℝ) 1 := by
  have hρ₀ := Real.sqrt_nonneg (h.normalHessian hn v.proj v.snd v.snd /
      h.normalHessian hn (T v).proj (h.negativeNormalProjection hn g (T v).proj (T v).snd)
        (h.negativeNormalProjection hn g (T v).proj (T v).snd))
  have hρ₁ := sqrt_div_le_one_of_le_of_nonpos
    ((h.negativeNormalProjection_normalHessian_le hn g (T v).snd).trans hTv)
    (h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g hv)
  exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

/-- The rescaled negative component carries the negative disc bundle `D_ε` into itself, for a map
`T` which does not raise the normal Hessian on `D_ε`. -/
theorem mapsTo_negativeComponentRescale_negativeDiscBundle {ε : ℝ}
    (hT : ∀ v ∈ h.negativeDiscBundle hn P g ε,
      h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
        h.normalHessian hn v.proj v.snd v.snd) :
    MapsTo (h.negativeComponentRescale hn g T) (h.negativeDiscBundle hn P g ε)
      (h.negativeDiscBundle hn P g ε) := fun v hv ↦ by
  obtain ⟨hv₁, hv₂⟩ := (IsCriticalSubmanifold.mem_negativeDiscBundle hn).1 hv
  refine (IsCriticalSubmanifold.mem_negativeDiscBundle hn).2
    ⟨h.negativeComponentRescale_snd_mem hn g T v, ?_⟩
  rwa [h.normalHessian_negativeComponentRescale hn g T v hv₁ (hT v hv)]

/-- The rescaled negative component carries the negative sphere bundle `S_ε` into itself, for a map
`T` which does not raise the normal Hessian on `S_ε`. -/
theorem mapsTo_negativeComponentRescale_negativeSphereBundle {ε : ℝ}
    (hT : ∀ v ∈ h.negativeSphereBundle hn P g ε,
      h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
        h.normalHessian hn v.proj v.snd v.snd) :
    MapsTo (h.negativeComponentRescale hn g T) (h.negativeSphereBundle hn P g ε)
      (h.negativeSphereBundle hn P g ε) := fun v hv ↦ by
  obtain ⟨hv₁, hv₂⟩ := (IsCriticalSubmanifold.mem_negativeSphereBundle hn).1 hv
  refine (IsCriticalSubmanifold.mem_negativeSphereBundle hn).2
    ⟨h.negativeComponentRescale_snd_mem hn g T v, ?_⟩
  rwa [h.normalHessian_negativeComponentRescale hn g T v hv₁ (hT v hv)]

/-- Rescale the negative component of a normal vector by `a` and its positive component by `b`. -/
private def scaleComponents (a b : ℝ) (w : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :
    TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn :=
  ⟨w.proj, a • h.negativeNormalProjection hn g w.proj w.snd +
    b • (w.snd - h.negativeNormalProjection hn g w.proj w.snd)⟩

/-- Rescaling the components fixes the zero section. -/
private theorem scaleComponents_zeroSection (a b : ℝ) (s : S) :
    h.scaleComponents hn g a b (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) =
      zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s :=
  calc h.scaleComponents hn g a b (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s)
      _ = ⟨s, a • h.negativeNormalProjection hn g s 0 +
          b • (0 - h.negativeNormalProjection hn g s 0)⟩ := (rfl)
      _ = ⟨s, 0⟩ := by rw [map_zero, smul_zero, sub_zero, smul_zero, add_zero]

/-- Rescaling the components of a normal vector rescales their normal Hessians, which add up to
that of the rescaled vector. -/
private theorem normalHessian_smul_add_smul {s : S} (a b : ℝ)
    (w : i.isImmersion.NormalSpace s hn) :
    h.normalHessian hn s (a • h.negativeNormalProjection hn g s w +
        b • (w - h.negativeNormalProjection hn g s w))
      (a • h.negativeNormalProjection hn g s w + b • (w - h.negativeNormalProjection hn g s w)) =
      a ^ 2 * h.normalHessian hn s (h.negativeNormalProjection hn g s w)
          (h.negativeNormalProjection hn g s w) +
        b ^ 2 * h.normalHessian hn s (w - h.negativeNormalProjection hn g s w)
          (w - h.negativeNormalProjection hn g s w) := by
  have hu := h.negativeNormalProjection_apply_mem hn g w
  have hr := h.sub_negativeNormalProjection_apply_mem hn g w
  have h₁ := h.normalHessian_eq_zero_of_mem_negativeNormalSpace hn g hu hr
  have h₂ := h.normalHessian_eq_zero_of_mem_negativeNormalSpace hn g hu hr
  rw [(h.isSymm_normalHessian hn s).eq] at h₂
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h₁, h₂]
  ring

private theorem normalHessian_scaleComponents (a b : ℝ)
    (w : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :
    h.normalHessian hn (h.scaleComponents hn g a b w).proj (h.scaleComponents hn g a b w).snd
        (h.scaleComponents hn g a b w).snd =
      a ^ 2 * h.normalHessian hn w.proj (h.negativeNormalProjection hn g w.proj w.snd)
          (h.negativeNormalProjection hn g w.proj w.snd) +
        b ^ 2 * h.normalHessian hn w.proj (w.snd - h.negativeNormalProjection hn g w.proj w.snd)
          (w.snd - h.negativeNormalProjection hn g w.proj w.snd) :=
  h.normalHessian_smul_add_smul hn g a b w.snd

/-- Along the first stage, contracting the positive component of `T v`, the normal Hessian stays at
most that of `v`. -/
private theorem normalHessian_scaleComponents_one_le
    (hTv : h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
      h.normalHessian hn v.proj v.snd v.snd)
    {b : ℝ} (hb : b ^ 2 ≤ 1) :
    h.normalHessian hn (h.scaleComponents hn g 1 b (T v)).proj
        (h.scaleComponents hn g 1 b (T v)).snd (h.scaleComponents hn g 1 b (T v)).snd ≤
      h.normalHessian hn v.proj v.snd v.snd := by
  rw [h.normalHessian_scaleComponents hn g 1 b (T v)]
  have := h.normalHessian_apply_eq_normalHessian_negativeNormalProjection_add hn g
    (T v).snd (T v).snd
  have := h.normalHessian_apply_self_nonneg_of_mem_positiveNormalSpace hn g
    (h.sub_negativeNormalProjection_apply_mem hn g (T v).snd)
  nlinarith

/-- Along the second stage, rescaling the negative component of `T v`, the normal Hessian stays at
most that of `v`. -/
private theorem normalHessian_scaleComponents_scale_le
    (hv : v.snd ∈ h.negativeNormalSpace hn g v.proj)
    (hTv : h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
      h.normalHessian hn v.proj v.snd v.snd)
    {t : ℝ} (ht : t ≤ 1) :
    letI w := h.scaleComponents hn g (1 - t + t * √(h.normalHessian hn v.proj v.snd v.snd /
      h.normalHessian hn (T v).proj (h.negativeNormalProjection hn g (T v).proj (T v).snd)
        (h.negativeNormalProjection hn g (T v).proj (T v).snd))) 0 (T v)
    h.normalHessian hn w.proj w.snd w.snd ≤ h.normalHessian hn v.proj v.snd v.snd := by
  rw [h.normalHessian_scaleComponents]
  have := sq_mul_le_of_le_of_nonpos
    ((h.negativeNormalProjection_normalHessian_le hn g (T v).snd).trans hTv)
    (h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g hv) ht
  linarith

end IsNondegenerateCriticalSubmanifold

end Rescale

section Homotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E' H' S P : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ} {i : SmoothEmbedding J I ∞ S M}
  (hn : (∞ : ℕ∞ω) ≠ 0)

namespace IsNondegenerateCriticalSubmanifold

/-- The projections onto the negative and positive normal spaces and the quadratic form of the
normal Hessian are continuous on the total space of the normal bundle. -/
private theorem continuous_negativeNormalProjection_normalHessian
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    (Continuous fun w : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) w.proj
          (h.negativeNormalProjection hn g.toRiemannianMetric w.proj w.snd)) ∧
      (Continuous fun w : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) w.proj
          (w.snd - h.negativeNormalProjection hn g.toRiemannianMetric w.proj w.snd)) ∧
      Continuous fun w : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        h.normalHessian hn w.proj w.snd w.snd := by
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  have hk : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  have hf2 (s : S) : ContMDiffAt I 𝓘(ℝ) (∞ + 2) f (i s) := (hfs (i s)).of_le (by simp)
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  exact ⟨(h.contMDiff_negativeNormalProjection hn hk hf2 hdim g).continuous,
    (h.contMDiff_sub_negativeNormalProjection hn hk hf2 hdim g).continuous,
    (h.toIsCriticalSubmanifold.contMDiff_normalHessian_apply_self hn hk hf2 hdim).continuous⟩

/-- Rescaling the negative and positive components of a normal vector is jointly continuous in
the two scales and the vector. -/
private theorem continuous_scaleComponents (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    Continuous fun p : (ℝ × ℝ) × TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      h.scaleComponents hn g.toRiemannianMetric p.1.1 p.1.2 p.2 := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  obtain ⟨hP, hQ, -⟩ := h.continuous_negativeNormalProjection_normalHessian hn hfs hdim g
  exact ((continuous_fst.comp continuous_fst).smul_totalSpace
    (hP.comp continuous_snd)).add_totalSpace ℝ
      ((continuous_snd.comp continuous_fst).smul_totalSpace (hQ.comp continuous_snd))

/-- The second stage, rescaling the negative component of `T v` by
`(1 - t) + t √(Hessₛ (v, v) / Hessₛ (P⁻ (T v), P⁻ (T v)))`, is jointly continuous in `t ∈ [0, 1]`
and `v` on a set `A` of negative normal vectors on which `T` is continuous and does not raise the
normal Hessian. At a vector whose negative component vanishes the scale need not be continuous, but
it is bounded. -/
private theorem continuous_scaleNegativeComponent (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    {A : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hT : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn T A)
    (hTA : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ v ∈ A, v.snd ∈ h.negativeNormalSpace hn g.toRiemannianMetric v.proj ∧
        h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
          h.normalHessian hn v.proj v.snd v.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    Continuous fun p : unitInterval × A ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) (T p.2).proj
      ((1 - p.1 + p.1 * √(h.normalHessian hn p.2.val.proj p.2.val.snd p.2.val.snd /
        h.normalHessian hn (T p.2).proj
          (h.negativeNormalProjection hn g.toRiemannianMetric (T p.2).proj (T p.2).snd)
          (h.negativeNormalProjection hn g.toRiemannianMetric (T p.2).proj (T p.2).snd))) •
        h.negativeNormalProjection hn g.toRiemannianMetric (T p.2).proj (T p.2).snd) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  obtain ⟨hP, -, hH⟩ := h.continuous_negativeNormalProjection_normalHessian hn hfs hdim g
  have hTc : Continuous fun p : unitInterval × A ↦ T p.2 :=
    (continuousOn_iff_continuous_domRestrict.1 hT).comp continuous_snd
  refine (hP.comp hTc).smul_totalSpace_of_norm_le (C := 1) (fun p ↦ ?_) (fun p hp ↦ ?_)
  · have hlam := h.scale_mem_Icc hn g.toRiemannianMetric T p.2.val (hTA p.2 p.2.property).1
      (hTA p.2 p.2.property).2 p.1.property
    rw [Real.norm_of_nonneg hlam.1]
    exact hlam.2
  · -- At a nonzero negative component the denominator is negative, so the scale is continuous.
    have hneg := h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn g.toRiemannianMetric
      (h.negativeNormalProjection_apply_mem hn g.toRiemannianMetric (T p.2).snd) hp
    have hρ : ContinuousAt (fun p : unitInterval × A ↦
        √(h.normalHessian hn p.2.val.proj p.2.val.snd p.2.val.snd /
          h.normalHessian hn (T p.2).proj
            (h.negativeNormalProjection hn g.toRiemannianMetric (T p.2).proj (T p.2).snd)
            (h.negativeNormalProjection hn g.toRiemannianMetric (T p.2).proj (T p.2).snd))) p :=
      ((hH.comp (continuous_subtypeVal.comp continuous_snd)).continuousAt.div
        (hH.comp (hP.comp hTc)).continuousAt hneg.ne).sqrt
    exact (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).continuousAt.add
      ((continuous_subtypeVal.comp continuous_fst).continuousAt.mul hρ)

/-- **The rescaled negative component is continuous wherever the map is.** Let `T` be continuous
on a set `A` of negative normal vectors on which it does not raise the normal Hessian. Then the
rescaled negative component of `T` is continuous on `A`. -/
theorem continuousOn_negativeComponentRescale (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    {A : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hT : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn T A)
    (hTA : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ v ∈ A, v.snd ∈ h.negativeNormalSpace hn g.toRiemannianMetric v.proj ∧
        h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
          h.normalHessian hn v.proj v.snd v.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ContinuousOn (h.negativeComponentRescale hn g.toRiemannianMetric T) A := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((h.continuous_scaleNegativeComponent hn hfs hdim g hT hTA).comp
    (continuous_const.prodMk continuous_id : Continuous fun v : A ↦ ((1 : unitInterval), v))).congr
    fun v ↦ ?_
  simp [negativeComponentRescale_def]

/-- **Small negative disc bundles are rescaled into `O`.** For a map `T` continuous on an open
neighbourhood `W` of the zero section and keeping the zero section in the zero section, there is a
`δ > 0` such that the negative disc bundle `D_δ` lies in `W` and the rescalings of the components of
`T v`, by scales in `[0, 1]`, lie in a prescribed open neighbourhood `O` of the zero section for all
`v ∈ D_δ`. This is the tube lemma over the compact zero section and the compact square of scales. -/
private theorem exists_pos_scaleComponents_mem [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    {T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    {W : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hW : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen W)
    (hzW : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ W)
    (hT : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn T W)
    (hTz : ∀ s, (T (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s)).snd = 0) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∃ δ > 0, h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ W ∧
      ∀ v ∈ h.negativeDiscBundle hn P g.toRiemannianMetric δ, ∀ a ∈ Icc (0 : ℝ) 1,
        ∀ b ∈ Icc (0 : ℝ) 1, h.scaleComponents hn g.toRiemannianMetric a b (T v) ∈ O := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  have hzero (w : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) (hw : w.snd = 0) :
      w ∈ range (zeroSection P fun s ↦ i.isImmersion.NormalSpace s hn) := by
    obtain ⟨b, x⟩ := w
    obtain rfl : x = 0 := hw
    exact ⟨b, rfl⟩
  -- By the tube lemma, all rescalings by scales in `[0, 1]` carry some open neighbourhood `V` of
  -- the zero section into `O`.
  obtain ⟨U, V, -, hV, hU, hzV, hUV⟩ := generalized_tube_lemma (isCompact_Icc.prod isCompact_Icc)
    (isCompact_range (Trivialization.continuous_zeroSection ℝ))
    (hO.preimage (h.continuous_scaleComponents hn hfs hdim g)) (by
      rintro ⟨ab, w⟩ ⟨-, s, rfl⟩
      rw [mem_preimage, h.scaleComponents_zeroSection hn g.toRiemannianMetric ab.1 ab.2 s]
      exact hzO s)
  -- Small negative disc bundles lie in `W` and are carried by `T` into `V`.
  obtain ⟨δ, hδ, hδV⟩ := h.exists_pos_negativeDiscBundle_subset hn hfs hdim g
    (hT.isOpen_inter_preimage hW hV) fun s ↦ ⟨hzW s, hzV (hzero _ (hTz s))⟩
  exact ⟨δ, hδ, fun v hv ↦ (hδV hv).1, fun v hv a ha b hb ↦
    hUV (mk_mem_prod (hU (mk_mem_prod ha hb)) (hδV hv).2)⟩

/-- Two stages `A` and `B` of maps into `O`, joined at `A (1, v) = B (0, v)` and along which the
normal Hessian stays at most that of `v`, give through `Θ` a homotopy from `Θ (A (0, v))` to
`Θ (B (1, v))` along which `f` stays at most `c + ½ Hessₛ (v, v)`. -/
private theorem exists_homotopy_of_stages (h : i.IsNondegenerateCriticalSubmanifold f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    {D O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)} {c : ℝ}
    {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ v ∈ O, f (Θ v) = c + 2⁻¹ * h.normalHessian hn v.proj v.snd v.snd)
    {A B : unitInterval × D → TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      Continuous A)
    (hB : letI := i.normalSpaceFiberBundle hn hdim
      Continuous B)
    (hAO : ∀ p, A p ∈ O) (hBO : ∀ p, B p ∈ O) (hAB : ∀ v, A (1, v) = B (0, v))
    (hAH : ∀ p, h.normalHessian hn (A p).proj (A p).snd (A p).snd ≤
      h.normalHessian hn p.2.val.proj p.2.val.snd p.2.val.snd)
    (hBH : ∀ p, h.normalHessian hn (B p).proj (B p).snd (B p).snd ≤
      h.normalHessian hn p.2.val.proj p.2.val.snd p.2.val.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    ∃ H : C(unitInterval × D, M), (∀ v, H (0, v) = Θ (A (0, v))) ∧
      (∀ v, H (1, v) = Θ (B (1, v))) ∧
      ∀ t v, f (H (t, v)) ≤ c + 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd := by
  let := i.normalSpaceFiberBundle hn hdim
  let ΘA : C(unitInterval × D, M) := ⟨fun p ↦ Θ (A p), hΘ.comp_continuous hA hAO⟩
  let ΘB : C(unitInterval × D, M) := ⟨fun p ↦ Θ (B p), hΘ.comp_continuous hB hBO⟩
  let ι (t : unitInterval) : C(D, unitInterval × D) := ⟨fun v ↦ (t, v), by fun_prop⟩
  let Pr : C(D, M) → Prop := fun F ↦ ∀ v : D,
    f (F v) ≤ c + 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd
  have hf {w} (hw : w ∈ O) (p : unitInterval × D)
      (hH : h.normalHessian hn w.proj w.snd w.snd ≤
        h.normalHessian hn p.2.val.proj p.2.val.snd p.2.val.snd) :
      f (Θ w) ≤ c + 2⁻¹ * h.normalHessian hn p.2.val.proj p.2.val.snd p.2.val.snd := by
    rw [hΘf w hw]
    linarith
  let HA : ContinuousMap.HomotopyWith (ΘA.comp (ι 0)) (ΘA.comp (ι 1)) Pr :=
    { toFun := ΘA
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl
      prop' := fun t v ↦ hf (hAO (t, v)) (t, v) (hAH (t, v)) }
  let HB : ContinuousMap.HomotopyWith (ΘA.comp (ι 1)) (ΘB.comp (ι 1)) Pr :=
    { toFun := ΘB
      map_zero_left := fun v ↦ congrArg Θ (hAB v).symm
      map_one_left := fun _ ↦ rfl
      prop' := fun t v ↦ hf (hBO (t, v)) (t, v) (hBH (t, v)) }
  exact ⟨(HA.trans HB).toContinuousMap, (HA.trans HB).apply_zero, (HA.trans HB).apply_one,
    fun t v ↦ (HA.trans HB).prop t v⟩

/-- **Deforming `Θ ∘ T` to `Θ` composed with a self-map of the negative disc bundle.** Let `i` be a
compact Morse–Bott submanifold of a smooth function `f`, with a smooth fibre metric `g` on its
normal bundle. Let `Θ` be continuous on an open neighbourhood `O` of the zero section of the normal
bundle, with `f (Θ v) = c + ½ Hessₛ (v, v)` on `O`. Let `T` be a map of the normal bundle,
continuous on an open neighbourhood `W` of the zero section, which keeps the zero section in the
zero section and satisfies `Hessₛ (T v, T v) ≤ Hessₛ (v, v)` for the negative normal vectors `v` of
`W`.

Then for some `δ > 0` and every `ε ≤ δ` there is a homotopy `H` on the negative disc bundle `D_ε`
from `Θ ∘ T` to `Θ ∘ R`, where `R` is the rescaled negative component of `T`
(`IsNondegenerateCriticalSubmanifold.negativeComponentRescale`), along which
`f (H (t, v)) ≤ c + ½ Hessₛ (v, v)`. In particular it keeps the negative sphere bundle `S_ε` in
`{f ≤ c - ε}` and `D_ε` in `{f ≤ c}`, while `R` carries `D_ε` into `D_ε` and `S_ε` into `S_ε`. -/
theorem exists_homotopy_comp_negativeComponentRescale [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ v ∈ O, f (Θ v) = c + 2⁻¹ * h.normalHessian hn v.proj v.snd v.snd)
    {T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    {W : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hW : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen W)
    (hzW : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ W)
    (hT : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn T W)
    (hTz : ∀ s, (T (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s)).snd = 0)
    (hTH : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ v ∈ W, v.snd ∈ h.negativeNormalSpace hn g.toRiemannianMetric v.proj →
        h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
          h.normalHessian hn v.proj v.snd v.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∃ δ > 0, ∀ ε ≤ δ, ∃ H : C(unitInterval × h.negativeDiscBundle hn P g.toRiemannianMetric ε, M),
      (∀ v, H (0, v) = Θ (T v)) ∧
      (∀ v, H (1, v) = Θ (h.negativeComponentRescale hn g.toRiemannianMetric T v)) ∧
      ∀ t v, f (H (t, v)) ≤ c + 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  obtain ⟨δ, hδ, hδW, hδO⟩ :=
    h.exists_pos_scaleComponents_mem hn hfs hdim g hO hzO hW hzW hT hTz
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
  set D := h.negativeDiscBundle hn P g.toRiemannianMetric ε
  have hDδ : D ⊆ h.negativeDiscBundle hn P g.toRiemannianMetric δ :=
    h.negativeDiscBundle_mono hn P g.toRiemannianMetric hε
  have hTD (v : D) : v.val.snd ∈ h.negativeNormalSpace hn g.toRiemannianMetric v.val.proj ∧
      h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
        h.normalHessian hn v.val.proj v.val.snd v.val.snd :=
    have hv := ((IsCriticalSubmanifold.mem_negativeDiscBundle hn).1 v.property).1
    ⟨hv, hTH v (hδW (hDδ v.property)) hv⟩
  -- The scale of the second stage, which rescales the negative component of `T v`.
  set lam : unitInterval × D → ℝ := fun p ↦ 1 - p.1 + p.1 * √(h.normalHessian hn p.2.val.proj
    p.2.val.snd p.2.val.snd / h.normalHessian hn (T p.2).proj
      (h.negativeNormalProjection hn g.toRiemannianMetric (T p.2).proj (T p.2).snd)
      (h.negativeNormalProjection hn g.toRiemannianMetric (T p.2).proj (T p.2).snd))
  have hlam (p : unitInterval × D) : lam p ∈ Icc (0 : ℝ) 1 :=
    h.scale_mem_Icc hn g.toRiemannianMetric T p.2.val (hTD p.2).1 (hTD p.2).2 p.1.property
  -- The two stages, as maps into the normal bundle: contract the positive component of `T v`,
  -- then rescale its negative component.
  set A : unitInterval × D → TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) :=
    fun p ↦ h.scaleComponents hn g.toRiemannianMetric 1 (1 - p.1) (T p.2)
  set B : unitInterval × D → TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) :=
    fun p ↦ h.scaleComponents hn g.toRiemannianMetric (lam p) 0 (T p.2)
  have hAO (p : unitInterval × D) : A p ∈ O := hδO _ (hDδ p.2.property) 1 ⟨zero_le_one, le_rfl⟩
    (1 - p.1) ⟨sub_nonneg.2 p.1.property.2, sub_le_self _ p.1.property.1⟩
  have hBO (p : unitInterval × D) : B p ∈ O :=
    hδO _ (hDδ p.2.property) _ (hlam p) 0 ⟨le_rfl, zero_le_one⟩
  have hA : Continuous A := (h.continuous_scaleComponents hn hfs hdim g).comp
    ((continuous_const.prodMk
      (continuous_const.sub (continuous_subtypeVal.comp continuous_fst))).prodMk
      ((hT.comp_continuous continuous_subtypeVal fun v ↦ hδW (hDδ v.property)).comp continuous_snd))
  have hB : Continuous B := (h.continuous_scaleNegativeComponent hn hfs hdim g
    (hT.mono fun v hv ↦ hδW (hDδ hv)) fun v hv ↦ hTD ⟨v, hv⟩).congr fun p ↦ by
      simp [B, lam, scaleComponents]
  -- Along both stages the normal Hessian stays at most that of `v`; they meet at `P⁻ (T v)`.
  obtain ⟨H, hH₀, hH₁, hHf⟩ := h.exists_homotopy_of_stages hn hdim hΘ hΘf hA hB hAO hBO
    (fun v ↦ by simp [A, B, lam])
    (fun p ↦ h.normalHessian_scaleComponents_one_le hn g.toRiemannianMetric T p.2.val (hTD p.2).2
      (by nlinarith [p.1.property.1, p.1.property.2]))
    (fun p ↦ h.normalHessian_scaleComponents_scale_le hn g.toRiemannianMetric T p.2.val
      (hTD p.2).1 (hTD p.2).2 p.1.property.2)
  refine ⟨H, fun v ↦ ?_, fun v ↦ ?_, hHf⟩
  · rw [hH₀]
    simp [A, scaleComponents]
  · rw [hH₁]
    simp [B, lam, scaleComponents, negativeComponentRescale_def]

end IsNondegenerateCriticalSubmanifold

end Homotopy

end TauCeti.SmoothEmbedding
