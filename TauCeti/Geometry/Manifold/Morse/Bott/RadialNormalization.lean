/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
public import TauCeti.Geometry.Manifold.Morse.Bott.DiscBundle
import TauCeti.Topology.VectorBundle.Smul

/-!
# Radial normalization of a fibrewise linear map on the negative disc bundle

Let `i : S → M` be a critical submanifold of `f`, with normal Hessian `Hessₛ` and a fibre metric
`g` on its normal bundle, which selects the negative normal spaces `ν⁻`, on which `Hessₛ` is
negative definite. Let `A` be a fibrewise linear map of the normal bundle which does not raise the
normal Hessian on `ν⁻`: `Hessₛ (A v, A v) ≤ Hessₛ (v, v)`. It therefore does not shrink the norm
`√(-Hessₛ)` on `ν⁻`, so even when it maps `ν⁻` into itself it need not map the negative disc bundle
`D_ε = {v ∈ ν⁻ | -½ Hessₛ (v, v) ≤ ε}` into itself. Rescaling `A v` along its ray by the factor
`r v = √(Hessₛ (v, v) / Hessₛ (A v, A v)) ∈ [0, 1]` brings it back to the level of `v`. This file
studies the linear interpolation in the factor,

`N_t v = (1 - t + t r v) • A v`,  `t ∈ [0, 1]`

(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.radialDeformation`), the radial deformation of
`A`, which runs from `A` at `t = 0` (`radialDeformation_zero`) to its radial normalization `N₁` at
`t = 1` (`radialDeformation_one`). Unqualified names here are in the namespace
`TauCeti.SmoothEmbedding.IsCriticalSubmanifold`.

* **The normal Hessian along the interpolation.** `Hessₛ (N_t v, N_t v)` is `(1 - t + t r v)²`
  times `Hessₛ (A v, A v)` (`normalHessian_radialDeformation`). For `t ∈ [0, 1]` it lies between
  `Hessₛ (A v, A v)` and `Hessₛ (v, v)` (`normalHessian_le_normalHessian_radialDeformation`,
  `normalHessian_radialDeformation_le`), so the interpolation never moves a vector of `ν⁻` closer
  to the zero section than `v`, nor further out than `A v`; at `t = 1` it equals `Hessₛ (v, v)`
  (`normalHessian_radialDeformation_one`). A nonzero vector of `ν⁻` stays nonzero
  (`radialDeformation_snd_ne_zero`).
* **The normalization is a map of disc-sphere pairs.** If `A` also maps `ν⁻` into itself, `N₁`
  maps the negative disc bundle `D_ε` into itself and the negative sphere bundle `S_ε` into itself
  (`mapsTo_radialDeformation_one_negativeDiscBundle`,
  `mapsTo_radialDeformation_one_negativeSphereBundle`).
* **Continuity.** If `A` is continuous on the total space, `(t, v) ↦ N_t v` is continuous on
  `[0, 1] × ν⁻` (`continuousOn_radialDeformation`), including along the zero section, where the
  factor `r` itself need not be continuous: it is bounded by `1` and multiplies a vector tending
  to zero.
* **The homotopy through a normal form.** Let `Θ` be continuous on an open neighbourhood `O` of
  the zero section, in the normal form `f (Θ x) = c + ½ Hessₛ (x, x)` on `O`. Over a compact
  nondegenerate critical submanifold, for every small `ε`, `(t, v) ↦ Θ (N_t v)` is a homotopy on
  `D_ε` from `Θ ∘ A` to `Θ ∘ N₁` along which `f (Θ (N_t v)) ≤ c + ½ Hessₛ (v, v)`
  (`IsNondegenerateCriticalSubmanifold.exists_homotopy_negativeDiscBundle_radialDeformation`).
  So it keeps the negative sphere bundle `S_ε` in the sublevel `{f ≤ c - ε}`, and it is a homotopy
  of maps of pairs `(D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` from `Θ ∘ A` to `Θ ∘ N₁`, whose
  endpoint factors through the self-map `N₁` of the pair `(D_ε, S_ε)`.

When two Morse–Bott normal forms of the same critical submanifold are compared, as Milnor compares
the cells attached by two Morse charts, the attaching map of one of them is deformed to the other
composed with a fibrewise linear map of `ν⁻` not shrinking `√(-Hessₛ)`. The radial normalization
turns that composite into the other normal form composed with a self-map of the disc-sphere pair
`(D_ε, S_ε)`. For a nonzero `v ∈ ν⁻` every `N_t v` is a positive multiple of `A v`, so the same
interpolation is a homotopy from `A` to `N₁` through maps of the Thom pair `(ν⁻, ν⁻ ∖ 0)`
(`continuousOn_radialDeformation`, `radialDeformation_snd_ne_zero`). Milnor, and the
coordinate comparison `HasFDerivAt.exists_negativeDisc_homotopy` for Morse charts, deform the
linear map to its polar factor instead, an isometry for a fixed inner product; on a bundle the
quadratic form `-Hessₛ` varies from fibre to fibre, and the radial deformation needs no polar
decomposition of fibrewise operators.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Remark 3.3 and Lemma 3.6.
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle Function Set Module Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

/-! ### The radial factor -/

/-- For `p ≤ q ≤ 0`, the square of the radial factor `√(q / p)` times `p` is `q`. -/
private theorem sq_sqrt_div_mul {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 0) : √(q / p) ^ 2 * p = q := by
  rcases (hpq.trans hq).lt_or_eq with hp | rfl
  · rw [Real.sq_sqrt (div_nonneg_of_nonpos hq hp.le), div_mul_cancel₀ _ hp.ne]
  · rw [le_antisymm hq hpq, mul_zero]

/-- For `p ≤ q ≤ 0` the radial factor `√(q / p)` is at most `1`. -/
private theorem sqrt_div_le_one {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 0) : √(q / p) ≤ 1 := by
  refine Real.sqrt_le_one.2 ?_
  rcases (hpq.trans hq).lt_or_eq with hp | rfl
  · exact (div_le_one_of_neg hp).2 hpq
  · simp

/-- For `p ≤ q ≤ 0` and `t ∈ [0, 1]`, the interpolated factor `σ = 1 - t + t √(q / p)` lies in
`[√(q / p), 1]`, hence `σ² p` lies between `p` and `q`. -/
private theorem radialFactor_bounds {p q t : ℝ} (hpq : p ≤ q) (hq : q ≤ 0) (ht : t ∈ Icc 0 1) :
    0 ≤ 1 - t + t * √(q / p) ∧ 1 - t + t * √(q / p) ≤ 1 ∧
      (1 - t + t * √(q / p)) ^ 2 * p ≤ q ∧ p ≤ (1 - t + t * √(q / p)) ^ 2 * p := by
  have hr0 := Real.sqrt_nonneg (q / p)
  have hr1 := sqrt_div_le_one hpq hq
  have hrq := sq_sqrt_div_mul hpq hq
  obtain ⟨ht0, ht1⟩ := ht
  have hσr : √(q / p) ≤ 1 - t + t * √(q / p) := by nlinarith
  have hσ1 : 1 - t + t * √(q / p) ≤ 1 := by nlinarith
  refine ⟨hr0.trans hσr, hσ1, ?_, ?_⟩
  · nlinarith [mul_le_mul hσr hσr hr0 (hr0.trans hσr)]
  · nlinarith [mul_le_mul hσ1 hσ1 (hr0.trans hσr) zero_le_one]

section Linear

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0) {P : Type*}
  [I.Boundaryless] [IsManifold I 2 M]

namespace IsCriticalSubmanifold

variable (h : i.IsCriticalSubmanifold f)
  (A : ∀ s, i.isImmersion.NormalSpace s hn →ₗ[ℝ] i.isImmersion.NormalSpace s hn)

/-- The **radial deformation** of a fibrewise linear map `A` of the normal bundle, from `A` to
its radial normalization: at time `t` it sends a normal vector `v` to `(1 - t + t r v) • A v`, where
`r v = √(Hessₛ (v, v) / Hessₛ (A v, A v))` and `Hessₛ` is the normal Hessian. At `t = 0` it is `A`
(`radialDeformation_zero`). When `Hessₛ (A v, A v) ≤ Hessₛ (v, v) ≤ 0`, at `t = 1` it rescales
`A v` along its ray to the value `Hessₛ (v, v)` of the normal Hessian
(`normalHessian_radialDeformation_one`). -/
@[expose] def radialDeformation (t : ℝ) (x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :
    TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn :=
  TotalSpace.mk' P x.proj ((1 - t + t * √(h.normalHessian hn x.proj x.snd x.snd /
    h.normalHessian hn x.proj (A x.proj x.snd) (A x.proj x.snd))) • A x.proj x.snd)

variable {h A}

theorem radialDeformation_def (t : ℝ) (x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :
    h.radialDeformation hn A t x =
      TotalSpace.mk' P x.proj ((1 - t + t * √(h.normalHessian hn x.proj x.snd x.snd /
        h.normalHessian hn x.proj (A x.proj x.snd) (A x.proj x.snd))) • A x.proj x.snd) :=
  (rfl)

@[simp]
theorem radialDeformation_proj (t : ℝ)
    (x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :
    (h.radialDeformation hn A t x).proj = x.proj :=
  (rfl)

theorem radialDeformation_snd (t : ℝ)
    (x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :
    (h.radialDeformation hn A t x).snd =
      (1 - t + t * √(h.normalHessian hn x.proj x.snd x.snd /
        h.normalHessian hn x.proj (A x.proj x.snd) (A x.proj x.snd))) • A x.proj x.snd :=
  (rfl)

/-- At time `0` the radial deformation of `A` is `A`. -/
@[simp]
theorem radialDeformation_zero (x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :
    h.radialDeformation hn A 0 x = TotalSpace.mk' P x.proj (A x.proj x.snd) := by
  rw [radialDeformation_def, zero_mul, sub_zero, add_zero, one_smul]

/-- At time `1` the radial deformation rescales `A v` by `√(Hessₛ (v, v) / Hessₛ (A v, A v))`. -/
theorem radialDeformation_one (x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :
    h.radialDeformation hn A 1 x =
      TotalSpace.mk' P x.proj (√(h.normalHessian hn x.proj x.snd x.snd /
        h.normalHessian hn x.proj (A x.proj x.snd) (A x.proj x.snd)) • A x.proj x.snd) := by
  rw [radialDeformation_def, sub_self, zero_add, one_mul]

/-- **The normal Hessian along the radial deformation**: it is the square of the interpolated
factor `1 - t + t r v` times `Hessₛ (A v, A v)`. -/
theorem normalHessian_radialDeformation (t : ℝ)
    (x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :
    h.normalHessian hn (h.radialDeformation hn A t x).proj
        (h.radialDeformation hn A t x).snd (h.radialDeformation hn A t x).snd =
      (1 - t + t * √(h.normalHessian hn x.proj x.snd x.snd /
        h.normalHessian hn x.proj (A x.proj x.snd) (A x.proj x.snd))) ^ 2 *
        h.normalHessian hn x.proj (A x.proj x.snd) (A x.proj x.snd) := by
  set σ := 1 - t + t * √(h.normalHessian hn x.proj x.snd x.snd /
    h.normalHessian hn x.proj (A x.proj x.snd) (A x.proj x.snd))
  -- The base point does not move, so the normal Hessian is read in the fibre over `x.proj`.
  calc _ = h.normalHessian hn x.proj (σ • A x.proj x.snd) (σ • A x.proj x.snd) := rfl
    _ = _ := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring

/-- **The radial deformation does not move a vector closer to the zero section.** If
`Hessₛ (A v, A v) ≤ Hessₛ (v, v) ≤ 0`, then for `t ∈ [0, 1]` the normal Hessian of the radial
normalization at time `t` is at most `Hessₛ (v, v)`. -/
theorem normalHessian_radialDeformation_le {t : ℝ} (ht : t ∈ Icc 0 1)
    {x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hq : h.normalHessian hn x.proj x.snd x.snd ≤ 0)
    (hpq : h.normalHessian hn x.proj (A x.proj x.snd) (A x.proj x.snd) ≤
      h.normalHessian hn x.proj x.snd x.snd) :
    h.normalHessian hn (h.radialDeformation hn A t x).proj
        (h.radialDeformation hn A t x).snd (h.radialDeformation hn A t x).snd ≤
      h.normalHessian hn x.proj x.snd x.snd := by
  rw [normalHessian_radialDeformation]
  exact (radialFactor_bounds hpq hq ht).2.2.1

/-- **The radial deformation does not move a vector further out than `A`.** If
`Hessₛ (A v, A v) ≤ Hessₛ (v, v) ≤ 0`, then for `t ∈ [0, 1]` the normal Hessian of the radial
normalization at time `t` is at least `Hessₛ (A v, A v)`. -/
theorem normalHessian_le_normalHessian_radialDeformation {t : ℝ} (ht : t ∈ Icc 0 1)
    {x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hq : h.normalHessian hn x.proj x.snd x.snd ≤ 0)
    (hpq : h.normalHessian hn x.proj (A x.proj x.snd) (A x.proj x.snd) ≤
      h.normalHessian hn x.proj x.snd x.snd) :
    h.normalHessian hn x.proj (A x.proj x.snd) (A x.proj x.snd) ≤
      h.normalHessian hn (h.radialDeformation hn A t x).proj
        (h.radialDeformation hn A t x).snd (h.radialDeformation hn A t x).snd := by
  rw [normalHessian_radialDeformation]
  exact (radialFactor_bounds hpq hq ht).2.2.2

/-- **The radial deformation restores the normal Hessian.** If
`Hessₛ (A v, A v) ≤ Hessₛ (v, v) ≤ 0`, the radial deformation at time `1` has the same normal
Hessian as `v`. -/
theorem normalHessian_radialDeformation_one
    {x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hq : h.normalHessian hn x.proj x.snd x.snd ≤ 0)
    (hpq : h.normalHessian hn x.proj (A x.proj x.snd) (A x.proj x.snd) ≤
      h.normalHessian hn x.proj x.snd x.snd) :
    h.normalHessian hn (h.radialDeformation hn A 1 x).proj
        (h.radialDeformation hn A 1 x).snd (h.radialDeformation hn A 1 x).snd =
      h.normalHessian hn x.proj x.snd x.snd := by
  rw [normalHessian_radialDeformation, sub_self, zero_add, one_mul]
  exact sq_sqrt_div_mul hpq hq

/-- **The radial deformation keeps nonzero vectors nonzero.** If
`Hessₛ (A v, A v) ≤ Hessₛ (v, v) < 0`, then for `t ∈ [0, 1]` the radial deformation of `v` at
time `t` is nonzero. -/
theorem radialDeformation_snd_ne_zero {t : ℝ} (ht : t ∈ Icc 0 1)
    {x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hq : h.normalHessian hn x.proj x.snd x.snd < 0)
    (hpq : h.normalHessian hn x.proj (A x.proj x.snd) (A x.proj x.snd) ≤
      h.normalHessian hn x.proj x.snd x.snd) :
    (h.radialDeformation hn A t x).snd ≠ 0 := by
  intro h0
  have hle := normalHessian_radialDeformation_le hn ht hq.le hpq
  rw [h0, LinearMap.map_zero₂] at hle
  exact hq.not_ge hle

variable (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn)

/-- The radial deformation of a map preserving the negative normal spaces stays in them. -/
theorem radialDeformation_snd_mem_negativeNormalSpace (t : ℝ)
    {x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hAx : A x.proj x.snd ∈ h.negativeNormalSpace hn g x.proj) :
    (h.radialDeformation hn A t x).snd ∈
      h.negativeNormalSpace hn g (h.radialDeformation hn A t x).proj :=
  Submodule.smul_mem _ _ hAx

variable [FiniteDimensional ℝ E]

variable {g} in
/-- **The radial normalization of a map preserving `ν⁻` stays in `ν⁻` at the same level.** If `A`
maps the negative normal spaces into themselves and does not raise the normal Hessian on them, then
for `v ∈ ν⁻` its radial deformation at time `1` lies in `ν⁻` and has the same normal Hessian as
`v`. -/
private theorem radialDeformation_one_mem_negativeNormalSpace_and_normalHessian_eq
    (hAν : ∀ s, ∀ v ∈ h.negativeNormalSpace hn g s, A s v ∈ h.negativeNormalSpace hn g s)
    (hAQ : ∀ s, ∀ v ∈ h.negativeNormalSpace hn g s,
      h.normalHessian hn s (A s v) (A s v) ≤ h.normalHessian hn s v v)
    {x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hx : x.snd ∈ h.negativeNormalSpace hn g x.proj) :
    (h.radialDeformation hn A 1 x).snd ∈
        h.negativeNormalSpace hn g (h.radialDeformation hn A 1 x).proj ∧
      h.normalHessian hn (h.radialDeformation hn A 1 x).proj
          (h.radialDeformation hn A 1 x).snd (h.radialDeformation hn A 1 x).snd =
        h.normalHessian hn x.proj x.snd x.snd :=
  ⟨radialDeformation_snd_mem_negativeNormalSpace hn g 1 (hAν _ _ hx),
    normalHessian_radialDeformation_one hn
      (h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g hx) (hAQ _ _ hx)⟩

variable {g} in
/-- **The radial normalization is a self-map of the negative disc bundle.** If `A` maps the
negative normal spaces into themselves and does not raise the normal Hessian on them, its radial
deformation at time `1` maps the negative disc bundle `D_ε` into itself. -/
theorem mapsTo_radialDeformation_one_negativeDiscBundle
    (hAν : ∀ s, ∀ v ∈ h.negativeNormalSpace hn g s, A s v ∈ h.negativeNormalSpace hn g s)
    (hAQ : ∀ s, ∀ v ∈ h.negativeNormalSpace hn g s,
      h.normalHessian hn s (A s v) (A s v) ≤ h.normalHessian hn s v v) (ε : ℝ) :
    MapsTo (h.radialDeformation hn A 1) (h.negativeDiscBundle hn P g ε)
      (h.negativeDiscBundle hn P g ε) := fun x hx ↦ by
  rw [mem_negativeDiscBundle] at hx ⊢
  obtain ⟨hν, hQ⟩ :=
    radialDeformation_one_mem_negativeNormalSpace_and_normalHessian_eq hn hAν hAQ hx.1
  exact ⟨hν, hQ ▸ hx.2⟩

variable {g} in
/-- **The radial normalization is a self-map of the negative sphere bundle.** If `A` maps the
negative normal spaces into themselves and does not raise the normal Hessian on them, its radial
deformation at time `1` maps the negative sphere bundle `S_ε` into itself. -/
theorem mapsTo_radialDeformation_one_negativeSphereBundle
    (hAν : ∀ s, ∀ v ∈ h.negativeNormalSpace hn g s, A s v ∈ h.negativeNormalSpace hn g s)
    (hAQ : ∀ s, ∀ v ∈ h.negativeNormalSpace hn g s,
      h.normalHessian hn s (A s v) (A s v) ≤ h.normalHessian hn s v v) (ε : ℝ) :
    MapsTo (h.radialDeformation hn A 1) (h.negativeSphereBundle hn P g ε)
      (h.negativeSphereBundle hn P g ε) := fun x hx ↦ by
  rw [mem_negativeSphereBundle] at hx ⊢
  obtain ⟨hν, hQ⟩ :=
    radialDeformation_one_mem_negativeNormalSpace_and_normalHessian_eq hn hAν hAQ hx.1
  exact ⟨hν, hQ ▸ hx.2⟩

end IsCriticalSubmanifold

end Linear

section Continuity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {E' H' S : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J 1 S]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0)

namespace IsCriticalSubmanifold

/-- **The radial deformation is continuous on the negative normal bundle.** Let `A` be a
fibrewise linear map of the normal bundle of a critical submanifold, continuous on the total space,
which does not raise the normal Hessian on the negative normal spaces of a fibre metric `g`. Then
`(t, v) ↦ N_t v`, the radial deformation of `A` at time `t`, is continuous on `[0, 1]` times the
negative normal vectors. -/
theorem continuousOn_radialDeformation (h : i.IsCriticalSubmanifold f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn)
    (A : ∀ s, i.isImmersion.NormalSpace s hn →ₗ[ℝ] i.isImmersion.NormalSpace s hn)
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (A v.proj v.snd))
    (hAQ : ∀ s, ∀ v ∈ h.negativeNormalSpace hn g s,
      h.normalHessian hn s (A s v) (A s v) ≤ h.normalHessian hn s v v) :
    letI := i.normalSpaceFiberBundle hn hdim
    ContinuousOn (fun p : ℝ × TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        h.radialDeformation hn A p.1 p.2)
      (Icc 0 1 ×ˢ {x | x.snd ∈ h.negativeNormalSpace hn g x.proj}) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  set D := Icc (0 : ℝ) 1 ×ˢ {x : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) |
    x.snd ∈ h.negativeNormalSpace hn g x.proj}
  rw [continuousOn_iff_continuous_domRestrict]
  -- On `D` the map is `A` rescaled by the factor `σ = 1 - t + t r`, with `σ ∈ [0, 1]`.
  set φ : D → TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) := fun p ↦
    TotalSpace.mk' P p.val.2.proj (A p.val.2.proj p.val.2.snd)
  set q : D → ℝ := fun p ↦ h.normalHessian hn p.val.2.proj p.val.2.snd p.val.2.snd
  set p' : D → ℝ := fun p ↦ h.normalHessian hn (φ p).proj (φ p).snd (φ p).snd
  have hφ : Continuous φ := hA.comp (continuous_snd.comp continuous_subtypeVal)
  have hq : Continuous q :=
    (h.continuous_normalHessian_apply_self hn hdim).comp
      (continuous_snd.comp continuous_subtypeVal)
  have hp : Continuous p' := (h.continuous_normalHessian_apply_self hn hdim).comp hφ
  have hq0 (p : D) : q p ≤ 0 :=
    h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g p.property.2
  have hpq (p : D) : p' p ≤ q p := hAQ _ _ p.property.2
  refine Continuous.smul_totalSpace_of_norm_le
    (c := fun p ↦ 1 - p.val.1 + p.val.1 * √(q p / p' p)) (C := 1) hφ (fun p ↦ ?_)
    (fun p hp0 ↦ ?_)
  · obtain ⟨h0, h1, -⟩ := radialFactor_bounds (hpq p) (hq0 p) p.property.1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  -- Where `A v ≠ 0`, also `v ≠ 0`, so `Hessₛ (A v, A v) ≤ Hessₛ (v, v) < 0` and the factor is
  -- continuous.
  · have hv0 : p.val.2.snd ≠ 0 := fun hv ↦ hp0 (by simp [φ, hv])
    have hqn : q p < 0 :=
      h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn g p.property.2 hv0
    have hfst : Continuous fun p : D ↦ p.val.1 := continuous_fst.comp continuous_subtypeVal
    exact (continuous_const.sub hfst).continuousAt.add (hfst.continuousAt.mul
      (Real.continuous_sqrt.continuousAt.comp (hq.continuousAt.div hp.continuousAt
        ((hpq p).trans_lt hqn).ne)))

end IsCriticalSubmanifold

end Continuity

section Homotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E' H' S : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S] [T2Space S] [CompactSpace S]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

namespace IsNondegenerateCriticalSubmanifold

/-- Over a compact Morse–Bott submanifold, the radial deformation of a fibrewise linear map
preserving the negative normal bundle and not raising the normal Hessian on it maps `[0, 1]` times
every small negative disc bundle into a given open neighbourhood `O` of the zero section. -/
private theorem exists_pos_radialDeformation_mem
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)} (hO : IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (A : ∀ s, i.isImmersion.NormalSpace s hn →ₗ[ℝ] i.isImmersion.NormalSpace s hn)
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (A v.proj v.snd))
    (hAν : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        A s v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s)
    (hAQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (A s v) (A s v) ≤ h.normalHessian hn s v v) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∃ δ > 0, ∀ ε ≤ δ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
      h.radialDeformation hn A t v ∈ O := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 S := .of_le (n := ∞) (by simp)
  set gR := g.toRiemannianMetric
  -- A small negative disc bundle `D_{δ₁}` lies in `O`.
  obtain ⟨δ₁, hδ₁, hδ₁O⟩ := h.exists_pos_negativeDiscBundle_subset hn hfs hdim g hO hzO
  -- The vectors `v` with `-½ Hessₛ (A v, A v) < δ₁` form an open neighbourhood `U` of the zero
  -- section, which contains a small negative disc bundle `D_δ`.
  set U : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :=
    {v | -(2⁻¹ * h.normalHessian hn v.proj (A v.proj v.snd) (A v.proj v.snd)) < δ₁}
  have hUo : IsOpen U :=
    isOpen_lt (((h.toIsCriticalSubmanifold.continuous_normalHessian_apply_self hn hdim).comp
      hA).const_mul _).neg continuous_const
  have hzU (s : S) : zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ U := by
    simpa [U, zeroSection] using hδ₁
  obtain ⟨δ, hδ, hδU⟩ := h.exists_pos_negativeDiscBundle_subset hn hfs hdim g hUo hzU
  -- Along the radial deformation a vector of `D_δ` stays in `D_{δ₁}`, hence in `O`.
  refine ⟨δ, hδ, fun ε hε t ht v hv ↦ ?_⟩
  have hν := IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hv
  refine hδ₁O ((IsCriticalSubmanifold.mem_negativeDiscBundle hn).2
    ⟨IsCriticalSubmanifold.radialDeformation_snd_mem_negativeNormalSpace hn gR t
      (hAν _ _ hν), ?_⟩)
  have hle := IsCriticalSubmanifold.normalHessian_le_normalHessian_radialDeformation hn ht
    (h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn gR hν) (hAQ _ _ hν)
  have hU : v ∈ U := hδU (h.negativeDiscBundle_mono hn P gR hε hv)
  simp only [U, mem_ofPred_eq] at hU
  linarith

/-- **Radially normalizing a fibrewise linear map, read through a normal form.** Let `i`
be a compact nondegenerate critical submanifold of a smooth function `f` on a boundaryless
manifold, with a smooth fibre metric `g` on its normal bundle. Let `Θ` be a map from the total
space of the normal bundle to `M`, continuous on an open neighbourhood `O` of the zero section,
with `f (Θ x) = c + ½ Hessₛ (x, x)` on `O`. Let `A` be a fibrewise linear map of the normal bundle,
continuous on the total space, mapping the negative normal bundle into itself and not raising the
normal Hessian on it.

Then there is a `δ > 0` such that for every `ε ≤ δ` the radial deformation `N_t` of `A` maps
`[0, 1]` times the negative disc bundle `D_ε` into `O`, and `(t, v) ↦ Θ (N_t v)` is a homotopy
`H` on `D_ε` from `v ↦ Θ (A v)` to `v ↦ Θ (N₁ v)` with `f (H (t, v)) ≤ c + ½ Hessₛ (v, v)`. In
particular `H` keeps the negative sphere bundle `S_ε` in the sublevel `{f ≤ c - ε}`, while `N₁`
maps `D_ε` and `S_ε` into themselves
(`IsCriticalSubmanifold.mapsTo_radialDeformation_one_negativeDiscBundle`). -/
theorem exists_homotopy_negativeDiscBundle_radialDeformation
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)} (hO : IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : ContinuousOn Θ O) {c : ℝ}
    (hΘf : ∀ x ∈ O, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (A : ∀ s, i.isImmersion.NormalSpace s hn →ₗ[ℝ] i.isImmersion.NormalSpace s hn)
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (A v.proj v.snd))
    (hAν : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        A s v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s)
    (hAQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (A s v) (A s v) ≤ h.normalHessian hn s v v) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∃ δ > 0, ∀ ε ≤ δ,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
        h.radialDeformation hn A t v ∈ O) ∧
      ∃ H : C(unitInterval × h.negativeDiscBundle hn P g.toRiemannianMetric ε, M),
        (∀ t v, H (t, v) = Θ (h.radialDeformation hn A t v)) ∧
        ∀ t v, f (H (t, v)) ≤ c + 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  set gR := g.toRiemannianMetric
  obtain ⟨δ, hδ, hmemO⟩ := exists_pos_radialDeformation_mem hn h hfs hdim g hO hzO A hA hAν hAQ
  refine ⟨δ, hδ, fun ε hε ↦ ⟨hmemO ε hε, ?_⟩⟩
  -- The homotopy is `Θ` composed with the radial deformation, restricted to `[0, 1] × D_ε`.
  have hNc : Continuous fun p : unitInterval × h.negativeDiscBundle hn P gR ε ↦
      h.radialDeformation hn A (p.1 : ℝ)
        (p.2 : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :=
    (IsCriticalSubmanifold.continuousOn_radialDeformation hn h.toIsCriticalSubmanifold hdim gR
      A hA hAQ).comp_continuous (f := fun p : unitInterval × h.negativeDiscBundle hn P gR ε ↦
        ((p.1 : ℝ), (p.2 : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn))) (by fun_prop)
        fun p ↦ ⟨p.1.property,
          IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn p.2.property⟩
  refine ⟨⟨fun p ↦ Θ (h.radialDeformation hn A p.1 p.2),
    hΘ.comp_continuous hNc fun p ↦ hmemO ε hε _ p.1.property _ p.2.property⟩, fun t v ↦ rfl,
    fun t v ↦ ?_⟩
  -- Along the homotopy `f` stays at most `c + ½ Hessₛ (v, v)`.
  have hν := IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn v.property
  simp only [ContinuousMap.coe_mk]
  rw [hΘf _ (hmemO ε hε _ t.property _ v.property)]
  have := IsCriticalSubmanifold.normalHessian_radialDeformation_le hn t.property
    (h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn gR hν) (hAQ _ _ hν)
  linarith

end IsNondegenerateCriticalSubmanifold

end Homotopy

end TauCeti.SmoothEmbedding
