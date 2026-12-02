/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart
public import TauCeti.Geometry.Manifold.Riemannian.Section
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.LinearAlgebra.TotallyReal.CompatibleForm
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Metrics for which `J T L` is orthogonal to `T L`

Let `J` be a `C^ℓ` almost complex structure on a boundaryless manifold `M` and `ι : N → M` a
totally real embedding with closed image, so that `T_{ι y} M = T L ⊕ J T L` at every point of
`L = ι (N)`, where `T L` is the tangent image `dι (T_y N)`. Boundary value problems for
`J`-holomorphic curves with boundary on `L` are set up with a Riemannian metric `g` on `M` for which

* `J` is an isometry, `g (J u, J v) = g (u, v)`, so that `g` is the real part of a Hermitian metric
  on `(T M, J)`;
* `J T L` is the `g`-orthogonal complement of `T L` at every point of `L`.

With such a metric the normal bundle of `L` is `J T L`, which is how the boundary mean-value
estimates, the normal exponential tube around `L` and the removal of boundary singularities of
McDuff and Salamon are arranged. This file proves that such metrics exist
(`TauCeti.IsTotallyRealEmbedding.exists_contMDiffRiemannianMetric_compatible`) on a σ-compact
Hausdorff manifold, of class `C^n` whenever `n + 1 ≤ ℓ`; for smooth `J` and `ι` the metric is
smooth.

The metric is glued by a smooth partition of unity from local metrics, all of the form
`β (u, v) + β (J u, J v)`, which is `J`-invariant for every `β`. The conditions asked of the metric
at each point (symmetry, positivity, `J`-invariance and, along `L`, `g (a, J c) = 0` for `a, c` in
`T L`) are convex, so they survive the gluing.

* Near a point of `L`, take an adapted chart `ψ` with values in `F × F`
  (`TauCeti.IsTotallyRealEmbedding.exists_adaptedChart`), which flattens `L` onto `F × {0}` and
  turns `J` into the standard structure `(p, q) ↦ (-q, p)` along `L`, and let `β` be the pullback
  by `ψ` of a product inner product on `F × F`. Along `L` the differential of `ψ` takes `T L` into
  `F × {0}` (`TauCeti.IsAdaptedChart.snd_mfderiv_mfderiv_eq_zero`) and `J T L` into `{0} × F`, which
  are orthogonal for the product inner product.
* Away from the closed set `L`, let `β` be any metric.

At a point of `L` the glued metric is `J`-invariant and makes `T L` orthogonal to `J T L`; since
`T L` is maximal totally real, `J T L` is then the whole orthogonal complement of `T L`
(`TauCeti.IsMaximalTotallyReal.orthogonal_eq_map`).

McDuff and Salamon also ask that `L` be totally geodesic for the metric; that refinement, which
needs the Levi-Civita connection, is not part of this file.

## Main results

* `TauCeti.IsTotallyRealEmbedding.exists_contMDiffRiemannianMetric_compatible`: there is a metric
  for which `J` is an isometry and `J T L` is the orthogonal complement of `T L` along `L`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Section 4.3 (the mean value inequality at a totally real
  boundary, which is proved with such a metric) and Section C.1 (the linear model).
-/

public section

noncomputable section

open Bundle Set Filter Manifold Module
open scoped Topology Manifold ContDiff

namespace TauCeti

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  {ℓ : ℕ∞} {J : ContMDiffAlmostComplexStructure I ℓ M} {ι : N → M}

/-! ### A product inner product on `F × F` -/

section ProdForm

variable [FiniteDimensional ℝ F]

variable (F) in
/-- An inner product on `F`, transported from a Euclidean space of the same dimension. -/
private def euclidForm : F →L[ℝ] F →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (toEuclidean : F ≃L[ℝ] _).toContinuousLinearMap
    (toEuclidean : F ≃L[ℝ] _).toContinuousLinearMap

private theorem euclidForm_comm (a b : F) : euclidForm F a b = euclidForm F b a := by
  simp [euclidForm, real_inner_comm]

private theorem euclidForm_self_nonneg (a : F) : 0 ≤ euclidForm F a a := by
  simp [euclidForm]

private theorem euclidForm_self_pos {a : F} (ha : a ≠ 0) : 0 < euclidForm F a a := by
  have h := (toEuclidean : F ≃L[ℝ] _).map_ne_zero_iff.2 ha
  simpa [euclidForm] using pow_pos (norm_pos_iff.2 h) 2

variable (F) in
/-- The product inner product `⟨(a, b), (c, d)⟩ = ⟨a, c⟩ + ⟨b, d⟩` on `F × F`, for which
`F × {0}` and `{0} × F` are orthogonal. -/
private def prodForm : (F × F) →L[ℝ] (F × F) →L[ℝ] ℝ :=
  (euclidForm F).bilinearComp (ContinuousLinearMap.fst ℝ F F) (ContinuousLinearMap.fst ℝ F F) +
    (euclidForm F).bilinearComp (ContinuousLinearMap.snd ℝ F F) (ContinuousLinearMap.snd ℝ F F)

private theorem prodForm_apply (p q : F × F) :
    prodForm F p q = euclidForm F p.1 q.1 + euclidForm F p.2 q.2 := by
  simp [prodForm]

private theorem prodForm_comm (p q : F × F) : prodForm F p q = prodForm F q p := by
  rw [prodForm_apply, prodForm_apply, euclidForm_comm p.1, euclidForm_comm p.2]

private theorem prodForm_self_nonneg (p : F × F) : 0 ≤ prodForm F p p := by
  rw [prodForm_apply]
  exact add_nonneg (euclidForm_self_nonneg _) (euclidForm_self_nonneg _)

private theorem prodForm_self_pos {p : F × F} (hp : p ≠ 0) : 0 < prodForm F p p := by
  rw [prodForm_apply]
  rcases eq_or_ne p.1 0 with h₁ | h₁
  · have h₂ : p.2 ≠ 0 := fun h₂ ↦ hp (Prod.ext h₁ h₂)
    exact add_pos_of_nonneg_of_pos (euclidForm_self_nonneg _) (euclidForm_self_pos h₂)
  · exact add_pos_of_pos_of_nonneg (euclidForm_self_pos h₁) (euclidForm_self_nonneg _)

variable (F) in
/-- The product inner product `prodForm` on every tangent space of `F × F`. -/
private def prodFormField (z : F × F) :
    TangentSpace 𝓘(ℝ, F × F) z →L[ℝ] TangentSpace 𝓘(ℝ, F × F) z →L[ℝ] ℝ :=
  prodForm F

/-- The constant field `prodForm` of bilinear forms on the tangent spaces of `F × F` is smooth. -/
private theorem contMDiffAt_prodFormField {n : ℕ∞ω} (p : F × F) :
    ContMDiffAt 𝓘(ℝ, F × F) (𝓘(ℝ, F × F).prod 𝓘(ℝ, (F × F) →L[ℝ] (F × F) →L[ℝ] ℝ)) n
      (fun z : F × F ↦ TotalSpace.mk' ((F × F) →L[ℝ] (F × F) →L[ℝ] ℝ)
        (E := fun z : F × F ↦
          TangentSpace 𝓘(ℝ, F × F) z →L[ℝ] TangentSpace 𝓘(ℝ, F × F) z →L[ℝ] ℝ) z
        (prodFormField F z)) p := by
  rw [contMDiffAt_section_iff]
  convert contMDiffAt_const (c := prodForm F) using 1
  funext z
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [Bundle.trivializationAt_bilinearForm_apply (by simp)]
  -- The tangent coordinate changes of `F × F` are the identity.
  simp only [prodFormField, TangentBundle.coordChange_model_space, one_apply_eq_self]
  with_reducible_and_instances rfl

end ProdForm

/-! ### `J`-averages of fields of bilinear forms -/

section JAverage

/-- The tangent spaces of `M` are normable, being the model space `E`. -/
local instance (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (IsNormableSpace ℝ E)

/-- The `J`-average `(u, v) ↦ β (u, v) + β (J u, J v)` of a field of bilinear forms on the tangent
spaces, which is invariant under `J`. -/
private def jAverage (J : ContMDiffAlmostComplexStructure I ℓ M)
    (β : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  β x + (β x).bilinearComp (J.toEndomorphism x) (J.toEndomorphism x)

variable {β : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

private theorem jAverage_apply (x : M) (u v : TangentSpace I x) :
    jAverage J β x u v = β x u v + β x (J.toEndomorphism x u) (J.toEndomorphism x v) := by
  simp [jAverage]

private theorem jAverage_apply_apply (x : M) (u v : TangentSpace I x) :
    jAverage J β x (J.toEndomorphism x u) (J.toEndomorphism x v) = jAverage J β x u v := by
  rw [jAverage_apply, jAverage_apply, show J.toEndomorphism x (J.toEndomorphism x u) = -u from
    J.apply_apply x u, show J.toEndomorphism x (J.toEndomorphism x v) = -v from J.apply_apply x v]
  simp only [map_neg, neg_apply, neg_neg]
  exact add_comm _ _

private theorem jAverage_comm {x : M} (hβ : ∀ u v, β x u v = β x v u) (u v : TangentSpace I x) :
    jAverage J β x u v = jAverage J β x v u := by
  rw [jAverage_apply, jAverage_apply, hβ u, hβ (J x u)]

private theorem jAverage_self_pos {x : M} (hβ : ∀ u, 0 ≤ β x u u) {u : TangentSpace I x}
    (hu : 0 < β x u u) : 0 < jAverage J β x u u := by
  rw [jAverage_apply]
  exact add_pos_of_pos_of_nonneg hu (hβ _)

/-- The `J`-average of a `C^n` field of bilinear forms is `C^n`, for `n ≤ ℓ`. -/
private theorem contMDiffAt_jAverage {n : ℕ∞} (hn : n ≤ ℓ) {x : M}
    (hβ : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (β x)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (jAverage J β x)) x := by
  have hJ : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J.toEndomorphism x)) x :=
    (J.toEndomorphism.contMDiff x).of_le (by exact_mod_cast hn)
  exact hβ.add_section (hβ.bilinearComp_bundle hJ)

end JAverage

/-! ### The metric -/

section Metric

variable [FiniteDimensional ℝ F]

/-- The differential of a chart with values in `F × F`, with codomain `F × F`. -/
private def chartDeriv (ψ : OpenPartialHomeomorph M (F × F)) (x : M) :
    TangentSpace I x →L[ℝ] F × F :=
  mfderiv I 𝓘(ℝ, F × F) ψ x

/-- The pullback `(u, v) ↦ ⟨dψ u, dψ v⟩` of the product inner product of `F × F` by a chart. -/
private def chartForm (ψ : OpenPartialHomeomorph M (F × F)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (chartDeriv ψ x)).comp ((prodForm F).comp (chartDeriv ψ x))

omit [IsManifold I ∞ M] in
private theorem chartForm_apply (ψ : OpenPartialHomeomorph M (F × F)) (x : M)
    (u v : TangentSpace I x) :
    chartForm ψ x u v = prodForm F (chartDeriv ψ x u) (chartDeriv ψ x v) :=
  rfl

omit [IsManifold I ∞ M] in
private theorem chartForm_comm (ψ : OpenPartialHomeomorph M (F × F)) (x : M)
    (u v : TangentSpace I x) : chartForm ψ x u v = chartForm ψ x v u := by
  rw [chartForm_apply, chartForm_apply, prodForm_comm]

omit [IsManifold I ∞ M] in
private theorem chartForm_self_nonneg (ψ : OpenPartialHomeomorph M (F × F)) (x : M)
    (u : TangentSpace I x) : 0 ≤ chartForm ψ x u u := by
  rw [chartForm_apply]
  exact prodForm_self_nonneg _

private theorem chartForm_self_pos {s : Set M} {ψ : OpenPartialHomeomorph M (F × F)}
    (hψ : IsAdaptedChart J s ψ) (hℓ : 1 ≤ ℓ) {x : M} (hx : x ∈ ψ.source)
    {u : TangentSpace I x} (hu : u ≠ 0) : 0 < chartForm ψ x u u := by
  rw [chartForm_apply]
  refine prodForm_self_pos fun h0 ↦ hu (hψ.injective_mfderiv hℓ hx ?_)
  rw [map_zero]
  exact h0

/-- The metric of an adapted chart is `C^n` on its source, for `n + 1 ≤ ℓ`. -/
private theorem contMDiffAt_chartForm {s : Set M} {ψ : OpenPartialHomeomorph M (F × F)}
    (hψ : IsAdaptedChart J s ψ) {n : ℕ∞} (hn : n + 1 ≤ ℓ) {x : M} (hx : x ∈ ψ.source) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (chartForm ψ x)) x :=
  Bundle.contMDiffAt_bilinearForm_pullback (b := prodFormField F) (f := ψ)
    (contMDiffAt_prodFormField _)
    ((hψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hx)).of_le (by exact_mod_cast hn))

/-- Along the image of `ι`, the `J`-average of the metric of an adapted chart pairs a tangent
vector of the image with the `J`-image of another one to zero: the chart takes the first into
`F × {0}` and the second into `{0} × F`. -/
private theorem jAverage_chartForm_apply_eq_zero {ψ : OpenPartialHomeomorph M (F × F)}
    (hψ : IsAdaptedChart J (range ι) ψ) (hℓ : 1 ≤ ℓ) {y : N} (hι : MDifferentiableAt I' I ι y)
    (hy : ι y ∈ ψ.source) (u u' : TangentSpace I' y) :
    jAverage J (chartForm ψ) (ι y) (mfderiv I' I ι y u)
      (J.toEndomorphism (ι y) (mfderiv I' I ι y u')) = 0 := by
  have hflat (w : TangentSpace I' y) : (chartDeriv ψ (ι y) (mfderiv I' I ι y w)).2 = 0 :=
    hψ.snd_mfderiv_mfderiv_eq_zero hℓ hι (Eventually.of_forall mem_range_self) hy w
  have hJψ (v : TangentSpace I (ι y)) :
      chartDeriv ψ (ι y) (J.toEndomorphism (ι y) v) =
        (-(chartDeriv ψ (ι y) v).2, (chartDeriv ψ (ι y) v).1) :=
    congrArg (fun A : TangentSpace I (ι y) →L[ℝ] F × F ↦ A v)
      (hψ.mfderiv_comp_toEndomorphism (ι y) ⟨hy, mem_range_self y⟩)
  have hJJ : J.toEndomorphism (ι y) (J.toEndomorphism (ι y) (mfderiv I' I ι y u')) =
      -mfderiv I' I ι y u' :=
    J.apply_apply _ _
  rw [jAverage_apply, chartForm_apply, chartForm_apply, hJJ, map_neg, hJψ, hJψ, prodForm_apply,
    prodForm_apply]
  simp [hflat u, hflat u']

variable (I' J ι) in
/-- The fibrewise conditions on the metric at `b`: a positive definite symmetric form, invariant
under `J`, which at a point `b = ι y` pairs the tangent image of `ι` with its `J`-image to zero. -/
private def compatibleSet (b : M) : Set (TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) :=
  {s | (∀ v w, s v w = s w v) ∧ (∀ v, v ≠ 0 → 0 < s v v) ∧
    (∀ v w, s (J.toEndomorphism b v) (J.toEndomorphism b w) = s v w) ∧
    ∀ y, ι y = b → ∀ u u' : TangentSpace I' y,
      s (mfderiv I' I ι y u) (J.toEndomorphism b (mfderiv I' I ι y u')) = 0}

omit [FiniteDimensional ℝ F] in
private theorem convex_compatibleSet (b : M) : Convex ℝ (compatibleSet I' J ι b) := by
  rintro s ⟨hs₁, hs₂, hs₃, hs₄⟩ s' ⟨hs₁', hs₂', hs₃', hs₄'⟩ a d ha hd had
  obtain ⟨h₁, h₂⟩ := convex_setOfPred_symm_pos ⟨hs₁, hs₂⟩ ⟨hs₁', hs₂'⟩ ha hd had
  refine ⟨h₁, h₂, fun v w ↦ by simp [hs₃ v w, hs₃' v w], fun y hy u u' ↦ ?_⟩
  subst hy
  simp [hs₄ y rfl u u', hs₄' y rfl u u']

/-- **Local metrics satisfying the conditions.** Near a point of `ι (N)`, the `J`-average of the
metric of an adapted chart satisfies the conditions `compatibleSet`; away from the closed set
`ι (N)`, so does the `J`-average of any metric. -/
private theorem exists_nhds_mem_compatibleSet [FiniteDimensional ℝ E] [I.Boundaryless]
    [I'.Boundaryless] {k : ℕ∞ω} [IsManifold I' k N] [T2Space M] [SigmaCompactSpace M]
    (h : IsTotallyRealEmbedding I' I k J.almostComplexStructureAt ι) (hι : IsClosed (range ι))
    {n : ℕ∞} (hn : n + 1 ≤ ℓ) (hk : (ℓ : ℕ∞ω) + 1 ≤ k) (x₀ : M) :
    ∃ U ∈ 𝓝 x₀, ∃ s : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (s x)) U ∧
      ∀ x ∈ U, s x ∈ compatibleSet I' J ι x := by
  have hℓ : 1 ≤ ℓ := le_trans le_add_self hn
  have hnℓ : n ≤ ℓ := le_trans le_self_add hn
  by_cases hx₀ : x₀ ∈ range ι
  · -- Near a point of `ι (N)`: the `J`-average of the product metric of an adapted chart.
    obtain ⟨y₀, rfl⟩ := hx₀
    obtain ⟨ψ, -, -, -, -, hy₀ψ, -, hψ⟩ := h.exists_adaptedChart hℓ hk y₀
    refine ⟨ψ.source, ψ.open_source.mem_nhds hy₀ψ, jAverage J (chartForm ψ),
      fun x hx ↦ (contMDiffAt_jAverage hnℓ (contMDiffAt_chartForm hψ hn hx)).contMDiffWithinAt,
      fun x hx ↦ ⟨jAverage_comm (chartForm_comm ψ x), fun v hv ↦
        jAverage_self_pos (chartForm_self_nonneg ψ x) (chartForm_self_pos hψ hℓ hx hv),
        jAverage_apply_apply x, fun y hy u u' ↦ ?_⟩⟩
    subst hy
    exact jAverage_chartForm_apply_eq_zero hψ hℓ
      ((h.isSmoothEmbedding.contMDiff y).mdifferentiableAt
        (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast zero_lt_one.trans_le hℓ)
          (le_trans le_self_add hk)))) hx u u'
  · -- Away from `ι (N)`: the `J`-average of any metric.
    obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := n) (F := E)
      (E := fun x : M ↦ TangentSpace I x)
    refine ⟨(range ι)ᶜ, hι.isOpen_compl.mem_nhds hx₀, jAverage J g₀.inner,
      fun x _ ↦ (contMDiffAt_jAverage hnℓ (g₀.contMDiff x)).contMDiffWithinAt, fun x hx ↦
        ⟨jAverage_comm (g₀.symm x), fun v hv ↦ jAverage_self_pos (fun u ↦ ?_) (g₀.pos x v hv),
          jAverage_apply_apply x, fun y hy ↦ (hx ⟨y, hy⟩).elim⟩⟩
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (g₀.pos x u hu).le

/-- **Metrics for which `J T L` is the orthogonal complement of `T L`.** Let `J` be a `C^ℓ` almost
complex structure on a σ-compact Hausdorff boundaryless manifold `M` and `ι : N → M` a totally real
embedding with closed image, of class `C^k` with `ℓ + 1 ≤ k`. For every `n` with `n + 1 ≤ ℓ` there
is a `C^n` Riemannian metric `g` on `M` for which `J` is an isometry, `g (J u, J v) = g (u, v)`, and
at every point `ι y` the image `J (dι (T_y N))` is the `g`-orthogonal complement of the tangent
image `dι (T_y N)`. For smooth `J` and `ι` the metric is smooth. -/
theorem IsTotallyRealEmbedding.exists_contMDiffRiemannianMetric_compatible
    [FiniteDimensional ℝ E] [I.Boundaryless] [I'.Boundaryless] {k : ℕ∞ω} [IsManifold I' k N]
    [T2Space M] [SigmaCompactSpace M]
    (h : IsTotallyRealEmbedding I' I k J.almostComplexStructureAt ι) (hι : IsClosed (range ι))
    {n : ℕ∞} (hn : n + 1 ≤ ℓ) (hk : (ℓ : ℕ∞ω) + 1 ≤ k) :
    ∃ g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x),
      (∀ x (u v : TangentSpace I x), g.inner x (J x u) (J x v) = g.inner x u v) ∧
      ∀ y, LinearMap.BilinForm.orthogonal (g.inner (ι y)).toLinearMap₁₂
          (LinearMap.range (mfderiv I' I ι y).toLinearMap) =
        (LinearMap.range (mfderiv I' I ι y).toLinearMap).map
          (J.toEndomorphism (ι y)).toLinearMap := by
  have : ∀ b : M, ContinuousAdd (TangentSpace I b →L[ℝ] ℝ) := fun b ↦ inferInstance
  let : ∀ b : M, AddCommGroup (TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) :=
    fun b ↦ inferInstance
  -- Glue the local metrics by a partition of unity; the conditions are convex.
  obtain ⟨σ, hσ⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := n) I
    (fun b ↦ TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) (compatibleSet I' J ι)
    convex_compatibleSet (exists_nhds_mem_compatibleSet h hι hn hk)
  let G : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x) :=
    ContMDiffRiemannianMetric.ofPositiveDefiniteSection ⟨σ, σ.contMDiff⟩
      ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
        ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun x v w ↦ (hσ x).1 v w,
          fun x v hv ↦ (hσ x).2.1 v hv⟩)
  have hGσ (x : M) (v w : TangentSpace I x) : G.inner x v w = σ x v w :=
    ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ x v w
  refine ⟨G, fun x v w ↦ by rw [hGσ, hGσ]; exact (hσ x).2.2.1 v w, fun y ↦ ?_⟩
  -- At `ι y` the metric is `J`-invariant and makes `T L` orthogonal to `J T L`.
  have hL : IsMaximalTotallyReal (J.toEndomorphism (ι y)).toLinearMap
      (LinearMap.range (mfderiv I' I ι y).toLinearMap) := by
    simpa using isMaximalTotallyRealMap_iff.1 h.isMaximalTotallyRealMap y
  refine hL.orthogonal_eq_map (LinearMap.ext fun v ↦ J.apply_apply (ι y) v)
    (fun v w ↦ by simpa [hGσ] using (hσ (ι y)).2.2.1 v w) ?_ fun a _ ha ↦ by
      simpa using G.pos _ a ha
  rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩
  simpa [hGσ] using (hσ (ι y)).2.2.2 y rfl u u'

end Metric

end TauCeti
