/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric

/-!
# Kähler metrics on complex manifolds

Let `M` be a complex manifold modelled on `𝓘(ℂ, E)`, regarded as a real manifold modelled on
`𝓘(ℝ, E)`, and let `g` be a smooth Riemannian metric on it. Every tangent space of `M` is `E`, on
which the almost complex structure of `M` is multiplication by `i`. The metric is *Hermitian*
when `g(i v, i w) = g(v, w)`; its *fundamental form* is then the smooth real two-form
`ω(v, w) = g(i v, w)` (`Bundle.ContMDiffRiemannianMetric.fundamentalForm`). A Hermitian metric is
*Kähler* when its fundamental form is closed (`TauCeti.IsKahlerMetric`).

If the differential of a holomorphic map `f : M → N` carries the inner products of a Hermitian
metric `g` to those of a Hermitian metric `h`, then `f` pulls the fundamental form of `h` back to
that of `g`: indeed `h(i df v, df w) = h(df (i v), df w) = g(i v, w)`.

The fundamental form is compatible with the complex structure: it is invariant under `i` and
positive on complex lines, `ω(v, i v) = g(v, v)`. On a complex manifold the almost complex structure
is integrable, so a Kähler metric makes its fundamental form a Kähler form on the real carrier
(`TauCeti.SmoothTwoForm.IsKahler`). Conversely, a metric is Kähler as soon as `g(v, w) = ω(v, i w)`
for some Kähler form `ω`, which is then its fundamental form
(`TauCeti.isKahlerMetric_iff_exists_isKahler`). A finite-dimensional complex inner product space,
such as flat `ℂⁿ`, with the metric `Re ⟪·, ·⟫`, is Kähler (`TauCeti.isKahlerMetric_of_inner_eq`).
On a manifold of complex dimension at most one every two-form is closed, so every Hermitian metric
is Kähler (`TauCeti.isKahlerMetric_iff_of_finrank_le_one`).

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.fundamentalForm`: the fundamental form `ω(v, w) = g(i v, w)` of
  a Hermitian metric on a complex manifold.
* `TauCeti.IsKahlerMetric`: a Riemannian metric on a complex manifold is Kähler.

## Main results

* `Bundle.ContMDiffRiemannianMetric.fundamentalForm_eq_kahlerTwoForm`: the fundamental form is
  the Kähler two-form `TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm` for the metric `g`.
* `Bundle.ContMDiffRiemannianMetric.val_fundamentalForm_eq_iff`: a rough two-form `ψ` is the
  fundamental form exactly when `ψ_x(v) = g(i v₀, v₁)`.
* `Bundle.ContMDiffRiemannianMetric.mpullback_fundamentalForm`: the fundamental form is natural
  under holomorphic maps preserving the metrics.
* `Bundle.ContMDiffRiemannianMetric.compatible_fundamentalForm`: the fundamental form of a
  Hermitian metric is compatible with the complex structure.
* `Bundle.ContMDiffRiemannianMetric.exists_fundamentalForm_eq_of_inner_eq` and
  `TauCeti.SmoothTwoForm.Compatible.exists_fundamentalForm_eq`: a metric `g(v, w) = σ(v, i w)` is
  Hermitian with fundamental form `σ`, and every form compatible with the complex structure is the
  fundamental form of a Hermitian metric.
* `TauCeti.isKahlerMetric_iff`: a metric is Kähler exactly when it is Hermitian and some closed
  rough two-form `ψ` satisfies `ψ_x(v) = g(i v₀, v₁)`.
* `TauCeti.IsKahlerMetric.isKahler_fundamentalForm` and
  `TauCeti.isKahlerMetric_iff_exists_isKahler`: comparison with the Kähler condition
  `TauCeti.SmoothTwoForm.IsKahler` on two-forms.
* `TauCeti.isKahlerMetric_of_inner_eq`: the flat metric of a complex inner product space, such
  as `ℂⁿ`, is Kähler.
* `TauCeti.isKahlerMetric_iff_of_finrank_le_one`: on a complex curve every Hermitian metric is
  Kähler.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.1.
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold RealInnerProductSpace TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti TauCeti.SmoothAlmostComplexStructure

/-- The **fundamental form** `ω(v, w) = g(i v, w)` of a Hermitian metric `g` on a complex
manifold, the smooth real two-form of the almost complex structure of the manifold
(`TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm`) for the metric `g`. -/
def fundamentalForm
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) :
    SmoothTwoForm 𝓘(ℝ, E) M :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  (ofComplexManifold E M).kahlerTwoForm fun x u w ↦ by
    rw [ofComplexManifold_apply_tangentSpace, ofComplexManifold_apply_tangentSpace]
    exact hg x u w

omit [FiniteDimensional ℂ E] in
/-- At a point, a metric is invariant under the almost complex structure of the manifold exactly
when it is invariant under multiplication by `i`. -/
theorem forall_inner_ofComplexManifold_iff_forall_inner_I_smul {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) n E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) (x : M) :
    (∀ v w : TangentSpace 𝓘(ℝ, E) x,
      g.inner x (ofComplexManifold E M x v) (ofComplexManifold E M x w) = g.inner x v w) ↔
      ∀ v w : E, g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w := by
  simp only [ofComplexManifold_apply_tangentSpace]
  -- The two sides differ only in the type of `v` and `w`, and `TangentSpace` is the model space
  -- by definition.
  rfl

omit [FiniteDimensional ℂ E] in
/-- A Hermitian metric is invariant under the almost complex structure of the manifold. -/
theorem inner_ofComplexManifold_apply {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) n E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x (ofComplexManifold E M x v) (ofComplexManifold E M x w) = g.inner x v w :=
  (g.forall_inner_ofComplexManifold_iff_forall_inner_I_smul x).2 (hg x) v w

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)

/-- The fundamental form of a Hermitian metric `g` is the Kähler two-form of the almost complex
structure of the manifold, once `g` is installed as the Riemannian bundle structure. -/
theorem fundamentalForm_eq_kahlerTwoForm :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ hJ : ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
        ⟪ofComplexManifold E M x u, ofComplexManifold E M x w⟫ = ⟪u, w⟫,
      g.fundamentalForm hg = (ofComplexManifold E M).kahlerTwoForm hJ :=
  fun _ ↦ (rfl)

/-- The fundamental form of a Hermitian metric is `ω(v₀, v₁) = g(J v₀, v₁)` for the almost complex
structure `J` of the manifold, which is multiplication by `i`. -/
theorem fundamentalForm_apply (x : M) (v : Fin 2 → TangentSpace 𝓘(ℝ, E) x) :
    (g.fundamentalForm hg).val x v = g.inner x (ofComplexManifold E M x (v 0)) (v 1) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [← FinVec.etaExpand_eq v]
  exact kahlerTwoForm_apply_two _ _ x (v 0) (v 1)

/-- The fundamental form of a Hermitian metric is `ω(v₀, v₁) = g(i v₀, v₁)`. -/
theorem fundamentalForm_apply_eq_inner_I_smul (x : M) (v : Fin 2 → E) :
    (g.fundamentalForm hg).val x v = g.inner x (Complex.I • v 0) (v 1) :=
  (g.fundamentalForm_apply hg x v).trans
    (congrArg (fun u ↦ g.inner x u (v 1)) (ofComplexManifold_apply_tangentSpace x (v 0)))

/-- A rough two-form `ψ` is the fundamental form of a Hermitian metric exactly when
`ψ_x(v) = g(i v₀, v₁)`. -/
theorem val_fundamentalForm_eq_iff {ψ : RoughForm 𝓘(ℝ, E) M ℝ 2} :
    (g.fundamentalForm hg).val = ψ ↔
      ∀ x (v : Fin 2 → E), ψ x v = g.inner x (Complex.I • v 0) (v 1) := by
  refine ⟨fun h x v ↦ h ▸ g.fundamentalForm_apply_eq_inner_I_smul hg x v,
    fun h ↦ funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_⟩
  exact (g.fundamentalForm_apply_eq_inner_I_smul hg x v).trans (h x v).symm

/-- The fundamental form of a Hermitian metric evaluated on a pair is `ω(v, w) = g(J v, w)`. -/
@[simp]
theorem fundamentalForm_apply_two (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (g.fundamentalForm hg).val x ![v, w] = g.inner x (ofComplexManifold E M x v) w := by
  rw [fundamentalForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- `fundamentalForm_apply_two` for the pair evaluation `TauCeti.SmoothBundleForm.eval₂`, in which
compatibility with the complex structure is stated. -/
theorem eval₂_fundamentalForm (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (g.fundamentalForm hg).eval₂ x v w = g.inner x (ofComplexManifold E M x v) w := by
  rw [SmoothBundleForm.eval₂_apply, fundamentalForm_apply_two]

section Pullback

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- **The fundamental form is natural.** A holomorphic map whose differential carries the inner
products of a Hermitian metric `g` to those of a Hermitian metric `h` pulls the fundamental form of
`h` back to the fundamental form of `g`. -/
theorem mpullback_fundamentalForm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
    (hh : ∀ y (v w : F), h.inner y (Complex.I • v) (Complex.I • w) = h.inner y v w)
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hfd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f)
    (hinner : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      h.inner (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x w) =
        g.inner x v w) :
    SmoothForm.mpullback f hf (h.fundamentalForm hh) = g.fundamentalForm hg := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, eval₂_fundamentalForm, eval₂_fundamentalForm,
    ← (hfd x).mfderiv_ofComplexManifold_apply, hinner]

end Pullback

/-- A Hermitian metric is recovered from its fundamental form as `g(v, w) = ω(v, J w)`. -/
theorem inner_eq_eval₂_fundamentalForm (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x v w = (g.fundamentalForm hg).eval₂ x v (ofComplexManifold E M x w) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hJ := g.inner_ofComplexManifold_apply hg
  rw [g.fundamentalForm_eq_kahlerTwoForm hg hJ]
  exact inner_eq_eval₂_kahlerTwoForm hJ x v w

/-- The fundamental form of a Hermitian metric is **compatible** with the complex structure: it is
invariant under multiplication by `i`, and `ω(v, i v) = g(v, v)` is positive for `v ≠ 0`. -/
theorem compatible_fundamentalForm :
    (g.fundamentalForm hg).Compatible (ofComplexManifold E M) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hJ := g.inner_ofComplexManifold_apply hg
  rw [g.fundamentalForm_eq_kahlerTwoForm hg hJ]
  exact compatible_kahlerTwoForm hJ

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

open SmoothAlmostComplexStructure

/-- A smooth Riemannian metric `g` on a complex manifold is **Kähler** when it is Hermitian,
`g(i v, i w) = g(v, w)`, and its fundamental form `ω(v, w) = g(i v, w)` is closed. -/
structure IsKahlerMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) : Prop where
  /-- A Kähler metric is Hermitian: multiplication by `i` is orthogonal. -/
  inner_I_smul (x : M) (v w : E) : g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w
  /-- The fundamental form of a Kähler metric is closed. -/
  isClosed_fundamentalForm : (g.fundamentalForm inner_I_smul).IsClosed

variable {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- A metric is Kähler exactly when it is Hermitian and the rough two-form `ψ_x(v) = g(i v₀, v₁)`
is closed. -/
theorem isKahlerMetric_iff :
    IsKahlerMetric g ↔
      (∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) ∧
        ∃ ψ : RoughForm 𝓘(ℝ, E) M ℝ 2, mextDeriv ψ = 0 ∧
          ∀ x (v : Fin 2 → E), ψ x v = g.inner x (Complex.I • v 0) (v 1) := by
  refine ⟨fun hg ↦ ⟨hg.inner_I_smul, (g.fundamentalForm hg.inner_I_smul).val,
      (SmoothForm.isClosed_def _).1 hg.isClosed_fundamentalForm,
      (g.val_fundamentalForm_eq_iff hg.inner_I_smul).1 rfl⟩,
    fun ⟨hg, ψ, hψ, hψg⟩ ↦ ⟨hg, ?_⟩⟩
  rwa [SmoothForm.isClosed_def, (g.val_fundamentalForm_eq_iff hg).2 hψg]

/-- The fundamental form of a Kähler metric is a Kähler form for the complex structure of the
manifold. -/
theorem IsKahlerMetric.isKahler_fundamentalForm (hg : IsKahlerMetric g) :
    (g.fundamentalForm hg.inner_I_smul).IsKahler (ofComplexManifold E M) :=
  SmoothTwoForm.isKahler_ofComplexManifold_iff.2
    ⟨hg.isClosed_fundamentalForm, g.compatible_fundamentalForm hg.inner_I_smul⟩

/-- If a metric is `g(v, w) = σ(v, J w)` for a two-form `σ` and the almost complex structure `J` of
the manifold, then it is Hermitian with fundamental form `σ`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.exists_fundamentalForm_eq_of_inner_eq
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hgσ : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x),
      g.inner x v w = σ.eval₂ x v (ofComplexManifold E M x w)) :
    ∃ hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w,
      g.fundamentalForm hg = σ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The metric is invariant under `J`, since `g(v, w) = σ(v, J w)`.
  have hJ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
      g.inner x (ofComplexManifold E M x v) (ofComplexManifold E M x w) = g.inner x v w :=
    inner_apply_apply_of_inner_eq (J := ofComplexManifold E M) hgσ x v w
  exact ⟨fun x ↦ (g.forall_inner_ofComplexManifold_iff_forall_inner_I_smul x).1 (hJ x),
    (g.fundamentalForm_eq_kahlerTwoForm _ hJ).trans (kahlerTwoForm_eq_of_inner_eq hgσ)⟩

/-- **Compatible forms are fundamental forms.** Every smooth two-form compatible with the complex
structure of the manifold is the fundamental form of a Hermitian metric. -/
theorem SmoothTwoForm.Compatible.exists_fundamentalForm_eq {κ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hκ : κ.Compatible (ofComplexManifold E M)) :
    ∃ (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
      (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w),
      g.fundamentalForm hg = κ :=
  ⟨hκ.metric, Bundle.ContMDiffRiemannianMetric.exists_fundamentalForm_eq_of_inner_eq
    hκ.metric_inner⟩

/-- **Kähler metrics are the metrics of Kähler forms.** A metric is Kähler exactly when it is
`g(v, w) = σ(v, J w)` for a Kähler form `σ` of the almost complex structure `J` of the manifold;
this form is then its fundamental form. -/
theorem isKahlerMetric_iff_exists_isKahler :
    IsKahlerMetric g ↔ ∃ σ : SmoothTwoForm 𝓘(ℝ, E) M, σ.IsKahler (ofComplexManifold E M) ∧
      ∀ x (v w : TangentSpace 𝓘(ℝ, E) x),
        g.inner x v w = σ.eval₂ x v (ofComplexManifold E M x w) := by
  refine ⟨fun hg ↦ ⟨_, hg.isKahler_fundamentalForm,
    g.inner_eq_eval₂_fundamentalForm hg.inner_I_smul⟩, fun ⟨σ, hσ, hgσ⟩ ↦ ?_⟩
  obtain ⟨hg, hσ'⟩ := g.exists_fundamentalForm_eq_of_inner_eq hgσ
  exact ⟨hg, hσ' ▸ hσ.isClosed⟩

/-- **Hermitian metrics on complex curves are Kähler.** On a complex manifold of complex dimension
at most one, a metric is Kähler exactly when it is Hermitian: the fundamental form is a two-form
on a manifold of real dimension at most two, so it is closed. -/
theorem isKahlerMetric_iff_of_finrank_le_one (hE : finrank ℂ E ≤ 1) :
    IsKahlerMetric g ↔
      ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w :=
  ⟨IsKahlerMetric.inner_I_smul, fun hg ↦ ⟨hg, SmoothForm.isClosed_of_finrank_le
    (by rw [finrank_real_of_complex]; omega) _⟩⟩

section Flat

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- **Flat complex inner product spaces are Kähler.** On a finite-dimensional complex inner
product space `V`, such as `ℂⁿ`, a smooth metric equal to the real part `Re ⟪u, w⟫` of the inner
product at every point is a Kähler metric. -/
theorem isKahlerMetric_of_inner_eq
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x)}
    (hg : ∀ x (u w : V), g.inner x u w = (inner ℂ u w).re) :
    IsKahlerMetric g := by
  -- The metric is that of the constant Kähler form `Im ⟪·, ·⟫` of multiplication by `i`.
  refine isKahlerMetric_iff_exists_isKahler.2
    ⟨(imInnerSymplecticForm V).constSmooth, ?_, fun x (v w : V) ↦ ?_⟩
  · rw [ofComplexManifold_self_eq_constSmooth]
    exact SymplecticForm.isKahler_constSmooth_iff.2 imInnerSymplecticForm_compatible
  · -- `Im ⟪v, i w⟫ = Re ⟪v, w⟫`.
    have him : (inner ℂ v (Complex.I • w)).im = (inner ℂ v w).re := by
      simp [inner_smul_right]
    rw [hg, ofComplexManifold_apply (E := V), SymplecticForm.constSmooth_apply,
      imInnerSymplecticForm_apply, him]

end Flat

end TauCeti
