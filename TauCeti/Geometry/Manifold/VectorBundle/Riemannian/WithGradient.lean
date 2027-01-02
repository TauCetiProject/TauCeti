/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.SectionTopology
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.WithGradient
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.WithGradient
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartSectionTopology
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Prescribing the gradient of a covector field over an open set

Let `g` be a `C^n` Riemannian metric on a finite-rank real vector bundle, `α` a covector field and
`v` a section, both `C^n` on an open set `U` of the base, with `α v > 0` on `U`. Suppose that
outside a closed set `K ⊆ U` the section `v` is already the `g`-gradient of `α`:
`g (v, ·) = α` on `U \ K`. This file modifies `g` over `U` so that `v` becomes the gradient of `α`
there, without changing it outside `K`
(`Bundle.ContMDiffRiemannianMetric.withGradientOn`). Over a point of `U` the new metric is

`g' (w, z) = g (P w, P z) + α w * α z / α v`, where `P w = w - (α w / α v) • v`

(`ContinuousLinearMap.withGradient`), the projection onto `ker α` along `v`. It is symmetric and
positive definite, it satisfies `g' (v, ·) = α` over `U`
(`Bundle.ContMDiffRiemannianMetric.withGradientOn_inner_apply_left_self`), and it is `g` itself
wherever `g (v, ·) = α` already held, so it equals `g` outside `K`
(`Bundle.ContMDiffRiemannianMetric.withGradientOn_inner_of_notMem`). It is a combination of `g`
and of products of the covectors `α` and `g v` with coefficients depending on `α v` and
`g (v, v)`, so it is `C^n` over `U`, and it is `g` near every point outside `K`; hence it is a
`C^n` metric. No smoothness beyond the order `n` of the data is used.

For the tangent bundle, take `α = -df` for a function `f` which is `C^(n+1)` on `U`, so that `-df`
is `C^n` there, and `v = X` a vector field which is `C^n` on `U` and along which `f` strictly
decreases there. If `X` is the negative `g`-gradient of `f` on `U` outside `K`, then it is the
negative gradient of `f` on all of `U` for a `C^n` metric which equals `g` outside `K`
(`Bundle.ContMDiffRiemannianMetric.exists_inner_apply_eq_neg_mvfderiv_and_inner_eq_of_notMem`).
This is how a modification of a negative gradient field supported in a closed subset of a region of
regular points, for instance a steering of the field across a slab between two regular levels,
is realized by a modification of the metric with the same support and the same finite regularity.
The global smooth statement, every adapted pseudo-gradient is a negative gradient, is
`TauCeti.IsAdaptedPseudoGradient.exists_contMDiffRiemannianMetric_neg_mgradient_eq`.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.withGradientOn`: the metric making `v` the gradient of `α` over
  `U`, equal to `g` outside `K`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.withGradientOn_inner_of_mem`: over `U` it is
  `(g b).withGradient (α b) (v b)`.
* `Bundle.ContMDiffRiemannianMetric.withGradientOn_inner_of_notMem`: outside `K` it is `g`.
* `Bundle.ContMDiffRiemannianMetric.withGradientOn_inner_apply_left_self`: `g' (v, ·) = α` over `U`.
* `Bundle.ContMDiffRiemannianMetric.contMDiff_withGradientOn_family`: if `v` depends `C^n` on a
  parameter, so does the metric.
* `Bundle.ContMDiffRiemannianMetric.exists_inner_apply_eq_neg_mvfderiv_and_inner_eq_of_notMem`: a
  vector field along which `f` decreases on `U`, and which is the negative gradient of `f` outside
  `K`, is the negative gradient of `f` on `U` for a `C^n` metric equal to `g` outside `K`.
* `Bundle.ContMDiffRiemannianMetric.eventually_exists_mem_frameTopology_inner_eq_neg_mvfderiv`: a
  jointly `C^n` family of perturbations of the negative gradient field of a `C^(n+1)` function,
  supported in a closed set along which `f` keeps decreasing, consists near the unperturbed
  parameter of negative gradient fields for `C^n` metrics as near as desired, in the compact
  derivative topology of order `n`, to the original one.
* `Bundle.ContMDiffRiemannianMetric.eventually_exists_mem_inner_eq_neg_mvfderiv`: a smooth family
  of perturbations of a smooth negative gradient field, supported in a closed set along which `f`
  keeps decreasing, consists near the unperturbed parameter of negative gradient fields for metrics
  as near as desired, in the `C^∞` topology, to the original one.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.2 (pseudo-gradient fields and gradient fields).
* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §3
  (gradient-like vector fields are gradients for suitable metrics).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

section VectorBundle

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {α : ∀ b, V b →L[ℝ] ℝ} {v : ∀ b, V b} {U K : Set B}

open Classical in
/-- The `C^n` metric making `v` the gradient of the covector field `α` over the open set `U`, and
equal to `g` elsewhere. Over a point `b` of `U` it is `g' (w, z) = g (P w, P z) + α w * α z / α v`
with `P w = w - (α w / α v) • v` (`ContinuousLinearMap.withGradient`). The data `α` and `v` are
`C^n` on `U` with `α v > 0` there, and `v` is already the `g`-gradient of `α` on `U` outside a
closed set `K ⊆ U`, so that the new metric is `g` outside `K`
(`Bundle.ContMDiffRiemannianMetric.withGradientOn_inner_of_notMem`). -/
def withGradientOn (g : ContMDiffRiemannianMetric IB n F V) (α : ∀ b, V b →L[ℝ] ℝ)
    (v : ∀ b, V b) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hα : ContMDiffOn IB (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun b ↦ V b →L[ℝ] ℝ) b (α b)) U)
    (hv : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (fun b ↦ TotalSpace.mk' F (E := V) b (v b)) U)
    (hαv : ∀ b ∈ U, 0 < α b (v b)) (hgv : ∀ b ∈ U \ K, ∀ w, g.inner b (v b) w = α b w) :
    ContMDiffRiemannianMetric IB n F V :=
  ofPositiveDefiniteSection
    ⟨fun b ↦ if b ∈ U then (g.inner b).withGradient (α b) (v b) else g.inner b,
      by
        refine contMDiff_of_contMDiffOn_union_of_isOpen (s := U) (t := Kᶜ) ?_ ?_
          (eq_univ_of_forall fun b ↦ (Classical.em (b ∈ K)).imp (fun h ↦ hKU h) id) hU
          hK.isOpen_compl
        · -- Over `U` the field is the combination `withGradient` of `C^n` data with `α v ≠ 0`.
          intro b hb
          refine (((g.contMDiff b).clm_bundle_withGradient
            ((hα b hb).contMDiffAt (hU.mem_nhds hb)) ((hv b hb).contMDiffAt (hU.mem_nhds hb))
            (hαv b hb).ne').congr_of_eventuallyEq ?_).contMDiffWithinAt
          filter_upwards [hU.mem_nhds hb] with y hy
          simp [hy]
        · -- Outside `K` it is `g`, since `withGradient` does not change `g` where `g v = α`.
          refine g.contMDiff.contMDiffOn.congr fun b hb ↦ ?_
          split_ifs with hbU
          · rw [ContinuousLinearMap.withGradient_eq_self (hgv b ⟨hbU, hb⟩)]
          · rfl⟩
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun b w z ↦ by
          simp only [ContMDiffSection.coeFn_mk]
          split_ifs with hb
          · exact ContinuousLinearMap.withGradient_comm (g.symm b) w z
          · exact g.symm b w z,
        fun b w hw ↦ by
          simp only [ContMDiffSection.coeFn_mk]
          split_ifs with hb
          · exact ContinuousLinearMap.withGradient_apply_self_pos (g.symm b) (g.pos b)
              (hαv b hb).le hw
          · exact g.pos b w hw⟩)

variable {g : ContMDiffRiemannianMetric IB n F V} {hU : IsOpen U} {hK : IsClosed K}
  {hKU : K ⊆ U}
  {hα : ContMDiffOn IB (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
    (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun b ↦ V b →L[ℝ] ℝ) b (α b)) U}
  {hv : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (fun b ↦ TotalSpace.mk' F (E := V) b (v b)) U}
  {hαv : ∀ b ∈ U, 0 < α b (v b)} {hgv : ∀ b ∈ U \ K, ∀ w, g.inner b (v b) w = α b w}

/-- Over `U`, the metric `g.withGradientOn α v ...` is `(g b).withGradient (α b) (v b)`. -/
@[simp]
theorem withGradientOn_inner_of_mem {b : B} (hb : b ∈ U) :
    (g.withGradientOn α v hU hK hKU hα hv hαv hgv).inner b =
      (g.inner b).withGradient (α b) (v b) := by
  ext w z
  simp [withGradientOn, hb]

/-- Outside `K`, the metric `g.withGradientOn α v ...` is `g`. -/
@[simp]
theorem withGradientOn_inner_of_notMem {b : B} (hb : b ∉ K) :
    (g.withGradientOn α v hU hK hKU hα hv hαv hgv).inner b = g.inner b := by
  by_cases hbU : b ∈ U
  · rw [withGradientOn_inner_of_mem hbU,
      ContinuousLinearMap.withGradient_eq_self (hgv b ⟨hbU, hb⟩)]
  · ext w z
    simp [withGradientOn, hbU]

/-- **The section `v` is the gradient of `α` over `U`** for the metric `g.withGradientOn α v ...`:
`g' (v, w) = α w`. -/
theorem withGradientOn_inner_apply_left_self {b : B} (hb : b ∈ U) (w : V b) :
    (g.withGradientOn α v hU hK hKU hα hv hαv hgv).inner b (v b) w = α b w := by
  rw [withGradientOn_inner_of_mem hb,
    ContinuousLinearMap.withGradient_apply_left_self (hαv b hb).ne']

/-- **Metrics with a varying prescribed gradient form a jointly `C^n` family.** Let the sections
`v p` depend on a parameter `p` so that `(p, b) ↦ v p b` is `C^n` on `P × U`, and let the closed set
`K` be the same for all of them. Then `(p, b) ↦ (g.withGradientOn α (v p) ...).inner b` is `C^n`
on `P × B`. -/
theorem contMDiff_withGradientOn_family
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {v : P → ∀ b, V b}
    (hvP : ContMDiffOn (IP.prod IB) (IB.prod 𝓘(ℝ, F)) n
      (fun z : P × B ↦ TotalSpace.mk' F (E := V) z.2 (v z.1 z.2)) (Prod.snd ⁻¹' U))
    (hv : ∀ p, ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun b ↦ TotalSpace.mk' F (E := V) b (v p b)) U)
    (hαv : ∀ p, ∀ b ∈ U, 0 < α b (v p b))
    (hgv : ∀ p, ∀ b ∈ U \ K, ∀ w, g.inner b (v p b) w = α b w) :
    ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      fun z : P × B ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun b ↦ V b →L[ℝ] V b →L[ℝ] ℝ) z.2
        ((g.withGradientOn α (v z.1) hU hK hKU hα (hv z.1) (hαv z.1) (hgv z.1)).inner z.2) := by
  have hUo : IsOpen (Prod.snd ⁻¹' U : Set (P × B)) := hU.preimage continuous_snd
  refine contMDiff_of_contMDiffOn_union_of_isOpen (s := Prod.snd ⁻¹' U) (t := Prod.snd ⁻¹' Kᶜ)
    ?_ ?_ (eq_univ_of_forall fun z ↦ (Classical.em (z.2 ∈ K)).imp (fun h ↦ hKU h) id) hUo
    (hK.isOpen_compl.preimage continuous_snd)
  · intro z hz
    refine ((ContMDiffAt.clm_bundle_withGradient (b := Prod.snd)
      ((g.contMDiff z.2).comp z contMDiffAt_snd)
      (((hα z.2 hz).contMDiffAt (hU.mem_nhds hz)).comp z contMDiffAt_snd)
      ((hvP z hz).contMDiffAt (hUo.mem_nhds hz)) (hαv z.1 z.2 hz).ne').congr_of_eventuallyEq
        ?_).contMDiffWithinAt
    filter_upwards [hUo.mem_nhds hz] with y hy
    rw [withGradientOn_inner_of_mem (b := y.2) hy]
  · refine (g.contMDiff.comp contMDiff_snd).contMDiffOn.congr fun z hz ↦ ?_
    rw [withGradientOn_inner_of_notMem (b := z.2) hz]
    rfl

end VectorBundle

section Gradient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {n : WithTop ℕ∞} {f : M → ℝ} {X : (x : M) → TangentSpace I x}
  {U K : Set M}

/-- **A vector field along which `f` decreases is a negative gradient, relative to a closed set.**
Let `g` be a `C^n` metric, `f` a function which is `C^(n+1)` on an open set `U`, and `X` a vector
field which is `C^n` on `U`, along which `f` strictly decreases on `U`, and which is already the
negative `g`-gradient of `f` on `U` outside a closed set `K ⊆ U`. Then `X` is the negative gradient
of `f` on all of `U` for a `C^n` metric `g'` equal to `g` outside `K`: `g' (X y, w) = -df_y w`
for `y ∈ U`. -/
theorem exists_inner_apply_eq_neg_mvfderiv_and_inner_eq_of_notMem
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ) (n + 1) f U)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) n
      (fun y ↦ TotalSpace.mk' E (E := fun x : M ↦ TangentSpace I x) y (X y)) U)
    (hfX : ∀ y ∈ U, mvfderiv I f y (X y) < 0)
    (hgX : ∀ y ∈ U \ K, ∀ w, g.inner y (X y) w = -mvfderiv I f y w) :
    ∃ g' : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x),
      (∀ y ∈ U, ∀ w, g'.inner y (X y) w = -mvfderiv I f y w) ∧
        ∀ y ∉ K, g'.inner y = g.inner y := by
  -- The covector field `-df` is `C^n` on `U`, since `f` is `C^(n+1)` there.
  have hα : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y
        (-mvfderiv I f y)) U := fun y hy ↦
    ((hf y hy).contMDiffAt (hU.mem_nhds hy)).contMDiffAt_totalSpaceMk_mvfderiv.neg_section
      |>.contMDiffWithinAt
  have hαX : ∀ y ∈ U, 0 < -mvfderiv I f y (X y) := fun y hy ↦ neg_pos.2 (hfX y hy)
  let g' := g.withGradientOn (fun y ↦ -mvfderiv I f y) X hU hK hKU hα hX hαX
    fun y hy w ↦ by rw [hgX y hy w, neg_apply]
  exact ⟨g', fun y hy w ↦ by
    rw [withGradientOn_inner_apply_left_self hy, neg_apply],
    fun y hy ↦ withGradientOn_inner_of_notMem hy⟩

end Gradient

section Family

open Filter TauCeti TopologicalSpace Topology
open scoped TauCeti.MetricCInfty

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] {n : ℕ∞ω} {f : M → ℝ} {X : (x : M) → TangentSpace I x}

/-- **Families of perturbations of a negative gradient field are negative gradient fields of nearby
metrics, at finite order.** Let `X` be the negative gradient of the `C^(n+1)` function `f` for the
`C^n` metric `g`, and let `V p` be a jointly `C^n` family of vector fields, indexed by a manifold,
with `V p₀ = X`, all equal to `X` outside a closed set `K`, and along which `f` decreases on `K` for
`p` near `p₀`. For `p` near `p₀`, the field `V p` is the negative gradient of `f` for a `C^n` metric
which is as near to `g` as desired in the compact derivative topology of order `n`, and which is
equal to `g` at every point where `V p` is equal to `X`. -/
theorem eventually_exists_mem_frameTopology_inner_eq_neg_mvfderiv
    [IsManifold I 1 M] [IsManifold I n M]
    [ContMDiffVectorBundle n E (fun x : M ↦ TangentSpace I x) I] {ι : Type*}
    (e : ι → Trivialization (symmetricBilinearMaps ℝ E ℝ)
      (π (symmetricBilinearMaps ℝ E ℝ)
        (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
    {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) (hgX : ∀ y v, g.inner y (X y) v = -mvfderiv I f y v)
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP n P]
    {V : P → (x : M) → TangentSpace I x}
    (hV : ContMDiff (IP.prod I) I.tangent n
      (fun z : P × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
    {p₀ : P} (hV₀ : V p₀ = X) {K : Set M} (hK : IsClosed K) (hVK : ∀ p, ∀ x ∉ K, V p x = X x)
    (hfV : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K, mvfderiv I f y (V p y) < 0)
    {𝒲 : Set (ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))}
    (h𝒲 : 𝒲 ∈ @nhds _ (frameTopology I n e U hU) g) :
    ∀ᶠ p in 𝓝 p₀, ∃ g' ∈ 𝒲, (∀ x, V p x = X x → g'.inner x = g.inner x) ∧
      ∀ y v, g'.inner y (V p y) v = -mvfderiv I f y v := by
  let _ := frameTopology I n e U hU
  -- The metrics are modified over the open set `O'` where `f` decreases along `X`.
  have hcont : Continuous fun z : P × M ↦ mvfderiv I f z.2 (V z.1 z.2) :=
    (hf.contMDiff_mvfderiv_apply (m := n) le_rfl).continuous.comp hV.continuous
  let O' := {y | mvfderiv I f y (X y) < 0}
  have hO' : IsOpen O' := by
    simp only [O', ← hV₀]
    exact isOpen_lt (hcont.comp (Continuous.prodMk_right p₀)) continuous_const
  obtain ⟨O, hO, hOo, hp₀O⟩ := eventually_nhds_iff.1 hfV
  have hKU : K ⊆ O' := fun y hy ↦ by simpa [O', hV₀] using hO p₀ hp₀O y hy
  let P' : TopologicalSpace.Opens P := ⟨O, hOo⟩
  have hα := (hf.contMDiff_totalSpaceMk_mvfderiv.neg_section).contMDiffOn (s := O')
  have hVP (p : P') : ContMDiff I I.tangent n (fun y ↦ (⟨y, V p y⟩ : TangentBundle I M)) :=
    ContMDiff.curry_right (f := fun p y ↦ (⟨y, V p y⟩ : TangentBundle I M)) (x := (p : P)) hV
  have hpos (p : P') (y : M) (hy : y ∈ O') : 0 < (-mvfderiv I f) y (V p y) := by
    refine neg_pos.2 ?_
    by_cases hyK : y ∈ K
    · exact hO p p.property y hyK
    · rw [hVK p y hyK]
      exact hy
  have hgV (p : P) (y : M) (hy : V p y = X y) (v : TangentSpace I y) :
      g.inner y (V p y) v = (-mvfderiv I f) y v := by
    rw [hy, hgX, Pi.neg_apply, neg_apply]
  let G (p : P') := g.withGradientOn (-mvfderiv I f) (V p) hO' hK hKU hα (hVP p).contMDiffOn
    (hpos p) fun y hy ↦ hgV p y (hVK p y hy.2)
  have hG : Continuous G := continuous_frameTopology_of_contMDiff (I' := IP) e U hU
    (contMDiff_withGradientOn_family
      ((hV.comp (contMDiff_subtypeVal.prodMap contMDiff_id)).contMDiffOn)
      (fun p ↦ (hVP p).contMDiffOn) hpos fun p y hy ↦ hgV p y (hVK p y hy.2))
  have hGg (p : P') (y : M) (hy : V p y = X y) : (G p).inner y = g.inner y := by
    by_cases hyU : y ∈ O'
    · rw [withGradientOn_inner_of_mem (b := y) hyU,
        ContinuousLinearMap.withGradient_eq_self (hgV p y hy)]
    · rw [withGradientOn_inner_of_notMem fun h ↦ hyU (hKU h)]
  have hG₀ : G ⟨p₀, hp₀O⟩ = g := by
    ext y v w
    rw [hGg ⟨p₀, hp₀O⟩ y (congrFun hV₀ y)]
  have hev : ∀ᶠ p : P' in 𝓝 ⟨p₀, hp₀O⟩, G p ∈ 𝒲 := hG.continuousAt.eventually_mem (hG₀ ▸ h𝒲)
  rw [nhds_subtype_eq_comap, eventually_comap] at hev
  filter_upwards [hev, hOo.mem_nhds hp₀O] with p hp hpO
  refine ⟨G ⟨p, hpO⟩, hp ⟨p, hpO⟩ rfl, hGg ⟨p, hpO⟩, fun y v ↦ ?_⟩
  by_cases hy : y ∈ O'
  · rw [withGradientOn_inner_apply_left_self (b := y) hy, Pi.neg_apply, neg_apply]
  · have hyK : y ∉ K := fun h ↦ hy (hKU h)
    rw [withGradientOn_inner_of_notMem hyK]
    exact hgV p y (hVK p y hyK) v

/-- **Smooth families of perturbations of a negative gradient field are negative gradient fields of
nearby metrics.** Let `X` be the negative gradient of the smooth function `f` for the smooth metric
`g`, and let `V p` be a smooth family of vector fields, indexed by a manifold, with `V p₀ = X`, all
equal to `X` outside a closed set `K`, and along which `f` decreases on `K` for `p` near `p₀`. For
`p` near `p₀`, the field `V p` is the negative gradient of `f` for a metric which is as near to `g`
as desired in the `C^∞` topology, and equal to `g` outside `K`. -/
theorem eventually_exists_mem_inner_eq_neg_mvfderiv [I.Boundaryless] [IsManifold I ∞ M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hgX : ∀ y v, g.inner y (X y) v = -mvfderiv I f y v)
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
    {V : P → (x : M) → TangentSpace I x}
    (hV : ContMDiff (IP.prod I) I.tangent ∞
      (fun z : P × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
    {p₀ : P} (hV₀ : V p₀ = X) {K : Set M} (hK : IsClosed K) (hVK : ∀ p, ∀ x ∉ K, V p x = X x)
    (hfV : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K, mvfderiv I f y (V p y) < 0)
    {𝒲 : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))} (h𝒲 : 𝒲 ∈ 𝓝 g) :
    ∀ᶠ p in 𝓝 p₀, ∃ g' ∈ 𝒲, (∀ x ∉ K, g'.inner x = g.inner x) ∧
      ∀ y v, g'.inner y (V p y) v = -mvfderiv I f y v := by
  -- The `C^∞` topology is the derivative topology of the frames of the charts.
  rw [chartCInftyTopology_eq_frameTopology
    (fun x₀ : M ↦ trivializationAt (symmetricBilinearMaps ℝ E ℝ)
      (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ) x₀)
    (fun x₀ ↦ ⟨_, (trivializationAt (symmetricBilinearMaps ℝ E ℝ)
      (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ) x₀).open_baseSet⟩)
    (fun _ ↦ subset_rfl) fun x ↦ ⟨x, mem_baseSet_trivializationAt _ _ x⟩] at h𝒲
  filter_upwards [eventually_exists_mem_frameTopology_inner_eq_neg_mvfderiv _ _ _
    (hf.of_le (by simp)) hgX hV hV₀ hK hVK hfV h𝒲] with p ⟨g', hg'𝒲, hg', hg'V⟩
  exact ⟨g', hg'𝒲, fun x hx ↦ hg' x (hVK p x hx), hg'V⟩

end Family

end Bundle.ContMDiffRiemannianMetric
