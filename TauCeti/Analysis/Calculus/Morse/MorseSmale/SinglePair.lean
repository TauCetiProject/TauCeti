/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Perturbation
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import TauCeti.Analysis.Calculus.Morse.MorseSmale.Surjective
import TauCeti.Analysis.Calculus.Morse.SpectralSplitting
import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import TauCeti.Analysis.Calculus.Morse.GlobalChart
import TauCeti.Analysis.Calculus.Morse.MorseSmale.TransverseMap
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Analysis.Calculus.Morse.FlowExistence
import TauCeti.Dynamics.Flow.TangentCone

/-!
# Transversality for one pair of critical points, by perturbation on a slab

Let `f` be a function on a finite-dimensional real inner product space, with globally Lipschitz
gradient, `p` and `q` nondegenerate critical points, and `c₁ < c₂` two levels. Perturb `f` by a
finite family `h` of compactly supported functions with supports in the slab `c₁ < f < c₂`:
`f_s = f + ∑ sᵢ hᵢ`. Above `c₂` the unstable set of `p` does not move, and below `c₁` the stable set
of `q` does not move (`TauCeti.unstableSet_perturb_inter_preimage_Ici`,
`TauCeti.stableSet_perturb_inter_preimage_Iic`). So the only effect of the perturbation is to move
the trajectories while they cross the slab.

Let `f` and the family be `C^r` with `r ≥ max (ind p - ind q) 0 + 2`, the regularity that the
parametric transversality theorem asks for (in Lean the difference of indices is the truncated
subtraction of natural numbers, so `r ≥ 2` always). Fix a compact set `C` of points of the
unstable set of `p` above `c₂` and a time `T`. If, at the parameter `0`, the derivative in the
parameter of
`s ↦ φ^{f_s}_T x` spans `E` together with the flow direction at every `x ∈ C` (as
`TauCeti.exists_admissible_forall_mem_range_fderiv_perturbedFlow_sup_span_eq_top` provides), then
for `ν`-almost every small parameter `s`, where `ν` is an additive Haar measure on the parameter
space, the unstable set of `p` and the stable set of `q` for `f_s` are transverse at every point
`y = φ^{f_s}_T x` (`x ∈ C`) with `f y < c₁` lying on a trajectory of `f_s` to `q`
(`exists_pos_ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top`).
This is the single-pair step toward the Morse–Smale condition `TauCeti.IsMorseSmale`. To reach it
through `TauCeti.IsMorseSmale.of_forall_exists_negativeGradientFlow`, one also needs every
trajectory from `p` to `q` to pass through `C` and to end below `c₁`.

The slab is only used through two consequences, and the general form
(`ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top`) assumes just
these, for every parameter `s` with `‖s‖ < δ`: on an open set `O'` containing `C` the unstable set
of `p` for `f_s` is that for `f`, and on an open set `O` disjoint from the supports the stable set
of `q` for `f_s` is that for `f`; the spanning condition is assumed for all these parameters. This
allows families whose supports also lie below `c₁` or above `c₂`, as long as the time-`T` images
that matter lie in `O`.

The proof parametrizes the unstable set of `p` near each point of `C` by `v ↦ e.symm v` on its
unstable subspace, where `e` is a chart flattening it
(`TauCeti.IsNondegenerateCriticalPoint.exists_unstableSet_chart`), and applies the transversality of
a map to the perturbed stable set of `q`
(`TauCeti.ae_range_fderiv_comp_sup_span_tangentConeAt_stableSet_perturb_eq_top`) to this
parametrization. That theorem is parametric transversality for the universal map
`G (v, s) = φ^{f_s}_T (e.symm v)`, whose derivative in the parameter spans `E` together with the
flow direction (`TauCeti.exists_pos_forall_range_fderiv_perturbedFlow_sup_span_eq_top`). For almost
every `s`, the derivative of `G` in `v` is then transverse to the stable set, and that derivative
spans the image under the flow of the tangent space of the unstable set.

## Main results

* `ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top`: for almost
  every parameter `s` with `‖s‖ < δ`, the perturbed unstable set of `p` and stable set of `q` are
  transverse at every time-`T` image `y = φ^{f_s}_T x` (`x ∈ C`) in `O` that lies in the perturbed
  stable set of `q`, given the two agreement conditions and the spanning condition below `δ`.
* `exists_pos_ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top`:
  for almost every small parameter `s`, the perturbed unstable set of `p` and stable set of `q` are
  transverse at every time-`T` image `y = φ^{f_s}_T x` (`x ∈ C`) with `f y < c₁` that lies in the
  perturbed stable set of `q`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014
  (transversality of the unstable and stable manifolds of a Morse function by perturbation).
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 3, Theorem 2.7.
-/

public section

open Set Filter Topology MeasureTheory Module
open scoped Gradient NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {K : ℝ≥0} {ι : Type*} [Fintype ι] {h : ι → E → ℝ}
  (ν : Measure (EuclideanSpace ℝ ι)) [ν.IsAddHaarMeasure]

/-- On an open set `O'` where the perturbed unstable set of `p` agrees with that of `f`, the
derivative of the perturbed flow sends the tangent space of the unstable set of `p` at `x`, read
through a chart `e` flattening it onto `L`, into the tangent space of the perturbed unstable set of
`p` at the end point. -/
private theorem range_fderiv_comp_le_span_tangentConeAt_unstableSet_perturb
    (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i)) {p x : E}
    {L : Submodule ℝ E} {e : OpenPartialHomeomorph E E}
    (hS : IsSliceChart e (L : Set E) (Flow.unstableSet (negativeGradientFlow f hf) p))
    (hxe : x ∈ e.source) (hxu : x ∈ Flow.unstableSet (negativeGradientFlow f hf) p)
    (he : DifferentiableAt ℝ e x) (hes : DifferentiableAt ℝ e.symm (e x)) (s : EuclideanSpace ℝ ι)
    {K' : ℝ≥0} (hf' : LipschitzWith K' (∇ (perturb f h s))) {O' : Set E} (hO' : IsOpen O')
    (hx : x ∈ O')
    (hUO : Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p ∩ O' =
      Flow.unstableSet (negativeGradientFlow f hf) p ∩ O') (T : ℝ) :
    LinearMap.range ((fderiv ℝ (negativeGradientFlow (perturb f h s) hf' T) x).comp
        ((fderiv ℝ e.symm (e x)).comp L.subtypeL) : L →ₗ[ℝ] E) ≤
      Submodule.span ℝ (tangentConeAt ℝ
        (Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p)
        (negativeGradientFlow (perturb f h s) hf' T x)) := by
  have hφs : ContDiff ℝ 2 (perturb f h s) := contDiff_perturb hfs hh s
  obtain ⟨A, hA⟩ := e.exists_hasFDerivAt_of_chart hxe he hes
  have hAs : fderiv ℝ e.symm (e x) = (A.symm : E →L[ℝ] E) :=
    (e.hasFDerivAt_symm (e.map_source hxe) (by rwa [e.left_inv hxe])).fderiv
  rw [Flow.span_tangentConeAt_apply (Flow.isInvariant_unstableSet _ p)
    (differentiable_negativeGradientFlow_apply _ hf' hφs (-T) _)
    (differentiable_negativeGradientFlow_apply _ hf' hφs T x),
    tangentConeAt_congr (nhdsWithin_eq_nhdsWithin' (hO'.mem_nhds hx) hUO),
    hS.span_tangentConeAt_eq_comap (Submodule.isClosed_of_finiteDimensional _) hxe hxu hA, hAs]
  rintro _ ⟨w, rfl⟩
  exact ⟨A.symm (w : E), by simp, by simp⟩

/-- **Transversality in one chart of the unstable set.** The statement of
`ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top` for the points
of `C` in the source of one chart `e` flattening the unstable set of `p`. -/
private theorem ae_span_tangentConeAt_sup_span_tangentConeAt_perturb_eq_top_of_unstableSet_chart
    {m : ℕ}
    (hfs : ContDiff ℝ (m + 2) f) (hf : LipschitzWith K (∇ f))
    (hc : ∀ i, HasCompactSupport (h i)) (hhs : ∀ i, ContDiff ℝ (m + 2) (h i)) {p q : E}
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hm : morseIndex f p ≤ morseIndex f q + m)
    {C : Set E} (hCu : C ⊆ Flow.unstableSet (negativeGradientFlow f hf) p) {O O' : Set E}
    (hO : IsOpen O) (hO' : IsOpen O') (hCO' : C ⊆ O') (hhO : ∀ i, Disjoint (tsupport (h i)) O)
    {T δ : ℝ} (hδ : δ ≤ 1)
    (hSO : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))),
      Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q ∩ O =
        Flow.stableSet (negativeGradientFlow f hf) q ∩ O)
    (hUO : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))),
      Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p ∩ O' =
        Flow.unstableSet (negativeGradientFlow f hf) p ∩ O')
    (hspan : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ x ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T)
            (x, s)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f h s)
          (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (x, s)).1) = ⊤)
    {e : OpenPartialHomeomorph E E} (he : ∀ z ∈ e.source, ContDiffAt ℝ (m + 1 : ℕ) e z)
    (hes : ∀ z ∈ e.target, ContDiffAt ℝ (m + 1 : ℕ) e.symm z)
    (heS : ∀ z ∈ e.source, z ∈ Flow.unstableSet (negativeGradientFlow f hf) p ↔
      e z ∈ hp.contDiffAt.unstableLinearSubspace) :
    ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ x ∈ C, x ∈ e.source → negativeGradientFlow (perturb f h s) hf' T x ∈ O →
        negativeGradientFlow (perturb f h s) hf' T x ∈
          Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q →
        Submodule.span ℝ (tangentConeAt ℝ
            (Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p)
            (negativeGradientFlow (perturb f h s) hf' T x)) ⊔
          Submodule.span ℝ (tangentConeAt ℝ
            (Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q)
            (negativeGradientFlow (perturb f h s) hf' T x)) = ⊤ := by
  have hfs2 : ContDiff ℝ 2 f := hfs.of_le le_add_self
  have hh : ∀ i, ContDiff ℝ 2 (h i) := fun i ↦ (hhs i).of_le le_add_self
  have hm0 : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  set Lu := hp.contDiffAt.unstableLinearSubspace
  -- Parametrize the unstable set of `p` near `C` by `v ↦ e.symm v` on the unstable subspace.
  have hae := ae_range_fderiv_comp_sup_span_tangentConeAt_stableSet_perturb_eq_top ν hfs hf hc
    hhs hq (g := fun v : Lu ↦ e.symm (v : E)) (C := {v | (v : E) ∈ e.target ∧ e.symm (v : E) ∈ C})
    (by rwa [hp.contDiffAt.finrank_unstableLinearSubspace])
    (fun v hv ↦ (hes _ hv.1).comp v Lu.subtypeL.contDiff.contDiffAt) hO hhO hδ hSO
    fun s hs v hv ↦ hspan s hs _ hv.2
  filter_upwards [hae] with s hs hsδ K' hf' x hxC hxe hyO hys
  -- Read the conclusion at `v = e x`.
  set φ := negativeGradientFlow (perturb f h s) hf'
  set v : Lu := ⟨e x, (heS x hxe).1 (hCu hxC)⟩
  have hxv : e.symm (v : E) = x := e.left_inv hxe
  have key := hs hsδ hf' v ⟨e.map_source hxe, by rwa [hxv]⟩ (by rwa [hxv]) (by rwa [hxv])
  have hD : fderiv ℝ (fun v : Lu ↦ e.symm (v : E)) v =
      (fderiv ℝ e.symm (e x)).comp Lu.subtypeL :=
    (((hes _ (e.map_source hxe)).differentiableAt hm0).hasFDerivAt.comp v
      Lu.subtypeL.hasFDerivAt).fderiv
  rw [hD, hxv] at key
  -- The image of the tangent space of the unstable set lies in that of the perturbed one.
  exact eq_top_iff.2 (key.symm.le.trans (sup_le_sup_right
    (range_fderiv_comp_le_span_tangentConeAt_unstableSet_perturb hfs2 hf hh
      (isSliceChart_iff.2 heS) hxe (hCu hxC) ((he x hxe).differentiableAt hm0)
      ((hes _ (e.map_source hxe)).differentiableAt hm0) s hf' hO' (hCO' hxC) (hUO s hsδ hf') T)
    _))

/-- **Transversality for one pair of critical points, for almost every small perturbation.** Let
`f` be a `C^r` function with Lipschitz gradient, `p` and `q` nondegenerate critical points with
`max (ind p - ind q) 0 + 2 ≤ r` (truncated subtraction in the statement), and `h` a family of
`C^r` compactly supported functions. Let `C` be a set of points of the unstable set of `p`,
`O'` an open set containing `C` and `O` an open set disjoint from the supports of the family, and
`δ ≤ 1`. Suppose that for every parameter `s` with `‖s‖ < δ` the unstable set of `p` for `f_s`
agrees with that for `f` on `O'`, the stable set of `q` for `f_s` agrees with that for `f` on `O`,
and at every `x ∈ C` the derivative in the parameter of `s ↦ φ^{f_s}_T x` spans `E` together with
the flow direction. Then for `ν`-almost every parameter `s` with `‖s‖ < δ`, at every point
`y = φ^{f_s}_T x` (`x ∈ C`) in `O` lying on a trajectory of `f_s` to `q`, the unstable set of `p`
and the stable set of `q` for `f_s` are transverse. -/
theorem ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top
    {r : WithTop ℕ∞}
    (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f)) (hc : ∀ i, HasCompactSupport (h i))
    (hhs : ∀ i, ContDiff ℝ r (h i)) {p q : E}
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hr : ((morseIndex f p - morseIndex f q : ℕ) : WithTop ℕ∞) + 2 ≤ r)
    {C : Set E} (hCu : C ⊆ Flow.unstableSet (negativeGradientFlow f hf) p)
    {O O' : Set E} (hO : IsOpen O) (hO' : IsOpen O') (hCO' : C ⊆ O')
    (hhO : ∀ i, Disjoint (tsupport (h i)) O) {T δ : ℝ} (hδ : δ ≤ 1)
    (hSO : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))),
      Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q ∩ O =
        Flow.stableSet (negativeGradientFlow f hf) q ∩ O)
    (hUO : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))),
      Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p ∩ O' =
        Flow.unstableSet (negativeGradientFlow f hf) p ∩ O')
    (hspan : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ x ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le (le_add_self.trans hr)) hc T)
            (x, s)).comp (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f h s)
          (perturbedFlow f h hf (fun i ↦ (hhs i).of_le (le_add_self.trans hr)) hc T
            (x, s)).1) = ⊤) :
    ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ x ∈ C, negativeGradientFlow (perturb f h s) hf' T x ∈ O →
        negativeGradientFlow (perturb f h s) hf' T x ∈
          Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q →
        Submodule.span ℝ (tangentConeAt ℝ
            (Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p)
            (negativeGradientFlow (perturb f h s) hf' T x)) ⊔
          Submodule.span ℝ (tangentConeAt ℝ
            (Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q)
            (negativeGradientFlow (perturb f h s) hf' T x)) = ⊤ := by
  set m := morseIndex f p - morseIndex f q
  have hfs : ContDiff ℝ (m + 2) f := hfs.of_le hr
  have hhs : ∀ i, ContDiff ℝ (m + 2) (h i) := fun i ↦ (hhs i).of_le hr
  have hfs' : ContDiff ℝ ((m + 1 : ℕ) + 1) f := by exact_mod_cast hfs
  -- Countably many charts of the unstable set of `p` cover `C`.
  have key : ∀ x : C, ∃ e : OpenPartialHomeomorph E E, (x : E) ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt ℝ (m + 1 : ℕ) e z) ∧
      (∀ z ∈ e.target, ContDiffAt ℝ (m + 1 : ℕ) e.symm z) ∧
      ∀ z ∈ e.source, z ∈ Flow.unstableSet (negativeGradientFlow f hf) p ↔
        e z ∈ hp.contDiffAt.unstableLinearSubspace := fun x ↦
    hp.exists_unstableSet_chart hfs' hf (hCu x.property)
  choose e hxe he hes heS using key
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : C ↦ (e x).source)
    fun x ↦ (e x).open_source
  have : Countable t := htc.to_subtype
  have hall := ae_all_iff.2 fun i : t ↦
    ae_span_tangentConeAt_sup_span_tangentConeAt_perturb_eq_top_of_unstableSet_chart ν hfs hf
      hc hhs hp hq (by omega) hCu hO hO' hCO' hhO hδ hSO hUO hspan (he i) (hes i) (heS i)
  filter_upwards [hall] with s hs hsδ K' hf' x hx hO hys
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht.symm ▸ mem_iUnion.2 ⟨⟨x, hx⟩, hxe _⟩ :
    x ∈ ⋃ i ∈ t, (e i).source)
  exact hs ⟨i, hi⟩ hsδ hf' x hx hxi hO hys

/-- **Transversality for one pair of critical points, by perturbation on a slab.** Let `f` be a
`C^r` function with Lipschitz gradient, `p` and `q` nondegenerate critical points with
`max (ind p - ind q) 0 + 2 ≤ r` (truncated subtraction in the statement), and `h` a family of
`C^r` functions with compact supports in the slab `c₁ < f < c₂`. Let `C` be a compact set of
points of the unstable set of `p` above `c₂`. If, at
every `x ∈ C`, the derivative at the parameter `0` of `s ↦ φ^{f_s}_T x` spans `E` together with the
flow direction, then for `ν`-almost every small parameter `s`, at every point `y = φ^{f_s}_T x`
(`x ∈ C`) with `f y < c₁` lying on a trajectory of `f_s` to `q`, the unstable set of `p` and the
stable set of `q` for `f_s` are transverse. -/
theorem exists_pos_ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top
    {r : WithTop ℕ∞}
    (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f)) (hc : ∀ i, HasCompactSupport (h i))
    (hhs : ∀ i, ContDiff ℝ r (h i)) {p q : E}
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hr : ((morseIndex f p - morseIndex f q : ℕ) : WithTop ℕ∞) + 2 ≤ r) {c₁ c₂ : ℝ}
    (hc₁ : ∀ i, tsupport (h i) ⊆ f ⁻¹' Ioi c₁) (hc₂ : ∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c₂)
    {C : Set E} (hC : IsCompact C) (hCu : C ⊆ Flow.unstableSet (negativeGradientFlow f hf) p)
    (hCc : C ⊆ f ⁻¹' Ioi c₂) {T : ℝ}
    (hspan : ∀ x ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le (le_add_self.trans hr)) hc T)
            (x, 0)).comp (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ f (negativeGradientFlow f hf T x)) = ⊤) :
    ∃ δ > 0, ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ x ∈ C, f (negativeGradientFlow (perturb f h s) hf' T x) < c₁ →
        negativeGradientFlow (perturb f h s) hf' T x ∈
          Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q →
        Submodule.span ℝ (tangentConeAt ℝ
            (Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p)
            (negativeGradientFlow (perturb f h s) hf' T x)) ⊔
          Submodule.span ℝ (tangentConeAt ℝ
            (Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q)
            (negativeGradientFlow (perturb f h s) hf' T x)) = ⊤ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hfs2 : ContDiff ℝ 2 f := hfs.of_le (le_add_self.trans hr)
  have hfc : Continuous f := hfs2.continuous
  obtain ⟨δ₀, hδ₀, hδspan⟩ := exists_pos_forall_range_fderiv_perturbedFlow_sup_span_eq_top hfs2 hf
    (fun i ↦ (hhs i).of_le (le_add_self.trans hr)) hc hC hspan
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, ?_⟩
  filter_upwards [ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top
    ν hfs hf hc hhs hp hq hr hCu (O := f ⁻¹' Iio c₁) (O' := f ⁻¹' Ioi c₂)
    (hfc.isOpen_preimage _ isOpen_Iio) (hfc.isOpen_preimage _ isOpen_Ioi) hCc
    (fun i ↦ disjoint_left.2 fun z hz hz' ↦ lt_asymm (hc₁ i hz) hz') (min_le_right _ _)
    (fun s _ K' hf' ↦ inter_eq_inter_mono_right
      (stableSet_perturb_inter_preimage_Iic hf hf' hc₁ q) (preimage_mono Iio_subset_Iic_self))
    (fun s _ K' hf' ↦ inter_eq_inter_mono_right
      (unstableSet_perturb_inter_preimage_Ici hf hf' hc₂ p) (preimage_mono Ioi_subset_Ici_self))
    fun s hs ↦ hδspan s (hs.trans_le (min_le_left _ _))] with s hs hsδ K' hf' x hx hlt hys
  exact hs hsδ hf' x hx hlt hys

end TauCeti
