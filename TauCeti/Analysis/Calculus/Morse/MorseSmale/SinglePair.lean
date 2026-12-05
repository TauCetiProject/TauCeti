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
import TauCeti.Analysis.Fredholm.LevelSet.Transverse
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

The proof applies the parametric transversality theorem
`TauCeti.ae_range_fderiv_comp_inl_sup_span_tangentConeAt_eq_top` to the universal map
`G (v, s) = φ^{f_s}_T (e.symm v)`, where `e` is a chart flattening the unstable set of `p` onto its
unstable subspace (`TauCeti.IsNondegenerateCriticalPoint.exists_unstableSet_chart`), and to the
stable set of `q` for `f`, flattened by
`TauCeti.IsNondegenerateCriticalPoint.exists_stableSet_chart`. The derivative of `G` in the
parameter, together with the flow direction, spans `E`
(`TauCeti.exists_pos_forall_range_fderiv_perturbedFlow_sup_span_eq_top`), and the flow direction is
tangent to the stable set; so `G` is transverse to the stable set. For almost every `s`, the
derivative of `G` in `v` is then transverse to it too, and that derivative spans the image under
the flow of the tangent space of the unstable set.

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

omit [FiniteDimensional ℝ E] in
/-- The chain rule for `(v, s) ↦ (Ψ (e.symm v, s)).1`, where `Ψ : E × Λ → E × Λ` is a
differentiable map, `e` a chart and `v` ranges over a linear subspace `L` of `E`. -/
private theorem hasFDerivAt_fst_apply_symm {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {L : Submodule ℝ E} {e : OpenPartialHomeomorph E E} {Ψ : E × Λ → E × Λ} {z : L × Λ}
    (he : DifferentiableAt ℝ e.symm (z.1 : E)) (hΨ : DifferentiableAt ℝ Ψ (e.symm (z.1 : E), z.2)) :
    HasFDerivAt (fun z : L × Λ ↦ (Ψ (e.symm (z.1 : E), z.2)).1)
      ((ContinuousLinearMap.fst ℝ E Λ).comp ((fderiv ℝ Ψ (e.symm (z.1 : E), z.2)).comp
        (((fderiv ℝ e.symm (z.1 : E)).comp (L.subtypeL.comp (ContinuousLinearMap.fst ℝ L Λ))).prod
          (ContinuousLinearMap.snd ℝ L Λ)))) z :=
  hasFDerivAt_fst.comp z (hΨ.hasFDerivAt.comp z ((he.hasFDerivAt.comp z
    (L.subtypeL.hasFDerivAt.comp z hasFDerivAt_fst)).prodMk hasFDerivAt_snd))

omit [FiniteDimensional ℝ E] in
/-- The derivative of `(v, s) ↦ (Ψ (e.symm v, s)).1` in the parameter `s`. -/
private theorem fderiv_fst_apply_symm_comp_inr {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {L : Submodule ℝ E} {e : OpenPartialHomeomorph E E} {Ψ : E × Λ → E × Λ}
    {z : L × Λ} (he : DifferentiableAt ℝ e.symm (z.1 : E))
    (hΨ : DifferentiableAt ℝ Ψ (e.symm (z.1 : E), z.2)) :
    (fderiv ℝ (fun z : L × Λ ↦ (Ψ (e.symm (z.1 : E), z.2)).1) z).comp
        (ContinuousLinearMap.inr ℝ L Λ) =
      (ContinuousLinearMap.fst ℝ E Λ).comp
        ((fderiv ℝ Ψ (e.symm (z.1 : E), z.2)).comp (ContinuousLinearMap.inr ℝ E Λ)) := by
  rw [(hasFDerivAt_fst_apply_symm he hΨ).fderiv]
  ext w
  simp

omit [FiniteDimensional ℝ E] in
/-- The derivative of `(v, s) ↦ (Ψ (e.symm v, s)).1` in the starting point `v ∈ L`. -/
private theorem fderiv_fst_apply_symm_comp_inl {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {L : Submodule ℝ E} {e : OpenPartialHomeomorph E E} {Ψ : E × Λ → E × Λ}
    {z : L × Λ} (he : DifferentiableAt ℝ e.symm (z.1 : E))
    (hΨ : DifferentiableAt ℝ Ψ (e.symm (z.1 : E), z.2)) :
    (fderiv ℝ (fun z : L × Λ ↦ (Ψ (e.symm (z.1 : E), z.2)).1) z).comp
        (ContinuousLinearMap.inl ℝ L Λ) =
      ((ContinuousLinearMap.fst ℝ E Λ).comp
        ((fderiv ℝ Ψ (e.symm (z.1 : E), z.2)).comp (ContinuousLinearMap.inl ℝ E Λ))).comp
          ((fderiv ℝ e.symm (z.1 : E)).comp L.subtypeL) := by
  rw [(hasFDerivAt_fst_apply_symm he hΨ).fderiv]
  ext w
  simp

/-- The stable set of a nondegenerate critical point `q` of a `C^(n+2)` function is flattened by
`C^(n+1)` slice charts around each of its points, in the form of the chart hypothesis of
`TauCeti.ae_range_fderiv_comp_inl_sup_span_tangentConeAt_eq_top`. -/
private theorem IsNondegenerateCriticalPoint.exists_isSliceChart_stableSet {q : E}
    (hq : IsNondegenerateCriticalPoint f q) {n : ℕ} (hfs : ContDiff ℝ (n + 2) f)
    (hf : LipschitzWith K (∇ f)) {y : E}
    (hy : y ∈ Flow.stableSet (negativeGradientFlow f hf) q) :
    ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧
      (∀ z ∈ e.source, z ∈ Flow.stableSet (negativeGradientFlow f hf) q →
        ContDiffAt ℝ (n + 1 : ℕ) e z) ∧
      (∀ z ∈ e.source, z ∈ Flow.stableSet (negativeGradientFlow f hf) q →
        DifferentiableAt ℝ e.symm (e z)) ∧
      IsSliceChart e (hq.contDiffAt.stableLinearSubspace : Set E)
        (Flow.stableSet (negativeGradientFlow f hf) q) := by
  obtain ⟨e, hy, he, hes, hS⟩ :=
    hq.exists_stableSet_chart (n := n + 1) (by exact_mod_cast hfs) hf hy
  exact ⟨e, hy, fun z hz _ ↦ he z hz, fun z hz _ ↦ (hes _ (e.map_source hz)).differentiableAt
    (by exact_mod_cast (by omega : n + 1 ≠ 0)), isSliceChart_iff.2 hS⟩

/-- On an open set `O` disjoint from the supports of the family, a linear map whose range spans `E`
together with the gradient of the perturbation spans `E` together with the tangent space of the
stable set of `q` for `f`: the gradients agree there, and the flow direction is tangent to the
stable set. -/
private theorem range_sup_span_tangentConeAt_stableSet_eq_top {W : Type*} [AddCommGroup W]
    [Module ℝ W] (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι} {O : Set E}
    (hO : ∀ i, Disjoint (tsupport (h i)) O) {q y : E} (hy : y ∈ O)
    (hyS : y ∈ Flow.stableSet (negativeGradientFlow f hf) q) {A : W →ₗ[ℝ] E}
    (hA : LinearMap.range A ⊔ (ℝ ∙ ∇ (perturb f h s) y) = ⊤) :
    LinearMap.range A ⊔
      Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y) = ⊤ := by
  have hgrad : ∇ (perturb f h s) y = ∇ f y :=
    gradient_perturb_of_forall_notMem_tsupport s fun i hi ↦ disjoint_left.1 (hO i) hi hy
  have hmem := Submodule.subset_span (R := ℝ)
    (neg_gradient_mem_tangentConeAt_of_isInvariant f hf (Flow.isInvariant_stableSet _ q) hyS)
  have hneg : ∇ f y ∈ Submodule.span ℝ
      (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y) := by
    simpa using Submodule.neg_mem _ hmem
  rw [eq_top_iff, ← hA, hgrad]
  exact sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 hneg) _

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
  have hN := hO'.mem_nhds hx
  rw [Flow.span_tangentConeAt_apply (Flow.isInvariant_unstableSet _ p)
    (differentiable_negativeGradientFlow_apply _ hf' hφs (-T) _)
    (differentiable_negativeGradientFlow_apply _ hf' hφs T x),
    ← tangentConeAt_inter_nhds hN, hUO, tangentConeAt_inter_nhds hN,
    hS.span_tangentConeAt_eq_comap (Submodule.isClosed_of_finiteDimensional _) hxe hxu hA, hAs]
  rintro _ ⟨w, rfl⟩
  exact ⟨A.symm (w : E), by simp, by simp⟩

/-- **The universal map is transverse in the starting point.** For `ν`-almost every parameter
`s`, the map `v ↦ φ^{f_s}_T (e.symm v)` on the unstable subspace of `p`, read through a chart `e`,
is transverse to the stable set of `q` for `f` at every `v` sent from `C` into `O` and into that
stable set: this is parametric transversality for `G (v, s) = φ^{f_s}_T (e.symm v)`, which is
transverse there because of the spanning condition. -/
private theorem ae_range_fderiv_comp_inl_sup_span_tangentConeAt_stableSet_eq_top {m : ℕ}
    (hfs : ContDiff ℝ (m + 2) f) (hf : LipschitzWith K (∇ f))
    (hc : ∀ i, HasCompactSupport (h i)) (hhs : ∀ i, ContDiff ℝ (m + 2) (h i)) {p q : E}
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hm : morseIndex f p ≤ morseIndex f q + m) {C O : Set E}
    (hhO : ∀ i, Disjoint (tsupport (h i)) O) {T δ : ℝ}
    (hspan : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ x ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T)
            (x, s)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f h s)
          (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (x, s)).1) = ⊤)
    {e : OpenPartialHomeomorph E E} (hes : ∀ z ∈ e.target, ContDiffAt ℝ (m + 1 : ℕ) e.symm z) :
    ∀ᵐ s ∂ν, ∀ v : hp.contDiffAt.unstableLinearSubspace,
      ((v : E) ∈ e.target ∧ e.symm (v : E) ∈ C ∧ ‖s‖ < δ ∧
        (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (e.symm (v : E), s)).1 ∈
          O) →
      (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (e.symm (v : E), s)).1 ∈
        Flow.stableSet (negativeGradientFlow f hf) q →
      LinearMap.range ((fderiv ℝ (fun z : hp.contDiffAt.unstableLinearSubspace ×
          EuclideanSpace ℝ ι ↦ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T
            (e.symm (z.1 : E), z.2)).1) (v, s)).comp
          (ContinuousLinearMap.inl ℝ _ (EuclideanSpace ℝ ι)) :
          hp.contDiffAt.unstableLinearSubspace →ₗ[ℝ] E) ⊔
        Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q)
          (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T
            (e.symm (v : E), s)).1) = ⊤ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hh : ∀ i, ContDiff ℝ 2 (h i) := fun i ↦ (hhs i).of_le le_add_self
  have hm0 : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  set Lu := hp.contDiffAt.unstableLinearSubspace
  set Ls := hq.contDiffAt.stableLinearSubspace
  set Φ := perturbedFlow f h hf hh hc
  set S := Flow.stableSet (negativeGradientFlow f hf) q
  set G : Lu × EuclideanSpace ℝ ι → E := fun z ↦ (Φ T (e.symm (z.1 : E), z.2)).1
  set U : Set (Lu × EuclideanSpace ℝ ι) :=
    {z | (z.1 : E) ∈ e.target ∧ e.symm (z.1 : E) ∈ C ∧ ‖z.2‖ < δ ∧ G z ∈ O}
  have hΦ : ContDiff ℝ (m + 1 : ℕ) (Function.uncurry Φ) := by
    exact_mod_cast contDiff_perturbedFlow_of_contDiff m hfs hf hh hc hhs
  have hΦT : ContDiff ℝ (m + 1 : ℕ) (Φ T) :=
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hGcont : ∀ z ∈ U, G z ∈ S → ContDiffAt ℝ (m + 1 : ℕ) G z := fun z hz _ ↦
    contDiffAt_fst.comp z (hΦT.contDiffAt.comp z (((hes _ hz.1).comp z
      (Lu.subtypeL.contDiff.contDiffAt.comp z contDiffAt_fst)).prodMk contDiffAt_snd))
  -- The stable set of `q` is flattened by `C^(m+1)` charts.
  have hchart : ∀ z ∈ U, G z ∈ S → ∃ e' : OpenPartialHomeomorph E E, G z ∈ e'.source ∧
      (∀ y ∈ e'.source, y ∈ S → ContDiffAt ℝ (m + 1 : ℕ) e' y) ∧
      (∀ y ∈ e'.source, y ∈ S → DifferentiableAt ℝ e'.symm (e' y)) ∧
      IsSliceChart e' (Ls : Set E) S := fun z _ hz ↦
    hq.exists_isSliceChart_stableSet hfs hf hz
  -- `G` is transverse to the stable set: its parameter derivative spans with the flow direction.
  have htotal : ∀ z ∈ U, G z ∈ S →
      LinearMap.range (fderiv ℝ G z : Lu × EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        Submodule.span ℝ (tangentConeAt ℝ S (G z)) = ⊤ := by
    rintro ⟨v, s⟩ hz hGS
    obtain ⟨-, hxC, hs, hGO⟩ := id hz
    have hD := fderiv_fst_apply_symm_comp_inr (z := (v, s)) ((hes _ hz.1).differentiableAt hm0)
      (hΦT.differentiable hm0 _)
    refine eq_top_iff.2 ((range_sup_span_tangentConeAt_stableSet_eq_top hf hhO hGO hGS
      (hspan s hs _ hxC)).symm.le.trans (sup_le_sup_right ?_ _))
    rw [← hD]
    simp only [ContinuousLinearMap.toLinearMap_comp]
    exact LinearMap.range_comp_le_range _ _
  have hn : ((finrank ℝ Lu - (finrank ℝ E - finrank ℝ Ls) + 1 : ℕ) : WithTop ℕ∞) ≤
      ((m + 1 : ℕ) : WithTop ℕ∞) := by
    rw [hp.finrank_unstableLinearSubspace_sub_sub_finrank_stableLinearSubspace hq]
    exact_mod_cast (by omega : morseIndex f p - morseIndex f q + 1 ≤ m + 1)
  exact ae_range_fderiv_comp_inl_sup_span_tangentConeAt_eq_top ν hGcont hchart htotal hn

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
  have hae := ae_range_fderiv_comp_inl_sup_span_tangentConeAt_stableSet_eq_top ν hfs hf hc hhs hp
    hq hm hhO hspan hes
  set Lu := hp.contDiffAt.unstableLinearSubspace
  set Φ := perturbedFlow f h hf hh hc
  set S := Flow.stableSet (negativeGradientFlow f hf) q
  set G : Lu × EuclideanSpace ℝ ι → E := fun z ↦ (Φ T (e.symm (z.1 : E), z.2)).1
  have hΦ : ContDiff ℝ (m + 1 : ℕ) (Function.uncurry Φ) := by
    exact_mod_cast contDiff_perturbedFlow_of_contDiff m hfs hf hh hc hhs
  have hΦT : ContDiff ℝ (m + 1 : ℕ) (Φ T) :=
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  filter_upwards [hae] with s hs hsδ K' hf' x hxC hxe hyO hys
  -- Read the conclusion at `v = e x`.
  set φ := negativeGradientFlow (perturb f h s) hf'
  set v : Lu := ⟨e x, (heS x hxe).1 (hCu hxC)⟩
  have hxv : e.symm (v : E) = x := e.left_inv hxe
  have hGv : G (v, s) = φ T x := by
    simp only [G, hxv]
    rw [perturbedFlow_apply_of_norm_le (hfs2.differentiable two_ne_zero) hf hh hc
      (hsδ.le.trans hδ) hf']
  have hyS : φ T x ∈ S := by
    have h1 : φ T x ∈ Flow.stableSet φ q ∩ O := ⟨hys, hyO⟩
    rw [hSO s hsδ hf'] at h1
    exact h1.1
  have hU : (v : E) ∈ e.target ∧ e.symm (v : E) ∈ C ∧ ‖s‖ < δ ∧ G (v, s) ∈ O :=
    ⟨e.map_source hxe, by rwa [hxv], hsδ, by rwa [hGv]⟩
  have hGv' : (Φ T (e.symm (v : E), s)).1 = φ T x := hGv
  have key := hs v hU (hGv' ▸ hyS)
  rw [hGv'] at key
  refine eq_top_iff.2 (key.symm.le.trans (sup_le_sup ?_ ?_))
  · -- The derivative in `v` is the image under the flow of the tangent space of the unstable set.
    have hD : (fderiv ℝ G (v, s)).comp (ContinuousLinearMap.inl ℝ Lu (EuclideanSpace ℝ ι)) =
        (fderiv ℝ (φ T) x).comp ((fderiv ℝ e.symm (e x)).comp Lu.subtypeL) := by
      rw [fderiv_fst_apply_symm_comp_inl ((hes _ hU.1).differentiableAt hm0)
        (hΦT.differentiable hm0 _), fderiv_negativeGradientFlow_perturb hfs2 hf hh hc
        (hsδ.le.trans hδ) hf', hxv]
    rw [hD]
    exact range_fderiv_comp_le_span_tangentConeAt_unstableSet_perturb hfs2 hf hh
      (isSliceChart_iff.2 heS) hxe (hCu hxC) ((he x hxe).differentiableAt hm0)
      ((hes _ (e.map_source hxe)).differentiableAt hm0) s hf' hO' (hCO' hxC) (hUO s hsδ hf') T
  · have hN := hO.mem_nhds hyO
    have ht : tangentConeAt ℝ (Flow.stableSet φ q) (φ T x) = tangentConeAt ℝ S (φ T x) := by
      rw [← tangentConeAt_inter_nhds hN, hSO s hsδ hf', tangentConeAt_inter_nhds hN]
    exact (congrArg (Submodule.span ℝ) ht).ge

/-- **Transversality for one pair of critical points, for almost every small perturbation.** Let
`f` be a `C^r` function with Lipschitz gradient, `p` and `q` nondegenerate critical points with
`max (ind p - ind q) 0 + 2 ≤ r` (truncated subtraction in the statement), and `h` a family of
`C^r` compactly supported functions. Let `C` be a compact set of points of the unstable set of `p`,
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
    {C : Set E} (hC : IsCompact C) (hCu : C ⊆ Flow.unstableSet (negativeGradientFlow f hf) p)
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
  -- Finitely many charts of the unstable set of `p` cover `C`.
  have key : ∀ x : C, ∃ e : OpenPartialHomeomorph E E, (x : E) ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt ℝ (m + 1 : ℕ) e z) ∧
      (∀ z ∈ e.target, ContDiffAt ℝ (m + 1 : ℕ) e.symm z) ∧
      ∀ z ∈ e.source, z ∈ Flow.unstableSet (negativeGradientFlow f hf) p ↔
        e z ∈ hp.contDiffAt.unstableLinearSubspace := fun x ↦
    hp.exists_unstableSet_chart hfs' hf (hCu x.property)
  choose e hxe he hes heS using key
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C ↦ (e x).source)
    (fun x ↦ (e x).open_source) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxe _⟩
  have hall := (Filter.eventually_all_finset t).2 fun i _ ↦
    ae_span_tangentConeAt_sup_span_tangentConeAt_perturb_eq_top_of_unstableSet_chart ν hfs hf
      hc hhs hp hq (by omega) hCu hO hO' hCO' hhO hδ hSO hUO hspan (he i) (hes i) (heS i)
  filter_upwards [hall] with s hs hsδ K' hf' x hx hO hys
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
  exact hs i hi hsδ hf' x hx hxi hO hys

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
    ν hfs hf hc hhs hp hq hr hC hCu (O := f ⁻¹' Iio c₁) (O' := f ⁻¹' Ioi c₂)
    (hfc.isOpen_preimage _ isOpen_Iio) (hfc.isOpen_preimage _ isOpen_Ioi) hCc
    (fun i ↦ disjoint_left.2 fun z hz hz' ↦ lt_asymm (hc₁ i hz) hz') (min_le_right _ _)
    (fun s _ K' hf' ↦ by
      rw [← inter_eq_right.2 (preimage_mono Iio_subset_Iic_self), ← inter_assoc,
        stableSet_perturb_inter_preimage_Iic hf hf' hc₁ q, inter_assoc])
    (fun s _ K' hf' ↦ by
      rw [← inter_eq_right.2 (preimage_mono Ioi_subset_Ici_self), ← inter_assoc,
        unstableSet_perturb_inter_preimage_Ici hf hf' hc₂ p, inter_assoc])
    fun s hs ↦ hδspan s (hs.trans_le (min_le_left _ _))] with s hs hsδ K' hf' x hx hlt hys
  exact hs hsδ hf' x hx hlt hys

end TauCeti
