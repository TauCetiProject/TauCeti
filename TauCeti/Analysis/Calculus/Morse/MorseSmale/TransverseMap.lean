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
import TauCeti.Analysis.Calculus.FDeriv.Prod.Map
import TauCeti.Analysis.Calculus.Morse.MorseSmale.Surjective
import TauCeti.Analysis.Calculus.Morse.SpectralSplitting
import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import TauCeti.Analysis.Calculus.Morse.GlobalChart
import TauCeti.Analysis.Fredholm.LevelSet.Transverse
import TauCeti.Analysis.Calculus.Morse.FlowExistence
import TauCeti.Dynamics.Flow.TangentCone

/-!
# Transversality of a map to a stable or unstable set, by perturbation on a slab

Let `f` be a function on a finite-dimensional real inner product space `E`, with globally Lipschitz
gradient, and `q` a nondegenerate critical point. Perturb `f` by a finite family `h` of compactly
supported functions, `f_s = f + ∑ sᵢ hᵢ`. Let `g : N → E` be a map from a finite-dimensional real
normed space, such as the endpoint map of a family of trajectories, and `T` a time. If, at the
points `g n` that matter, the derivative in the parameter of `s ↦ φ^{f_s}_T (g n)` spans `E`
together with the flow direction (as
`TauCeti.exists_admissible_forall_mem_range_fderiv_perturbedFlow_sup_span_eq_top` provides for
points whose trajectories cross a slab), then for almost every small parameter `s`, the map `g` is
transverse to the stable set of `q` for `f_s`:

`range (Dg(n)) + T_{g n} W^s_{f_s}(q) = E`

at every `n` with `g n` on a trajectory of `f_s` to `q` whose time-`T` point lies where the
stable set of `q` has not moved. The map `g` must be `C^(m+1)` and `f` and the family `C^(m+2)`,
where `dim N ≤ ind q + m`: the codimension of the stable set is the Morse index of `q`, so this is
the Morse–Sard threshold for the equation `g n ∈ W^s(q)`. The same holds for the unstable set of a
nondegenerate critical point `p`, of codimension `dim E - ind p`, at every `n` whose time-`T` point
lies where the unstable set has not moved; typically `T` is then negative.

This is a local, Euclidean step toward the transversality to beginning and endpoint maps that
Morse–Bott cascades need (Banyaga–Hurtubise, Lemma 12): there `g` is the map sending a trajectory
of the Morse–Bott function to its beginning or end point on a critical manifold, and the unstable
and stable sets are those of an auxiliary Morse function on that manifold. It is conditional: it
assumes the parameter-spanning hypothesis, and it gives transversality only at the `n` whose
time-`T` point lies in the open set `O` where the stable or unstable set has not moved (in the slab
forms, below the level `c₁` or above the level `c₂`). The transfer to the auxiliary function on a
compact critical manifold through charts, and the simultaneous transversality for countably many
endpoint maps and their fiber products, are not covered here. The transversality of the unstable
set of a second critical point `p` to the stable set of `q`
(`TauCeti.ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top`) is
the case where `g` parametrizes the unstable set of `p` through a chart.

The proof applies the parametric transversality theorem
`TauCeti.ae_range_fderiv_comp_inl_sup_span_tangentConeAt_eq_top` to the universal map
`G (n, s) = φ^{f_s}_T (g n)` and to the stable (or unstable) set of `q` for `f`, flattened by
`TauCeti.IsNondegenerateCriticalPoint.exists_stableSet_chart`
(`TauCeti.IsNondegenerateCriticalPoint.exists_unstableSet_chart`). The derivative of `G` in the
parameter, together with the flow direction, spans `E`, and the flow direction is tangent to the
invariant set; so `G` is transverse to it, and for almost every `s` so is its derivative in `n`, the
image of `Dg(n)` under `Dφ^{f_s}_T`. Since `Dφ^{f_s}_T` carries the tangent space of the invariant
set at `g n` onto that at `φ^{f_s}_T (g n)` (`Flow.span_tangentConeAt_apply`), this is the
transversality of `g` at `n`.

## Main results

* `TauCeti.ae_range_fderiv_comp_sup_span_tangentConeAt_stableSet_perturb_eq_top`: for almost
  every parameter `s` with `‖s‖ < δ`, the image of `Dg(n)` under `Dφ^{f_s}_T` is transverse to the
  stable set of `q` for `f_s` at `φ^{f_s}_T (g n)`, given that on an open set `O` disjoint from the
  supports this stable set agrees with that for `f`, and the spanning condition below `δ`.
* `TauCeti.ae_range_fderiv_sup_span_tangentConeAt_stableSet_perturb_eq_top`: the same
  transversality, read at `g n`: `g` is transverse to the stable set of `q` for `f_s`.
* `TauCeti.exists_pos_ae_range_fderiv_sup_span_tangentConeAt_stableSet_perturb_eq_top`: for a
  family supported above the level `c₁` and a compact set of `n`, if the spanning condition holds at
  the parameter `0`, then for almost every small parameter `s` the map `g` is transverse to the
  stable set of `q` for `f_s` at every `n` whose time-`T` point lies below `c₁`.
* `TauCeti.ae_range_fderiv_comp_sup_span_tangentConeAt_unstableSet_perturb_eq_top`,
  `TauCeti.ae_range_fderiv_sup_span_tangentConeAt_unstableSet_perturb_eq_top` and
  `TauCeti.exists_pos_ae_range_fderiv_sup_span_tangentConeAt_unstableSet_perturb_eq_top`: the same
  three statements for the unstable set of `p`, the last for a family supported below the level `c₂`
  and the points `n` whose time-`T` point lies above `c₂`.

## References

* A. Banyaga and D. E. Hurtubise, *Cascades and perturbed Morse–Bott functions*, Algebr. Geom.
  Topol. **13** (2013), [arXiv:1110.4609](https://arxiv.org/abs/1110.4609), Definitions 10 and 11
  and Lemma 12 (the transversality of the stable and unstable manifolds of the auxiliary Morse
  functions to the beginning and endpoint maps, toward which this file proves a local, conditional
  Euclidean step).
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 3, Theorem 2.7.
-/

public section

open Set Filter Topology MeasureTheory Module
open scoped Gradient NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {K : ℝ≥0} {ι : Type*} [Fintype ι] {h : ι → E → ℝ}
  {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  (ν : Measure (EuclideanSpace ℝ ι)) [ν.IsAddHaarMeasure]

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

/-- The unstable set of a nondegenerate critical point `p` of a `C^(n+2)` function is flattened by
`C^(n+1)` slice charts around each of its points, in the form of the chart hypothesis of
`TauCeti.ae_range_fderiv_comp_inl_sup_span_tangentConeAt_eq_top`. -/
private theorem IsNondegenerateCriticalPoint.exists_isSliceChart_unstableSet {p : E}
    (hp : IsNondegenerateCriticalPoint f p) {n : ℕ} (hfs : ContDiff ℝ (n + 2) f)
    (hf : LipschitzWith K (∇ f)) {y : E}
    (hy : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p) :
    ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧
      (∀ z ∈ e.source, z ∈ Flow.unstableSet (negativeGradientFlow f hf) p →
        ContDiffAt ℝ (n + 1 : ℕ) e z) ∧
      (∀ z ∈ e.source, z ∈ Flow.unstableSet (negativeGradientFlow f hf) p →
        DifferentiableAt ℝ e.symm (e z)) ∧
      IsSliceChart e (hp.contDiffAt.unstableLinearSubspace : Set E)
        (Flow.unstableSet (negativeGradientFlow f hf) p) := by
  obtain ⟨e, hy, he, hes, hS⟩ :=
    hp.exists_unstableSet_chart (n := n + 1) (by exact_mod_cast hfs) hf hy
  exact ⟨e, hy, fun z hz _ ↦ he z hz, fun z hz _ ↦ (hes _ (e.map_source hz)).differentiableAt
    (by exact_mod_cast (by omega : n + 1 ≠ 0)), isSliceChart_iff.2 hS⟩

/-- On an open set `O` disjoint from the supports of the family, a linear map whose range spans `E`
together with the gradient of the perturbation spans `E` together with the tangent space of any set
invariant under the flow of `f`, such as a stable or unstable set: the gradients agree there, and
the flow direction is tangent to the invariant set. -/
private theorem range_sup_span_tangentConeAt_eq_top_of_isInvariant {W : Type*} [AddCommGroup W]
    [Module ℝ W] (hf : LipschitzWith K (∇ f)) {S : Set E}
    (hS : IsInvariant (negativeGradientFlow f hf) S) {s : EuclideanSpace ℝ ι} {O : Set E}
    (hO : ∀ i, Disjoint (tsupport (h i)) O) {y : E} (hy : y ∈ O) (hyS : y ∈ S) {A : W →ₗ[ℝ] E}
    (hA : LinearMap.range A ⊔ (ℝ ∙ ∇ (perturb f h s) y) = ⊤) :
    LinearMap.range A ⊔ Submodule.span ℝ (tangentConeAt ℝ S y) = ⊤ := by
  have hgrad : ∇ (perturb f h s) y = ∇ f y :=
    gradient_perturb_of_forall_notMem_tsupport s fun i hi ↦ disjoint_left.1 (hO i) hi hy
  have hmem := Submodule.subset_span (R := ℝ)
    (neg_gradient_mem_tangentConeAt_of_isInvariant f hf hS hyS)
  have hneg : ∇ f y ∈ Submodule.span ℝ (tangentConeAt ℝ S y) := by
    simpa using Submodule.neg_mem _ hmem
  rw [eq_top_iff, ← hA, hgrad]
  exact sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 hneg) _

/-- **The universal map is transverse in the point.** Let `S` be a set invariant under the flow of
`f` and flattened onto a linear subspace `L` by `C^(m+1)` slice charts, with
`dim N ≤ codim L + m`. For `ν`-almost every parameter `s`, the map `n ↦ φ^{f_s}_T (g n)` is
transverse to `S` at every `n ∈ C` sent into `O` and into `S`: this is parametric transversality
for `G (n, s) = φ^{f_s}_T (g n)`, which is transverse there because of the spanning condition. -/
private theorem ae_range_fderiv_comp_inl_sup_span_tangentConeAt_eq_top_of_isInvariant {m : ℕ}
    (hfs : ContDiff ℝ (m + 2) f) (hf : LipschitzWith K (∇ f))
    (hc : ∀ i, HasCompactSupport (h i)) (hhs : ∀ i, ContDiff ℝ (m + 2) (h i)) {S : Set E}
    (hS : IsInvariant (negativeGradientFlow f hf) S) {L : Submodule ℝ E}
    (hchart : ∀ y ∈ S, ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧
      (∀ z ∈ e.source, z ∈ S → ContDiffAt ℝ (m + 1 : ℕ) e z) ∧
      (∀ z ∈ e.source, z ∈ S → DifferentiableAt ℝ e.symm (e z)) ∧ IsSliceChart e (L : Set E) S)
    (hm : finrank ℝ N ≤ finrank ℝ E - finrank ℝ L + m)
    {g : N → E} {C : Set N} (hg : ∀ n ∈ C, ContDiffAt ℝ (m + 1 : ℕ) g n) {O : Set E}
    (hhO : ∀ i, Disjoint (tsupport (h i)) O) {T δ : ℝ}
    (hspan : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ n ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T)
            (g n, s)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f h s)
          (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (g n, s)).1) = ⊤) :
    ∀ᵐ s ∂ν, ∀ n : N,
      (n ∈ C ∧ ‖s‖ < δ ∧
        (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (g n, s)).1 ∈ O) →
      (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (g n, s)).1 ∈ S →
      LinearMap.range ((fderiv ℝ (fun z : N × EuclideanSpace ℝ ι ↦
          (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (g z.1, z.2)).1)
            (n, s)).comp (ContinuousLinearMap.inl ℝ N (EuclideanSpace ℝ ι)) :
          N →ₗ[ℝ] E) ⊔
        Submodule.span ℝ (tangentConeAt ℝ S
          (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (g n, s)).1) = ⊤ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hh : ∀ i, ContDiff ℝ 2 (h i) := fun i ↦ (hhs i).of_le le_add_self
  have hm0 : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  set Φ := perturbedFlow f h hf hh hc
  set G : N × EuclideanSpace ℝ ι → E := fun z ↦ (Φ T (g z.1, z.2)).1
  set U : Set (N × EuclideanSpace ℝ ι) := {z | z.1 ∈ C ∧ ‖z.2‖ < δ ∧ G z ∈ O}
  have hΦ : ContDiff ℝ (m + 1 : ℕ) (Function.uncurry Φ) := by
    exact_mod_cast contDiff_perturbedFlow_of_contDiff (m + 1)
      (by simpa [add_assoc, one_add_one_eq_two] using hfs) hf hh hc
      fun i ↦ by simpa [add_assoc, one_add_one_eq_two] using hhs i
  have hΦT : ContDiff ℝ (m + 1 : ℕ) (Φ T) :=
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hGcont : ∀ z ∈ U, G z ∈ S → ContDiffAt ℝ (m + 1 : ℕ) G z := fun z hz _ ↦
    contDiffAt_fst.comp z (hΦT.contDiffAt.comp z (((hg _ hz.1).comp z contDiffAt_fst).prodMk
      contDiffAt_snd))
  -- `G` is transverse to `S`: its parameter derivative spans with the flow direction.
  have htotal : ∀ z ∈ U, G z ∈ S →
      LinearMap.range (fderiv ℝ G z : N × EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        Submodule.span ℝ (tangentConeAt ℝ S (G z)) = ⊤ := by
    rintro ⟨n, s⟩ hz hGS
    obtain ⟨hnC, hs, hGO⟩ := id hz
    have hD := fderiv_comp_prodMap_comp_inr (f := fun y ↦ (Φ T y).1) (z := (n, s))
      ((hg _ hnC).differentiableAt hm0) (hΦT.differentiable hm0 _).fst
    rw [fderiv.fst (hΦT.differentiable hm0 _), ContinuousLinearMap.comp_assoc] at hD
    refine eq_top_iff.2 ((range_sup_span_tangentConeAt_eq_top_of_isInvariant hf hS hhO hGO hGS
      (hspan s hs _ hnC)).symm.le.trans (sup_le_sup_right ?_ _))
    rw [← hD]
    simp only [ContinuousLinearMap.toLinearMap_comp]
    exact LinearMap.range_comp_le_range _ _
  have hL := L.finrank_quotient_add_finrank
  have hn : ((finrank ℝ N - finrank ℝ (E ⧸ L) + 1 : ℕ) : WithTop ℕ∞) ≤
      ((m + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : finrank ℝ N - finrank ℝ (E ⧸ L) + 1 ≤ m + 1)
  exact ae_range_fderiv_comp_inl_sup_span_tangentConeAt_eq_top ν
    L.isClosed_of_finiteDimensional hGcont
    (fun z _ hz ↦ hchart _ hz) htotal hn

/-- The statement of `TauCeti.ae_range_fderiv_comp_sup_span_tangentConeAt_stableSet_perturb_eq_top`
for a set `S` invariant under the flow of `f` and flattened by `C^(m+1)` slice charts onto `L`, and
sets `Sp s hf'` agreeing with `S` on `O`, such as the stable or unstable sets of a critical point
for `f_s`. -/
private theorem ae_range_fderiv_comp_sup_span_tangentConeAt_perturb_eq_top_of_isInvariant
    {m : ℕ} (hfs : ContDiff ℝ (m + 2) f) (hf : LipschitzWith K (∇ f))
    (hc : ∀ i, HasCompactSupport (h i)) (hhs : ∀ i, ContDiff ℝ (m + 2) (h i)) {S : Set E}
    (hS : IsInvariant (negativeGradientFlow f hf) S) {L : Submodule ℝ E}
    (hchart : ∀ y ∈ S, ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧
      (∀ z ∈ e.source, z ∈ S → ContDiffAt ℝ (m + 1 : ℕ) e z) ∧
      (∀ z ∈ e.source, z ∈ S → DifferentiableAt ℝ e.symm (e z)) ∧ IsSliceChart e (L : Set E) S)
    (hm : finrank ℝ N ≤ finrank ℝ E - finrank ℝ L + m)
    {g : N → E} {C : Set N} (hg : ∀ n ∈ C, ContDiffAt ℝ (m + 1 : ℕ) g n) {O : Set E}
    (hO : IsOpen O) (hhO : ∀ i, Disjoint (tsupport (h i)) O) {T δ : ℝ} (hδ : δ ≤ 1)
    {Sp : ∀ s : EuclideanSpace ℝ ι, ∀ ⦃K' : ℝ≥0⦄, LipschitzWith K' (∇ (perturb f h s)) → Set E}
    (hSO : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))), Sp s hf' ∩ O = S ∩ O)
    (hspan : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ n ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T)
            (g n, s)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f h s)
          (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (g n, s)).1) = ⊤) :
    ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ n ∈ C, negativeGradientFlow (perturb f h s) hf' T (g n) ∈ O →
        negativeGradientFlow (perturb f h s) hf' T (g n) ∈ Sp s hf' →
        LinearMap.range ((fderiv ℝ (negativeGradientFlow (perturb f h s) hf' T) (g n)).comp
            (fderiv ℝ g n) : N →ₗ[ℝ] E) ⊔
          Submodule.span ℝ (tangentConeAt ℝ (Sp s hf')
            (negativeGradientFlow (perturb f h s) hf' T (g n))) = ⊤ := by
  have hfs2 : ContDiff ℝ 2 f := hfs.of_le le_add_self
  have hh : ∀ i, ContDiff ℝ 2 (h i) := fun i ↦ (hhs i).of_le le_add_self
  have hm0 : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  have hΦT : Differentiable ℝ (perturbedFlow f h hf hh hc T) :=
    ((contDiff_perturbedFlow hfs2 hf hh hc).comp
      (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
  filter_upwards [ae_range_fderiv_comp_inl_sup_span_tangentConeAt_eq_top_of_isInvariant ν hfs hf hc
    hhs hS hchart hm hg hhO hspan] with s hs hsδ K' hf' n hnC hyO hys
  set φ := negativeGradientFlow (perturb f h s) hf'
  have hGn : (perturbedFlow f h hf hh hc T (g n, s)).1 = φ T (g n) := by
    rw [perturbedFlow_apply_of_norm_le (hfs2.differentiable two_ne_zero) hf hh hc
      (hsδ.le.trans hδ) hf']
  have hyS : φ T (g n) ∈ S := by
    have h1 : φ T (g n) ∈ Sp s hf' ∩ O := ⟨hys, hyO⟩
    rw [hSO s hsδ hf'] at h1
    exact h1.1
  have key := hs n ⟨hnC, hsδ, by rwa [hGn]⟩ (hGn ▸ hyS)
  rw [hGn, fderiv_comp_prodMap_comp_inl (f := fun y ↦ (perturbedFlow f h hf hh hc T y).1)
    (z := (n, s)) ((hg n hnC).differentiableAt hm0) (hΦT _).fst, fderiv.fst (hΦT _),
    ContinuousLinearMap.comp_assoc (ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)),
    ← fderiv_negativeGradientFlow_perturb hfs2 hf hh hc (hsδ.le.trans hδ) hf'] at key
  rwa [tangentConeAt_congr (𝕜 := ℝ) (nhdsWithin_eq_nhdsWithin' (hO.mem_nhds hyO) (hSO s hsδ hf'))]

omit [FiniteDimensional ℝ N] in
/-- Transversality at the time-`T` point `φ^{f_s}_T (g n)` of a set invariant under the flow of
`f_s` is transversality of `g` at `n`: `Dφ^{f_s}_T` is invertible and carries the tangent space
of the invariant set at `g n` onto that at `φ^{f_s}_T (g n)`
(`Flow.range_comp_sup_span_tangentConeAt_apply_eq_top_iff`). -/
private theorem range_fderiv_sup_span_tangentConeAt_eq_top_of_comp (hfs : ContDiff ℝ 2 f)
    (hh : ∀ i, ContDiff ℝ 2 (h i)) {s : EuclideanSpace ℝ ι} {K' : ℝ≥0}
    (hf' : LipschitzWith K' (∇ (perturb f h s))) {S : Set E}
    (hS : IsInvariant (negativeGradientFlow (perturb f h s) hf') S) (T : ℝ) {g : N → E} {n : N}
    (key : LinearMap.range ((fderiv ℝ (negativeGradientFlow (perturb f h s) hf' T) (g n)).comp
        (fderiv ℝ g n) : N →ₗ[ℝ] E) ⊔
      Submodule.span ℝ (tangentConeAt ℝ S (negativeGradientFlow (perturb f h s) hf' T (g n))) =
        ⊤) :
    LinearMap.range (fderiv ℝ g n : N →ₗ[ℝ] E) ⊔ Submodule.span ℝ (tangentConeAt ℝ S (g n)) =
      ⊤ := by
  set φ := negativeGradientFlow (perturb f h s) hf'
  have hφs : ContDiff ℝ 2 (perturb f h s) := contDiff_perturb hfs hh s
  have hdT := differentiable_negativeGradientFlow_apply _ hf' hφs T (g n)
  have hdT' := differentiable_negativeGradientFlow_apply _ hf' hφs (-T) (φ T (g n))
  rw [ContinuousLinearMap.toLinearMap_comp] at key
  exact (Flow.range_comp_sup_span_tangentConeAt_apply_eq_top_iff hS hdT' hdT).1 key

omit [FiniteDimensional ℝ N] [ν.IsAddHaarMeasure] in
/-- Transversality of `g` at the time-`T` points, for almost every perturbation, to sets `Sp s hf'`
invariant under the flow of `f_s`, such as the stable or unstable sets of a critical point for
`f_s`, is transversality of `g` itself to these sets. -/
private theorem ae_range_fderiv_sup_span_tangentConeAt_perturb_eq_top_of_isInvariant
    (hfs : ContDiff ℝ 2 f) (hh : ∀ i, ContDiff ℝ 2 (h i)) {g : N → E} {C : Set N} {O : Set E}
    {T δ : ℝ}
    {Sp : ∀ s : EuclideanSpace ℝ ι, ∀ ⦃K' : ℝ≥0⦄, LipschitzWith K' (∇ (perturb f h s)) → Set E}
    (hSp : ∀ s : EuclideanSpace ℝ ι, ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      IsInvariant (negativeGradientFlow (perturb f h s) hf') (Sp s hf'))
    (hT : ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ n ∈ C, negativeGradientFlow (perturb f h s) hf' T (g n) ∈ O →
        negativeGradientFlow (perturb f h s) hf' T (g n) ∈ Sp s hf' →
        LinearMap.range ((fderiv ℝ (negativeGradientFlow (perturb f h s) hf' T) (g n)).comp
            (fderiv ℝ g n) : N →ₗ[ℝ] E) ⊔
          Submodule.span ℝ (tangentConeAt ℝ (Sp s hf')
            (negativeGradientFlow (perturb f h s) hf' T (g n))) = ⊤) :
    ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ n ∈ C, negativeGradientFlow (perturb f h s) hf' T (g n) ∈ O →
        g n ∈ Sp s hf' →
        LinearMap.range (fderiv ℝ g n : N →ₗ[ℝ] E) ⊔
          Submodule.span ℝ (tangentConeAt ℝ (Sp s hf') (g n)) = ⊤ := by
  filter_upwards [hT] with s hs hsδ K' hf' n hnC hyO hys
  exact range_fderiv_sup_span_tangentConeAt_eq_top_of_comp hfs hh hf' (hSp s hf') T
    (hs hsδ hf' n hnC hyO (((hSp s hf').flow_apply_mem_iff T).2 hys))

/-- The slab form of
`TauCeti.exists_pos_ae_range_fderiv_sup_span_tangentConeAt_stableSet_perturb_eq_top` for a set `S`
invariant under the flow of `f` and flattened by `C^(m+1)` slice charts onto `L`, and sets
`Sp s hf'` invariant under the flow of `f_s` and agreeing with `S` on an open set `O` disjoint from
the supports, such as the stable or unstable sets of a critical point for `f_s`. -/
private theorem exists_pos_ae_range_fderiv_sup_span_tangentConeAt_perturb_eq_top_of_isInvariant
    {m : ℕ} (hfs : ContDiff ℝ (m + 2) f) (hf : LipschitzWith K (∇ f))
    (hc : ∀ i, HasCompactSupport (h i)) (hhs : ∀ i, ContDiff ℝ (m + 2) (h i)) {S : Set E}
    (hS : IsInvariant (negativeGradientFlow f hf) S) {L : Submodule ℝ E}
    (hchart : ∀ y ∈ S, ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧
      (∀ z ∈ e.source, z ∈ S → ContDiffAt ℝ (m + 1 : ℕ) e z) ∧
      (∀ z ∈ e.source, z ∈ S → DifferentiableAt ℝ e.symm (e z)) ∧ IsSliceChart e (L : Set E) S)
    (hm : finrank ℝ N ≤ finrank ℝ E - finrank ℝ L + m)
    {g : N → E} {C : Set N} (hC : IsCompact C) (hg : ∀ n ∈ C, ContDiffAt ℝ (m + 1 : ℕ) g n)
    {O : Set E} (hO : IsOpen O) (hhO : ∀ i, Disjoint (tsupport (h i)) O)
    {Sp : ∀ s : EuclideanSpace ℝ ι, ∀ ⦃K' : ℝ≥0⦄, LipschitzWith K' (∇ (perturb f h s)) → Set E}
    (hSp : ∀ s : EuclideanSpace ℝ ι, ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      IsInvariant (negativeGradientFlow (perturb f h s) hf') (Sp s hf'))
    (hSO : ∀ s : EuclideanSpace ℝ ι, ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      Sp s hf' ∩ O = S ∩ O) {T : ℝ}
    (hspan : ∀ n ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T)
            (g n, 0)).comp (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ f (negativeGradientFlow f hf T (g n))) = ⊤) :
    ∃ δ > 0, ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ n ∈ C, negativeGradientFlow (perturb f h s) hf' T (g n) ∈ O →
        g n ∈ Sp s hf' →
        LinearMap.range (fderiv ℝ g n : N →ₗ[ℝ] E) ⊔
          Submodule.span ℝ (tangentConeAt ℝ (Sp s hf') (g n)) = ⊤ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hfs2 : ContDiff ℝ 2 f := hfs.of_le le_add_self
  have hh : ∀ i, ContDiff ℝ 2 (h i) := fun i ↦ (hhs i).of_le le_add_self
  have hgC : IsCompact (g '' C) := hC.image_of_continuousOn fun n hn ↦
    (hg n hn).continuousAt.continuousWithinAt
  obtain ⟨δ₀, hδ₀, hδspan⟩ := exists_pos_forall_range_fderiv_perturbedFlow_sup_span_eq_top hfs2 hf
    hh hc hgC (forall_mem_image.2 hspan)
  exact ⟨min δ₀ 1, lt_min hδ₀ one_pos,
    ae_range_fderiv_sup_span_tangentConeAt_perturb_eq_top_of_isInvariant ν hfs2 hh hSp
      (ae_range_fderiv_comp_sup_span_tangentConeAt_perturb_eq_top_of_isInvariant ν hfs hf hc hhs hS
        hchart hm hg hO hhO (min_le_right _ _) (fun s _ ↦ hSO s)
        fun s hs n hn ↦ hδspan s (hs.trans_le (min_le_left _ _)) _ (mem_image_of_mem g hn))⟩

/-! ### Stable sets -/

/-- **Transversality of a map to a stable set at the time-`T` points, for almost every
perturbation.** Let `f` be a `C^(m+2)` function with Lipschitz gradient, `q` a nondegenerate
critical point, `h` a family of `C^(m+2)` compactly supported functions, and `g : N → E` a map
that is `C^(m+1)` at the points of a set `C`, where `dim N ≤ ind q + m`. Let `O` be an open set
disjoint from the supports of the family, and `δ ≤ 1`. Suppose that for every parameter `s` with
`‖s‖ < δ` the stable set of `q` for `f_s` agrees with that for `f` on `O`, and at every `n ∈ C`
the derivative in the parameter of `s ↦ φ^{f_s}_T (g n)` spans `E` together with the flow
direction. Then for `ν`-almost every parameter `s` with `‖s‖ < δ`, at every `n ∈ C` whose time-`T`
point `y = φ^{f_s}_T (g n)` lies in `O` on a trajectory of `f_s` to `q`, the image of `Dg(n)` under
`Dφ^{f_s}_T` and the tangent space at `y` of the stable set of `q` for `f_s` span `E`. -/
theorem ae_range_fderiv_comp_sup_span_tangentConeAt_stableSet_perturb_eq_top {m : ℕ}
    (hfs : ContDiff ℝ (m + 2) f) (hf : LipschitzWith K (∇ f))
    (hc : ∀ i, HasCompactSupport (h i)) (hhs : ∀ i, ContDiff ℝ (m + 2) (h i)) {q : E}
    (hq : IsNondegenerateCriticalPoint f q) (hm : finrank ℝ N ≤ morseIndex f q + m)
    {g : N → E} {C : Set N} (hg : ∀ n ∈ C, ContDiffAt ℝ (m + 1 : ℕ) g n) {O : Set E}
    (hO : IsOpen O) (hhO : ∀ i, Disjoint (tsupport (h i)) O) {T δ : ℝ} (hδ : δ ≤ 1)
    (hSO : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))),
      Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q ∩ O =
        Flow.stableSet (negativeGradientFlow f hf) q ∩ O)
    (hspan : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ n ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T)
            (g n, s)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f h s)
          (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (g n, s)).1) = ⊤) :
    ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ n ∈ C, negativeGradientFlow (perturb f h s) hf' T (g n) ∈ O →
        negativeGradientFlow (perturb f h s) hf' T (g n) ∈
          Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q →
        LinearMap.range ((fderiv ℝ (negativeGradientFlow (perturb f h s) hf' T) (g n)).comp
            (fderiv ℝ g n) : N →ₗ[ℝ] E) ⊔
          Submodule.span ℝ (tangentConeAt ℝ
            (Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q)
            (negativeGradientFlow (perturb f h s) hf' T (g n))) = ⊤ := by
  have : finrank ℝ hq.contDiffAt.stableLinearSubspace + morseIndex f q = finrank ℝ E :=
    hq.finrank_stableLinearSubspace_add_morseIndex
  exact ae_range_fderiv_comp_sup_span_tangentConeAt_perturb_eq_top_of_isInvariant ν hfs hf hc hhs
    (Flow.isInvariant_stableSet _ q) (fun y hy ↦ hq.exists_isSliceChart_stableSet hfs hf hy)
    (by omega) hg hO hhO hδ (Sp := fun s _ hf' ↦
      Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q) hSO hspan

/-- **Transversality of a map to a stable set, for almost every perturbation.** Under the
hypotheses of `TauCeti.ae_range_fderiv_comp_sup_span_tangentConeAt_stableSet_perturb_eq_top`, for
`ν`-almost every parameter `s` with `‖s‖ < δ`, the map `g` is transverse to the stable set of `q`
for `f_s` at every `n ∈ C` with `g n` on a trajectory of `f_s` to `q` whose time-`T` point lies in
`O`: the range of `Dg(n)` and the tangent space at `g n` of the stable set span `E`. -/
theorem ae_range_fderiv_sup_span_tangentConeAt_stableSet_perturb_eq_top {m : ℕ}
    (hfs : ContDiff ℝ (m + 2) f) (hf : LipschitzWith K (∇ f))
    (hc : ∀ i, HasCompactSupport (h i)) (hhs : ∀ i, ContDiff ℝ (m + 2) (h i)) {q : E}
    (hq : IsNondegenerateCriticalPoint f q) (hm : finrank ℝ N ≤ morseIndex f q + m)
    {g : N → E} {C : Set N} (hg : ∀ n ∈ C, ContDiffAt ℝ (m + 1 : ℕ) g n) {O : Set E}
    (hO : IsOpen O) (hhO : ∀ i, Disjoint (tsupport (h i)) O) {T δ : ℝ} (hδ : δ ≤ 1)
    (hSO : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))),
      Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q ∩ O =
        Flow.stableSet (negativeGradientFlow f hf) q ∩ O)
    (hspan : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ n ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T)
            (g n, s)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f h s)
          (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (g n, s)).1) = ⊤) :
    ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ n ∈ C, negativeGradientFlow (perturb f h s) hf' T (g n) ∈ O →
        g n ∈ Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q →
        LinearMap.range (fderiv ℝ g n : N →ₗ[ℝ] E) ⊔
          Submodule.span ℝ (tangentConeAt ℝ
            (Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q) (g n)) = ⊤ := by
  exact ae_range_fderiv_sup_span_tangentConeAt_perturb_eq_top_of_isInvariant ν
    (hfs.of_le le_add_self) (fun i ↦ (hhs i).of_le le_add_self)
    (Sp := fun s _ hf' ↦ Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q)
    (fun _ _ _ ↦ Flow.isInvariant_stableSet _ q)
    (ae_range_fderiv_comp_sup_span_tangentConeAt_stableSet_perturb_eq_top ν hfs hf hc hhs hq hm hg
      hO hhO hδ hSO hspan)

/-- **Transversality of a map to a stable set, by perturbation on a slab.** Let `f` be a
`C^(m+2)` function with Lipschitz gradient, `q` a nondegenerate critical point, `h` a family of
`C^(m+2)` functions with compact supports above the level `c₁`, and `g : N → E` a map that is
`C^(m+1)` at the points of a compact set `C`, where `dim N ≤ ind q + m`. If, at every `n ∈ C`, the
derivative at the parameter `0` of `s ↦ φ^{f_s}_T (g n)` spans `E` together with the flow direction,
then for `ν`-almost every small parameter `s`, the map `g` is transverse to the stable set of `q`
for `f_s` at every `n ∈ C` with `g n` on a trajectory of `f_s` to `q` whose time-`T` point lies
below `c₁`. -/
theorem exists_pos_ae_range_fderiv_sup_span_tangentConeAt_stableSet_perturb_eq_top {m : ℕ}
    (hfs : ContDiff ℝ (m + 2) f) (hf : LipschitzWith K (∇ f))
    (hc : ∀ i, HasCompactSupport (h i)) (hhs : ∀ i, ContDiff ℝ (m + 2) (h i)) {q : E}
    (hq : IsNondegenerateCriticalPoint f q) (hm : finrank ℝ N ≤ morseIndex f q + m) {c₁ : ℝ}
    (hc₁ : ∀ i, tsupport (h i) ⊆ f ⁻¹' Ioi c₁) {g : N → E} {C : Set N} (hC : IsCompact C)
    (hg : ∀ n ∈ C, ContDiffAt ℝ (m + 1 : ℕ) g n) {T : ℝ}
    (hspan : ∀ n ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T)
            (g n, 0)).comp (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ f (negativeGradientFlow f hf T (g n))) = ⊤) :
    ∃ δ > 0, ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ n ∈ C, f (negativeGradientFlow (perturb f h s) hf' T (g n)) < c₁ →
        g n ∈ Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q →
        LinearMap.range (fderiv ℝ g n : N →ₗ[ℝ] E) ⊔
          Submodule.span ℝ (tangentConeAt ℝ
            (Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q) (g n)) = ⊤ := by
  have : finrank ℝ hq.contDiffAt.stableLinearSubspace + morseIndex f q = finrank ℝ E :=
    hq.finrank_stableLinearSubspace_add_morseIndex
  exact exists_pos_ae_range_fderiv_sup_span_tangentConeAt_perturb_eq_top_of_isInvariant ν hfs hf hc
    hhs (Flow.isInvariant_stableSet _ q) (fun y hy ↦ hq.exists_isSliceChart_stableSet hfs hf hy)
    (by omega) hC hg (hfs.continuous.isOpen_preimage _ isOpen_Iio)
    (fun i ↦ disjoint_left.2 fun z hz hz' ↦ lt_asymm (hc₁ i hz) hz')
    (Sp := fun s _ hf' ↦ Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q)
    (fun _ _ _ ↦ Flow.isInvariant_stableSet _ q)
    (fun _ _ hf' ↦ inter_eq_inter_mono_right (stableSet_perturb_inter_preimage_Iic hf hf' hc₁ q)
      (preimage_mono Iio_subset_Iic_self)) hspan

/-! ### Unstable sets -/

/-- **Transversality of a map to an unstable set at the time-`T` points, for almost every
perturbation.** Let `f` be a `C^(m+2)` function with Lipschitz gradient, `p` a nondegenerate
critical point, `h` a family of `C^(m+2)` compactly supported functions, and `g : N → E` a map
that is `C^(m+1)` at the points of a set `C`, where `dim N + ind p ≤ dim E + m` (the codimension
of the unstable set is `dim E - ind p`). Let `O` be an open set disjoint from the supports of the
family, and `δ ≤ 1`. Suppose that for every parameter `s` with `‖s‖ < δ` the unstable set of `p`
for `f_s` agrees with that for `f` on `O`, and at every `n ∈ C` the derivative in the parameter of
`s ↦ φ^{f_s}_T (g n)` spans `E` together with the flow direction. Then for `ν`-almost every
parameter `s` with `‖s‖ < δ`, at every `n ∈ C` whose time-`T` point `y = φ^{f_s}_T (g n)` lies in
`O` on a trajectory of `f_s` from `p`, the image of `Dg(n)` under `Dφ^{f_s}_T` and the tangent
space at `y` of the unstable set of `p` for `f_s` span `E`. -/
theorem ae_range_fderiv_comp_sup_span_tangentConeAt_unstableSet_perturb_eq_top {m : ℕ}
    (hfs : ContDiff ℝ (m + 2) f) (hf : LipschitzWith K (∇ f))
    (hc : ∀ i, HasCompactSupport (h i)) (hhs : ∀ i, ContDiff ℝ (m + 2) (h i)) {p : E}
    (hp : IsNondegenerateCriticalPoint f p) (hm : finrank ℝ N + morseIndex f p ≤ finrank ℝ E + m)
    {g : N → E} {C : Set N} (hg : ∀ n ∈ C, ContDiffAt ℝ (m + 1 : ℕ) g n) {O : Set E}
    (hO : IsOpen O) (hhO : ∀ i, Disjoint (tsupport (h i)) O) {T δ : ℝ} (hδ : δ ≤ 1)
    (hUO : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))),
      Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p ∩ O =
        Flow.unstableSet (negativeGradientFlow f hf) p ∩ O)
    (hspan : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ n ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T)
            (g n, s)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f h s)
          (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (g n, s)).1) = ⊤) :
    ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ n ∈ C, negativeGradientFlow (perturb f h s) hf' T (g n) ∈ O →
        negativeGradientFlow (perturb f h s) hf' T (g n) ∈
          Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p →
        LinearMap.range ((fderiv ℝ (negativeGradientFlow (perturb f h s) hf' T) (g n)).comp
            (fderiv ℝ g n) : N →ₗ[ℝ] E) ⊔
          Submodule.span ℝ (tangentConeAt ℝ
            (Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p)
            (negativeGradientFlow (perturb f h s) hf' T (g n))) = ⊤ := by
  have : finrank ℝ hp.contDiffAt.unstableLinearSubspace = morseIndex f p :=
    hp.contDiffAt.finrank_unstableLinearSubspace
  have : finrank ℝ hp.contDiffAt.unstableLinearSubspace ≤ finrank ℝ E :=
    Submodule.finrank_le _
  exact ae_range_fderiv_comp_sup_span_tangentConeAt_perturb_eq_top_of_isInvariant ν hfs hf hc hhs
    (Flow.isInvariant_unstableSet _ p) (fun y hy ↦ hp.exists_isSliceChart_unstableSet hfs hf hy)
    (by omega) hg hO hhO hδ (Sp := fun s _ hf' ↦
      Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p) hUO hspan

/-- **Transversality of a map to an unstable set, for almost every perturbation.** Under the
hypotheses of `TauCeti.ae_range_fderiv_comp_sup_span_tangentConeAt_unstableSet_perturb_eq_top`,
for `ν`-almost every parameter `s` with `‖s‖ < δ`, the map `g` is transverse to the unstable set of
`p` for `f_s` at every `n ∈ C` with `g n` on a trajectory of `f_s` from `p` whose time-`T` point
lies in `O`: the range of `Dg(n)` and the tangent space at `g n` of the unstable set span `E`. -/
theorem ae_range_fderiv_sup_span_tangentConeAt_unstableSet_perturb_eq_top {m : ℕ}
    (hfs : ContDiff ℝ (m + 2) f) (hf : LipschitzWith K (∇ f))
    (hc : ∀ i, HasCompactSupport (h i)) (hhs : ∀ i, ContDiff ℝ (m + 2) (h i)) {p : E}
    (hp : IsNondegenerateCriticalPoint f p) (hm : finrank ℝ N + morseIndex f p ≤ finrank ℝ E + m)
    {g : N → E} {C : Set N} (hg : ∀ n ∈ C, ContDiffAt ℝ (m + 1 : ℕ) g n) {O : Set E}
    (hO : IsOpen O) (hhO : ∀ i, Disjoint (tsupport (h i)) O) {T δ : ℝ} (hδ : δ ≤ 1)
    (hUO : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))),
      Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p ∩ O =
        Flow.unstableSet (negativeGradientFlow f hf) p ∩ O)
    (hspan : ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ n ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T)
            (g n, s)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f h s)
          (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T (g n, s)).1) = ⊤) :
    ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ n ∈ C, negativeGradientFlow (perturb f h s) hf' T (g n) ∈ O →
        g n ∈ Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p →
        LinearMap.range (fderiv ℝ g n : N →ₗ[ℝ] E) ⊔
          Submodule.span ℝ (tangentConeAt ℝ
            (Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p) (g n)) = ⊤ := by
  exact ae_range_fderiv_sup_span_tangentConeAt_perturb_eq_top_of_isInvariant ν
    (hfs.of_le le_add_self) (fun i ↦ (hhs i).of_le le_add_self)
    (Sp := fun s _ hf' ↦ Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p)
    (fun _ _ _ ↦ Flow.isInvariant_unstableSet _ p)
    (ae_range_fderiv_comp_sup_span_tangentConeAt_unstableSet_perturb_eq_top ν hfs hf hc hhs hp hm hg
      hO hhO hδ hUO hspan)

/-- **Transversality of a map to an unstable set, by perturbation on a slab.** Let `f` be a
`C^(m+2)` function with Lipschitz gradient, `p` a nondegenerate critical point, `h` a family of
`C^(m+2)` functions with compact supports below the level `c₂`, and `g : N → E` a map that is
`C^(m+1)` at the points of a compact set `C`, where `dim N + ind p ≤ dim E + m`. If, at every
`n ∈ C`, the derivative at the parameter `0` of `s ↦ φ^{f_s}_T (g n)` spans `E` together with the
flow direction, then for `ν`-almost every small parameter `s`, the map `g` is transverse to the
unstable set of `p` for `f_s` at every `n ∈ C` with `g n` on a trajectory of `f_s` from `p` whose
time-`T` point lies above `c₂`. Typically `T` is negative: the trajectory through `g n` is followed
backwards across the slab. -/
theorem exists_pos_ae_range_fderiv_sup_span_tangentConeAt_unstableSet_perturb_eq_top {m : ℕ}
    (hfs : ContDiff ℝ (m + 2) f) (hf : LipschitzWith K (∇ f))
    (hc : ∀ i, HasCompactSupport (h i)) (hhs : ∀ i, ContDiff ℝ (m + 2) (h i)) {p : E}
    (hp : IsNondegenerateCriticalPoint f p) (hm : finrank ℝ N + morseIndex f p ≤ finrank ℝ E + m)
    {c₂ : ℝ} (hc₂ : ∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c₂) {g : N → E} {C : Set N}
    (hC : IsCompact C) (hg : ∀ n ∈ C, ContDiffAt ℝ (m + 1 : ℕ) g n) {T : ℝ}
    (hspan : ∀ n ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf (fun i ↦ (hhs i).of_le le_add_self) hc T)
            (g n, 0)).comp (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ f (negativeGradientFlow f hf T (g n))) = ⊤) :
    ∃ δ > 0, ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ n ∈ C, c₂ < f (negativeGradientFlow (perturb f h s) hf' T (g n)) →
        g n ∈ Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p →
        LinearMap.range (fderiv ℝ g n : N →ₗ[ℝ] E) ⊔
          Submodule.span ℝ (tangentConeAt ℝ
            (Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p) (g n)) = ⊤ := by
  have : finrank ℝ hp.contDiffAt.unstableLinearSubspace = morseIndex f p :=
    hp.contDiffAt.finrank_unstableLinearSubspace
  have : finrank ℝ hp.contDiffAt.unstableLinearSubspace ≤ finrank ℝ E :=
    Submodule.finrank_le _
  exact exists_pos_ae_range_fderiv_sup_span_tangentConeAt_perturb_eq_top_of_isInvariant ν hfs hf hc
    hhs (Flow.isInvariant_unstableSet _ p) (fun y hy ↦ hp.exists_isSliceChart_unstableSet hfs hf hy)
    (by omega) hC hg (hfs.continuous.isOpen_preimage _ isOpen_Ioi)
    (fun i ↦ disjoint_left.2 fun z hz hz' ↦ lt_asymm (hc₂ i hz) hz')
    (Sp := fun s _ hf' ↦ Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p)
    (fun _ _ _ ↦ Flow.isInvariant_unstableSet _ p)
    (fun _ _ hf' ↦ inter_eq_inter_mono_right (unstableSet_perturb_inter_preimage_Ici hf hf' hc₂ p)
      (preimage_mono Ioi_subset_Ici_self)) hspan

end TauCeti
