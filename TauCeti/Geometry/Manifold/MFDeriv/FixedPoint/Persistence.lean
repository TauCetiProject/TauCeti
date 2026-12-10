/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Sequences
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Persistence of nondegenerate periodic points under perturbations in a chart

Let `g : M → M` be a `C¹` map of a boundaryless manifold modelled on a finite-dimensional real
space, `K ⊆ M` compact and `k` a period, and suppose that every point `x ∈ K` with `g^[k] x = x`
is a nondegenerate fixed point of `g^[k]` (`TauCeti.IsNondegenerateFixedPt`). Perturb `g` to
`g ∘ Φ`, where `Φ : M → M` is continuous, equal to the identity outside a closed subset `L` of the
source of a partial diffeomorphism `κ : M → V` into a normed space, such as a Darboux chart, and is
read through `κ` as a map `ψ` of `V`: `Φ = κ⁻¹ ∘ ψ ∘ κ` on the source of `κ`. This file shows that
if `ψ` is close enough to the identity in value and derivative,

`‖ψ z - z‖ ≤ ε`  and  `‖Dψ(z) - 1‖ ≤ ε`  for all `z`,

then every point of `K` of period `k` for `g ∘ Φ` is again nondegenerate
(`IsCompact.eventually_forall_isNondegenerateFixedPt_iterate_comp`), and that if no point of `K`
has period `k` for `g`, none has for `g ∘ Φ`
(`IsCompact.eventually_forall_not_isFixedPt_iterate_comp`).
Both hold for all small enough `ε > 0`, so finitely many such conditions hold together.

These are the persistence statements of Robinson's Baire argument on a manifold: the perturbations
making the periodic points of an area-preserving surface map nondegenerate, one chart ball at a
time, are of this form, by
`exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate_comp` in the namespace
`TauCeti.SmoothTwoForm.IsSymplectic`, and each must be small enough not to destroy the
nondegeneracy reached before. On a vector space, where the perturbation is measured by global
`C¹` norms, this is `IsCompact.exists_pos_forall_isNondegenerateFixedPt_iterate`. On a manifold
the orbits of the points of `K` pass through other charts on their way, so the perturbation is
measured in the one chart that carries it, and the iterates are read through the extended charts
at the orbit points.

**The proof.** Suppose that perturbations `Φₘ`, read as `ψₘ` with `ψₘ → id` in `C¹`, have
degenerate points `xₘ ∈ K` of period `k`. A subsequence of `xₘ` converges to some `x ∈ K`. Read in
extended charts, the `k`-th iterates of `g ∘ Φₘ` converge to that of `g` in `C¹` along sequences
of points: their values and derivatives at points tending to `z` tend to the value and derivative
of the limit at `z`. This is proved one step of the orbit at a time. The factors coming from `g` do
not move; a factor coming from `Φₘ`, read in the chart at an orbit point `y`, is the identity near
`y` when `y` lies outside `L`, and is `ψₘ` composed with two fixed transition maps when `y` lies in
the source of `κ`. Hence `x` is fixed by `g^[k]`, and, in the chart at `x`, the derivatives of the
iterates of `g ∘ Φₘ` at `xₘ`, which have the eigenvalue `1`, tend to that of `g^[k]` at `x`. The
determinant of `1 - D` is continuous, so the limit has the eigenvalue `1` too, against the
nondegeneracy of `x`. Nondegeneracy is read in a chart by
`PartialDiffeomorph.isNondegenerateFixedPt_of_eventuallyEq_symm_comp`, in both directions.

## Main results

* `IsCompact.eventually_forall_isNondegenerateFixedPt_iterate_comp`: nondegeneracy of the points
  of period `k` in `K` survives every perturbation in a chart that is small enough in `C¹`.
* `IsCompact.eventually_forall_not_isFixedPt_iterate_comp`: so does the absence of points of
  period `k` in `K`; this only needs `g` continuous.

## References

* R. C. Robinson, *Generic properties of conservative systems*, Amer. J. Math. 92 (1970),
  562–603.
* V. Guillemin, A. Pollack, *Differential Topology*, Prentice-Hall, 1974, Chapter 3, §4.
-/

public section

noncomputable section

open Filter Function Set
open scoped Topology Manifold ContDiff

namespace TauCeti

/-! ### Convergence in `C¹` along sequences of points -/

section Sequence

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The maps `A m` converge to `f` in `C¹` at `z` along sequences: `f` is differentiable at `z`,
and along every sequence of points `u m → z` the maps `A m` are eventually differentiable at
`u m`, with `A m (u m) → f z` and `D(A m)(u m) → Df(z)`. -/
private def TendstoCOneAt (A : ℕ → E → F) (f : E → F) (z : E) : Prop :=
  DifferentiableAt ℝ f z ∧ ∀ u : ℕ → E, Tendsto u atTop (𝓝 z) →
    (∀ᶠ m in atTop, DifferentiableAt ℝ (A m) (u m)) ∧
      Tendsto (fun m ↦ A m (u m)) atTop (𝓝 (f z)) ∧
      Tendsto (fun m ↦ fderiv ℝ (A m) (u m)) atTop (𝓝 (fderiv ℝ f z))

/-- A fixed map that is `C¹` at `z` converges to itself in `C¹` at `z`. -/
private theorem tendstoCOneAt_const {f : E → F} {z : E} (hf : ContDiffAt ℝ 1 f z) :
    TendstoCOneAt (fun _ ↦ f) f z := by
  refine ⟨hf.differentiableAt one_ne_zero, fun u hu ↦ ⟨?_, hf.continuousAt.tendsto.comp hu,
    ((hf.fderiv_right (m := 0) (by norm_num)).continuousAt.tendsto).comp hu⟩⟩
  exact (hu.eventually (hf.eventually (by simp))).mono fun m h ↦ h.differentiableAt one_ne_zero

/-- Convergence in `C¹` along sequences is compatible with composition. -/
private theorem TendstoCOneAt.comp {A : ℕ → E → F} {f : E → F} {Γ : ℕ → F → G} {γ : F → G}
    {z : E} (hΓ : TendstoCOneAt Γ γ (f z)) (hF : TendstoCOneAt A f z) :
    TendstoCOneAt (fun m ↦ Γ m ∘ A m) (γ ∘ f) z := by
  refine ⟨hΓ.1.comp z hF.1, fun u hu ↦ ?_⟩
  obtain ⟨hFd, hFv, hFD⟩ := hF.2 u hu
  obtain ⟨hΓd, hΓv, hΓD⟩ := hΓ.2 _ hFv
  have hD : Tendsto (fun m ↦ (fderiv ℝ (Γ m) (A m (u m))).comp (fderiv ℝ (A m) (u m))) atTop
      (𝓝 ((fderiv ℝ γ (f z)).comp (fderiv ℝ f z))) :=
    ((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := F) (G := G)).continuous.tendsto
      (fderiv ℝ γ (f z), fderiv ℝ f z)).comp (hΓD.prodMk_nhds hFD)
  refine ⟨(hΓd.and hFd).mono fun m h ↦ h.1.comp _ h.2, hΓv, ?_⟩
  rw [fderiv_comp z hΓ.1 hF.1]
  exact hD.congr' ((hΓd.and hFd).mono fun m h ↦ (fderiv_comp (u m) h.1 h.2).symm)

/-- Convergence in `C¹` along sequences only depends on the maps near the points of the
sequences, and on the limit near `z`. -/
private theorem TendstoCOneAt.congr {A A' : ℕ → E → F} {f f' : E → F} {z : E}
    (hF : TendstoCOneAt A f z)
    (hFF' : ∀ u : ℕ → E, Tendsto u atTop (𝓝 z) → ∀ᶠ m in atTop, A' m =ᶠ[𝓝 (u m)] A m)
    (hff' : f' =ᶠ[𝓝 z] f) : TendstoCOneAt A' f' z := by
  refine ⟨hF.1.congr_of_eventuallyEq hff', fun u hu ↦ ?_⟩
  obtain ⟨hd, hv, hD⟩ := hF.2 u hu
  have he := hFF' u hu
  refine ⟨(hd.and he).mono fun m h ↦ h.1.congr_of_eventuallyEq h.2, ?_, ?_⟩
  · rw [hff'.eq_of_nhds]
    exact hv.congr' (he.mono fun m h ↦ h.eq_of_nhds.symm)
  · rw [hff'.fderiv_eq]
    exact hD.congr' (he.mono fun m h ↦ h.fderiv_eq.symm)

/-- `TendstoCOneAt.congr` for maps and limits that agree with the given ones on a fixed
neighbourhood of `z`. -/
private theorem TendstoCOneAt.congr_of_eqOn {A A' : ℕ → E → F} {f f' : E → F} {z : E}
    (hF : TendstoCOneAt A f z) {U : Set E} (hU : U ∈ 𝓝 z) (hAA' : ∀ m, EqOn (A' m) (A m) U)
    (hff' : EqOn f' f U) : TendstoCOneAt A' f' z := by
  refine hF.congr (fun u hu ↦ ?_) (eventuallyEq_of_mem hU hff')
  filter_upwards [hu.eventually (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU))]
    with m hm
  exact eventually_of_mem (isOpen_interior.mem_nhds hm) fun w hw ↦ hAA' m (interior_subset hw)

/-- Maps uniformly close to the identity in value and derivative, with closeness tending to zero,
converge to the identity in `C¹` at every point. -/
private theorem tendstoCOneAt_id_of_norm_le {ψ : ℕ → E → E} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hψ : ∀ m, Differentiable ℝ (ψ m))
    (h₀ : ∀ m w, ‖ψ m w - w‖ ≤ ε m)
    (h₁ : ∀ m w, ‖fderiv ℝ (ψ m) w - ContinuousLinearMap.id ℝ E‖ ≤ ε m) (z : E) :
    TendstoCOneAt ψ id z := by
  refine ⟨differentiableAt_id, fun u hu ↦ ⟨.of_forall fun m ↦ hψ m _, ?_, ?_⟩⟩
  · have h : Tendsto (fun m ↦ ψ m (u m) - u m) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m ↦ h₀ m (u m)) hε
    simpa using h.add hu
  · rw [fderiv_id]
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' (.of_forall fun m ↦ by
      rw [norm_norm]; exact h₁ m (u m)) hε)

end Sequence

/-! ### Perturbations in a chart -/

section Chart

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : PartialDiffeomorph I 𝓘(ℝ, V) M V n}

/-- A sequence of perturbations `Φ m` carried by the partial diffeomorphism `κ`: each is
continuous, the identity outside the closed set `L` inside the source of `κ`, and read through `κ`
as `ψ m`, with `ψ m` tending to the identity uniformly in value and derivative. -/
private structure IsChartPerturbationSeq (κ : PartialDiffeomorph I 𝓘(ℝ, V) M V n) (L : Set M)
    (Φ : ℕ → M → M) (ψ : ℕ → V → V) : Prop where
  isClosed : IsClosed L
  subset_source : L ⊆ κ.source
  continuous : ∀ m, Continuous (Φ m)
  eq_self : ∀ m x, x ∉ L → Φ m x = x
  eq_symm : ∀ m, ∀ x ∈ κ.source, Φ m x = κ.symm (ψ m (κ x))
  tendsto : ∀ z, TendstoCOneAt ψ id z

variable {L : Set M} {Φ : ℕ → M → M} {ψ : ℕ → V → V}

/-- A `C¹` map read in two partial diffeomorphisms into normed spaces is `C¹` there. -/
private theorem contDiffAt_comp_symm {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (hn : 1 ≤ n)
    (c₁ : PartialDiffeomorph I 𝓘(ℝ, E₁) M E₁ n) (c₂ : PartialDiffeomorph I 𝓘(ℝ, E₂) M E₂ n)
    {g : M → M} {y : M} (hg : ContMDiffAt I I 1 g y) (hy : y ∈ c₁.source)
    (hgy : g y ∈ c₂.source) : ContDiffAt ℝ 1 (c₂ ∘ g ∘ c₁.symm) (c₁ y) := by
  rw [← c₁.symm_apply_apply hy] at hg hgy
  exact contMDiffAt_iff_contDiffAt.1 <|
    ((c₂.contMDiffOn.contMDiffAt (c₂.open_source.mem_nhds hgy)).of_le hn).comp (c₁ y) <|
      hg.comp (c₁ y) ((c₁.symm.contMDiffOn.contMDiffAt
        (c₁.open_target.mem_nhds (c₁.map_source hy))).of_le hn)

namespace IsChartPerturbationSeq

/-- The perturbations tend to the identity along sequences of points. -/
private theorem tendsto_apply (hP : IsChartPerturbationSeq κ L Φ ψ) {q : ℕ → M} {y : M}
    (hq : Tendsto q atTop (𝓝 y)) : Tendsto (fun m ↦ Φ m (q m)) atTop (𝓝 y) := by
  by_cases hy : y ∈ κ.source
  · have hψ : Tendsto (fun m ↦ ψ m (κ (q m))) atTop (𝓝 (κ y)) :=
      ((hP.tendsto (κ y)).2 _ ((κ.continuousAt hy).tendsto.comp hq)).2.1
    have hs := (κ.symm.continuousAt (κ.map_source hy)).tendsto.comp hψ
    rw [comp_def, κ.symm_apply_apply hy] at hs
    exact hs.congr' ((hq.eventually (κ.open_source.mem_nhds hy)).mono fun m hm ↦
      (hP.eq_symm m _ hm).symm)
  · have hyL : y ∈ Lᶜ := fun h ↦ hy (hP.subset_source h)
    exact hq.congr' ((hq.eventually (hP.isClosed.isOpen_compl.mem_nhds hyL)).mono fun m hm ↦
      (hP.eq_self m _ hm).symm)

/-- The iterates of the perturbed maps `g ∘ Φ m` tend to those of `g` along sequences of
points. -/
private theorem tendsto_iterate_comp (hP : IsChartPerturbationSeq κ L Φ ψ) {g : M → M}
    (hg : Continuous g) (j : ℕ) {q : ℕ → M} {y : M} (hq : Tendsto q atTop (𝓝 y)) :
    Tendsto (fun m ↦ (g ∘ Φ m)^[j] (q m)) atTop (𝓝 (g^[j] y)) := by
  induction j with
  | zero => simpa using hq
  | succ j ih =>
    simp only [iterate_succ_apply', comp_apply]
    exact (hg.tendsto _).comp (hP.tendsto_apply ih)

/-- Read in a chart `κ'` at `y`, the perturbations converge to the identity in `C¹` at `κ' y`. Near
a point outside `L` they are the identity; near a point of the source of `κ` they are `ψ m`
composed with the transition maps between `κ'` and `κ`. -/
private theorem tendstoCOneAt_chart (hP : IsChartPerturbationSeq κ L Φ ψ) (hn : 1 ≤ n)
    (κ' : PartialDiffeomorph I 𝓘(ℝ, E) M E n) {y : M} (hy : y ∈ κ'.source) :
    TendstoCOneAt (fun m ↦ κ' ∘ Φ m ∘ κ'.symm) id (κ' y) := by
  have hκ'y : κ' y ∈ κ'.target := κ'.map_source hy
  have hopen {S : Set M} (hS : IsOpen S) : IsOpen (κ'.target ∩ κ'.symm ⁻¹' S) :=
    κ'.symm.contMDiffOn.continuousOn.isOpen_inter_preimage κ'.open_target hS
  by_cases hyκ : y ∈ κ.source
  · -- Near `y` the perturbations are `ψ m` composed with the transition maps.
    have hT₁y : (κ ∘ κ'.symm) (κ' y) = κ y := by rw [comp_apply, κ'.symm_apply_apply hy]
    have hT₂ : ContDiffAt ℝ 1 (κ' ∘ κ.symm) (id ((κ ∘ κ'.symm) (κ' y))) := by
      rw [id, hT₁y]
      exact contDiffAt_comp_symm hn κ κ' contMDiffAt_id hyκ hy
    have hin := TendstoCOneAt.comp (f := κ ∘ κ'.symm) (z := κ' y) (hP.tendsto _)
      (tendstoCOneAt_const (contDiffAt_comp_symm hn κ' κ contMDiffAt_id hy hyκ))
    refine (TendstoCOneAt.comp (f := id ∘ (κ ∘ κ'.symm)) (z := κ' y) (tendstoCOneAt_const hT₂)
      hin).congr_of_eqOn
      ((hopen κ.open_source).mem_nhds ⟨hκ'y, by rwa [mem_preimage, κ'.symm_apply_apply hy]⟩)
      (fun m w hw ↦ ?_) (fun w hw ↦ ?_)
    · simp only [comp_apply]
      rw [hP.eq_symm m _ hw.2]
    · simp only [comp_apply, id_eq]
      rw [κ.symm_apply_apply hw.2, κ'.apply_symm_apply hw.1]
  · -- Near `y`, outside `L`, the perturbations are the identity.
    have hyL : κ'.symm (κ' y) ∈ Lᶜ := by
      rw [κ'.symm_apply_apply hy]
      exact fun h ↦ hyκ (hP.subset_source h)
    refine (tendstoCOneAt_const contDiffAt_id).congr_of_eqOn
      ((hopen hP.isClosed.isOpen_compl).mem_nhds ⟨hκ'y, hyL⟩) (fun m w hw ↦ ?_) fun _ _ ↦ rfl
    simp only [comp_apply, id_eq]
    rw [hP.eq_self m _ hw.2, κ'.apply_symm_apply hw.1]

variable [IsManifold I n M] [BoundarylessManifold I M]

/-- Every point of a boundaryless manifold lies in the source of its extended chart, regarded as a
partial diffeomorphism. -/
private theorem mem_source (y : M) : y ∈ (extChartPartialDiffeomorph I n y).source :=
  (mem_extChartPartialDiffeomorph_source I n y).2 BoundarylessManifold.isInteriorPoint

/-- The inductive step of `IsChartPerturbationSeq.tendstoCOneAt_iterate_comp`: from the `j`-th
iterates to the `(j + 1)`-th, through the chart at `g^[j] x`. -/
private theorem tendstoCOneAt_iterate_comp_succ (hP : IsChartPerturbationSeq κ L Φ ψ)
    (hn : 1 ≤ n) {g : M → M} (hg : ContMDiff I I 1 g) (x : M) (j : ℕ)
    (ih : TendstoCOneAt
      (fun m ↦ extChartPartialDiffeomorph I n (g^[j] x) ∘ (g ∘ Φ m)^[j] ∘
        (extChartPartialDiffeomorph I n x).symm)
      (extChartPartialDiffeomorph I n (g^[j] x) ∘ g^[j] ∘ (extChartPartialDiffeomorph I n x).symm)
      (extChartPartialDiffeomorph I n x x)) :
    TendstoCOneAt
      (fun m ↦ extChartPartialDiffeomorph I n (g^[j + 1] x) ∘ (g ∘ Φ m)^[j + 1] ∘
        (extChartPartialDiffeomorph I n x).symm)
      (extChartPartialDiffeomorph I n (g^[j + 1] x) ∘ g^[j + 1] ∘
        (extChartPartialDiffeomorph I n x).symm)
      (extChartPartialDiffeomorph I n x x) := by
  set c := extChartPartialDiffeomorph I n (M := M)
  set y := g^[j] x
  have hx : x ∈ (c x).source := mem_source x
  have hcx : c x x ∈ (c x).target := (c x).map_source hx
  have hy : y ∈ (c y).source := mem_source y
  have hgc := hg.continuous
  -- The fixed factor `c (g y) ∘ g ∘ (c y)⁻¹`, the perturbation factor and the `j`-th iterates.
  have hCx : (c y ∘ g^[j] ∘ (c x).symm) (c x x) = c y y := by
    rw [comp_apply, comp_apply, (c x).symm_apply_apply hx]
  have hA := contDiffAt_comp_symm hn (c y) (c (g^[j + 1] x)) (hg y) hy
    (by rw [iterate_succ_apply']; exact mem_source _)
  have hB := hP.tendstoCOneAt_chart hn (c y) hy
  rw [← hCx] at hB hA
  refine ((tendstoCOneAt_const hA).comp (hB.comp ih)).congr (fun u hu ↦ ?_) ?_
  · -- Near `u m` the orbit point and its perturbation both lie in the source of `c y`.
    have hp := hP.tendsto_iterate_comp hgc j (by
      simpa only [comp_def, (c x).symm_apply_apply hx] using
        ((c x).symm.continuousAt hcx).tendsto.comp hu)
    filter_upwards [hu.eventually ((c x).open_target.mem_nhds hcx),
      hp.eventually ((c y).open_source.mem_nhds hy),
      (hP.tendsto_apply hp).eventually ((c y).open_source.mem_nhds hy)] with m hum hpm hΦm
    have hcont : ContinuousAt (fun w ↦ (g ∘ Φ m)^[j] ((c x).symm w)) (u m) :=
      ((hgc.comp (hP.continuous m)).iterate j).continuousAt.comp ((c x).symm.continuousAt hum)
    filter_upwards [hcont.eventually ((c y).open_source.mem_nhds hpm),
      ((hP.continuous m).continuousAt.comp hcont).eventually
        ((c y).open_source.mem_nhds hΦm)] with w hw hw'
    replace hw : (g ∘ Φ m)^[j] ((c x).symm w) ∈ (c y).source := hw
    replace hw' : Φ m ((g ∘ Φ m)^[j] ((c x).symm w)) ∈ (c y).source := hw'
    simp only [comp_apply]
    rw [(c y).symm_apply_apply hw, (c y).symm_apply_apply hw', ← comp_apply (f := g) (g := Φ m),
      ← iterate_succ_apply' (g ∘ Φ m)]
  · have hy' : g^[j] ((c x).symm (c x x)) ∈ (c y).source := by
      rwa [(c x).symm_apply_apply hx]
    filter_upwards [((hgc.iterate j).continuousAt.comp ((c x).symm.continuousAt hcx)).eventually
      ((c y).open_source.mem_nhds hy')] with w hw
    replace hw : g^[j] ((c x).symm w) ∈ (c y).source := hw
    simp only [comp_apply]
    rw [(c y).symm_apply_apply hw, ← iterate_succ_apply' g]

/-- **The iterates in charts.** Read in the extended charts at `x` and at `g^[j] x`, the `j`-th
iterates of the perturbed maps `g ∘ Φ m` converge in `C¹` to that of `g` at the chart point of
`x`. -/
private theorem tendstoCOneAt_iterate_comp (hP : IsChartPerturbationSeq κ L Φ ψ) (hn : 1 ≤ n)
    {g : M → M} (hg : ContMDiff I I 1 g) (x : M) (j : ℕ) :
    TendstoCOneAt
      (fun m ↦ extChartPartialDiffeomorph I n (g^[j] x) ∘ (g ∘ Φ m)^[j] ∘
        (extChartPartialDiffeomorph I n x).symm)
      (extChartPartialDiffeomorph I n (g^[j] x) ∘ g^[j] ∘ (extChartPartialDiffeomorph I n x).symm)
      (extChartPartialDiffeomorph I n x x) := by
  induction j with
  | zero =>
    have hcx := (extChartPartialDiffeomorph I n x).map_source (mem_source x)
    refine (tendstoCOneAt_const contDiffAt_id).congr_of_eqOn
      ((extChartPartialDiffeomorph I n x).open_target.mem_nhds hcx) (fun m w hw ↦ ?_)
      fun w hw ↦ ?_ <;>
    simp only [iterate_zero, comp_apply, id_eq,
      (extChartPartialDiffeomorph I n x).apply_symm_apply hw]
  | succ j ih => exact hP.tendstoCOneAt_iterate_comp_succ hn hg x j ih

end IsChartPerturbationSeq

/-- **Nondegeneracy read in a chart, by determinants.** At a point `x` of the source of a partial
diffeomorphism `c` into the finite-dimensional model space, fixed by a map `G` continuous at `x`
whose expression `c ∘ G ∘ c⁻¹` is differentiable at `c x`, `x` is a nondegenerate fixed point of
`G` exactly when `det (1 - D(c ∘ G ∘ c⁻¹)(c x)) ≠ 0`. -/
private theorem isNondegenerateFixedPt_iff_det_ne_zero [FiniteDimensional ℝ E]
    (c : PartialDiffeomorph I 𝓘(ℝ, E) M E n) (hn : n ≠ 0) {G : M → M} {x : M}
    (hx : x ∈ c.source) (hG : ContinuousAt G x) (hGx : G x = x)
    (hd : DifferentiableAt ℝ (c ∘ G ∘ c.symm) (c x)) :
    IsNondegenerateFixedPt I G x ↔
      (ContinuousLinearMap.id ℝ E - fderiv ℝ (c ∘ G ∘ c.symm) (c x)).det ≠ 0 := by
  have hfix : IsFixedPt (c ∘ G ∘ c.symm) (c x) := by
    change c (G (c.symm (c x))) = c x
    rw [c.symm_apply_apply hx, hGx]
  rw [ContinuousLinearMap.det, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
    LinearMap.ker_eq_bot, ContinuousLinearMap.coe_coe,
    ← hd.hasFDerivAt.isNondegenerateFixedPt_iff_injective_id_sub hfix]
  refine ⟨fun h ↦ c.symm.isNondegenerateFixedPt_of_eventuallyEq_symm_comp hn (c.map_source hx)
    EventuallyEq.rfl (by rwa [c.symm_apply_apply hx]), fun h ↦
    c.isNondegenerateFixedPt_of_eventuallyEq_symm_comp hn hx ?_ h⟩
  filter_upwards [c.open_source.mem_nhds hx,
    hG.eventually (c.open_source.mem_nhds (hGx.symm ▸ hx))] with y hy hGy
  change G y = c.symm (c (G (c.symm (c y))))
  rw [c.symm_apply_apply hy, c.symm_apply_apply hGy]

/-- A sequence of counterexamples to persistence with closeness `ε m → 0`, with a convergent
subsequence of degenerate points, is a sequence of perturbations in the sense of
`IsChartPerturbationSeq`. -/
private theorem isChartPerturbationSeq_comp {L : Set M} (hL : IsClosed L)
    (hLκ : L ⊆ κ.source) {Φ : ℕ → M → M} {ψ : ℕ → V → V} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hε₁ : ∀ m, ε m < 1) (hΦc : ∀ m, Continuous (Φ m))
    (hΦL : ∀ m, ∀ x ∉ L, Φ m x = x) (hΦκ : ∀ m, ∀ x ∈ κ.source, Φ m x = κ.symm (ψ m (κ x)))
    (h₀ : ∀ m z, ‖ψ m z - z‖ ≤ ε m)
    (h₁ : ∀ m z, ‖fderiv ℝ (ψ m) z - ContinuousLinearMap.id ℝ V‖ ≤ ε m) :
    IsChartPerturbationSeq κ L Φ ψ where
  isClosed := hL
  subset_source := hLκ
  continuous := hΦc
  eq_self := hΦL
  eq_symm := hΦκ
  tendsto := by
    -- A derivative within `ε m < 1` of the identity is not the junk value `0`.
    refine tendstoCOneAt_id_of_norm_le hε (fun m z ↦ ?_) h₀ h₁
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact (differentiableAt_const (ψ m 0)).congr_of_eventuallyEq
        (.of_forall fun w ↦ congrArg (ψ m) (Subsingleton.elim w 0))
    · by_contra h
      have := h₁ m z
      rw [fderiv_zero_of_not_differentiableAt h, zero_sub, norm_neg,
        ContinuousLinearMap.norm_id] at this
      linarith [hε₁ m]

/-- The perturbation hypotheses with closeness `ε` imply those with any larger closeness. -/
private theorem eventually_of_exists {P : ℝ → Prop} (hP : ∀ ε ε', ε ≤ ε' → P ε' → P ε)
    (h : ∃ ε > 0, P ε) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  exact hP ε ε₀ hε.2 h

/-- The closeness `1 / (m + 1) / 2` of the counterexamples tends to zero and stays below one. -/
private theorem tendsto_closeness :
    Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) / 2) atTop (𝓝 0) := by
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)

private theorem closeness_lt_one (m : ℕ) : 1 / ((m : ℝ) + 1) / 2 < 1 := by
  rw [div_lt_one two_pos]
  exact (div_le_one (by positivity)).2 (by simp) |>.trans_lt one_lt_two

variable [IsManifold I n M] [BoundarylessManifold I M]

/-- **Nondegenerate periodic points persist under perturbations in a chart.** Let `g` be a `C¹`
map of a boundaryless manifold `M` modelled on a finite-dimensional real space, `K ⊆ M` compact
and `k` a period such that every point `x ∈ K` with `g^[k] x = x` is a nondegenerate fixed point of
`g^[k]`. Let `κ` be a partial diffeomorphism from `M` to a normed space `V`, such as a Darboux
chart, and `L` a closed subset of its source. For all small enough `ε > 0`, every continuous
`Φ : M → M` equal to the identity outside `L` and read through `κ` as a map `ψ` of `V` with
`‖ψ z - z‖ ≤ ε` and `‖Dψ(z) - 1‖ ≤ ε` for all `z` keeps the points of `K` of period `k`
nondegenerate: every `x ∈ K` with `(g ∘ Φ)^[k] x = x` is a nondegenerate fixed point of
`(g ∘ Φ)^[k]`. -/
theorem IsCompact.eventually_forall_isNondegenerateFixedPt_iterate_comp [FiniteDimensional ℝ E]
    [T2Space M] {K : Set M} (hK : IsCompact K) {g : M → M} (hg : ContMDiff I I 1 g) {k : ℕ}
    (hnd : ∀ x ∈ K, IsFixedPt g^[k] x → IsNondegenerateFixedPt I g^[k] x) (hn : 1 ≤ n)
    (κ : PartialDiffeomorph I 𝓘(ℝ, V) M V n) {L : Set M} (hL : IsClosed L)
    (hLκ : L ⊆ κ.source) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Φ : M → M) (ψ : V → V), Continuous Φ → (∀ x ∉ L, Φ x = x) →
      (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) → (∀ z, ‖ψ z - z‖ ≤ ε) →
      (∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ V‖ ≤ ε) →
      ∀ x ∈ K, IsFixedPt (g ∘ Φ)^[k] x → IsNondegenerateFixedPt I (g ∘ Φ)^[k] x := by
  refine eventually_of_exists (fun ε ε' hεε' h Φ ψ hΦc hΦL hΦκ h₀ h₁ ↦
    h Φ ψ hΦc hΦL hΦκ (fun z ↦ (h₀ z).trans hεε') fun z ↦ (h₁ z).trans hεε') ?_
  by_contra hcon
  push Not at hcon
  choose Φ ψ hΦc hΦL hΦκ h₀ h₁ x hxK hfix hdeg using
    fun m : ℕ ↦ hcon (1 / ((m : ℝ) + 1) / 2) (by positivity)
  have : FirstCountableTopology H := I.isClosedEmbedding.isInducing.firstCountableTopology
  have := ChartedSpace.firstCountableTopology (H := H) (X := M)
  obtain ⟨x₀, hx₀K, φ, hφ, hxφ⟩ := hK.tendsto_subseq hxK
  have hP := isChartPerturbationSeq_comp (Φ := fun m ↦ Φ (φ m)) (ψ := fun m ↦ ψ (φ m)) hL hLκ
    (tendsto_closeness.comp hφ.tendsto_atTop) (fun m ↦ closeness_lt_one _) (fun m ↦ hΦc _)
    (fun m ↦ hΦL _) (fun m ↦ hΦκ _) (fun m ↦ h₀ _) (fun m ↦ h₁ _)
  -- The limit `x₀` is a fixed point of `g^[k]`.
  have hfix₀ : g^[k] x₀ = x₀ := tendsto_nhds_unique
    (hP.tendsto_iterate_comp hg.continuous k hxφ) (hxφ.congr fun m ↦ (hfix (φ m)).symm)
  -- Read in the extended chart `c` at `x₀`, the iterates converge in `C¹`.
  set c := extChartPartialDiffeomorph I n x₀
  have hx₀ : x₀ ∈ c.source := IsChartPerturbationSeq.mem_source x₀
  have hT := hP.tendstoCOneAt_iterate_comp hn hg x₀ k
  rw [hfix₀] at hT
  set u : ℕ → E := fun m ↦ c (x (φ m))
  have hu : Tendsto u atTop (𝓝 (c x₀)) :=
    (c.continuousAt hx₀).tendsto.comp hxφ
  obtain ⟨hd, -, hD⟩ := hT.2 u hu
  have hdet := ((ContinuousLinearMap.continuous_det (E := E)).tendsto _).comp
    ((tendsto_const_nhds (x := ContinuousLinearMap.id ℝ E)).sub hD)
  -- Along the sequence `det (1 - D)` vanishes, since the points `x (φ m)` are degenerate.
  have hzero : ∀ᶠ m in atTop, (ContinuousLinearMap.id ℝ E -
      fderiv ℝ (c ∘ (g ∘ Φ (φ m))^[k] ∘ c.symm) (u m)).det = 0 := by
    filter_upwards [hd, hxφ.eventually (c.open_source.mem_nhds hx₀)] with m hdm hxm
    exact not_not.1 fun h ↦ hdeg (φ m) ((isNondegenerateFixedPt_iff_det_ne_zero c
      (by positivity) hxm ((hg.continuous.comp (hΦc _)).iterate k).continuousAt (hfix (φ m))
      hdm).2 h)
  -- In the limit `det (1 - D) = 0` at `x₀`, against its nondegeneracy.
  exact (isNondegenerateFixedPt_iff_det_ne_zero c (by positivity) hx₀
    (hg.continuous.iterate k).continuousAt hfix₀ hT.1).1 (hnd x₀ hx₀K hfix₀)
    (tendsto_nhds_unique hdet (tendsto_const_nhds.congr' (hzero.mono fun m h ↦ h.symm)))

omit [IsManifold I n M] [BoundarylessManifold I M] in
/-- **Absence of periodic points persists under perturbations in a chart.** Let `g` be a
continuous map of a boundaryless manifold `M`, `K ⊆ M` compact and `k` a period such that no point
of `K` is fixed by `g^[k]`. Let `κ` be a partial diffeomorphism from `M` to a normed space `V` and
`L` a closed subset of its source. For all small enough `ε > 0`, no continuous `Φ : M → M` equal
to the identity outside `L` and read through `κ` as a map `ψ` of `V` with `‖ψ z - z‖ ≤ ε` and
`‖Dψ(z) - 1‖ ≤ ε` for all `z` creates a point of `K` fixed by `(g ∘ Φ)^[k]`. -/
theorem IsCompact.eventually_forall_not_isFixedPt_iterate_comp [T2Space M] {K : Set M}
    (hK : IsCompact K) {g : M → M} (hg : Continuous g) {k : ℕ}
    (hK₀ : ∀ x ∈ K, ¬IsFixedPt g^[k] x) (κ : PartialDiffeomorph I 𝓘(ℝ, V) M V n) {L : Set M}
    (hL : IsClosed L) (hLκ : L ⊆ κ.source) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Φ : M → M) (ψ : V → V), Continuous Φ → (∀ x ∉ L, Φ x = x) →
      (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) → (∀ z, ‖ψ z - z‖ ≤ ε) →
      (∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ V‖ ≤ ε) →
      ∀ x ∈ K, ¬IsFixedPt (g ∘ Φ)^[k] x := by
  refine eventually_of_exists (fun ε ε' hεε' h Φ ψ hΦc hΦL hΦκ h₀ h₁ ↦
    h Φ ψ hΦc hΦL hΦκ (fun z ↦ (h₀ z).trans hεε') fun z ↦ (h₁ z).trans hεε') ?_
  by_contra hcon
  push Not at hcon
  choose Φ ψ hΦc hΦL hΦκ h₀ h₁ x hxK hfix using
    fun m : ℕ ↦ hcon (1 / ((m : ℝ) + 1) / 2) (by positivity)
  have : FirstCountableTopology H := I.isClosedEmbedding.isInducing.firstCountableTopology
  have := ChartedSpace.firstCountableTopology (H := H) (X := M)
  obtain ⟨x₀, hx₀K, φ, hφ, hxφ⟩ := hK.tendsto_subseq hxK
  have hP := isChartPerturbationSeq_comp (Φ := fun m ↦ Φ (φ m)) (ψ := fun m ↦ ψ (φ m)) hL hLκ
    (tendsto_closeness.comp hφ.tendsto_atTop) (fun m ↦ closeness_lt_one _) (fun m ↦ hΦc _)
    (fun m ↦ hΦL _) (fun m ↦ hΦκ _) (fun m ↦ h₀ _) (fun m ↦ h₁ _)
  exact hK₀ x₀ hx₀K (tendsto_nhds_unique (hP.tendsto_iterate_comp hg k hxφ)
    (hxφ.congr fun m ↦ (hfix (φ m)).symm))

end Chart

end TauCeti
