/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.Hom.AlongMap

/-!
# Regularity of a map through its tangent map

Let `f : M → N` be a map between manifolds, `M` modelled on a finite-dimensional space. Mathlib
shows that the tangent map `Tf : TM → TN` of a `C^m` map is `C^n` when `n + 1 ≤ m`
(`ContMDiff.contMDiff_tangentMap`). This file proves the converse: a differentiable map whose
tangent map is `C^n` is `C^(n + 1)`. So `f` is `C^(n + 1)` exactly when it is differentiable and
`Tf` is `C^n`. For maps between normed spaces this is Mathlib's `contDiff_succ_iff_fderiv_apply`.

Finite-dimensionality of the model of `M` is used to pass from the regularity of
`(x, v) ↦ df_x v`, which is what the tangent map records, to that of `x ↦ df_x` for the operator
norm.

## Main results

* `TauCeti.contMDiffAt_succ_of_contMDiffAt_tangentMap`: the converse at a point.
* `TauCeti.contMDiff_succ_iff_contMDiff_tangentMap`: the characterization of `C^(n + 1)` maps.
* `TauCeti.continuousOn_chartTangentHom`: more generally, for a family `Df` of linear maps
  along `f`, continuity of `(x, v) ↦ (f x, Df x v)` gives continuity of the chart expression of
  `Df` for the operator norm.
* `TauCeti.contMDiff_succ_of_forall_hasMFDerivAt`: the solutions `f` of a total differential
  equation `df_x = Ψ x (f x)` with `C^n` right-hand side are `C^(n + 1)`.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {f : M → N} {x : M} {n : ℕ∞ω}

/-- **Regularity through the tangent map, at a point.** If `f` is differentiable near `x` and its
tangent map is `C^n` at every tangent vector at `x`, then `f` is `C^(n + 1)` at `x`. -/
theorem contMDiffAt_succ_of_contMDiffAt_tangentMap
    [IsManifold I (n + 1) M] [IsManifold J (n + 1) N]
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt I J f y)
    (hT : ∀ v : TangentSpace I x, ContMDiffAt I.tangent J.tangent n (tangentMap I J f) ⟨x, v⟩) :
    ContMDiffAt I J (n + 1) f x := by
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle n E' (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  -- The base point of the tangent map along the zero section is `f`.
  have hbase : ContMDiffAt I J n f x :=
    (contMDiff_proj (TangentSpace J) _).comp x ((hT 0).comp x
      (contMDiff_zeroSection 𝕜 (TangentSpace I : M → Type _) x))
  -- At smooth and analytic orders adding one leaves the order unchanged.
  by_cases hn : n = ∞ ∨ n = ω
  · rcases hn with rfl | rfl <;> exact hbase
  have hc := hf.self_of_nhds.continuousAt
  refine contMDiffAt_iff.2 ⟨hc, ?_⟩
  have hsymm : Tendsto (extChartAt I x).symm (𝓝[range I] extChartAt I x x) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range x).le
  -- The differentials of `f` in tangent coordinates are `C^n` at `x` as operators.
  have hcoord : ContMDiffAt I 𝓘(𝕜, E →L[𝕜] E') n
      (inTangentCoordinates I J id f (fun y ↦ mfderiv I J f y) x) x :=
    contMDiffAt_inCoordinates_of_forall_contMDiffAt (mem_baseSet_trivializationAt E _ x)
      (mem_baseSet_trivializationAt E' _ (f x)) hT
  have hD : ContDiffWithinAt 𝕜 n
      (inTangentCoordinates I J id f (fun y ↦ mfderiv I J f y) x ∘ (extChartAt I x).symm)
      (range I) (extChartAt I x x) := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] using
      (contMDiffAt_iff.1 hcoord).2
  have hmem : extChartAt I x x ∈ range I := mem_range_self _
  rw [contDiffWithinAt_succ_iff_hasFDerivWithinAt' (mt Or.inl hn), insert_eq_of_mem hmem]
  have hsrc : f ⁻¹' (chartAt H' (f x)).source ∈ 𝓝 x :=
    hc ((chartAt H' (f x)).open_source.mem_nhds (mem_chart_source H' (f x)))
  have hev : ∀ᶠ y in 𝓝[range I] (extChartAt I x x),
      MDifferentiableAt I J f ((extChartAt I x).symm y) ∧
        f ((extChartAt I x).symm y) ∈ (chartAt H' (f x)).source :=
    hsymm.eventually (hf.and hsrc)
  refine ⟨_, inter_mem (extChartAt_target_mem_nhdsWithin (I := I) x) hev,
    fun y hy ↦ extChartAt_target_subset_range x hy.1, fun h ↦ (hn (.inr h)).elim, _, ?_, hD⟩
  rintro y ⟨hyt, hy⟩
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ (extChartAt I x).source, extChartAt I x z = y :=
    ⟨_, (extChartAt I x).map_target hyt, (extChartAt I x).right_inv hyt⟩
  have hleft := (extChartAt I x).left_inv hz
  rw [mem_ofPred_eq, hleft] at hy
  rw [Function.comp_apply, hleft]
  exact hy.1.hasFDerivWithinAt_writtenInExtChartAt_inTangentCoordinates
    (by rwa [extChartAt_source] at hz) hy.2

/-- **Regularity through the tangent map.** A map from a manifold with finite-dimensional model is
`C^(n + 1)` exactly when it is differentiable and its tangent map is `C^n`. -/
theorem contMDiff_succ_iff_contMDiff_tangentMap [IsManifold I (n + 1) M] [IsManifold J (n + 1) N] :
    ContMDiff I J (n + 1) f ↔
      MDifferentiable I J f ∧ ContMDiff I.tangent J.tangent n (tangentMap I J f) :=
  ⟨fun hf ↦ ⟨hf.mdifferentiable (by simp), hf.contMDiff_tangentMap le_rfl⟩, fun hf x ↦
    contMDiffAt_succ_of_contMDiffAt_tangentMap (.of_forall hf.1) fun v ↦ hf.2 _⟩

/-! ### Chart expressions of families of tangent-space homomorphisms -/

/-- **Continuity in charts of a family of tangent-space homomorphisms.** Let
`Df x : T_x M →L[𝕜] T_(f x) N` be a family of linear maps along `f : M → N`. If
`(x, v) ↦ (f x, Df x v)` is a continuous map `TM → TN`, then the chart expression of `Df` in the
preferred charts at `x` and `f x` is continuous, for the operator norm, at the points of the target
of the chart at `x` which `f` maps into the source of the chart at `f x`. -/
theorem continuousOn_chartTangentHom {Df : (y : M) → TangentSpace I y →L[𝕜] TangentSpace J (f y)}
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, Df v.proj v.snd⟩ : TangentBundle J N))
    (x : M) :
    ContinuousOn (chartTangentHom I J (chartAt H x) (chartAt H' (f x)) f Df)
      ((extChartAt I x).target ∩
        (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source)) := by
  have : IsManifold I (0 + 1) M := by simpa using ‹IsManifold I 1 M›
  have : IsManifold J (0 + 1) N := by simpa using ‹IsManifold J 1 N›
  have : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 0 E' (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  set s := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source)
  -- Points of `s` come from the source of the chart at `x`, and `f` maps them into the source of
  -- the chart at `f x`.
  have hmem : ∀ z ∈ s, (extChartAt I x).symm z ∈ (chartAt H x).source ∧
      f ((extChartAt I x).symm z) ∈ (chartAt H' (f x)).source := fun z ⟨hzt, hzf⟩ ↦ by
    rw [mem_preimage, mem_preimage, extChartAt_source] at hzf
    exact ⟨extChartAt_source (I := I) x ▸ (extChartAt I x).map_target hzt, hzf⟩
  intro y hy
  obtain ⟨hys, hyf⟩ := hmem y hy
  have hcoord : ContinuousAt (fun z ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E'
      (TangentSpace J) x z (f x) (f z) (Df z)) ((extChartAt I x).symm y) :=
    (contMDiffAt_inCoordinates_of_forall_contMDiffAt (IB := I) (IB' := J) (n := 0) hys hyf
      fun v ↦ (contMDiff_zero_iff.2 hD) _).continuousAt
  -- On `s`, the chart expression of `Df` is its expression in tangent coordinates.
  have heq : EqOn (chartTangentHom I J (chartAt H x) (chartAt H' (f x)) f Df)
      ((fun z ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace J)
        x z (f x) (f z) (Df z)) ∘ (extChartAt I x).symm) s := fun z hz ↦ by
    simpa only [(extChartAt I x).right_inv hz.1, Function.comp_apply] using
      chartTangentHom_chartAt_eq_inCoordinates (J := I) (I := J) Df (hmem z hz).1 (hmem z hz).2
  exact (hcoord.comp_continuousWithinAt ((continuousOn_extChartAt_symm x y hy.1).mono
    inter_subset_left)).congr heq (heq hy)

/-! ### Total differential equations -/

section TotalDifferentialEquation

variable {Ψ : ∀ (x : M) (y : N), TangentSpace I x →L[𝕜] TangentSpace J y}

/-- **Regularity of total differential equations.** Let `Ψ x y : T_x M →L[𝕜] T_y N` be a family of
linear maps which is `C^n` in all variables, in the sense that `((x, v), y) ↦ (y, Ψ x y v)` is a
`C^n` map `TM × N → TN`. Then every solution `f : M → N` of `df_x = Ψ x (f x)` is `C^(n + 1)`. For
open subsets of normed spaces this is `TauCeti.contDiffOn_succ_of_hasFDerivWithinAt_comp`. -/
theorem contMDiff_succ_of_forall_hasMFDerivAt {n : ℕ∞} [IsManifold I (n + 1) M]
    [IsManifold J (n + 1) N]
    (hΨ : ContMDiff (I.tangent.prod J) J.tangent n
      (fun p : TangentBundle I M × N ↦ (⟨p.2, Ψ p.1.proj p.2 p.1.snd⟩ : TangentBundle J N)))
    (hf : ∀ x, HasMFDerivAt I J f x (Ψ x (f x))) : ContMDiff I J (n + 1) f := by
  have hd : MDifferentiable I J f := fun x ↦ (hf x).mdifferentiableAt
  -- The equation expresses the tangent map of `f` through `f`, so regularity of `f` up to order
  -- `n` passes to its tangent map.
  have hT (m : ℕ∞ω) (hm : m ≤ n) [IsManifold I (m + 1) M] (h : ContMDiff I J m f) :
      ContMDiff I.tangent J.tangent m (tangentMap I J f) := by
    have hπ : ContMDiff I.tangent I m (TotalSpace.proj : TangentBundle I M → M) :=
      contMDiff_proj (TangentSpace I)
    refine ((hΨ.of_le hm).comp (contMDiff_id.prodMk (h.comp hπ))).congr fun v ↦ ?_
    simp only [tangentMap, Function.comp_apply, id, (hf v.proj).mfderiv]
  have key (k : ℕ) (hk : (k : ℕ∞) ≤ n) : ContMDiff I J k f := by
    induction k with
    | zero => exact contMDiff_zero_iff.2 hd.continuous
    | succ k ih =>
      have hkn : (k : ℕ∞) ≤ n := le_trans (mod_cast k.le_succ) hk
      have hle : ((k : ℕ∞ω) + 1) ≤ n + 1 := by gcongr; exact_mod_cast hkn
      have : IsManifold I ((k : ℕ∞ω) + 1) M := .of_le hle
      have : IsManifold J ((k : ℕ∞ω) + 1) N := .of_le hle
      exact_mod_cast contMDiff_succ_iff_contMDiff_tangentMap.2
        ⟨hd, hT k (mod_cast hkn) (ih hkn)⟩
  have hn : ContMDiff I J n f := by
    induction n using ENat.recTopCoe with
    | top => exact contMDiff_infty.2 fun k ↦ key k le_top
    | coe n => exact_mod_cast key n le_rfl
  exact contMDiff_succ_iff_contMDiff_tangentMap.2 ⟨hd, hT n le_rfl hn⟩

end TotalDifferentialEquation

end TauCeti
