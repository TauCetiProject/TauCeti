/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The derivative along the interval factor of `[a, b] × N`

Let `N` be a manifold and `g` a vector-valued `C^n` function on the product `[a, b] × N` of a
closed interval with `N`. Differentiating `g` along the tangent vector `(1, 0)`, where `1` is the
unit tangent vector of the interval, gives its partial derivative `∂ₜ g` in the interval direction,
one-sided at the two ends of the interval. For `m + 1 ≤ n`:

* `∂ₜ g` is a `C^m` function (`ContMDiff.mvfderiv_apply_one_zero_Icc`), being the derivative of
  `g` along the smooth vector field `(1, 0)`;
* `g ↦ ∂ₜ g` is a continuous linear map `C^n → C^m` for the weak Whitney topologies
  (`ContMDiffMap.derivIcc`).

On the rectangle `[a, b] × [c, d]` this is the horizontal derivative `∂ₓ`, which pushes the
horizontal unit field forward along diffeomorphisms of the rectangle
(`Diffeomorph.horizontalPushforward`, in `TauCeti.Geometry.Diffeomorphism.Rectangle.Pushforward`).

Continuity is read in the preferred charts of `[a, b] × N`, the products of a chart of the
interval with a chart of `N`, since the weak Whitney topology is tested on coordinate derivatives.
The interval charts are the translation `x ↦ x - a` and, near the right end, the reflection
`x ↦ b - x`, so the unit tangent vector has coordinate `+1` or `-1`, the sign of the chart
(`TauCeti.mvfderiv_extChartAt_Icc_one`). Hence `∂ₜ g` is the derivative of the coordinate
expression of `g` in the direction `(±1, 0)`
(`TauCeti.mvfderiv_apply_one_zero_eq_fderivWithin_extChartAt_Icc`), and the `k`-th coordinate
derivative of `∂ₜ g` is the `(k + 1)`-th coordinate derivative of `g` with that direction inserted
as its last argument (`ContMDiffMap.chartIteratedFDeriv_derivIcc`).

## References

* M. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 2, §1 (the weak topology on spaces of `C^r` maps).
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {a b : ℝ} [Fact (a < b)]

/-- The preferred chart of `[a, b]` at `α` sends the unit tangent vector `1` at any point `x` to
the sign of the chart times the unit vector: `+1` for the translation chart and `-1` for the
reflection chart at the right end. -/
theorem mvfderiv_extChartAt_Icc_one (α x : Icc a b) :
    mvfderiv (𝓡∂ 1) (extChartAt (𝓡∂ 1) α) x 1 =
      (if (α : ℝ) < b then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hcoord (r : ℝ) : WithLp.toLp 2 (fun _ : Fin 1 ↦ r) = r • e := by
    ext i
    fin_cases i
    simp [e]
  -- The chart is an affine function of the real coordinate, by `extChartAt_Icc_apply`.
  have hchart : (extChartAt (𝓡∂ 1) α : Icc a b → EuclideanSpace ℝ (Fin 1)) =
      (fun r : ℝ ↦ if (α : ℝ) < b then (r - a) • e else (b - r) • e) ∘ Subtype.val := by
    funext y
    rw [extChartAt_Icc_apply]
    split_ifs <;> simp [hcoord]
  rw [hchart]
  apply HasDerivAt.mvfderiv_comp_subtypeVal_Icc_one
  split_ifs
  · simpa using ((hasDerivAt_id (x : ℝ)).sub_const a).smul_const e
  · simpa using ((hasDerivAt_id (x : ℝ)).const_sub b).smul_const e

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : WithTop ℕ∞}

section Chart

variable [IsManifold J 1 N]

/-- The preferred chart of `[a, b] × N` at `x₀` sends the interval direction `(1, 0)` at a point of
its source to `(±1, 0)`, with the sign of the interval chart. -/
private theorem mvfderiv_extChartAt_prod_Icc (x₀ q : Icc a b × N)
    (hq : q ∈ (extChartAt ((𝓡∂ 1).prod J) x₀).source) :
    mvfderiv ((𝓡∂ 1).prod J) (extChartAt ((𝓡∂ 1).prod J) x₀) q
        ((1 : TangentSpace (𝓡∂ 1) q.1), (0 : TangentSpace J q.2)) =
      ((if (x₀.1 : ℝ) < b then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        0) := by
  have hd : MDifferentiableAt ((𝓡∂ 1).prod J) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × E)
      (extChartAt ((𝓡∂ 1).prod J) x₀) q :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := (𝓡∂ 1).prod J)])
  rw [extChartAt_source, prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source] at hq
  have h1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (extChartAt (𝓡∂ 1) x₀.1) q.1 :=
    mdifferentiableAt_extChartAt hq.1
  have h2 : MDifferentiableAt J 𝓘(ℝ, E) (extChartAt J x₀.2) q.2 :=
    mdifferentiableAt_extChartAt hq.2
  have hfst : Prod.fst ∘ extChartAt ((𝓡∂ 1).prod J) x₀ = extChartAt (𝓡∂ 1) x₀.1 ∘ Prod.fst := by
    funext p
    simp
  have hsnd : Prod.snd ∘ extChartAt ((𝓡∂ 1).prod J) x₀ = extChartAt J x₀.2 ∘ Prod.snd := by
    funext p
    simp
  set v : TangentSpace ((𝓡∂ 1).prod J) q :=
    ((1 : TangentSpace (𝓡∂ 1) q.1), (0 : TangentSpace J q.2))
  refine Prod.ext ?_ ?_
  · have h := mvfderiv_comp_apply_of_differentiableAt (φ := Prod.fst)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) E).differentiableAt hd v
    rw [hfst, mvfderiv_comp_apply q h1 mdifferentiableAt_fst, mfderiv_fst, fderiv_fst] at h
    -- The first component of `v` is `1`, by definition of `v`.
    exact h.symm.trans (mvfderiv_extChartAt_Icc_one x₀.1 q.1)
  · have h := mvfderiv_comp_apply_of_differentiableAt (φ := Prod.snd)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) E).differentiableAt hd v
    rw [hsnd, mvfderiv_comp_apply q h2 mdifferentiableAt_snd, mfderiv_snd, fderiv_snd] at h
    -- The second component of `v` is `0`, by definition of `v`.
    exact h.symm.trans (map_zero (mvfderiv J (extChartAt J x₀.2) q.2))

/-- The interval derivative at the point `φ⁻¹ z` of the chart target, for the preferred chart `φ`
of `[a, b] × N` at `x₀`, is the derivative within the model range of the coordinate expression in
the direction `(±1, 0)`. -/
private theorem mvfderiv_extChartAt_symm_eq_fderivWithin_Icc (x₀ : Icc a b × N)
    {g : Icc a b × N → F} {z : EuclideanSpace ℝ (Fin 1) × E}
    (hz : z ∈ (extChartAt ((𝓡∂ 1).prod J) x₀).target)
    (hg : MDifferentiableAt ((𝓡∂ 1).prod J) 𝓘(ℝ, F) g
      ((extChartAt ((𝓡∂ 1).prod J) x₀).symm z)) :
    mvfderiv ((𝓡∂ 1).prod J) g ((extChartAt ((𝓡∂ 1).prod J) x₀).symm z)
        ((1 : TangentSpace (𝓡∂ 1) ((extChartAt ((𝓡∂ 1).prod J) x₀).symm z).1),
          (0 : TangentSpace J ((extChartAt ((𝓡∂ 1).prod J) x₀).symm z).2)) =
      fderivWithin ℝ (g ∘ (extChartAt ((𝓡∂ 1).prod J) x₀).symm) (range ((𝓡∂ 1).prod J)) z
        ((if (x₀.1 : ℝ) < b then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
          0) := by
  set φ := extChartAt ((𝓡∂ 1).prod J) x₀
  set w : EuclideanSpace ℝ (Fin 1) × E :=
    ((if (x₀.1 : ℝ) < b then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0)
  set q := φ.symm z
  have hq : q ∈ φ.source := φ.map_target hz
  -- The derivative of the inverse chart at `z` inverts that of the chart at `q`, which sends the
  -- interval direction to `w`.
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := (𝓡∂ 1).prod J) hq
  rw [φ.right_inv hz] at hinv
  have hD : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × E) ((𝓡∂ 1).prod J) φ.symm
      (range ((𝓡∂ 1).prod J)) z w =
        ((1 : TangentSpace (𝓡∂ 1) q.1), (0 : TangentSpace J q.2)) := by
    rw [show w = _ from (mvfderiv_extChartAt_prod_Icc x₀ q hq).symm]
    exact congrArg (fun L ↦ L ((1 : TangentSpace (𝓡∂ 1) q.1), (0 : TangentSpace J q.2))) hinv
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × E) (range ((𝓡∂ 1).prod J)) z :=
    (((𝓡∂ 1).prod J).uniqueDiffOn z (extChartAt_target_subset_range x₀ hz)).uniqueMDiffWithinAt
  have hcomp := mvfderivWithin_comp (u := univ) z hg.mdifferentiableWithinAt
    (mdifferentiableWithinAt_extChartAt_symm hz) (fun _ _ ↦ mem_univ _) hU
  rw [mvfderivWithin_univ, mvfderivWithin_eq_fderivWithin] at hcomp
  calc mvfderiv ((𝓡∂ 1).prod J) g q ((1 : TangentSpace (𝓡∂ 1) q.1), (0 : TangentSpace J q.2))
      = mvfderiv ((𝓡∂ 1).prod J) g q (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × E)
          ((𝓡∂ 1).prod J) φ.symm (range ((𝓡∂ 1).prod J)) z w) := by
        -- The two sides differ only in how the pair `(1, 0)` is typed.
        rw [hD]
        rfl
    _ = _ := (DFunLike.congr_fun hcomp w).symm

/-- **The interval derivative in a chart.** In the preferred chart `φ` of `[a, b] × N` at `x₀`,
the derivative of a `C¹` function `g` along the interval direction `(1, 0)` at a point `p` of the
chart source is the derivative of the coordinate expression `g ∘ φ⁻¹` within the chart target in
the direction `(±1, 0)`, with the sign of the interval chart. -/
theorem mvfderiv_apply_one_zero_eq_fderivWithin_extChartAt_Icc (x₀ : Icc a b × N)
    {g : Icc a b × N → F} (hg : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, F) 1 g) {p : Icc a b × N}
    (hp : p ∈ (extChartAt ((𝓡∂ 1).prod J) x₀).source) :
    mvfderiv ((𝓡∂ 1).prod J) g p ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace J p.2)) =
      fderivWithin ℝ (g ∘ (extChartAt ((𝓡∂ 1).prod J) x₀).symm)
        (extChartAt ((𝓡∂ 1).prod J) x₀).target (extChartAt ((𝓡∂ 1).prod J) x₀ p)
        ((if (x₀.1 : ℝ) < b then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
          0) := by
  -- Write `p` as the inverse chart of a point `z` of the chart target.
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ (extChartAt ((𝓡∂ 1).prod J) x₀).target,
      (extChartAt ((𝓡∂ 1).prod J) x₀).symm z = p :=
    ⟨_, (extChartAt _ x₀).map_source hp, (extChartAt _ x₀).left_inv hp⟩
  rw [(extChartAt ((𝓡∂ 1).prod J) x₀).right_inv hz,
    mvfderiv_extChartAt_symm_eq_fderivWithin_Icc x₀ hz (hg.mdifferentiableAt one_ne_zero)]
  have hG : ContDiffOn ℝ 1 (g ∘ (extChartAt ((𝓡∂ 1).prod J) x₀).symm)
      (extChartAt ((𝓡∂ 1).prod J) x₀).target :=
    (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  rw [fderivWithin_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem hz)
    (((𝓡∂ 1).prod J).uniqueDiffOn z (extChartAt_target_subset_range x₀ hz))
    ((hG z hz).differentiableWithinAt one_ne_zero)]

end Chart

/-- **The interval derivative of a `C^n` function is `C^m`** for `m + 1 ≤ n`: on `[a, b] × N`, the
derivative of `g` along the interval direction `(1, 0)` is a `C^m` function, including at the ends
of the interval. -/
theorem _root_.ContMDiff.mvfderiv_apply_one_zero_Icc [IsManifold J n N] {g : Icc a b × N → F}
    (hg : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, F) n g) (hmn : m + 1 ≤ n) :
    ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, F) m fun p ↦
      mvfderiv ((𝓡∂ 1).prod J) g p ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace J p.2)) := by
  have : IsManifold J 1 N := IsManifold.of_le (le_trans le_add_self hmn)
  -- The field `(1, 0)` is a smooth section of the tangent bundle of the product.
  have hlift : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J).tangent m
      (fun p : Icc a b × N ↦
        (equivTangentBundleProd (𝓡∂ 1) (Icc a b) J N).symm (⟨p.1, 1⟩, ⟨p.2, 0⟩)) :=
    contMDiff_equivTangentBundleProd_symm.comp ((contMDiff_one_tangentSpace_Icc.comp
      contMDiff_fst).prodMk (contMDiff_tangentBundle_mk_zero contMDiff_snd))
  exact (hg.contMDiff_mvfderiv_apply hmn).comp hlift

end TauCeti

namespace ContMDiffMap

open TauCeti

variable {a b : ℝ} [Fact (a < b)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : WithTop ℕ∞}
  [IsManifold J n N] [IsManifold J m N]

/-- The `k`-th chart derivative of a function `d` which is the interval derivative of `g` is the
`(k + 1)`-th chart derivative of `g` with the coordinate direction `(±1, 0)` of the interval
inserted as last argument. -/
private theorem chartIteratedFDeriv_eq_snoc (hmn : m + 1 ≤ n)
    {g : C^n⟮(𝓡∂ 1).prod J, Icc a b × N; 𝓘(ℝ, F), F⟯}
    {d : C^m⟮(𝓡∂ 1).prod J, Icc a b × N; 𝓘(ℝ, F), F⟯}
    (hd : ∀ p, d p = mvfderiv ((𝓡∂ 1).prod J) g p
      ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace J p.2)))
    (x₀ : Icc a b × N) (k : ℕ) (hk : k ≤ m) (hk' : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ n)
    (z : (extChartAt ((𝓡∂ 1).prod J) x₀).target) (v : Fin k → EuclideanSpace ℝ (Fin 1) × E) :
    chartIteratedFDeriv d x₀ k hk z v =
      chartIteratedFDeriv g x₀ (k + 1) hk' z (Fin.snoc v
        ((if (x₀.1 : ℝ) < b then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
          0)) := by
  have h1n : (1 : WithTop ℕ∞) ≤ n := le_trans le_add_self hmn
  have : IsManifold J 1 N := IsManifold.of_le h1n
  rw [chartIteratedFDeriv_self_target_apply, chartIteratedFDeriv_self_target_apply]
  obtain ⟨z, hz⟩ := z
  set φ := extChartAt ((𝓡∂ 1).prod J) x₀
  set w : EuclideanSpace ℝ (Fin 1) × E :=
    ((if (x₀.1 : ℝ) < b then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0)
  have hT := uniqueDiffOn_extChartAt_target (I := (𝓡∂ 1).prod J) x₀
  have hG : ContDiffOn ℝ n (g ∘ φ.symm) φ.target :=
    (g.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  -- On the chart target, `d` read in the chart is the derivative of `g` read in the chart,
  -- applied to `w`.
  have heq : EqOn (d ∘ φ.symm)
      ((ContinuousLinearMap.apply ℝ F w) ∘ fderivWithin ℝ (g ∘ φ.symm) φ.target) φ.target :=
    fun u hu ↦ by
      have h := mvfderiv_apply_one_zero_eq_fderivWithin_extChartAt_Icc x₀
        (g.contMDiff.of_le h1n) (φ.map_target hu)
      rw [φ.right_inv hu] at h
      simp only [Function.comp_apply, hd, ContinuousLinearMap.apply_apply]
      exact h
  rw [iteratedFDerivWithin_congr heq hz,
    ContinuousLinearMap.iteratedFDerivWithin_comp_left _ ((hG.fderivWithin hT hmn) z hz) hT hz hk,
    iteratedFDerivWithin_succ_apply_right hT hz, Fin.init_snoc, Fin.snoc_last]
  -- Both sides evaluate the same multilinear map; only `compContinuousMultilinearMap` and
  -- `ContinuousLinearMap.apply` are unfolded.
  rfl

/-- **The derivative along the interval factor**, `g ↦ ∂ₜ g`, as a continuous linear map from the
`C^n` functions on `[a, b] × N` to the `C^m` functions, for `m + 1 ≤ n` and the weak Whitney
topologies. Its value at `p` is the derivative of `g` along the tangent vector `(1, 0)`, where `1`
is the unit tangent vector of the interval (`ContMDiffMap.derivIcc_apply`). -/
noncomputable def derivIcc (hmn : m + 1 ≤ n) :
    C^n⟮(𝓡∂ 1).prod J, Icc a b × N; 𝓘(ℝ, F), F⟯ →L[ℝ]
      C^m⟮(𝓡∂ 1).prod J, Icc a b × N; 𝓘(ℝ, F), F⟯ where
  toFun g := ⟨fun p ↦ mvfderiv ((𝓡∂ 1).prod J) g p
      ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace J p.2)),
    g.contMDiff.mvfderiv_apply_one_zero_Icc hmn⟩
  map_add' g g' := by
    have h1n : (1 : WithTop ℕ∞) ≤ n := le_trans le_add_self hmn
    have : IsManifold J 1 N := IsManifold.of_le h1n
    ext p
    exact DFunLike.congr_fun (mvfderiv_add (g.contMDiff.mdifferentiableAt
      (zero_lt_one.trans_le h1n).ne') (g'.contMDiff.mdifferentiableAt
        (zero_lt_one.trans_le h1n).ne')) _
  map_smul' c g := by
    ext p
    exact DFunLike.congr_fun (mvfderiv_const_smul_field (I := (𝓡∂ 1).prod J) (⇑g) p c) _
  cont := by
    refine continuous_manifoldWeakWhitney_iff_chartIteratedFDeriv.2 fun x₀ k hk ↦ ?_
    have hk' : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ n := by
      push_cast
      exact le_trans (add_le_add_left hk 1) hmn
    -- The `k`-th chart derivative of `∂ₜ g` is a fixed continuous function of the
    -- `(k + 1)`-th chart derivative of `g`: insert the interval direction as last argument.
    let Ψ : ((EuclideanSpace ℝ (Fin 1) × E) [×(k + 1)]→L[ℝ] F) →
        ((EuclideanSpace ℝ (Fin 1) × E) [×k]→L[ℝ] F) := fun A ↦
      (ContinuousLinearMap.apply ℝ F ((if (x₀.1 : ℝ) < b then (1 : ℝ) else -1) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0)).compContinuousMultilinearMap
          (continuousMultilinearCurryRightEquiv' ℝ k (EuclideanSpace ℝ (Fin 1) × E) F A)
    have hΨ : Continuous Ψ :=
      (ContinuousLinearMap.continuous_postcomp_continuousMultilinearMap _).comp
        (LinearIsometryEquiv.continuous _)
    refine ((ContinuousMap.continuous_postcomp ⟨Ψ, hΨ⟩).comp
      (continuous_chartIteratedFDeriv x₀ (k + 1) hk')).congr fun g ↦ ?_
    ext z v
    exact (chartIteratedFDeriv_eq_snoc hmn (d := ⟨_, g.contMDiff.mvfderiv_apply_one_zero_Icc hmn⟩)
      (fun _ ↦ rfl) x₀ k hk hk' z v).symm

/-- The interval derivative of `g` at `p` is the derivative of `g` along `(1, 0)`. -/
@[simp]
theorem derivIcc_apply (hmn : m + 1 ≤ n) (g : C^n⟮(𝓡∂ 1).prod J, Icc a b × N; 𝓘(ℝ, F), F⟯)
    (p : Icc a b × N) :
    derivIcc hmn g p =
      mvfderiv ((𝓡∂ 1).prod J) g p ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace J p.2)) :=
  (rfl)

/-- **Chart derivatives of the interval derivative.** In the preferred chart of `[a, b] × N` at
`x₀`, the `k`-th coordinate derivative of `∂ₜ g` is the `(k + 1)`-th coordinate derivative of `g`
with the coordinate direction `(±1, 0)` of the interval inserted as last argument; the sign is
that of the interval chart at `x₀.1`. -/
theorem chartIteratedFDeriv_derivIcc (hmn : m + 1 ≤ n)
    (g : C^n⟮(𝓡∂ 1).prod J, Icc a b × N; 𝓘(ℝ, F), F⟯) (x₀ : Icc a b × N) (k : ℕ) (hk : k ≤ m)
    (hk' : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ n) (z : (extChartAt ((𝓡∂ 1).prod J) x₀).target)
    (v : Fin k → EuclideanSpace ℝ (Fin 1) × E) :
    chartIteratedFDeriv (derivIcc hmn g) x₀ k hk z v =
      chartIteratedFDeriv g x₀ (k + 1) hk' z (Fin.snoc v
        ((if (x₀.1 : ℝ) < b then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
          0)) :=
  chartIteratedFDeriv_eq_snoc hmn (fun _ ↦ rfl) x₀ k hk hk' z v

end ContMDiffMap
