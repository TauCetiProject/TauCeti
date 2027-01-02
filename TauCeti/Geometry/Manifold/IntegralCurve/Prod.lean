/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
public import TauCeti.Geometry.Manifold.VectorField.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Integral curves of product vector fields

For vector fields `X` on `M` and `Y` on `N`, a curve in `M × N` is an integral curve of the
product field `TauCeti.Manifold.prodVectorField X Y` exactly when its two components are integral
curves of `X` and of `Y`. So the flow of a product field is the product of the flows, and its
trajectories are the pairs of trajectories of the factors, run with the same time: the maximal
interval of existence through `(x, y)` is the intersection of those through `x` and `y`
(`TauCeti.Manifold.maximalIntegralCurveInterval_prodVectorField`), and for `C¹` fields on
Hausdorff manifolds the maximal integral curve through `(x, y)` is the pair of maximal
integral curves through `x` and `y` there (`TauCeti.Manifold.maximalIntegralCurve_prodVectorField`).

For an arbitrary vector field `V` on a product `M × F` with a normed space `F`, the second component
of an integral curve is differentiable, with derivative the second component of `V`
(`IsMIntegralCurve.hasDerivAt_snd`, and `IsMIntegralCurveOn.hasDerivAt_snd` for a curve defined
near a time). For `F = ℝ`, the second component is strictly increasing when the second component of
`V` is positive along the curve (`IsMIntegralCurve.strictMono_snd`); if the second component of `V`
is positive on a level `t = c`, an integral curve whose second component runs from below `c` to
above `c` crosses that level exactly once (`IsMIntegralCurve.existsUnique_snd_eq`).

## Main results

* `TauCeti.Manifold.isMIntegralCurveOn_prodVectorField_iff`: integral curves on a set of times.
* `TauCeti.Manifold.isMIntegralCurve_prodVectorField_iff`: global integral curves.
* `TauCeti.Manifold.isMIntegralCurveOn_apply_snd_zero_iff`: the integral curves of the field
  `(q, p) ↦ (S p, 0)` on a product of normed spaces are straight lines with constant `p`.
* `TauCeti.Manifold.maximalIntegralCurveInterval_prodVectorField`: the maximal interval of a product
  field is the intersection of the maximal intervals of the factors.
* `TauCeti.Manifold.maximalIntegralCurve_prodVectorField`: the maximal integral curve of a product
  of `C¹` fields is the pair of maximal integral curves of the factors.
* `IsMIntegralCurveOn.hasDerivAt_snd`, `IsMIntegralCurve.hasDerivAt_snd`: the derivative of the
  second component of an integral curve in `M × F`.
* `IsMIntegralCurve.strictMono_snd`: the second component of an integral curve in `M × ℝ`
  increases strictly where the second component of the field is positive.
* `IsMIntegralCurve.existsUnique_snd_eq`: an integral curve in `M × ℝ` crosses a level exactly once
  when the field points upwards there.
-/

public section

open Filter Set Topology
open scoped Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {X : Π x : M, TangentSpace I x} {Y : Π y : N, TangentSpace J y} {γ : ℝ → M × N}

/-- **Integral curves of a product field** on a set of times are the pairs of integral curves of
the two factors. -/
theorem isMIntegralCurveOn_prodVectorField_iff {s : Set ℝ} :
    IsMIntegralCurveOn γ (prodVectorField X Y) s ↔
      IsMIntegralCurveOn (fun t ↦ (γ t).1) X s ∧ IsMIntegralCurveOn (fun t ↦ (γ t).2) Y s := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ t ht ↦ ?_⟩
  · exact h.map_of_mfderiv_eq (f := Prod.fst) (fun _ _ ↦ mdifferentiableAt_fst)
      fun t _ ↦ by rw [mfderiv_fst]; exact prodVectorField_fst X Y (γ t)
  · exact h.map_of_mfderiv_eq (f := Prod.snd) (fun _ _ ↦ mdifferentiableAt_snd)
      fun t _ ↦ by rw [mfderiv_snd]; exact prodVectorField_snd X Y (γ t)
  · refine HasMFDerivWithinAt.prodMk_curve (v := prodVectorField X Y (γ t)) ?_ ?_
    · rw [prodVectorField_fst]
      exact h₁ t ht
    · rw [prodVectorField_snd]
      exact h₂ t ht

/-- **Integral curves of a product field** are the pairs of integral curves of the two factors. -/
theorem isMIntegralCurve_prodVectorField_iff :
    IsMIntegralCurve γ (prodVectorField X Y) ↔
      IsMIntegralCurve (fun t ↦ (γ t).1) X ∧ IsMIntegralCurve (fun t ↦ (γ t).2) Y := by
  simp only [isMIntegralCurve_iff_isMIntegralCurveOn, isMIntegralCurveOn_prodVectorField_iff]

/-- **Straight-line integral curves.** On a preconnected set of times `s`, such as an interval, the
integral curves of the field `(q, p) ↦ (S p, 0)` on a product of normed spaces are the lines
`t ↦ (q + (t - t₀) • S p, p)`, where `(q, p)` is the point of the curve at a time `t₀` of `s`. -/
theorem isMIntegralCurveOn_apply_snd_zero_iff {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (S : G → F) {c : ℝ → F × G}
    {s : Set ℝ} (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, F × G)) c (fun y ↦ ((S y.2, 0) : F × G)) s ↔
      ∀ t ∈ s, c t = ((c t₀).1 + (t - t₀) • S (c t₀).2, (c t₀).2) := by
  refine ⟨fun h t ht ↦ ?_, fun h ↦ isMIntegralCurveOn_iff_isIntegralCurveOn.2 fun t ht ↦ ?_⟩
  · have hfst (y v : F × G) : mvfderiv 𝓘(ℝ, F × G) Prod.fst y v = v.1 :=
      (mvfderiv_eq_fderiv_apply _ y v).trans (by rw [fderiv_fst, ContinuousLinearMap.coe_fst'])
    have hsnd (y v : F × G) : mvfderiv 𝓘(ℝ, F × G) Prod.snd y v = v.2 :=
      (mvfderiv_eq_fderiv_apply _ y v).trans (by rw [fderiv_snd, ContinuousLinearMap.coe_snd'])
    have hp {r : ℝ} (hr : r ∈ s) : (c r).2 = (c t₀).2 := by
      simpa using h.apply_eq_add_smul_of_mvfderiv_apply_eq (g := Prod.snd) (c := 0) hs
        (fun _ _ ↦ differentiableAt_snd.mdifferentiableAt)
        (fun u _ ↦ hsnd (c u) (S (c u).2, 0)) ht₀ hr
    refine Prod.ext ?_ (hp ht)
    exact h.apply_eq_add_smul_of_mvfderiv_apply_eq (g := Prod.fst) hs
      (fun _ _ ↦ differentiableAt_fst.mdifferentiableAt)
      (fun u hu ↦ (hfst (c u) (S (c u).2, 0)).trans (congrArg S (hp hu))) ht₀ ht
  · have h1 : HasDerivAt (fun t : ℝ ↦ (c t₀).1 + (t - t₀) • S (c t₀).2) (S (c t₀).2) t := by
      simpa using (((hasDerivAt_id' t).sub_const t₀).smul_const (S (c t₀).2)).const_add (c t₀).1
    rw [h t ht]
    have h2 : HasDerivWithinAt (fun t : ℝ ↦ ((c t₀).1 + (t - t₀) • S (c t₀).2, (c t₀).2))
        (S (c t₀).2, 0) s t := h1.hasDerivWithinAt.prodMk (hasDerivWithinAt_const t s (c t₀).2)
    exact h2.congr h (h t ht)

/-- **The maximal interval of a product field** through `(x, y)` is the intersection of the
maximal intervals of the factors through `x` and through `y`. No regularity of the fields is
needed: the components of an integral curve of the product field are integral curves of the
factors, and a pair of integral curves of the factors is one of the product field on the
intersection of their intervals. -/
@[simp]
theorem maximalIntegralCurveInterval_prodVectorField (x : M) (y : N) :
    maximalIntegralCurveInterval (prodVectorField X Y) (x, y) =
      maximalIntegralCurveInterval X x ∩ maximalIntegralCurveInterval Y y := by
  ext t
  constructor
  · intro ht
    obtain ⟨γ, a, b, hγ, hγ0, h0, ht, -⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    rw [isMIntegralCurveOn_prodVectorField_iff] at hγ
    exact ⟨hγ.1.subset_maximalIntegralCurveInterval h0 (by simp [hγ0]) ht,
      hγ.2.subset_maximalIntegralCurveInterval h0 (by simp [hγ0]) ht⟩
  · rintro ⟨ht₁, ht₂⟩
    obtain ⟨γ₁, a₁, b₁, hγ₁, hγ₁0, h₁0, ht₁, -⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht₁
    obtain ⟨γ₂, a₂, b₂, hγ₂, hγ₂0, h₂0, ht₂, -⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht₂
    have hγ : IsMIntegralCurveOn (fun s ↦ (γ₁ s, γ₂ s)) (prodVectorField X Y)
        (Ioo (max a₁ a₂) (min b₁ b₂)) :=
      isMIntegralCurveOn_prodVectorField_iff.2
        ⟨hγ₁.mono (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)),
          hγ₂.mono (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _))⟩
    exact hγ.subset_maximalIntegralCurveInterval ⟨max_lt h₁0.1 h₂0.1, lt_min h₁0.2 h₂0.2⟩
      (by simp [hγ₁0, hγ₂0]) ⟨max_lt ht₁.1 ht₂.1, lt_min ht₁.2 ht₂.2⟩

/-- **The maximal integral curve of a product field** through `(x, y)` is, on its maximal interval
of existence, the pair of the maximal integral curves of the factors through `x` and through `y`,
for `C¹` fields on Hausdorff manifolds, possibly with boundary. -/
theorem maximalIntegralCurve_prodVectorField [T2Space M] [IsManifold I 1 M]
    [T2Space N] [IsManifold J 1 N]
    (hX : CMDiff 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle J N))) {x : M} {y : N} {t : ℝ}
    (ht : t ∈ maximalIntegralCurveInterval (prodVectorField X Y) (x, y)) :
    maximalIntegralCurve (prodVectorField X Y) (x, y) t =
      (maximalIntegralCurve X x t, maximalIntegralCurve Y y t) := by
  obtain ⟨γ, a, b, hγ, hγ0, h0, ht, heq⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  have hγ' := isMIntegralCurveOn_prodVectorField_iff.1 hγ
  rw [heq,
    hγ'.1.eqOn_maximalIntegralCurve (fun _ _ ↦ hX _) h0 (by simp [hγ0]) ht,
    hγ'.2.eqOn_maximalIntegralCurve (fun _ _ ↦ hY _) h0 (by simp [hγ0]) ht]

/-- **The second component of an integral curve in `M × F`** on a neighbourhood of a time `s` is
differentiable at `s`, with derivative the second component of the field: for an integral curve `γ`
of a vector field `V` on `M × F` on a set `S ∈ 𝓝 s`, `(γ s).2` has derivative `(V (γ s)).2` at
`s`. -/
theorem _root_.IsMIntegralCurveOn.hasDerivAt_snd
    {V : Π z : M × E', TangentSpace (I.prod 𝓘(ℝ, E')) z} {γ : ℝ → M × E'} {S : Set ℝ}
    (hγ : IsMIntegralCurveOn γ V S) {s : ℝ} (hS : S ∈ 𝓝 s) :
    HasDerivAt (fun s ↦ (γ s).2) (V (γ s) : E × E').2 s :=
  hasDerivAt_iff_hasFDerivAt.2 <|
    hasMFDerivAt_iff_hasFDerivAt.1 ((hγ s (mem_of_mem_nhds hS)).hasMFDerivAt hS).snd_curve

/-- **The second component of an integral curve in `M × F`** is differentiable, with derivative the
second component of the field: for an integral curve `γ` of a vector field `V` on `M × F`,
`(γ s).2` has derivative `(V (γ s)).2` at `s`. -/
theorem _root_.IsMIntegralCurve.hasDerivAt_snd {V : Π z : M × E', TangentSpace (I.prod 𝓘(ℝ, E')) z}
    {γ : ℝ → M × E'} (hγ : IsMIntegralCurve γ V) (s : ℝ) :
    HasDerivAt (fun s ↦ (γ s).2) (V (γ s) : E × E').2 s :=
  (hγ.isMIntegralCurveOn univ).hasDerivAt_snd univ_mem

/-- **The second component increases along an integral curve.** If the second component of a
vector field `V` on `M × ℝ` is positive along an integral curve `γ`, then the second component of
`γ` is strictly increasing. -/
theorem _root_.IsMIntegralCurve.strictMono_snd {V : Π z : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) z}
    {γ : ℝ → M × ℝ} (hγ : IsMIntegralCurve γ V) (hpos : ∀ s, 0 < (V (γ s) : E × ℝ).2) :
    StrictMono fun s ↦ (γ s).2 :=
  strictMono_of_hasDerivAt_pos hγ.hasDerivAt_snd hpos

/-- **An integral curve crosses a level exactly once.** If the second component of the vector
field `V` on `M × ℝ` is positive on the level `t = c`, then an integral curve of `V` whose second
component tends to `a < c` at `-∞` and to `b > c` at `+∞` meets this level at exactly one time. -/
theorem _root_.IsMIntegralCurve.existsUnique_snd_eq
    {V : Π z : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) z} {γ : ℝ → M × ℝ} (hγ : IsMIntegralCurve γ V)
    {a b c : ℝ} (hac : a < c) (hcb : c < b) (hV : ∀ x, 0 < (V (x, c) : E × ℝ).2)
    (h₀ : Tendsto (fun s ↦ (γ s).2) atBot (𝓝 a)) (h₁ : Tendsto (fun s ↦ (γ s).2) atTop (𝓝 b)) :
    ∃! s, (γ s).2 = c := by
  have hd := hγ.hasDerivAt_snd
  have hcont : Continuous fun s ↦ (γ s).2 :=
    continuous_iff_continuousAt.2 fun s ↦ (hd s).continuousAt
  -- On the level, the second component of `V`, the derivative of that of `γ`, is positive.
  have hpos : ∀ z : M × ℝ, z.2 = c → 0 < (V z : E × ℝ).2 := by
    rintro ⟨x, t⟩ (rfl : t = c)
    exact hV x
  obtain ⟨s₀, hs₀⟩ := (h₀.eventually (gt_mem_nhds hac)).exists
  obtain ⟨s₁, hs₁⟩ := (h₁.eventually (lt_mem_nhds hcb)).exists
  obtain ⟨s, hs⟩ := intermediate_value_univ s₀ s₁ hcont ⟨hs₀.le, hs₁.le⟩
  refine ⟨s, hs, fun s' hs' ↦ ?_⟩
  -- Two crossings would give a crossing downwards between them.
  have hcross : ∀ {s₁ s₂ : ℝ}, s₁ < s₂ → (γ s₁).2 = c → (γ s₂).2 ≠ c :=
    fun {s₁ s₂} h12 h₁ ↦ (lt_image_of_deriv_pos_boundary hcont.continuousOn
      (fun t _ ht ↦ ⟨hd t, hpos (γ t) ht⟩) h₁.ge ⟨h12, le_rfl⟩).ne'
  rcases lt_trichotomy s' s with h | h | h
  · exact absurd hs (hcross h hs')
  · exact h
  · exact absurd hs' (hcross h hs)

end TauCeti.Manifold
