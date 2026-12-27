/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section

/-!
# Families of fields of bilinear forms on the tangent bundle

This file collects regularity results for families of fields of bilinear forms on `TM`, jointly
`C^n` in the parameter and base point as maps into the bundle of bilinear forms. The pairing theorem
allows a charted parameter space, and the derivative results use a real parameter. The bilinear
forms may be arbitrary.

## Main results

* `TauCeti.Manifold.contMDiffAt_uncurry_apply_apply`: pairing two `C^n` vector fields with a jointly
  `C^n` family of fields of bilinear forms gives a jointly `C^n` family of functions.
* `TauCeti.Manifold.differentiableAt_apply_apply_of_contMDiffAt`: the parameter curves at `x` of a
  jointly `C¹` family are differentiable.
* `TauCeti.Manifold.hasDerivAt_mvfderiv_apply_apply`: for a jointly `C²` family, the parameter
  derivative commutes with the differential of the pairing with two vector fields.
* `TauCeti.Manifold.hasDerivAt_mvfderiv_apply_apply_of_hasDerivAt_family`: the same
  commutation identity with a prescribed parameter derivative near the base point.
* `TauCeti.Manifold.contMDiffAt_of_hasDerivAt_family`: the parameter derivative of a jointly `C^n`
  family of fields of bilinear forms is a `C^m` field for `m + 1 ≤ n`.
* `TauCeti.Manifold.mdifferentiableAt_apply_apply_of_hasDerivAt_family`: the parameter derivative
  of a jointly `C²` family pairs differentiable vector fields to a differentiable function.
-/

public section

noncomputable section

open Bundle FiberBundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {b : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {h : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {t : ℝ} {x : M}

variable [IsManifold I ∞ M]

/-- Pairing two `C^n` vector fields with a jointly `C^n` family of fields of bilinear forms gives
a jointly `C^n` family of functions. -/
theorem contMDiffAt_uncurry_apply_apply
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {q : P × M} {n : WithTop ℕ∞}
    {b : P → (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hb : ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun r : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) r.2 (b r.1 r.2)) q)
    {V W : Π y : M, TangentSpace I y} (hV : CMDiffAt n (T% V) q.2)
    (hW : CMDiffAt n (T% W) q.2) :
    ContMDiffAt (IP.prod I) 𝓘(ℝ) n (Function.uncurry fun p y ↦ b p y (V y) (W y)) q := by
  have hV' : ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, E)) n
      (fun r : P × M ↦ TotalSpace.mk' E r.2 (V r.2)) q := hV.comp q contMDiffAt_snd
  have hW' : ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, E)) n
      (fun r : P × M ↦ TotalSpace.mk' E r.2 (W r.2)) q := hW.comp q contMDiffAt_snd
  exact contMDiffWithinAt_univ.mp
    (hb.contMDiffWithinAt.clm_bundle_apply₂_trivial hV'.contMDiffWithinAt hW'.contMDiffWithinAt)

/-- The parameter curve `s ↦ b s x u w` of a family of fields of bilinear forms, jointly `C¹` at
`(t, x)`, is differentiable at `t`. -/
theorem differentiableAt_apply_apply_of_contMDiffAt {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hb : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (b q.1 q.2))
      (t, x))
    (u w : TangentSpace I x) : DifferentiableAt ℝ (fun s ↦ b s x u w) t := by
  have hpair := contMDiffAt_uncurry_apply_apply hb (contMDiffAt_extend I E u)
    (contMDiffAt_extend I E w)
  have hcurve := ((hpair.of_le hn).comp t (contMDiffAt_id.prodMk contMDiffAt_const)
    |>.mdifferentiableAt one_ne_zero).differentiableAt
  simpa [Function.uncurry_def, Function.comp_def] using hcurve

/-- For a family of fields of bilinear forms, jointly `C²` at `(t, x)`, and vector fields `V`, `W`
that are `C²` at `x`, the parameter derivative of the differential at `x` of the pairing
`y ↦ b_s(V, W)` is the differential of the parameter derivative of the pairing. -/
theorem hasDerivAt_mvfderiv_apply_apply
    (hb : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (b q.1 q.2))
      (t, x))
    {V W : Π x : M, TangentSpace I x} (hV : CMDiffAt 2 (T% V) x) (hW : CMDiffAt 2 (T% W) x)
    (u : TangentSpace I x) :
    HasDerivAt (fun s ↦ mvfderiv I (fun y ↦ b s y (V y) (W y)) x u)
      (mvfderiv I (fun y ↦ deriv (fun s ↦ b s y (V y) (W y)) t) x u) t := by
  refine hasDerivAt_mvfderiv_apply ?_ u
  rw [minSmoothness_of_isRCLikeNormedField]
  exact contMDiffAt_uncurry_apply_apply hb hV hW

/-- The parameter derivative of the spatial differential of a paired bilinear family is
the spatial differential of the pairing with its prescribed parameter derivative `h`,
provided the velocity identity holds near `x`. -/
theorem hasDerivAt_mvfderiv_apply_apply_of_hasDerivAt_family
    (hb : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (b q.1 q.2))
      (t, x))
    (hh : ∀ᶠ y in 𝓝 x, ∀ v w, HasDerivAt (fun s ↦ b s y v w) (h y v w) t)
    {V W : Π x : M, TangentSpace I x} (hV : CMDiffAt 2 (T% V) x) (hW : CMDiffAt 2 (T% W) x)
    (u : TangentSpace I x) :
    HasDerivAt (fun s ↦ mvfderiv I (fun y ↦ b s y (V y) (W y)) x u)
      (mvfderiv I (fun y ↦ h y (V y) (W y)) x u) t := by
  have hd := hasDerivAt_mvfderiv_apply_apply hb hV hW u
  have heq : (fun y ↦ deriv (fun s ↦ b s y (V y) (W y)) t) =ᶠ[𝓝 x]
      fun y ↦ h y (V y) (W y) := hh.mono fun y hy ↦ (hy _ _).deriv
  rwa [heq.mvfderiv_eq] at hd

/-- **Regularity of the parameter derivative of a family of bilinear forms.** Let `b_s` be a family
of fields of bilinear forms on `TM`, jointly `C^n` in `(s, y)` at `(t, x)`, and let `h` be its
parameter derivative at `s = t` near `x`. Then `h` is a `C^m` field of bilinear forms at `x`
whenever `m + 1 ≤ n`. -/
theorem contMDiffAt_of_hasDerivAt_family {m n : WithTop ℕ∞}
    (hb : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (b q.1 q.2))
      (t, x))
    (hmn : m + 1 ≤ n) (hh : ∀ᶠ y in 𝓝 x, ∀ v w, HasDerivAt (fun s ↦ b s y v w) (h y v w) t) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) m
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)) x := by
  rw [contMDiffAt_hom_bundle] at hb ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  -- `B s y` is `b s y` read in the tangent trivialization at `x`.
  set B : ℝ → M → E →L[ℝ] E →L[ℝ] ℝ := fun s y ↦ ContinuousLinearMap.inCoordinates E
    (TangentSpace I) (E →L[ℝ] ℝ) (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) x y x y (b s y)
  have hreg := contMDiffAt_deriv_of_contMDiffAt_uncurry (F := B) (t := t) (x := x) hb.2 hmn
  refine hreg.congr_of_eventuallyEq ?_
  -- Near `x`, the curve `s ↦ B s y` is differentiable at `t`, since `hb` holds on a neighbourhood.
  have hB1 := hb.2.of_le (show (1 : WithTop ℕ∞) ≤ n from le_trans le_add_self hmn)
  have hB1' := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 hB1
  have hdiff := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hB1' |>.mono fun y hy ↦
    ((hy.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
      one_ne_zero).differentiableAt
  filter_upwards [hh, hdiff, (chartAt H x).open_source.mem_nhds (mem_chart_source H x)]
    with y hy hdy hyx
  have key (φ : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (a c : E) :
      ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) x y x y φ a c =
        φ ((trivializationAt E (TangentSpace I) x).symm y a)
          ((trivializationAt E (TangentSpace I) x).symm y c) := by
    rw [inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ)
      (by simpa using hyx) (by simpa using hyx) (by simp)]
    simp
  -- Each evaluation of `B · y` is a parameter curve of `b` at `y`, with derivative given by `h`.
  have hcurve (a c : E) : HasDerivAt (fun s ↦ B s y a c)
      (h y ((trivializationAt E (TangentSpace I) x).symm y a)
        ((trivializationAt E (TangentSpace I) x).symm y c)) t := by
    simpa only [B, key] using hy _ _
  ext a c
  rw [key]
  have hD := hdy.hasDerivAt
  refine (hcurve a c).unique ?_
  -- Evaluating the derivative of `s ↦ B s y` at `(a, c)` gives the derivative of `s ↦ B s y a c`.
  exact ((ContinuousLinearMap.apply ℝ ℝ c).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a)).hasFDerivAt.comp_hasDerivAt t hD

/-- The parameter derivative `h` of a family of fields of bilinear forms, jointly `C²` at `(t, x)`,
pairs vector fields differentiable at `x` to a function differentiable at `x`. -/
theorem mdifferentiableAt_apply_apply_of_hasDerivAt_family
    (hb : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (b q.1 q.2))
      (t, x))
    (hh : ∀ᶠ y in 𝓝 x, ∀ v w, HasDerivAt (fun s ↦ b s y v w) (h y v w) t)
    {V W : Π x : M, TangentSpace I x} (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    MDiffAt (fun y ↦ h y (V y) (W y)) x := by
  have hreg := (contMDiffAt_of_hasDerivAt_family (m := 1) hb (by norm_num) hh).mdifferentiableAt
    one_ne_zero
  simpa [mdifferentiableAt_section_iff] using hreg.clm_bundle_apply₂ hV hW

end TauCeti.Manifold
