/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MeanZeroPrimitive
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.ConnectedComponent
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.ParametricPrimitive
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic

/-!
# Mean-zero primitives of smooth families of exact one-forms

Let `M` be a compact manifold with a finite measure `μ` charging every nonempty open set, such as
the Liouville measure of a symplectic form, and let `S = TauCeti.meanZeroPrimitive I μ` send an
exact one-form on `M` to its primitive with mean zero on every connected component. This file
shows that `S` depends smoothly on parameters: if `α_p`, for `p` in a manifold `P`, possibly with
boundary and corners, is a family of exact one-forms on `M` which is jointly `C^r` in the point and
the parameter, that is, `α_p` is the slice `v ↦ B_(x, p)(v, 0)` of a `C^r` one-form `B` on
`M × P`, then

`(x, p) ↦ (S α_p)(x)`

is `C^r` on `M × P` (`TauCeti.contMDiff_meanZeroPrimitive`). Unlike an arbitrary choice of
primitives, which need not even be continuous in `p`, the mean-zero primitives are determined by
the forms, so this is a canonical jointly smooth family of primitives.

The proof combines two smooth constructions. The smooth selection of primitives
(`TauCeti.exists_contMDiff_eventuallyEq_sub`) gives a `C^r` function `F` on `M × P` which on each
slice differs from `S α_p` by a locally constant function, so its slices are differentiable
primitives of the `α_p`. Subtracting from `F` its average over the connected component of each
point, which is `C^r` in the point and the parameter (`ContMDiff.setAverage_connectedComponent`),
gives a `C^r` function whose slices are the `S α_p`, by
`TauCeti.meanZeroPrimitive_apply_eq_sub_setAverage`.

Normalizing primitives in this way gives jointly smooth, componentwise normalized Hamiltonians
for smooth families of exact symplectic vector fields.

**Parameter derivatives.** For a real parameter `s`, differentiation in `s` commutes with `S`.
Let `B` be `C^r` on `M × ℝ` with `r ≥ 2`, and let `α'` be an exact one-form whose values are the
derivatives at `t` of the values of the `α_s`. Then

`∂ₜ (S α_t)(x) = (S α')(x)`

(`TauCeti.hasDerivAt_meanZeroPrimitive_apply`). The parameter derivative `g` of the mean-zero
primitives at `t` is a primitive of `α'`, by the symmetry of mixed derivatives on a manifold
(`TauCeti.Manifold.hasDerivAt_mvfderiv_apply`). It has integral zero over every connected
component, because the integrals of the `S α_s` over a component vanish for every `s` and may be
differentiated under the integral sign (`TauCeti.hasDerivAt_parametric_integral`). So `g = S α'`
by the characterization of `S`. The parameter derivatives of a smooth family of exact one-forms
form a smooth family of exact one-forms again
(`TauCeti.exists_isSmoothForm_forall_apply_eq_deriv`, in
`TauCeti.Geometry.Manifold.DifferentialForm.ParametricPrimitive`), so every higher parameter
derivative of the mean-zero primitives of a smooth family is the mean-zero primitive of a smooth
family of exact one-forms. In particular the estimates of
`TauCeti.Geometry.Manifold.DeRham.MeanZeroPrimitive.Estimate`, applied to `α'`, bound the
parameter derivatives of `S α_s` by those of `α_s`: `‖∂ₜ (S α_t)‖_(C^(k+1)) ≤ C ‖∂ₜ α_t‖_(C^k)`.

## Main results

* `TauCeti.contMDiff_meanZeroPrimitive`: the mean-zero primitives of a `C^r` family of exact
  one-forms form a `C^r` function of the point and the parameter.
* `TauCeti.hasDerivAt_meanZeroPrimitive_apply`: the parameter derivative of the mean-zero
  primitives of a `C²` family of exact one-forms is the mean-zero primitive of the parameter
  derivative of the forms.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 10.2 (Hamiltonian
  functions normalized to have mean zero).
* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Section 3.1.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
  [T2Space M] {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {G HP : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ G HP} {P : Type*} [TopologicalSpace P]
  [ChartedSpace HP P] [IsManifold IP ∞ P]

/-- **Mean-zero primitives depend smoothly on parameters.** Let `α_p`, for `p` in a manifold `P`
with boundary and corners allowed, be exact one-forms on a compact manifold `M` which are the slices
`v ↦ B_(x, p)(v, 0)` of a `C^r` one-form `B` on `M × P`. Then their primitives with mean zero on
every connected component of `M` form a `C^r` function `(x, p) ↦ (S α_p)(x)` on `M × P`. -/
theorem contMDiff_meanZeroPrimitive {r : ℕ∞} {B : RoughForm (I.prod IP) (M × P) ℝ 1}
    (hB : IsSmoothForm (I.prod IP) r B) {α : P → exactForms I M 1}
    (hα : ∀ (p : P) (x : M) (v : E),
      ((α p : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v] = B (x, p) ![(v, (0 : G))]) :
    ContMDiff (I.prod IP) 𝓘(ℝ) r fun z : M × P ↦ meanZeroPrimitive I μ (α z.2) z.1 := by
  have : IsManifold I r M := .of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold IP r P := .of_le (n := ∞) (by exact_mod_cast le_top)
  -- The mean-zero primitives are primitives of the slices of `B`.
  have hS (p : P) : MDifferentiable I 𝓘(ℝ) (meanZeroPrimitive I μ (α p)) :=
    (meanZeroPrimitive I μ (α p)).contMDiff.mdifferentiable (by simp)
  have hSB (p : P) (x : M) (v : E) :
      mvfderiv I (meanZeroPrimitive I μ (α p)) x v = B (x, p) ![(v, (0 : G))] := by
    -- `![v]` is read as a family of tangent vectors, so `Matrix.cons_val_zero` names that type.
    rw [← hα, ← mextDeriv_ofFunction_meanZeroPrimitive (μ := μ) (α p), mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      Matrix.cons_val_zero (α := TangentSpace I x) v]
  -- A jointly smooth family differing from them by locally constant functions. Its slices are
  -- therefore primitives too, and subtracting their componentwise averages normalizes them.
  obtain ⟨F, hF, hFS⟩ := exists_contMDiff_eventuallyEq_sub hB hS hSB
  have heq : (fun z : M × P ↦ meanZeroPrimitive I μ (α z.2) z.1) =
      fun z ↦ F z - ⨍ y in connectedComponent z.1, F (y, z.2) ∂μ := by
    funext ⟨x, p⟩
    have hFd : MDifferentiable I 𝓘(ℝ) fun y ↦ F (y, p) := fun y ↦ by
      obtain ⟨c, hc⟩ := hFS p y
      exact ((hS p y).sub mdifferentiableAt_const).congr_of_eventuallyEq hc
    refine meanZeroPrimitive_apply_eq_sub_setAverage hFd (funext fun y ↦ ?_) x
    obtain ⟨c, hc⟩ := hFS p y
    rw [mextDeriv_ofFunction_eq_of_eventuallyEq_add_const (g := meanZeroPrimitive I μ (α p))
      (c := -c) (hc.mono fun _ h ↦ h.trans (sub_eq_add_neg _ _)),
      mextDeriv_ofFunction_meanZeroPrimitive]
  rw [heq]
  exact hF.sub hF.setAverage_connectedComponent

section Deriv

/-! ### Parameter derivatives -/

/-- **Parameter derivatives of mean-zero primitives.** Let `α_s`, for `s ∈ ℝ`, be exact one-forms
on a compact manifold `M` which are the slices `v ↦ B_(x, s)(v, 0)` of a `C^r` one-form `B` on
`M × ℝ`, with `r ≥ 2`, and let `α'` be an exact one-form whose values are the derivatives at `t` of
the values of the `α_s`. Then the mean-zero primitive `S α_s` is differentiable in `s` at `t` at
every point `x`, with derivative `(S α')(x)`:

`∂ₜ (S α_t) = S (∂ₜ α_t)`. -/
theorem hasDerivAt_meanZeroPrimitive_apply {r : ℕ∞} (hr : 2 ≤ r)
    {B : RoughForm (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) ℝ 1} (hB : IsSmoothForm (I.prod 𝓘(ℝ, ℝ)) r B)
    {α : ℝ → exactForms I M 1}
    (hα : ∀ (s : ℝ) (x : M) (v : E),
      ((α s : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v] = B (x, s) ![(v, (0 : ℝ))])
    {t : ℝ} {α' : exactForms I M 1}
    (hα' : ∀ (x : M) (v : E), ((α' : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v] =
      deriv (fun s ↦ ((α s : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v]) t) (x : M) :
    HasDerivAt (fun s ↦ meanZeroPrimitive I μ (α s) x) (meanZeroPrimitive I μ α' x) t := by
  -- The mean-zero primitives, with the parameter first, form a jointly `C²` family.
  set F : ℝ → M → ℝ := fun s y ↦ meanZeroPrimitive I μ (α s) y
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (Function.uncurry F) :=
    ((contMDiff_meanZeroPrimitive (μ := μ) hB hα).of_le
      (by simpa using WithTop.coe_le_coe.2 hr)).comp
      (contMDiff_snd.prodMk contMDiff_fst)
  have hdF (s : ℝ) (y : M) (v : E) :
      mvfderiv I (F s) y v = ((α s : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) y ![v] := by
    rw [← mextDeriv_ofFunction_meanZeroPrimitive (μ := μ) (α s), mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      Matrix.cons_val_zero (α := TangentSpace I y) v]
  -- Their parameter derivative `g` at `t` is a primitive of `α'`, by the symmetry of mixed
  -- derivatives on a manifold.
  set g : M → ℝ := fun y ↦ deriv (fun s ↦ F s y) t
  have hg : MDifferentiable I 𝓘(ℝ, ℝ) g := fun y ↦
    (Manifold.contMDiffAt_deriv_of_contMDiffAt_uncurry (m := 1) (hF (t, y))
      (by norm_num)).mdifferentiableAt one_ne_zero
  have hdg : mextDeriv (RoughForm.ofFunction I g) =
      ((α' : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) := by
    funext y
    refine ContinuousAlternatingMap.ext fun w ↦ ?_
    -- A one-form is evaluated on one-element families `![v]`.
    obtain ⟨v, rfl⟩ : ∃ v : TangentSpace I y, w = ![v] :=
      ⟨w 0, funext fun i ↦ by fin_cases i; rfl⟩
    refine Eq.trans ?_ (hα' y v).symm
    rw [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      Matrix.cons_val_zero]
    exact Manifold.mvfderiv_deriv_apply_of_mvfderiv_eq ((hF (t, y)).of_le (by simp))
      (.of_forall fun s ↦ hdF s y v)
  -- It has integral zero over every connected component, since the integrals of the `F s`
  -- vanish for every `s`.
  have hint (y : M) : ∫ z in connectedComponent y, g z ∂μ = 0 := by
    have h := hasDerivAt_parametric_integral (μ := μ.restrict (connectedComponent y)) (f := F)
      (t₀ := t) fun a ↦ (hF (t, a)).of_le one_le_two
    have h0 : (fun s ↦ ∫ a in connectedComponent y, F s a ∂μ) = fun _ ↦ 0 :=
      funext fun s ↦ setIntegral_connectedComponent_meanZeroPrimitive (α s) y
    rw [h0] at h
    exact h.unique (hasDerivAt_const t 0)
  have hgS : g = meanZeroPrimitive I μ α' := (eq_meanZeroPrimitive_iff hg).2 ⟨hdg, hint⟩
  have hd : DifferentiableAt ℝ (fun s ↦ F s x) t :=
    (contMDiff_iff_contDiff.1 (hF.comp (contMDiff_id.prodMk contMDiff_const))).differentiable
      (by norm_num) t
  simpa only [← congrFun hgS x] using hd.hasDerivAt

end Deriv

end TauCeti
