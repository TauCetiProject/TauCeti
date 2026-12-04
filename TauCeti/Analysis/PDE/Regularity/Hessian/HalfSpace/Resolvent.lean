/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Resolvent
public import TauCeti.Analysis.Sobolev.Trace.OddReflection
public import TauCeti.Analysis.Sobolev.W1p.HyperplaneReflection
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Basic
import TauCeti.Analysis.Sobolev.Trace.Kernel

/-!
# `W^{2,p}` solutions of `u - Δu = f` on a half-space with zero boundary values

Let `E` be a finite-dimensional real inner product space, `1 < p < ∞`, and let
`H = {x | a < x.fst}` be a half-space of the Euclidean product `ℝ × E`, with boundary hyperplane
`{a} × E`. This file solves the Dirichlet problem

`u - Δu = f` in `H`, `u = 0` on `∂H`,

in `W^{2,p}(H) ∩ W^{1,p}_0(H)` for every `f ∈ Lᵖ(H)`, where `Δu` is the trace of the weak Hessian
`D²u`. The solution operator is the bounded linear map

`TauCeti.Wkp.halfSpaceDirichletResolventL : Lᵖ(H) →L[ℝ] W^{2,p}(H)`.

Its values have zero boundary values
(`TauCeti.Wkp.firstOrder_halfSpaceDirichletResolventL_mem_w1p0Submodule`) and solve the equation
(`TauCeti.Wkp.value_sub_trace_halfSpaceDirichletResolventL_ae_eq`), and they are the only such
solutions (`TauCeti.Wkp.eq_halfSpaceDirichletResolventL`): for every `1 ≤ p ≤ ∞`, a function in
`W^{2,p}(H) ∩ W^{1,p}_0(H)` with `u - Δu = 0` vanishes
(`TauCeti.Wkp.eq_zero_of_value_sub_trace_ae_eq_zero_of_normalHalfSpace`).

The solution is given by an explicit formula
(`TauCeti.Wkp.value_halfSpaceDirichletResolventL_ae`): on `H` it is `G₁ ⋆ F`, where `G₁` is the
heat resolvent kernel `TauCeti.heatResolventKernel 1` and `F` is the odd extension of `f`,
`F x = f x` on `H` and `F x = -f (ρ x)` on the other side, `ρ` being the reflection in the
boundary hyperplane. The formula does not depend on `p`, so solutions for different exponents
agree whenever the data do. This is what a fixed-point argument needs in order to improve the
integrability of a strong solution up to a flat boundary portion, as for the whole-space operator
`TauCeti.Wkp.oneSubLaplacianEquiv`.

The same holds on a half-space `H = {x | c < ⟪x, ν⟫}`, `ν ≠ 0`, of any finite-dimensional real
inner product space, for `μ u - Δu = f` with `μ > 0`: the problem has a solution in
`W^{2,p}(H) ∩ W^{1,p}_0(H)` for `1 < p < ∞`
(`TauCeti.Wkp.exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_inner_lt`), and
solutions in `W^{2,p}(H) ∩ W^{1,p}_0(H)` and `W^{2,r}(H) ∩ W^{1,r}_0(H)` of the same equation agree
almost everywhere, for `1 ≤ p, r < ∞`
(`TauCeti.Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq_of_inner_lt`). This is the starting point of
the method of continuity for variable coefficients on half-spaces in the form in which the
`W^{2,p}` estimates near a flat boundary are stated. The proofs are the ones below, with the
reflection `TauCeti.hyperplaneReflection` in the boundary hyperplane and the whole-space operator
`μ - Δ` (`TauCeti.Wkp.smul_valueL_sub_laplacianL_surjective`,
`TauCeti.Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq`).

## The argument

* **Existence.** Let `w ∈ W^{2,p}(ℝ × E)` be the whole-space solution of `w - Δw = F`
  (`TauCeti.Wkp.oneSubLaplacianEquiv`), whose value is `G₁ ⋆ F`
  (`TauCeti.Wkp.value_oneSubLaplacianEquiv_symm_ae`). Since `G₁` is radial
  (`TauCeti.heatResolventKernel_eq_of_norm_eq`) and `ρ` is an affine isometry, `G₁ ⋆ F` is odd
  with respect to `ρ`, like `F`. An odd function in `W^{1,p}(ℝ × E)` restricts to a function in
  `W^{1,p}_0(H)` (`TauCeti.W1p.restrictL_mem_w1p0Submodule_normalHalfSpace_of_odd`), so the
  restriction of `w` to `H` is the solution.
* **Uniqueness.** The odd reflection `v` of a solution `u ∈ W^{2,p}(H) ∩ W^{1,p}_0(H)` of
  `u - Δu = 0` lies in `W^{2,p}(ℝ × E)`
  (`TauCeti.Wkp.exists_value_ae_eq_sub_comp_normalReflection`), and since the trace is invariant
  under conjugation by the linear part of `ρ`
  (`TauCeti.traceCLM_ae_eq_sub_comp_normalReflection`), `v - Δv` is the odd reflection of
  `u - Δu = 0`. As
  `1 - Δ` is injective on `W^{2,p}(ℝ × E)`
  (`TauCeti.Wkp.oneSubLaplacianL_injective`), `v = 0`, so `u = 0`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §9.5 and Lemma 9.16 (regularity up to a flat boundary portion, by reflection).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Lemma 9.2 (extension by reflection across a hyperplane).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Convolution ENNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Odd data -/

section OddExtension

omit [MeasurableSpace E] [BorelSpace E] in
/-- The indicator difference `x ↦ g x - g (ρ x)` is odd with respect to the reflection `ρ` in
the hyperplane `{a} × E`. -/
private theorem sub_comp_normalReflection_odd (a : ℝ) (g : WithLp 2 (ℝ × E) → ℝ)
    (x : WithLp 2 (ℝ × E)) :
    g (normalReflection E a x) - g (normalReflection E a (normalReflection E a x)) =
      -(g x - g (normalReflection E a x)) := by
  rw [normalReflection_normalReflection]
  ring

/-- **Convolution with the heat resolvent kernel preserves oddness across an arbitrary
hyperplane.** If `g` is odd with respect to the reflection `ρ` in `{x | ⟪x, ν⟫ = c}`, so is
`G_λ ⋆ g`. -/
private theorem heatResolventKernel_convolution_hyperplaneReflection (lam : ℝ) (ν : E) (c : ℝ)
    {g : E → ℝ} (hg : ∀ x, g (hyperplaneReflection ν c x) = -g x) (x : E) :
    (heatResolventKernel lam ⋆ g) (hyperplaneReflection ν c x) =
      -(heatResolventKernel lam ⋆ g) x := by
  set R := (ℝ ∙ ν)ᗮ.reflection
  -- `ρ x - t = ρ (x - R t)`, because `ρ = R + v` and `R` is an involution.
  have hρ (t : E) : hyperplaneReflection ν c x - t = hyperplaneReflection ν c (x - R t) := by
    simp only [hyperplaneReflection_eq_reflection_add, map_sub, R,
      Submodule.reflection_reflection]
    abel
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  calc ∫ t, heatResolventKernel lam t * g (hyperplaneReflection ν c x - t)
      = ∫ t, -(heatResolventKernel lam (R t) * g (x - R t)) := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        dsimp only
        rw [hρ, hg, heatResolventKernel_eq_of_norm_eq lam (R.norm_map t).symm]
        ring
    _ = -∫ s, heatResolventKernel lam s * g (x - s) := by
        rw [integral_neg, R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
          fun s => heatResolventKernel lam s * g (x - s)]

/-- The odd extension `f ↦ F` from `Lᵖ(H)` to `Lᵖ(ℝ × E)`, `F = f` on `H` and `F = -f ∘ ρ` on
the other side. -/
private def oddExtensionL (a : ℝ) :
    Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →L[ℝ]
      Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (⊤ : Opens (WithLp 2 (ℝ × E)))) :=
  (ContinuousLinearMap.id ℝ _ - (Lp.compMeasurePreservingₗᵢ ℝ (normalReflection E a)
      (measurePreserving_normalReflection_top a)).toContinuousLinearMap).comp
    (extendByZeroLpₗᵢ ℝ volume (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr le_top)).toContinuousLinearMap

private theorem oddExtensionL_ae (a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    (oddExtensionL a f : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume] fun x =>
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x -
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
          (normalReflection E a x) := by
  set Z := extendByZeroLpₗᵢ ℝ volume
    (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr le_top) f
  have hZ := coeFn_extendByZeroLpₗᵢ ℝ
    (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (le_top : normalHalfSpace (E := E) a ≤ ⊤)) f
  rw [Measure.ae_restrict_coe_opens_top] at hZ
  have hsub := Lp.coeFn_sub Z (Lp.compMeasurePreservingₗᵢ ℝ (normalReflection E a)
    (measurePreserving_normalReflection_top a) Z)
  have hcomp := Lp.coeFn_compMeasurePreserving Z (measurePreserving_normalReflection_top (E := E) a)
  rw [Measure.ae_restrict_coe_opens_top] at hsub hcomp
  filter_upwards [hsub, hcomp, hZ,
    (measurePreserving_normalReflection (E := E) a).quasiMeasurePreserving.ae_eq_comp hZ]
    with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂ h₄
  simp only [oddExtensionL, ContinuousLinearMap.comp_apply, _root_.sub_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [h₁, Pi.sub_apply, Lp.compMeasurePreservingₗᵢ_apply, h₂, h₃, h₄]

end OddExtension

/-! ### The solution operator -/

namespace Wkp

/-- **The solution operator of the Dirichlet problem for `u - Δu = f` on a half-space.** For
`1 < p < ∞` and `f ∈ Lᵖ(H)` on `H = {x | a < x.fst}`, `halfSpaceDirichletResolventL hp hp_top a f`
is the unique `u ∈ W^{2,p}(H)` with zero boundary values solving `u - tr D²u = f` almost
everywhere on `H` (`TauCeti.Wkp.firstOrder_halfSpaceDirichletResolventL_mem_w1p0Submodule`,
`TauCeti.Wkp.value_sub_trace_halfSpaceDirichletResolventL_ae_eq` and
`TauCeti.Wkp.eq_halfSpaceDirichletResolventL`). Its value is the convolution of the heat resolvent
kernel with the odd extension of `f` (`TauCeti.Wkp.value_halfSpaceDirichletResolventL_ae`). -/
def halfSpaceDirichletResolventL (hp : 1 < p) (hp_top : p ≠ ⊤) (a : ℝ) :
    Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →L[ℝ]
      Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2 :=
  (restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤) 2).comp
    ((oneSubLaplacianEquiv (E := WithLp 2 (ℝ × E)) hp hp_top).symm.toContinuousLinearMap.comp
      (oddExtensionL a))

/-- The whole-space solution of `w - Δw = F` restricts to `halfSpaceDirichletResolventL`. -/
private theorem halfSpaceDirichletResolventL_apply (hp : 1 < p) (hp_top : p ≠ ⊤) (a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    halfSpaceDirichletResolventL hp hp_top a f =
      restrictL le_top 2 ((oneSubLaplacianEquiv hp hp_top).symm (oddExtensionL a f)) :=
  (rfl)

/-- The value of the whole-space solution of `w - Δw = F` is `G₁ ⋆ F`. -/
private theorem value_oneSubLaplacianEquiv_symm_oddExtensionL_ae (hp : 1 < p) (hp_top : p ≠ ⊤)
    (a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    (value 2 ((oneSubLaplacianEquiv hp hp_top).symm (oddExtensionL a f)) :
        WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume]
      heatResolventKernel 1 ⋆ fun x =>
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x -
          (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
            (normalReflection E a x) := by
  rw [← convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _)
    (oddExtensionL_ae a f)]
  exact value_oneSubLaplacianEquiv_symm_ae hp hp_top _

/-- **The value of the half-space solution.** On `H`, the value of
`halfSpaceDirichletResolventL hp hp_top a f` is `G₁ ⋆ F`, where `G₁` is the heat resolvent kernel
at `1` and `F` is the odd extension of `f` across the boundary hyperplane: `F = f` on `H` and
`F = -f ∘ ρ` on the other side, `ρ` being the reflection in `{a} × E`. -/
theorem value_halfSpaceDirichletResolventL_ae (hp : 1 < p) (hp_top : p ≠ ⊤) (a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    (value 2 (halfSpaceDirichletResolventL hp hp_top a f) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
      heatResolventKernel 1 ⋆ fun x =>
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x -
          (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
            (normalReflection E a x) := by
  rw [halfSpaceDirichletResolventL_apply]
  exact (value_restrictL_ae le_top 2 _).trans
    (ae_restrict_of_ae (value_oneSubLaplacianEquiv_symm_oddExtensionL_ae hp hp_top a f))

/-- **The half-space solution has zero boundary values**: the first-order part of
`halfSpaceDirichletResolventL hp hp_top a f` lies in `W^{1,p}_0(H)`. -/
theorem firstOrder_halfSpaceDirichletResolventL_mem_w1p0Submodule (hp : 1 < p) (hp_top : p ≠ ⊤)
    (a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    firstOrder 1 (halfSpaceDirichletResolventL hp hp_top a f) ∈
      w1p0Submodule volume (normalHalfSpace (E := E) a) p := by
  set w := (oneSubLaplacianEquiv hp hp_top).symm (oddExtensionL a f)
  -- The value of `w` is `G₁ ⋆ F`, which is odd with respect to `ρ` because `F` is.
  have hconv := value_oneSubLaplacianEquiv_symm_oddExtensionL_ae hp hp_top a f
  have hodd : ∀ᵐ x ∂volume, W1p.value (lowerOrder 1 w) (normalReflection E a x) =
      -W1p.value (lowerOrder 1 w) x := by
    rw [value_lowerOrder_one]
    filter_upwards [hconv,
      (measurePreserving_normalReflection (E := E) a).quasiMeasurePreserving.ae_eq_comp hconv]
      with x h₁ h₂
    simp only [Function.comp_apply] at h₂
    rw [h₁, h₂, normalReflection_eq_hyperplaneReflection]
    exact heatResolventKernel_convolution_hyperplaneReflection 1 _ a (fun y => by
      rw [← normalReflection_eq_hyperplaneReflection]
      exact sub_comp_normalReflection_odd a _ y) x
  rw [halfSpaceDirichletResolventL_apply, firstOrder_one, lowerOrder_restrictL, restrictL_one]
  exact W1p.restrictL_mem_w1p0Submodule_normalHalfSpace_of_odd hp_top a _ hodd

/-- **The half-space solution solves `u - Δu = f`**: for
`u = halfSpaceDirichletResolventL hp hp_top a f`, `u - tr D²u = f` almost everywhere on `H`. -/
theorem value_sub_trace_halfSpaceDirichletResolventL_ae_eq (hp : 1 < p) (hp_top : p ≠ ⊤)
    (a : ℝ)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    (fun x => value 2 (halfSpaceDirichletResolventL hp hp_top a f) x -
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (iteratedGradient 1 (halfSpaceDirichletResolventL hp hp_top a f) x))
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)] f := by
  set w := (oneSubLaplacianEquiv hp hp_top).symm (oddExtensionL a f)
  have hH : MeasurableSet (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) :=
    (normalHalfSpace (E := E) a).isOpen.measurableSet
  -- On the whole space, `w - Δw = F`, and `F = f` on `H`.
  have hw := oneSubLaplacianL_ae w
  rw [oneSubLaplacianL_oneSubLaplacianEquiv_symm] at hw
  rw [halfSpaceDirichletResolventL_apply]
  filter_upwards [value_restrictL_ae le_top 2 w, iteratedGradient_restrictL_ae le_top 1 w,
    ae_restrict_of_ae hw, ae_restrict_of_ae (oddExtensionL_ae a f), ae_restrict_mem hH]
    with x h₁ h₂ h₃ h₄ hx
  rw [h₁, h₂, ← h₃, h₄, indicator_of_mem hx,
    indicator_of_notMem (normalReflection_notMem_normalHalfSpace hx), sub_zero]

/-! ### Uniqueness -/

/-- **Uniqueness for the Dirichlet problem for `u - Δu` on a half-space.** For every
`1 ≤ p ≤ ∞`, a function `u ∈ W^{2,p}(H)` on `H = {x | a < x.fst}` whose first-order part lies in
`W^{1,p}_0(H)` and which solves `u - tr D²u = 0` almost everywhere on `H` vanishes. -/
theorem eq_zero_of_value_sub_trace_ae_eq_zero_of_normalHalfSpace {a : ℝ}
    {u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2}
    (hu : firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p)
    (heq : (fun x => value 2 u x - LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x))
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)] 0) :
    u = 0 := by
  set H := (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  have hH : MeasurableSet H := (normalHalfSpace (E := E) a).isOpen.measurableSet
  obtain ⟨v, hv, hvD⟩ := exists_value_ae_eq_sub_comp_normalReflection u hu
  -- `k` is `u - Δu`, extended by zero off `H`; it vanishes almost everywhere.
  set k : WithLp 2 (ℝ × E) → ℝ := H.indicator fun x =>
    value 2 u x - LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x)
  have hk : k =ᵐ[volume] 0 := by
    have h := (ae_eq_restrict_iff_indicator_ae_eq hH).1 heq
    rwa [indicator_zero'] at h
  have hkI (y : WithLp 2 (ℝ × E)) : H.indicator (value 2 u) y -
      H.indicator (fun x => traceCLM ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x)) y = k y := by
    by_cases hy : y ∈ H
    · simp only [k, indicator_of_mem hy, traceCLM_apply]
    · simp only [k, indicator_of_notMem hy, sub_zero]
  -- `v - Δv` is the odd reflection `k - k ∘ ρ` of `u - Δu`, since `tr (R ∘ M ∘ R) = tr M`.
  have hv0 : oneSubLaplacianL v = 0 := by
    refine Lp.ext ?_
    rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top]
    filter_upwards [oneSubLaplacianL_ae v, hv, traceCLM_ae_eq_sub_comp_normalReflection hvD, hk,
      (measurePreserving_normalReflection (E := E) a).quasiMeasurePreserving.ae_eq_comp hk,
      (Lp.coeFn_zero ℝ p _).filter_mono Measure.ae_le_ae_restrict_coe_opens_top]
      with x h₁ h₂ h₃ h₄ h₅ h₆
    simp only [Function.comp_apply, Pi.sub_apply, Pi.zero_apply] at h₃ h₄ h₅
    rw [h₁, h₂, h₆, Pi.zero_apply, ← traceCLM_apply, h₃]
    linear_combination hkI x - hkI (normalReflection E a x) + h₄ - h₅
  have hv' : v = 0 := oneSubLaplacianL_injective (by rw [hv0, map_zero])
  subst hv'
  -- On `H`, the value of `v = 0` is that of `u`.
  refine ext 2 (Lp.ext ?_)
  have h0 := (value_zero_ae (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (Omega := ⊤) (p := p)
    2).filter_mono Measure.ae_le_ae_restrict_coe_opens_top
  filter_upwards [ae_restrict_of_ae hv, ae_restrict_of_ae h0, ae_restrict_mem hH,
    value_zero_ae (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (Omega := normalHalfSpace a)
      (p := p) 2] with x h₁ h₂ hx h₃
  rw [Pi.zero_apply] at h₂ h₃
  rw [h₂, indicator_of_mem hx, indicator_of_notMem (normalReflection_notMem_normalHalfSpace hx),
    sub_zero] at h₁
  rw [h₃, ← h₁]

/-- **The half-space solution is the only one.** For `1 < p < ∞`, every `u ∈ W^{2,p}(H)` on
`H = {x | a < x.fst}` whose first-order part lies in `W^{1,p}_0(H)` and which solves
`u - tr D²u = f` almost everywhere on `H` is `halfSpaceDirichletResolventL hp hp_top a f`. -/
theorem eq_halfSpaceDirichletResolventL (hp : 1 < p) (hp_top : p ≠ ⊤) {a : ℝ}
    {u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2}
    {f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))}
    (hu : firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p)
    (heq : (fun x => value 2 u x - LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x))
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)] f) :
    u = halfSpaceDirichletResolventL hp hp_top a f := by
  set w := halfSpaceDirichletResolventL hp hp_top a f
  refine sub_eq_zero.1 (eq_zero_of_value_sub_trace_ae_eq_zero_of_normalHalfSpace ?_ ?_)
  · rw [firstOrder_sub, ← ClosedSubmodule.mem_toSubmodule_iff]
    exact Submodule.sub_mem _ hu
      (firstOrder_halfSpaceDirichletResolventL_mem_w1p0Submodule hp hp_top a f)
  · filter_upwards [Lp.coeFn_sub (value 2 u) (value 2 w), iteratedGradient_sub 1 u w ▸
      Lp.coeFn_sub (iteratedGradient 1 u) (iteratedGradient 1 w), heq,
      value_sub_trace_halfSpaceDirichletResolventL_ae_eq hp hp_top a f] with x h₁ h₂ h₃ h₄
    rw [value_sub, h₁, h₂, Pi.sub_apply, Pi.sub_apply, ContinuousLinearMap.toLinearMap_sub, map_sub,
      Pi.zero_apply]
    linear_combination h₃ - h₄

end Wkp

/-! ### Arbitrary half-spaces and `μ - Δ` -/

section Hyperplane

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The odd extension of `f ∈ Lᵖ(H)` across the boundary of `H = {x | c < ⟪x, ν⟫}`,
`F = f` on `H` and `F = -f ∘ ρ` on the other side, lies in `Lᵖ` of the whole space. -/
private theorem exists_lp_ae_eq_indicator_sub_indicator_comp_hyperplaneReflection {p : ℝ≥0∞}
    (ν : F) (c : ℝ) (H : Opens F) (f : Lp ℝ p (volume.restrict (H : Set F))) :
    ∃ G : Lp ℝ p ((volume : Measure F).restrict (⊤ : Opens F)),
      (G : F → ℝ) =ᵐ[volume] fun x => (H : Set F).indicator f x -
        (H : Set F).indicator f (hyperplaneReflection ν c x) := by
  have hf : MemLp f p (volume.restrict (univ ∩ (H : Set F))) := by
    rw [univ_inter]
    exact Lp.memLp f
  have hG : MemLp (fun x => (H : Set F).indicator f x -
      (H : Set F).indicator f (hyperplaneReflection ν c x)) p
      ((volume : Measure F).restrict (⊤ : Opens F)) := by
    rw [Measure.restrict_coe_opens_top]
    simpa only [Measure.restrict_univ] using
      memLp_indicator_sub_indicator_comp_hyperplaneReflection H.isOpen.measurableSet
        MeasurableSet.univ (mapsTo_univ _ _) hf hf
  refine ⟨hG.toLp _, ?_⟩
  rw [← Measure.ae_restrict_coe_opens_top]
  exact hG.coeFn_toLp

omit [MeasurableSpace F] [BorelSpace F] in
/-- The trace of the weak Hessian of an odd reflection is the odd reflection of the trace: if
`W = 1_H D - R ∘ (1_H D ∘ ρ) ∘ R` with `R = (ℝ ∙ ν)ᗮ.reflection`, then
`tr W = 1_H tr D - (1_H tr D) ∘ ρ`, since `tr (R ∘ M ∘ R) = tr M`. -/
private theorem trace_indicator_sub_reflection_comp (ν : F) (c : ℝ) (H : Set F) (D : F → F →L[ℝ] F)
    (x : F) :
    LinearMap.trace ℝ F ((H.indicator D x - ((ℝ ∙ ν)ᗮ.reflection : F →L[ℝ] F) ∘L
        H.indicator D (hyperplaneReflection ν c x) ∘L ((ℝ ∙ ν)ᗮ.reflection : F →L[ℝ] F) :
          F →L[ℝ] F) : F →ₗ[ℝ] F) =
      H.indicator (fun y => LinearMap.trace ℝ F (D y : F →ₗ[ℝ] F)) x -
        H.indicator (fun y => LinearMap.trace ℝ F (D y : F →ₗ[ℝ] F))
          (hyperplaneReflection ν c x) := by
  set R : F →L[ℝ] F := ((ℝ ∙ ν)ᗮ.reflection : F →L[ℝ] F)
  have hRR : (R : F →ₗ[ℝ] F) ∘ₗ (R : F →ₗ[ℝ] F) = LinearMap.id := by
    ext y
    simp [R]
  have hconj (M : F →L[ℝ] F) :
      LinearMap.trace ℝ F ((R ∘L M ∘L R : F →L[ℝ] F) : F →ₗ[ℝ] F) =
        LinearMap.trace ℝ F (M : F →ₗ[ℝ] F) := by
    rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.trace_comp_comm',
      LinearMap.comp_assoc, hRR, LinearMap.comp_id]
  rw [ContinuousLinearMap.toLinearMap_sub, map_sub, hconj]
  congr 1
  · by_cases hx : x ∈ H <;> simp [hx]
  · by_cases hx : hyperplaneReflection ν c x ∈ H <;> simp [hx]

namespace Wkp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`μ - Δ` is onto on a half-space, with zero boundary values.** Let `H = {x | c < ⟪x, ν⟫}`
with `ν ≠ 0`, let `1 < p < ∞` and `μ > 0`. For every `f ∈ Lᵖ(H)` there is `u ∈ W^{2,p}(H)` whose
first-order part lies in `W^{1,p}_0(H)` and with `μ u - tr D²u = f` almost everywhere on `H`: the
restriction to `H` of the whole-space solution with the odd extension of `f` as datum. -/
theorem exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) {ν : F} (hν : ν ≠ 0) {c : ℝ} {H : Opens F}
    (hH : ∀ x, x ∈ H ↔ c < ⟪x, ν⟫_ℝ) {μ : ℝ} (hμ : 0 < μ)
    (f : Lp ℝ p (volume.restrict (H : Set F))) :
    ∃ u : Wkp (volume : Measure F) H p 2, firstOrder 1 u ∈ w1p0Submodule volume H p ∧
      ∀ᵐ x ∂volume.restrict (H : Set F),
        μ * value 2 u x - LinearMap.trace ℝ F (iteratedGradient 1 u x) = f x := by
  set ρ := hyperplaneReflection ν c
  have hρm : MeasurePreserving ρ volume volume := measurePreserving_hyperplaneReflection volume ν c
  obtain ⟨G, hG⟩ := exists_lp_ae_eq_indicator_sub_indicator_comp_hyperplaneReflection ν c H f
  obtain ⟨w, hw⟩ := smul_valueL_sub_laplacianL_surjective (E := F) hp hp_top hμ G
  -- The value of `w` is `G_μ ⋆ F`, which is odd with respect to `ρ` because `F` is.
  have hconv : (value 2 w : F → ℝ) =ᵐ[volume] heatResolventKernel μ ⋆ fun x =>
      (H : Set F).indicator f x - (H : Set F).indicator f (ρ x) := by
    refine (heatResolventKernel_convolution_smul_valueL_sub_laplacianL_ae_eq hp_top hμ w).symm.trans
      ?_
    rw [hw, convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hG]
  have hodd : ∀ᵐ x ∂volume, W1p.value (lowerOrder 1 w) (ρ x) = -W1p.value (lowerOrder 1 w) x := by
    rw [value_lowerOrder_one]
    filter_upwards [hconv, hρm.quasiMeasurePreserving.ae_eq_comp hconv] with x h₁ h₂
    simp only [Function.comp_apply] at h₂
    rw [h₁, h₂]
    exact heatResolventKernel_convolution_hyperplaneReflection μ ν c (fun y => by
      simp only [ρ, hyperplaneReflection_hyperplaneReflection]
      ring) x
  refine ⟨restrictL (le_top : H ≤ ⊤) 2 w, ?_, ?_⟩
  · rw [firstOrder_one, lowerOrder_restrictL, restrictL_one]
    exact W1p.restrictL_mem_w1p0Submodule_of_odd hp_top hH _ hodd
  · -- On the whole space `μ w - Δw = F`, and `F = f` on `H`.
    have hw' := smul_valueL_sub_laplacianL_ae μ w
    rw [hw] at hw'
    filter_upwards [value_restrictL_ae le_top 2 w, iteratedGradient_restrictL_ae le_top 1 w,
      ae_restrict_of_ae hw', ae_restrict_of_ae hG, ae_restrict_mem H.isOpen.measurableSet]
      with x h₁ h₂ h₃ h₄ hx
    rw [h₁, h₂, ← h₃, h₄, indicator_of_mem hx,
      indicator_of_notMem (hyperplaneReflection_notMem hν hH hx), sub_zero]

/-- **Solutions of `μ u - Δu = f` on a half-space agree across exponents.** Let
`H = {x | c < ⟪x, ν⟫}` with `ν ≠ 0`, let `1 ≤ p, r < ∞` and `μ > 0`. If `v ∈ W^{2,p}(H)` and
`w ∈ W^{2,r}(H)` have first-order parts in `W^{1,p}_0(H)` and `W^{1,r}_0(H)` and satisfy
`μ v - tr D²v = μ w - tr D²w` almost everywhere on `H`, then `v = w` almost everywhere on `H`. In
particular (`r = p`) the problem `μ u - Δu = f`, `u = 0` on `∂H`, has at most one solution. -/
theorem value_ae_eq_of_smul_value_sub_trace_ae_eq_of_inner_lt {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hp_top : p ≠ ⊤) (hr_top : r ≠ ⊤) {ν : F} (hν : ν ≠ 0) {c : ℝ} {H : Opens F}
    (hH : ∀ x, x ∈ H ↔ c < ⟪x, ν⟫_ℝ) {μ : ℝ} (hμ : 0 < μ)
    {v : Wkp (volume : Measure F) H p 2} {w : Wkp (volume : Measure F) H r 2}
    (hv : firstOrder 1 v ∈ w1p0Submodule volume H p)
    (hw : firstOrder 1 w ∈ w1p0Submodule volume H r)
    (h : ∀ᵐ x ∂volume.restrict (H : Set F),
      μ * value 2 v x - LinearMap.trace ℝ F (iteratedGradient 1 v x) =
        μ * value 2 w x - LinearMap.trace ℝ F (iteratedGradient 1 w x)) :
    (value 2 v : F → ℝ) =ᵐ[volume.restrict (H : Set F)] value 2 w := by
  have hρm : MeasurePreserving (hyperplaneReflection ν c) volume volume :=
    measurePreserving_hyperplaneReflection volume ν c
  have hHm : MeasurableSet (H : Set F) := H.isOpen.measurableSet
  obtain ⟨V, hVv, hVD⟩ := exists_value_ae_eq_sub_comp_hyperplaneReflection hν hH v hv
  obtain ⟨W, hWv, hWD⟩ := exists_value_ae_eq_sub_comp_hyperplaneReflection hν hH w hw
  -- `μ v - Δv` and `μ w - Δw`, extended by zero off `H`, agree.
  have hk : (H : Set F).indicator (fun x => μ * value 2 v x -
        LinearMap.trace ℝ F (iteratedGradient 1 v x)) =ᵐ[volume]
      (H : Set F).indicator (fun x => μ * value 2 w x -
        LinearMap.trace ℝ F (iteratedGradient 1 w x)) :=
    (ae_eq_restrict_iff_indicator_ae_eq hHm).1 h
  -- `μ U - ΔU` is the odd reflection of `μ u - Δu` for the odd reflection `U` of `u`, since
  -- `tr (R ∘ M ∘ R) = tr M`.
  have hodd : ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : Wkp (volume : Measure F) H q 2)
      (U : Wkp (volume : Measure F) ⊤ q 2),
      (value 2 U : F → ℝ) =ᵐ[volume] (fun x => (H : Set F).indicator (value 2 u) x -
          (H : Set F).indicator (value 2 u) (hyperplaneReflection ν c x)) →
      (iteratedGradient 1 U : F → F →L[ℝ] F) =ᵐ[volume] (fun x =>
        (H : Set F).indicator (iteratedGradient 1 u) x -
          ((ℝ ∙ ν)ᗮ.reflection : F →L[ℝ] F) ∘L
            (H : Set F).indicator (iteratedGradient 1 u) (hyperplaneReflection ν c x) ∘L
            ((ℝ ∙ ν)ᗮ.reflection : F →L[ℝ] F)) →
      ∀ᵐ x ∂volume, μ * value 2 U x - LinearMap.trace ℝ F (iteratedGradient 1 U x) =
        (H : Set F).indicator (fun y => μ * value 2 u y -
            LinearMap.trace ℝ F (iteratedGradient 1 u y)) x -
          (H : Set F).indicator (fun y => μ * value 2 u y -
            LinearMap.trace ℝ F (iteratedGradient 1 u y)) (hyperplaneReflection ν c x) := by
    intro q _ u U hUv hUD
    filter_upwards [hUv, hUD] with x h₁ h₂
    rw [h₁, h₂, trace_indicator_sub_reflection_comp]
    by_cases hx : x ∈ (H : Set F) <;> by_cases hρx : hyperplaneReflection ν c x ∈ (H : Set F) <;>
      simp only [indicator_of_mem, indicator_of_notMem, hx, hρx, not_false_eq_true] <;> ring
  -- So `V` and `W` solve the same whole-space equation, and agree.
  have hVW : (value 2 V : F → ℝ) =ᵐ[volume] value 2 W := by
    refine value_ae_eq_of_smul_value_sub_trace_ae_eq hp_top hr_top hμ ?_
    filter_upwards [hodd v V hVv hVD, hodd w W hWv hWD, hk,
      hρm.quasiMeasurePreserving.ae_eq_comp hk] with x h₁ h₂ h₃ h₄
    simp only [Function.comp_apply] at h₄
    rw [h₁, h₂, h₃, h₄]
  -- On `H`, `V` is `v` and `W` is `w`.
  filter_upwards [ae_restrict_of_ae hVv, ae_restrict_of_ae hWv, ae_restrict_of_ae hVW,
    ae_restrict_mem hHm] with x h₁ h₂ h₃ hx
  rw [indicator_of_mem hx, indicator_of_notMem (hyperplaneReflection_notMem hν hH hx), sub_zero]
    at h₁ h₂
  rw [← h₁, ← h₂, h₃]

end Wkp

end Hyperplane

end TauCeti
