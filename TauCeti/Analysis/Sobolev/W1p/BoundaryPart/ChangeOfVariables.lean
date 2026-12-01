/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.GraphFlattening.Basic
public import TauCeti.Analysis.Sobolev.W1p.BoundaryPart
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Affine
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Affine.Scaling
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Changes of variables in the spaces `W^{1,p}_Γ(Ω)`

The space `W^{1,p}_Γ(Ω)` (`TauCeti.w1pVanishingOnSubmodule`), the `W^{1,p}(Ω)`-norm closure of
restricted test functions supported away from `closure Γ`, is transported by changes of
variables: if `p < ∞`, `Φ` is smooth and proper, maps `U` injectively into `V`, has derivative
bounded on `U` and Jacobian determinant bounded away from zero on `U`, and `u ∈ W^{1,p}_Γ(V)`, then
`u ∘ Φ ∈ W^{1,p}_{Φ⁻¹(Γ)}(U)` (`TauCeti.W1p.compL_mem_w1pVanishingOnSubmodule`). The composite
`φ ∘ Φ` of a generator `φ` is again a generator, since `tsupport (φ ∘ Φ) ⊆ Φ⁻¹(tsupport φ)` misses
`Φ⁻¹(closure Γ) ⊇ closure (Φ⁻¹(Γ))`, and the composition operator is continuous.

With an inverse change of variables this is an equivalence. For an invertible affine change of
variables `x ↦ B x + b` between finite-dimensional inner product spaces, it gives the invariance
of `W^{1,p}_Γ` under rigid motions, dilations, and general affine automorphisms of `(Ω, Γ)` for
every exponent `1 ≤ p ≤ ∞` (`TauCeti.Wkp.compAffineEquiv_mem_w1pVanishingOnSubmodule_iff`). For
non-affine smooth proper measure-preserving changes of variables `Φ` satisfying `U = Φ⁻¹(V)` with
uniformly bounded derivative `‖fderiv ℝ Φ x‖ ≤ M` on `U` (and `LocallyLipschitzOn U Φ`), the
transport also holds for every exponent `1 ≤ p ≤ ∞`
(`TauCeti.W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule`), and
for rigid motions `TauCeti.W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule_iff` gives the
equivalence for `W1p.compAffineIsometryEquivL`.

For finite `p`, smoothness of a proper measure-preserving `Φ` can be replaced by a local Lipschitz
bound (`TauCeti.W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_of_locallyLipschitz`). The
composite `φ ∘ Φ` of a generator is then only locally Lipschitz, with compact support missing
`closure (Φ⁻¹(Γ))`, which suffices for membership in `W^{1,p}_{Φ⁻¹(Γ)}(U)`
(`TauCeti.W1p.mem_w1pVanishingOnSubmodule_of_locallyLipschitz`). For a homeomorphism whose inverse
is locally Lipschitz too, this is an equivalence. Its main instance is the shear
`(t, y) ↦ (t - γ y, y)` of `ℝ × F` by a Lipschitz `γ` (`TauCeti.graphFlattening`), which carries the
region above the graph of `γ` onto a half-space and is not differentiable where `γ` is not: Sobolev
functions vanishing on a part of a Lipschitz graph correspond to Sobolev functions vanishing on the
matching part of the flat boundary. At `p = ∞` the transport fails for such shears: for
`γ y = |y|` on `ℝ × ℝ` and `Γ = ∅`, composing a test function whose `t`-derivative does not vanish
on the line `y = 0` with the shear creates a jump of the gradient across that line, which no
`W^{1,∞}`-limit of smooth functions has.

The same transport carries Poincaré–Friedrichs inequalities `‖u‖_{Lᵖ(Ω)} ≤ C ‖∇u‖_{Lᵖ(Ω)}` on
`W^{1,p}_Γ(Ω)`. Precomposition with a linear automorphism `e` multiplies both `Lᵖ` norms by the same
power of `|det e|`, and multiplies the gradient by `e*` inside, so a constant `C` for
`(e⁻¹(Ω), e⁻¹(Γ))` gives the constant `‖e‖ C` for `(Ω, Γ)`.

Under the dilation by `r ≠ 0`, the dilate `u (r • ·)` of `u ∈ W^{1,p}_{r Γ}(r V)` lies in
`W^{1,p}_Γ(V)`, its `Lᵖ` norm is `|r|^{-n/p} ‖u‖_p` and that of its gradient is
`|r|^{1 - n/p} ‖∇u‖_p`, where `n` is the dimension. So a Poincaré–Friedrichs inequality
`‖v‖_p ≤ C ‖∇v‖_p` on `W^{1,p}_Γ(V)` is equivalent to `‖u‖_p ≤ |r| C ‖∇u‖_p` on
`W^{1,p}_{r Γ}(r V)`: the Poincaré–Friedrichs constant scales linearly under dilation
(`TauCeti.W1p.forall_norm_value_le_mul_norm_gradient_iff_of_eq_smul`).

## Main results

* `TauCeti.W1p.compL_mem_w1pVanishingOnSubmodule`: for `p < ∞`, precomposition with a smooth
  proper change of variables admissible for `W1p.compL` maps `W^{1,p}_Γ(V)` into
  `W^{1,p}_{Φ⁻¹(Γ)}(U)`.
* `TauCeti.W1p.compL_mem_w1pVanishingOnSubmodule_iff`: the equivalence for a change of variables
  with a smooth proper inverse.
* `TauCeti.W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule`: smooth proper measure-preserving
  changes of variables with `U = Φ⁻¹(V)` and uniformly bounded derivative on `U`, for every
  exponent `1 ≤ p ≤ ∞`.
* `TauCeti.W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule_iff`: rigid motions for every
  exponent `1 ≤ p ≤ ∞`.
* `TauCeti.W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_of_locallyLipschitz`: for
  `p < ∞`, locally Lipschitz proper measure-preserving changes of variables, with the equivalence
  `TauCeti.W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_iff` for homeomorphisms.
* `TauCeti.W1p.compMeasurePreservingL_graphFlattening_mem_w1pVanishingOnSubmodule_iff`: for
  `p < ∞`, invariance of `W^{1,p}_Γ` under the shears flattening Lipschitz graphs.
* `TauCeti.Wkp.compAffineEquiv_mem_w1pVanishingOnSubmodule`,
  `TauCeti.Wkp.compAffineEquiv_mem_w1pVanishingOnSubmodule_iff`: invariance of `W^{1,p}_Γ` under
  invertible affine maps `x ↦ B x + b` between distinct spaces for every exponent `1 ≤ p ≤ ∞`.
* `W1p.norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_continuousLinearEquiv`,
  in the namespace `TauCeti`: a Poincaré–Friedrichs inequality `‖u‖_p ≤ C ‖∇u‖_p` on
  `W^{1,p}_{e⁻¹(Γ)}(e⁻¹(V))` gives one with constant `‖e‖ C` on `W^{1,p}_Γ(V)`, for a linear
  automorphism `e`.
* `TauCeti.W1p.forall_norm_value_le_mul_norm_gradient_iff_of_eq_smul`: the Poincaré–Friedrichs
  constant of `(r V, r Γ)` is `|r|` times that of `(V, Γ)`, for `1 ≤ p < ∞`.

## References

* S. Bauer, D. Pauly, M. Schomburg, *The Maxwell compactness property in bounded weak Lipschitz
  domains with mixed boundary conditions*, SIAM J. Math. Anal. 48 (2016), Lemma 3.1 and
  Appendix A (boundary parts are transported by bi-Lipschitz charts).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology ContDiff Pointwise

namespace TauCeti

/-- **The generator argument.** A continuous linear operator `T : W^{1,p}(V) → W^{1,p}(U)` that
sends the restriction of each test function `φ` to the restriction of `φ ∘ Φ`, for a smooth proper
`Φ`, maps `W^{1,p}_Γ(V)` into `W^{1,p}_{Φ⁻¹(Γ)}(U)`: the support of `φ ∘ Φ` lies in
`Φ⁻¹(tsupport φ)`, which misses `Φ⁻¹(closure Γ) ⊇ closure (Φ⁻¹(Γ))`. -/
private theorem map_mem_w1pVanishingOnSubmodule_of_compOfIsProperMap {D D' : Type*}
    [MeasurableSpace D] [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    [BorelSpace D] {mu : Measure D} [mu.IsAddHaarMeasure] [MeasurableSpace D']
    [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D'] [BorelSpace D']
    {nu : Measure D'} [nu.IsAddHaarMeasure] {U : Opens D} {V : Opens D'} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {Φ : D → D'} (hΦc : ContDiff ℝ ∞ Φ) (hΦp : IsProperMap Φ)
    (T : W1p nu V p →L[ℝ] W1p mu U p)
    (hT : ∀ φ : 𝓓((⊤ : Opens D'), ℝ),
      T (W1p.restrictL (le_top : V ≤ ⊤) (W1p.ofTestFunctionₗ nu ⊤ p φ)) =
        W1p.restrictL (le_top : U ≤ ⊤)
          (W1p.ofTestFunctionₗ mu ⊤ p (φ.compOfIsProperMap hΦc.contDiffOn hΦp (subset_univ _))))
    {Γ : Set D'} {u : W1p nu V p} (hu : u ∈ w1pVanishingOnSubmodule nu V p Γ) :
    T u ∈ w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ) := by
  refine w1pVanishingOnSubmodule_subset_of_isClosed
    ((w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ)).isClosed.preimage T.continuous)
    (fun φ hφ => ?_) hu
  rw [mem_preimage, hT]
  exact W1p.restrictL_ofTestFunctionₗ_mem_w1pVanishingOnSubmodule
    (((hφ.preimage Φ).mono_left
      (φ.tsupport_compOfIsProperMap_subset hΦc.contDiffOn hΦp _)).mono_right
        (hΦp.continuous.closure_preimage_subset Γ))

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {U V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Γ : Set E}

section ChangeOfVariables

variable {L c : ℝ} (Φ : E → E) (hp : p ≠ ⊤) (hΦ : DifferentiableOn ℝ Φ U) (hinj : InjOn Φ U)
  (hmaps : MapsTo Φ U V) (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L) (hc : 0 < c)
  (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|)

/-- **Changes of variables preserve vanishing on a boundary part.** Let `p < ∞`, and let `Φ` be
a change of variables admissible for `W1p.compL`: it maps `U` injectively into `V`, with
`‖fderiv Φ‖ ≤ L` and `0 < c ≤ |det fderiv Φ|` on `U`. If `Φ` is moreover smooth and proper,
precomposition with `Φ` maps `W^{1,p}_Γ(V)` into `W^{1,p}_{Φ⁻¹(Γ)}(U)`. -/
theorem W1p.compL_mem_w1pVanishingOnSubmodule (hΦc : ContDiff ℝ ∞ Φ) (hΦp : IsProperMap Φ)
    {u : W1p mu V p} (hu : u ∈ w1pVanishingOnSubmodule mu V p Γ) :
    W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u ∈ w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ) := by
  refine map_mem_w1pVanishingOnSubmodule_of_compOfIsProperMap hΦc hΦp _ (fun φ => ?_) hu
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_compL_ae Φ hp hΦ hinj hmaps hL hc hdet _,
    ae_comp_of_map_absolutelyContinuous (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn mu U.isOpen hΦ hinj hmaps hc hdet))
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : V ≤ ⊤) φ),
    W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : U ≤ ⊤) _]
    with x h1 h2 h3
  rw [h1, h2, h3, TestFunction.compOfIsProperMap_apply, Function.comp_apply]

/-- **Invariance of `W^{1,p}_Γ` under changes of variables.** Let `p < ∞`. If `Φ` and `Ψ` are
smooth and proper, `Φ` maps `U` injectively into `V`, `Ψ` maps `V` into `U`, both have bounded
derivative and Jacobian determinant bounded away from zero on their domains, and `Φ ∘ Ψ = id`,
then `u ∘ Φ` lies in `W^{1,p}_{Φ⁻¹(Γ)}(U)` exactly when `u` lies in `W^{1,p}_Γ(V)`. -/
theorem W1p.compL_mem_w1pVanishingOnSubmodule_iff {Ψ : E → E} {L' c' : ℝ}
    (hΦc : ContDiff ℝ ∞ Φ) (hΦp : IsProperMap Φ) (hΨc : ContDiff ℝ ∞ Ψ) (hΨp : IsProperMap Ψ)
    (hΨmaps : MapsTo Ψ V U) (hΨL : ∀ y ∈ (V : Set E), ‖fderiv ℝ Ψ y‖ ≤ L') (hc' : 0 < c')
    (hΨdet : ∀ y ∈ (V : Set E), c' ≤ |(fderiv ℝ Ψ y).det|) (hΦΨ : Function.RightInverse Ψ Φ)
    {u : W1p mu V p} :
    W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u ∈ w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ) ↔
      u ∈ w1pVanishingOnSubmodule mu V p Γ := by
  refine ⟨fun hu => ?_, W1p.compL_mem_w1pVanishingOnSubmodule Φ hp hΦ hinj hmaps hL hc hdet
    hΦc hΦp⟩
  have hΨ : DifferentiableOn ℝ Ψ V := (hΨc.differentiable (by simp)).differentiableOn
  have hΨinj : InjOn Ψ V := hΦΨ.injective.injOn
  have h := W1p.compL_mem_w1pVanishingOnSubmodule Ψ hp hΨ hΨinj hΨmaps hΨL hc' hΨdet hΨc hΨp hu
  rwa [← preimage_comp, hΦΨ.comp_eq_id, preimage_id,
    W1p.compL_compL_of_leftInvOn Ψ hp hΨ hΨinj hΨmaps hΨL hc' hΨdet hΦ hinj hmaps hL hc hdet
      (fun y _ => hΦΨ y)] at h

end ChangeOfVariables

/-! ### Affine changes of variables: rigid motions and dilations -/

/-- **Affine changes of variables transport `W^{1,p}_Γ` membership**, for every exponent
`1 ≤ p ≤ ∞`: for a continuous linear equivalence `B : E ≃L[ℝ] E'`, `b : E'`, and
`U = (fun x => B x + b) ⁻¹' V`, precomposition along `x => B x + b` maps `W^{1,p}_Γ(V)` into
`W^{1,p}_{(fun x => B x + b)⁻¹(Γ)}(U)`. -/
theorem Wkp.compAffineEquiv_mem_w1pVanishingOnSubmodule {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {nu : Measure E'} [nu.IsAddHaarMeasure]
    {V : Opens E'} (mu : Measure E) [mu.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUV : (U : Set E) = (fun x => B x + b) ⁻¹' V) {Γ : Set E'} {u : W1p nu V p}
    (hu : u ∈ w1pVanishingOnSubmodule nu V p Γ) :
    (Wkp.compAffineEquiv mu B b hUV 1 u : W1p mu U p) ∈
      w1pVanishingOnSubmodule mu U p ((fun x => B x + b) ⁻¹' Γ) := by
  have hΦc : ContDiff ℝ ∞ (fun x => B x + b) := (B : E →L[ℝ] E').contDiff.add contDiff_const
  have hΦp : IsProperMap (fun x => B x + b) :=
    ((B.toHomeomorph).trans (Homeomorph.addRight b)).isProperMap
  -- `Wkp _ _ p 1` is definitionally `W1p _ _ p` via semireducible `sobolevStage 0`.
  let T : W1p nu V p →L[ℝ] W1p mu U p :=
    (Wkp.compAffineEquiv (ν := nu) (p := p) mu B b hUV 1).toContinuousLinearMap
  refine map_mem_w1pVanishingOnSubmodule_of_compOfIsProperMap hΦc hΦp T (fun φ => ?_) hu
  refine W1p.ext_value (Lp.ext ?_)
  let φV : W1p nu V p := W1p.restrictL (le_top : V ≤ ⊤) (W1p.ofTestFunctionₗ nu ⊤ p φ)
  have h1 : (W1p.value (T φV) : E → ℝ) =ᵐ[mu.restrict U] fun x => W1p.value φV (B x + b) :=
    W1p.value_compAffineEquiv_ae mu B b hUV φV
  have hqmp := Measure.quasiMeasurePreserving_continuousLinearEquiv_add_restrict mu nu B b
    (hUV ▸ mapsTo_preimage _ _)
  filter_upwards [h1,
    hqmp.ae (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := nu) (p := p) (le_top : V ≤ ⊤) φ),
    W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : U ≤ ⊤) _]
    with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, TestFunction.compOfIsProperMap_apply, Function.comp_apply]

/-- **Invariance of `W^{1,p}_Γ` under affine changes of variables**, for every exponent
`1 ≤ p ≤ ∞`: for a continuous linear equivalence `B : E ≃L[ℝ] E'`, `b : E'`, and
`U = (fun x => B x + b) ⁻¹' V`, the pullback `u (B · + b)` lies in
`W^{1,p}_{(fun x => B x + b)⁻¹(Γ)}(U)` if and only if `u` lies in `W^{1,p}_Γ(V)`. -/
theorem Wkp.compAffineEquiv_mem_w1pVanishingOnSubmodule_iff {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {nu : Measure E'} [nu.IsAddHaarMeasure]
    {V : Opens E'} (mu : Measure E) [mu.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUV : (U : Set E) = (fun x => B x + b) ⁻¹' V) {Γ : Set E'} {u : W1p nu V p} :
    (Wkp.compAffineEquiv mu B b hUV 1 u : W1p mu U p) ∈
        w1pVanishingOnSubmodule mu U p ((fun x => B x + b) ⁻¹' Γ) ↔
      u ∈ w1pVanishingOnSubmodule nu V p Γ := by
  refine ⟨fun hu => ?_, Wkp.compAffineEquiv_mem_w1pVanishingOnSubmodule mu B b hUV⟩
  have h := Wkp.compAffineEquiv_mem_w1pVanishingOnSubmodule (nu := mu) nu B.symm (-B.symm b)
    (B.toLinearEquiv.eq_preimage_symm_add_neg b hUV) hu
  have hpre : (fun y => B.symm y + -B.symm b) ⁻¹' ((fun x => B x + b) ⁻¹' Γ) = Γ :=
    (B.toLinearEquiv.eq_preimage_symm_add_neg b rfl).symm
  have h' : ((Wkp.compAffineEquiv (ν := nu) (p := p) mu B b hUV 1).symm
      (Wkp.compAffineEquiv mu B b hUV 1 u) : W1p nu V p) ∈ w1pVanishingOnSubmodule nu V p Γ := by
    rw [Wkp.compAffineEquiv_symm mu B b hUV 1]
    rwa [← hpre]
  have hu' : ((Wkp.compAffineEquiv (ν := nu) (p := p) mu B b hUV 1).symm
      (Wkp.compAffineEquiv mu B b hUV 1 u) : W1p nu V p) = u :=
    (Wkp.compAffineEquiv (ν := nu) (p := p) mu B b hUV 1).symm_apply_apply u
  exact hu' ▸ h'

/-! ### Poincaré–Friedrichs constants under linear changes of variables -/

/-- A bound `‖u‖_p ≤ b` with `b ≤ 0` forces `u = 0`, so `u` satisfies every bound of
Poincaré type. -/
private theorem W1p.norm_value_le_mul_norm_gradient_of_norm_value_le_of_nonpos {u : W1p mu V p}
    {b : ℝ} (h : ‖W1p.value u‖ ≤ b) (hb : b ≤ 0) (a : ℝ) :
    ‖W1p.value u‖ ≤ a * ‖W1p.gradient u‖ := by
  obtain rfl : u = 0 :=
    W1p.ext_value (by rw [W1p.value_zero]; exact norm_le_zero_iff.1 (h.trans hb))
  simp [W1p.value_zero, W1p.gradient_zero]

/-- **Poincaré–Friedrichs constants under linear changes of variables.** Let `1 ≤ p ≤ ∞`, let
`e` be a linear automorphism of `E`, and let `U = e⁻¹(V)`. If `‖w‖_{Lᵖ(U)} ≤ C ‖∇w‖_{Lᵖ(U)}` for
every `w ∈ W^{1,p}_{e⁻¹(Γ)}(U)`, then `‖u‖_{Lᵖ(V)} ≤ ‖e‖ C ‖∇u‖_{Lᵖ(V)}` for every
`u ∈ W^{1,p}_Γ(V)`. For a linear isometry the constant is unchanged. -/
theorem W1p.norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_continuousLinearEquiv
    (e : E ≃L[ℝ] E) (hUV : (U : Set E) = e ⁻¹' V) {C : ℝ}
    (hC : ∀ w ∈ w1pVanishingOnSubmodule mu U p (e ⁻¹' Γ),
      ‖W1p.value w‖ ≤ C * ‖W1p.gradient w‖)
    {u : W1p mu V p} (hu : u ∈ w1pVanishingOnSubmodule mu V p Γ) :
    ‖W1p.value u‖ ≤ ‖(e : E →L[ℝ] E)‖ * C * ‖W1p.gradient u‖ := by
  -- With `w = u ∘ e` and `K = |det e| ^ (-1/p)`: `‖w‖ = K ‖u‖` and `‖∇w‖ ≤ ‖e‖ K ‖∇u‖`.
  -- Note that `Wkp _ _ p 1` is definitionally `W1p _ _ p` via semireducible `sobolevStage 0`.
  set w : W1p mu U p := Wkp.compAffineEquiv mu e 0 (by simpa using hUV) 1 u
  have hval : ‖W1p.value w‖ =
      |LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal * ‖W1p.value u‖ := by
    simpa [w, Wkp.value_one u, Wkp.value_one w] using
      Wkp.norm_value_compAffineEquiv e 0 (by simpa using hUV) 1 u
  have hgrad : ‖W1p.gradient w‖ ≤ ‖(e : E →L[ℝ] E)‖ *
      (|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal * ‖W1p.gradient u‖) := by
    simpa [w, Wkp.iteratedGradient_zero u, Wkp.iteratedGradient_zero w, pow_one, mul_assoc] using
      Wkp.norm_iteratedGradient_compAffineEquiv_le e 0 (by simpa using hUV) 0 u
  have hw : w ∈ w1pVanishingOnSubmodule mu U p (e ⁻¹' Γ) := by
    have hmem : w ∈ w1pVanishingOnSubmodule mu U p ((fun x => e x + 0) ⁻¹' Γ) :=
      Wkp.compAffineEquiv_mem_w1pVanishingOnSubmodule (nu := mu) mu e 0 (by simpa using hUV) hu
    simpa only [add_zero] using hmem
  have h := hC w hw
  rw [hval] at h
  set K := |LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal
  have hK : 0 < K := Real.rpow_pos_of_pos
    (inv_pos.2 (abs_pos.2 (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero)) _
  rcases le_or_gt 0 C with hC0 | hC0
  · refine le_of_mul_le_mul_left ?_ hK
    calc K * ‖W1p.value u‖ ≤ C * (‖(e : E →L[ℝ] E)‖ * (K * ‖W1p.gradient u‖)) :=
          h.trans (mul_le_mul_of_nonneg_left hgrad hC0)
      _ = K * (‖(e : E →L[ℝ] E)‖ * C * ‖W1p.gradient u‖) := by ring
  · -- A negative constant forces `u = 0`.
    refine W1p.norm_value_le_mul_norm_gradient_of_norm_value_le_of_nonpos (b := 0) ?_ le_rfl _
    nlinarith [norm_nonneg (W1p.value u), norm_nonneg (W1p.gradient w)]

/-! ### Measure-preserving changes of variables and rigid motions at every exponent -/

section MeasurePreserving

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {nu : Measure E'} [nu.IsAddHaarMeasure] {V : Opens E'}
  {Φ : E → E'} {M : ℝ}

/-- **Measure-preserving changes of variables transport `W^{1,p}_Γ` membership**, for every
exponent: if `Φ` is smooth, proper and measure-preserving, satisfies `U = Φ⁻¹(V)` and
`LocallyLipschitzOn U Φ`, and has uniformly bounded derivative `‖fderiv ℝ Φ x‖ ≤ M` on `U`,
then precomposition with `Φ` maps `W^{1,p}_Γ(V)` into `W^{1,p}_{Φ⁻¹(Γ)}(U)`. -/
theorem W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule (hΦc : ContDiff ℝ ∞ Φ)
    (hΦp : IsProperMap Φ) (hΦ : MeasurePreserving Φ mu nu) (hUV : (U : Set E) = Φ ⁻¹' V)
    (hΦl : LocallyLipschitzOn U Φ) (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {Γ : Set E'}
    {u : W1p nu V p} (hu : u ∈ w1pVanishingOnSubmodule nu V p Γ) :
    W1p.compMeasurePreservingL hΦ hUV hΦl hM u ∈ w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ) := by
  refine map_mem_w1pVanishingOnSubmodule_of_compOfIsProperMap hΦc hΦp _ (fun φ => ?_) hu
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_compMeasurePreservingL_ae (p := p) hΦ hUV hΦl hM _,
    (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV).quasiMeasurePreserving.ae
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := nu) (p := p) (le_top : V ≤ ⊤) φ),
    W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : U ≤ ⊤) _]
    with x h1 h2 h3
  rw [h1, h2, h3, TestFunction.compOfIsProperMap_apply, Function.comp_apply]

/-- **Lipschitz measure-preserving changes of variables preserve vanishing on a boundary part.**
Let `1 ≤ p < ∞`, let `Φ` be locally Lipschitz, proper and measure-preserving, and let
`U = Φ⁻¹(V)`. Then precomposition with `Φ` maps `W^{1,p}_Γ(V)` into `W^{1,p}_{Φ⁻¹(Γ)}(U)`. Unlike
in `TauCeti.W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule`, `Φ` need not be smooth, as
for the shear flattening the region above a Lipschitz graph. -/
theorem W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_of_locallyLipschitz
    (hp : p ≠ ⊤) (hΦlip : LocallyLipschitz Φ) (hΦp : IsProperMap Φ)
    (hΦ : MeasurePreserving Φ mu nu) (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {Γ : Set E'} {u : W1p nu V p}
    (hu : u ∈ w1pVanishingOnSubmodule nu V p Γ) :
    W1p.compMeasurePreservingL hΦ hUV hΦl hM u ∈ w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ) := by
  refine w1pVanishingOnSubmodule_subset_of_isClosed
    ((w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ)).isClosed.preimage
      (W1p.compMeasurePreservingL hΦ hUV hΦl hM).continuous) (fun φ hφ => ?_) hu
  -- The composite `φ ∘ Φ` of a generator is locally Lipschitz, and its support lies in the
  -- compact set `Φ⁻¹(tsupport φ)`, which misses `Φ⁻¹(closure Γ) ⊇ closure (Φ⁻¹(Γ))`.
  have hts : tsupport (⇑φ ∘ Φ) ⊆ Φ ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage (φ : E' → ℝ) hΦp.continuous
  refine W1p.mem_w1pVanishingOnSubmodule_of_locallyLipschitz hp
    ((φ.contDiff.of_le (by simp)).locallyLipschitz.comp hΦlip)
    ((hΦp.isCompact_preimage φ.hasCompactSupport.isCompact).of_isClosed_subset isClosed_closure hts)
    (((hφ.preimage Φ).mono_left hts).mono_right (hΦp.continuous.closure_preimage_subset Γ)) ?_
  filter_upwards [W1p.value_compMeasurePreservingL_ae (p := p) hΦ hUV hΦl hM _,
    (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV).quasiMeasurePreserving.ae
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := nu) (p := p) (le_top : V ≤ ⊤) φ)]
    with x h1 h2
  rw [h1, h2, Function.comp_apply]

/-- **Invariance of `W^{1,p}_Γ` under Lipschitz measure-preserving homeomorphisms.** Let
`1 ≤ p < ∞`, let `Φ` be a measure-preserving homeomorphism such that `Φ` and `Φ⁻¹` are locally
Lipschitz, and let `U = Φ⁻¹(V)`. If the derivative of `Φ⁻¹` is bounded on `V`, then `u ∘ Φ` lies
in `W^{1,p}_{Φ⁻¹(Γ)}(U)` exactly when `u` lies in `W^{1,p}_Γ(V)`. -/
theorem W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_iff (hp : p ≠ ⊤) (Φ : E ≃ₜ E')
    (hΦlip : LocallyLipschitz Φ) (hΨlip : LocallyLipschitz Φ.symm)
    (hΦ : MeasurePreserving Φ mu nu) (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {M' : ℝ}
    (hM' : ∀ y ∈ (V : Set E'), ‖fderiv ℝ Φ.symm y‖ ≤ M') {Γ : Set E'} {u : W1p nu V p} :
    W1p.compMeasurePreservingL hΦ hUV hΦl hM u ∈ w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ) ↔
      u ∈ w1pVanishingOnSubmodule nu V p Γ := by
  refine ⟨fun hu => ?_, W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_of_locallyLipschitz
    hp hΦlip Φ.isProperMap hΦ hUV hΦl hM⟩
  have hΨ : MeasurePreserving Φ.symm nu mu := by
    rw [← Φ.toMeasurableEquiv_symm_coe]
    exact MeasurePreserving.symm _ (by rwa [Φ.toMeasurableEquiv_coe])
  have hVU : (V : Set E') = Φ.symm ⁻¹' U := by
    rw [hUV, ← preimage_comp, Φ.self_comp_symm, preimage_id]
  have h := W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_of_locallyLipschitz hp hΨlip
    Φ.symm.isProperMap hΨ hVU hΨlip.locallyLipschitzOn hM' hu
  rwa [W1p.compMeasurePreservingL_compMeasurePreservingL hΨ hVU _ hM' hΦ hUV hΦl hM
    (fun y _ => Φ.apply_symm_apply y), ← preimage_comp, Φ.self_comp_symm, preimage_id] at h

end MeasurePreserving

/-! ### Lipschitz shears -/

section GraphFlattening

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {U V : Opens (WithLp 2 (ℝ × F))} {M : ℝ}

open scoped NNReal in
/-- **Invariance of `W^{1,p}_Γ` under Lipschitz shears.** Let `1 ≤ p < ∞`, let `γ` be Lipschitz,
and let `U = Φ⁻¹(V)` for the shear `Φ(t, y) = (t - γ y, y)` of `ℝ × F`
(`TauCeti.graphFlattening`), which flattens the region above the graph of `γ`. Then `u ∘ Φ` lies in
`W^{1,p}_{Φ⁻¹(Γ)}(U)` exactly when `u` lies in `W^{1,p}_Γ(V)`. The regularity hypotheses of
`TauCeti.W1p.compMeasurePreservingL` are arguments, since they appear in the statement; each holds
for every such `Φ` (`TauCeti.lipschitzWith_graphFlattening`). -/
theorem W1p.compMeasurePreservingL_graphFlattening_mem_w1pVanishingOnSubmodule_iff (hp : p ≠ ⊤)
    {γ : F → ℝ} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hUV : (U : Set (WithLp 2 (ℝ × F))) = graphFlattening γ hγ.continuous ⁻¹' V)
    (hΦl : LocallyLipschitzOn U (graphFlattening γ hγ.continuous))
    (hM : ∀ x ∈ (U : Set (WithLp 2 (ℝ × F))), ‖fderiv ℝ (graphFlattening γ hγ.continuous) x‖ ≤ M)
    {Γ : Set (WithLp 2 (ℝ × F))} {u : W1p volume V p} :
    W1p.compMeasurePreservingL (measurePreserving_graphFlattening γ hγ.continuous) hUV hΦl hM u ∈
        w1pVanishingOnSubmodule volume U p (graphFlattening γ hγ.continuous ⁻¹' Γ) ↔
      u ∈ w1pVanishingOnSubmodule volume V p Γ :=
  W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_iff hp _
    (lipschitzWith_graphFlattening hγ).locallyLipschitz
    (lipschitzWith_graphFlattening_symm hγ).locallyLipschitz _ hUV hΦl hM
    (fun _ _ => norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_graphFlattening_symm hγ))

end GraphFlattening

section AffineIsometry

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  [FiniteDimensional ℝ F'] [MeasurableSpace F'] [BorelSpace F'] {U : Opens F} {V : Opens F'}

/-- **Rigid motions preserve vanishing on a boundary part**, for every exponent: for an affine
isometry `g` and `U = g⁻¹(V)`, precomposition with `g` maps `W^{1,p}_Γ(V)` into
`W^{1,p}_{g⁻¹(Γ)}(U)`. -/
theorem W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) {Γ : Set F'} {u : W1p volume V p}
    (hu : u ∈ w1pVanishingOnSubmodule volume V p Γ) :
    W1p.compAffineIsometryEquivL g hUV u ∈ w1pVanishingOnSubmodule volume U p (g ⁻¹' Γ) := by
  -- `u ∘ g` is the measure-preserving composite of `u` with `g`; the body of
  -- `W1p.compAffineIsometryEquivL` is not exposed outside its module, so compare values.
  have h : W1p.compAffineIsometryEquivL g hUV u = W1p.compMeasurePreservingL (M := 1)
      g.measurePreserving hUV g.lipschitzWith.locallyLipschitz.locallyLipschitzOn
      (fun x _ => g.norm_fderiv_le x) u :=
    W1p.ext_value (Lp.ext ((W1p.value_compAffineIsometryEquivL_ae g hUV u).trans
      (W1p.value_compMeasurePreservingL_ae _ _ _ _ u).symm))
  rw [h]
  exact W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule
    g.toAffineIsometry.toContinuousAffineMap.contDiff g.toHomeomorph.isProperMap _ _ _ _ hu

/-- **Invariance of `W^{1,p}_Γ` under rigid motions**, for every exponent: for an affine isometry
`g` and `U = g⁻¹(V)`, the function `u ∘ g` lies in `W^{1,p}_{g⁻¹(Γ)}(U)` exactly when `u` lies in
`W^{1,p}_Γ(V)`. -/
@[simp]
theorem W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule_iff (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) {Γ : Set F'} {u : W1p volume V p} :
    W1p.compAffineIsometryEquivL g hUV u ∈ w1pVanishingOnSubmodule volume U p (g ⁻¹' Γ) ↔
      u ∈ w1pVanishingOnSubmodule volume V p Γ := by
  have hVU : (V : Set F') = g.symm ⁻¹' U := by
    rw [hUV, ← preimage_comp]
    ext x
    simp
  refine ⟨fun hu => ?_, W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule g hUV⟩
  have h := W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule g.symm hVU hu
  rwa [W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL, ← preimage_comp,
    show ⇑g ∘ ⇑g.symm = id from funext g.apply_symm_apply, preimage_id] at h

end AffineIsometry

/-! ### Dilations and the Poincaré–Friedrichs constant -/

section Dilation

open scoped Pointwise

/-- **The dilate of a Sobolev function.** Let `1 ≤ p < ∞`, `r ≠ 0` and `U = r V`. For
`u ∈ W^{1,p}(U)`, the dilate `v = u (r • ·) ∈ W^{1,p}(V)` lies in `W^{1,p}_Γ(V)` when `u` lies in
`W^{1,p}_{r Γ}(U)`, and `‖v‖_p = d ‖u‖_p`, `‖∇v‖_p = |r| d ‖∇u‖_p` for `d = |r|^{-n/p} > 0`. -/
private theorem exists_pos_dilate (hp : p ≠ ⊤) {r : ℝ} (hr : r ≠ 0)
    (hUV : (U : Set E) = r • (V : Set E)) (Γ : Set E) (u : W1p mu U p) :
    ∃ d > 0, ∃ v : W1p mu V p,
      (u ∈ w1pVanishingOnSubmodule mu U p (r • Γ) → v ∈ w1pVanishingOnSubmodule mu V p Γ) ∧
      ‖W1p.value v‖ = d * ‖W1p.value u‖ ∧ ‖W1p.gradient v‖ = |r| * (d * ‖W1p.gradient u‖) := by
  -- The dilation `e x = r • x` as a continuous linear equivalence, mapping `V` onto `U`.
  set e : E ≃L[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E r hr).toContinuousLinearEquiv
  have he' : (e : E →L[ℝ] E) = r • ContinuousLinearMap.id ℝ E := by
    ext x
    simp [e]
  have hpre (S : Set E) : e ⁻¹' (r • S) = S := by
    ext x
    simp [e, smul_mem_smul_set_iff₀ hr]
  have hVU : (V : Set E) = e ⁻¹' U := by rw [hUV, hpre]
  have hdet : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 :=
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  set v := W1p.compL e hp e.differentiable.differentiableOn e.injective.injOn
    (fun x hx => by rwa [hVU] at hx) (L := ‖(e : E →L[ℝ] E)‖)
    (fun x _ => (congrArg norm e.fderiv).le) (abs_pos.2 hdet)
    (fun x _ => (congrArg (fun A : E →L[ℝ] E => |A.det|) e.fderiv).ge) u
  have hvae : W1p.value v =ᵐ[mu.restrict V] fun x => W1p.value u (e x) :=
    W1p.value_compL_ae _ _ _ _ _ _ _ _ u
  have hgae' : W1p.gradient v =ᵐ[mu.restrict V]
      fun x => (fderiv ℝ e x).adjoint (W1p.gradient u (e x)) :=
    W1p.gradient_compL_ae _ _ _ _ _ _ _ _ u
  -- The adjoint of `D e = r • id` is `r • id`.
  have hgae : W1p.gradient v =ᵐ[mu.restrict V] r • (W1p.gradient u ∘ e) := by
    filter_upwards [hgae'] with x hx
    rw [hx, e.fderiv, he', map_smul, ContinuousLinearMap.adjoint_id]
    simp
  -- Both norms are those on `U` scaled by `d = |det e|^{-1/p}`, by the change of variables `e`.
  refine ⟨(ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal).toReal,
    ENNReal.toReal_pos (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hdet)))
      ENNReal.ofReal_ne_top).ne' (by finiteness), v, fun hu => ?_, ?_, ?_⟩
  · simpa [hpre] using W1p.compL_mem_w1pVanishingOnSubmodule _ hp _ _ _ _ _ _ e.contDiff
      e.toHomeomorph.isProperMap hu
  · rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hvae, ← Function.comp_def, hVU,
      Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage, ENNReal.toReal_mul]
  · rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgae, eLpNorm_const_smul, hVU,
      Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage, ENNReal.toReal_mul,
      ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]

/-- One direction of `TauCeti.W1p.forall_norm_value_le_mul_norm_gradient_iff_of_eq_smul`: a
Poincaré–Friedrichs inequality with constant `C` on `W^{1,p}_Γ(V)` gives one with constant `|r| C`
on `W^{1,p}_{r Γ}(r V)`, by testing it on dilates. -/
private theorem norm_value_le_mul_norm_gradient_of_eq_smul (hp : p ≠ ⊤) {r C : ℝ} (hr : r ≠ 0)
    (hUV : (U : Set E) = r • (V : Set E))
    (h : ∀ v ∈ w1pVanishingOnSubmodule mu V p Γ, ‖W1p.value v‖ ≤ C * ‖W1p.gradient v‖)
    {u : W1p mu U p} (hu : u ∈ w1pVanishingOnSubmodule mu U p (r • Γ)) :
    ‖W1p.value u‖ ≤ |r| * C * ‖W1p.gradient u‖ := by
  obtain ⟨d, hd, v, hv, hval, hgrad⟩ := exists_pos_dilate hp hr hUV Γ u
  have hvu := h v (hv hu)
  rw [hval, hgrad] at hvu
  refine le_of_mul_le_mul_left ?_ hd
  linarith

/-- **The Poincaré–Friedrichs constant scales linearly under dilation.** Let `1 ≤ p < ∞`, `r ≠ 0`
and `U = r V`. Then `‖u‖_{Lᵖ} ≤ |r| C ‖∇u‖_{Lᵖ}` for every `u ∈ W^{1,p}_{r Γ}(U)` exactly when
`‖v‖_{Lᵖ} ≤ C ‖∇v‖_{Lᵖ}` for every `v ∈ W^{1,p}_Γ(V)`: the best constant for the pair
`(r V, r Γ)` is `|r|` times the best constant for `(V, Γ)`. -/
theorem W1p.forall_norm_value_le_mul_norm_gradient_iff_of_eq_smul (hp : p ≠ ⊤) {r C : ℝ}
    (hr : r ≠ 0) (hUV : (U : Set E) = r • (V : Set E)) :
    (∀ u ∈ w1pVanishingOnSubmodule mu U p (r • Γ), ‖W1p.value u‖ ≤ |r| * C * ‖W1p.gradient u‖) ↔
      ∀ v ∈ w1pVanishingOnSubmodule mu V p Γ, ‖W1p.value v‖ ≤ C * ‖W1p.gradient v‖ := by
  refine ⟨fun h v hv => ?_, fun h u hu => norm_value_le_mul_norm_gradient_of_eq_smul hp hr hUV h hu⟩
  -- Dilate back by `r⁻¹`: `V = r⁻¹ U` and `Γ = r⁻¹ (r Γ)`.
  have hVU : (V : Set E) = r⁻¹ • (U : Set E) := by rw [hUV, inv_smul_smul₀ hr]
  have h' := norm_value_le_mul_norm_gradient_of_eq_smul hp (inv_ne_zero hr) hVU h
    (by rwa [inv_smul_smul₀ hr])
  rwa [← mul_assoc, abs_inv, inv_mul_cancel₀ (abs_ne_zero.2 hr), one_mul] at h'

end Dilation

end TauCeti
