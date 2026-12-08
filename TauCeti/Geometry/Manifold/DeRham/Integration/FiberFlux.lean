/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.SliceMoment
public import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
public import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.Orientation
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# The fibre flux of a closed current and its pairing with a taming form

Let `M` be a σ-compact preconnected oriented surface, for example an embedded pseudoholomorphic
curve `C`, and let `M × ℂ` be a tubular neighbourhood of it with trivial normal line, oriented as
the product of the orientation of `M` and the standard orientation of `ℂ`. A compactly supported
two-form `T` on `M × ℂ` has a **fibre flux** through each normal fibre `{x} × ℂ`,

`RoughForm.fiberFlux T x = ∫_ℂ T(x, w)((0, 1), (0, i)) dw`

(`TauCeti.RoughForm.fiberFlux`), the total mass of the normal slice `μ_x` of
`TauCeti.Analysis.Calculus.DifferentialForm.SliceMoment` at `x`. In Taubes's analysis of
Seiberg–Witten solutions concentrating along `C`, the role of `T` is played by the dilated cutoff
curvature current, whose mass is controlled by its pairing with a taming form `Ω = K π^*β + dη`,
where `β` is an area form on the curve and `π : M × ℂ → M` the projection. That current is the
pullback `Φ^*Θ` of a closed two-form along a map `Φ : M × ℂ → X`, and its flux through `{x} × ℂ`
is the integral of `Θ` over the normal disc `w ↦ Φ (x, w)`
(`TauCeti.RoughForm.fiberFlux_mpullback`). The identification of the pulled-back cutoff current
with a compactly supported closed form, and its taming pairing, are in
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffArea`.

**The flux is constant.** If `T` is a closed smooth two-form on `M × ℂ` vanishing outside `M × K`
for a compact `K ⊆ ℂ`, and `M` is preconnected and without boundary, then the fibre flux of `T`
does not depend on the fibre (`TauCeti.SmoothForm.IsClosed.fiberFlux_eq_fiberFlux`). It suffices
that the flux is locally constant. In the product chart `(extChartAt I x₀).symm × id` of `M × ℂ`,
the flux of `T` over a point of the chart is the flux of `T` read in that chart, a closed smooth
form on `(extChartAt I x₀).target × ℂ`, and differentiating under the integral sign, closedness
trades the base derivative of the flux for fibre derivatives, which integrate to zero
(`TauCeti.sliceMoment_const_eq_sliceMoment_const_of_isPreconnected`).

**The pairing is topological.** For a compactly supported closed `T` with flux `m`,

`∫_{M × ℂ} T ∧ (K π^*β + dη) = K m ∫_M β`

(`TauCeti.integralTopForm_wedge_smul_mpullback_fst_add_mextDerivₗ`), which is
`T(Ω) = K m area(C)` when `∫_M β = area(C)`. The proof replaces a partition of unity on the curve
by de Rham theory on `M`.

* **One chart.** If `θ` is supported in a chart of `M`, then the inverse chart of `M` times the
  identity of `ℂ` is a chart of `M × ℂ` containing the support of `T ∧ π^*θ`. In it the coefficient
  of `T ∧ π^*θ` on the product frame `(b₀, 0), (b₁, 0), (0, 1), (0, i)` is the slice density of
  `T` times the coefficient of `θ` on `b`
  (`TauCeti.wedge_compContinuousLinearMap_fst_apply`), so Fubini's theorem gives
  `∫ T ∧ π^*θ = m ∫ θ` when the flux is `m` over the support of `θ`
  (`TauCeti.integralTopForm_wedge_mpullback_fst_of_tsupport_subset_chart`). No closedness is needed.
* **The whole base.** Fix such a `θ` with `∫_M θ = 1`. On a preconnected surface, for a compactly
  supported `β` the form `β - (∫_M β) θ` has integral zero, so it is exact
  (`TauCeti.mem_exactCompactlySupportedForms_iff_integralTopForm_eq_zero`), and so is its pullback.
  Since `T` is closed and compactly supported, its wedge with an exact form is a compactly
  supported exact form, which integrates to zero by Stokes' theorem
  (`TauCeti.integralTopForm_wedge_eq_zero_of_mem_exactForms`). Hence
  `∫ T ∧ π^*β = (∫_M β) ∫ T ∧ π^*θ = m ∫_M β`
  (`TauCeti.integralTopForm_wedge_mpullback_fst`). The same argument kills `∫ T ∧ dη`.

## Main definitions and results

* `TauCeti.RoughForm.fiberFlux`: the flux of a two-form on `M × ℂ` through a normal fibre.
* `TauCeti.RoughForm.fiberFlux_mpullback`: the flux of a pullback `Φ^*θ` is the integral of `θ`
  over a normal disc.
* `TauCeti.SmoothForm.IsClosed.fiberFlux_eq_fiberFlux`: the flux of a closed form with compact
  support in the fibres is the same through every fibre.
* `TauCeti.SmoothForm.IsClosed.integral_mpullback_eq`: the integral of a closed form over the
  normal discs `w ↦ Φ (x, w)` of a tube does not depend on `x`.
* `TauCeti.integralTopForm_wedge_mpullback_fst_of_tsupport_subset_chart`: `∫ T ∧ π^*θ = m ∫ θ`
  for `θ` supported in one chart of the base.
* `TauCeti.integralTopForm_wedge_mpullback_fst`: `∫ T ∧ π^*β = m ∫_M β` for a compactly supported
  closed `T` of flux `m` and a compactly supported `β` over a preconnected base.
* `TauCeti.integralTopForm_wedge_smul_mpullback_fst_add_mextDerivₗ`: the taming pairing
  `∫ T ∧ (K π^*β + dη) = K m ∫_M β`.
* `TauCeti.SmoothForm.IsClosed.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ`:
  the taming pairing of a pullback `Φ^*θ` whose support has compact preimage.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §4 and §6.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The flux of a two-form `T` on `M × ℂ` through the normal fibre `{x} × ℂ`: the integral over
`ℂ` of its value on the frame `(0, 1), (0, i)` of the fibre. -/
def RoughForm.fiberFlux (T : RoughForm (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) ℝ 2) (x : M) : ℝ :=
  ∫ w : ℂ, T (x, w) ![((0 : E), (1 : ℂ)), (0, Complex.I)]

theorem RoughForm.fiberFlux_def (T : RoughForm (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) ℝ 2) (x : M) :
    RoughForm.fiberFlux T x = ∫ w : ℂ, T (x, w) ![((0 : E), (1 : ℂ)), (0, Complex.I)] :=
  (rfl)

/-- **The flux of a pullback is the integral over a normal disc.** For a map `Φ : M × ℂ → N`
differentiable at each point of the fibre `{x} × ℂ`, the flux of the pullback `Φ^*θ` of a
two-form `θ` through that fibre is the integral over `ℂ` of the pullback of `θ` along the normal
disc `w ↦ Φ (x, w)`. -/
theorem RoughForm.fiberFlux_mpullback {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] {Φ : M × ℂ → N} {x : M}
    (hΦ : ∀ w, MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) I' Φ (x, w)) (θ : RoughForm I' N ℝ 2) :
    RoughForm.fiberFlux (mpullback (I.prod 𝓘(ℝ, ℂ)) I' Φ θ) x =
      ∫ w : ℂ, mpullback 𝓘(ℝ, ℂ) I' (fun w ↦ Φ (x, w)) θ w ![(1 : ℂ), Complex.I] := by
  rw [RoughForm.fiberFlux_def]
  congr 1
  funext w
  simp only [mpullback_apply]
  congr 1
  funext i
  -- On the vertical vectors `(0, v)` the derivative of `Φ` is that of the normal disc; `Φ` is
  -- `Function.uncurry (Function.curry Φ)` by the η-rule for pairs.
  fin_cases i <;> exact (hΦ w).mfderiv_uncurry_apply_zero_mk (f := Function.curry Φ) _

section chart

/-- The wedge `T ∧ π^*θ` of a two-form on `M × ℂ` with the pullback of a two-form on `M` is
supported in the support of `T` and over the support of `θ`. -/
private theorem tsupport_wedge_mpullback_fst_subset (T : RoughForm (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) ℝ 2)
    (θ : RoughForm I M ℝ 2) :
    _root_.tsupport (α := (E × ℂ) [⋀^Fin (2 + 2)]→L[ℝ] ℝ)
        (RoughForm.wedge T (mpullback (I.prod 𝓘(ℝ, ℂ)) I Prod.fst θ)) ⊆
      _root_.tsupport (α := (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) T ∩
        Prod.fst ⁻¹' _root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) θ := by
  rw [RoughForm.wedge_def]
  exact subset_inter (RoughForm.tsupport_wedgeWith_subset_left _ _ _)
    ((RoughForm.tsupport_wedgeWith_subset_right _ _ _).trans
      (RoughForm.tsupport_mpullback_subset_preimage continuous_fst θ))

variable [IsManifold I ∞ M]

variable [I.Boundaryless]

/-- In the chart `(extChartAt I x₀).symm × id` of `M × ℂ`, a two-form `T` on `M × ℂ` read on the
fibre frame `(0, 1), (0, i)` is `T` on the same frame at the image point. -/
private theorem mpullback_extChartAt_prod_symm_apply_fiberFrame
    (T : RoughForm (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) ℝ 2) (x₀ : M) (w₀ : ℂ) {y : E × ℂ}
    (hy : y.1 ∈ (extChartAt I x₀).target) :
    mpullback 𝓘(ℝ, E × ℂ) (I.prod 𝓘(ℝ, ℂ)) (extChartAt (I.prod 𝓘(ℝ, ℂ)) (x₀, w₀)).symm T y
        ![((0 : E), (1 : ℂ)), (0, Complex.I)] =
      T ((extChartAt I x₀).symm y.1, y.2) ![((0 : E), (1 : ℂ)), (0, Complex.I)] := by
  -- The fibre frame of `E × ℂ` consists of tangent vectors only up to unfolding, so the evaluation
  -- lemma is applied with `erw`.
  erw [mpullback_apply_pair, mfderiv_extChartAt_symm_prod_modelSpace_apply x₀ w₀ hy,
    mfderiv_extChartAt_symm_prod_modelSpace_apply x₀ w₀ hy,
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y.1).map_zero,
    extChartAt_prod_modelSpace_symm_apply]
  -- The frame vectors are tangent vectors of `M × ℂ` only up to unfolding, so both sides agree
  -- by `rfl`.
  rfl

/-- Over a point of the chart at `x₀`, the flux of a two-form `T` on `M × ℂ` is the flux of `T` read
in the product chart `(extChartAt I x₀).symm × id`, a slice moment of a form on `E × ℂ`. -/
private theorem fiberFlux_extChartAt_symm (T : RoughForm (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) ℝ 2) (x₀ : M)
    {a : E} (ha : a ∈ (extChartAt I x₀).target) :
    RoughForm.fiberFlux T ((extChartAt I x₀).symm a) =
      sliceMoment (mpullback 𝓘(ℝ, E × ℂ) (I.prod 𝓘(ℝ, ℂ))
        (extChartAt (I.prod 𝓘(ℝ, ℂ)) (x₀, 0)).symm T) (fun _ ↦ (1 : ℝ)) a := by
  -- The pulled-back form is a function into alternating maps on tangent spaces of `E × ℂ`, which
  -- are `E × ℂ` only up to unfolding, so `sliceMoment_def` is applied as a term, not by `rw`.
  rw [RoughForm.fiberFlux_def]
  refine (integral_congr_ae (ae_of_all _ fun w ↦ ?_)).trans (sliceMoment_def _ _ _).symm
  rw [smul_eq_mul, mul_one]
  exact (mpullback_extChartAt_prod_symm_apply_fiberFrame T x₀ 0 (y := (a, w)) ha).symm

/-- In the chart `(extChartAt I x₀).symm × id` of `M × ℂ`, the coefficient of `T ∧ π^*θ` on the
product frame `(b₀, 0), (b₁, 0), (0, 1), (0, i)` is the slice density of `T` times the coefficient
of `θ` on `b`. -/
private theorem mpullback_extChartAt_prod_symm_wedge_apply
    (T : RoughForm (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) ℝ 2) (θ : RoughForm I M ℝ 2) (x₀ : M) (w₀ : ℂ)
    {y : E × ℂ} (hy : y.1 ∈ (extChartAt I x₀).target) (b : Module.Basis (Fin 2) ℝ E) :
    mpullback 𝓘(ℝ, E × ℂ) (I.prod 𝓘(ℝ, ℂ)) (extChartAt (I.prod 𝓘(ℝ, ℂ)) (x₀, w₀)).symm
        (RoughForm.wedge T (mpullback (I.prod 𝓘(ℝ, ℂ)) I Prod.fst θ)) y
        ((b.prod Complex.basisOneI).reindex finSumFinEquiv) =
      T ((extChartAt I x₀).symm y.1, y.2) ![((0 : E), (1 : ℂ)), (0, Complex.I)] *
        mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm θ y.1 b := by
  have hD := mfderiv_extChartAt_symm_prod_modelSpace_apply (I := I) x₀ w₀ hy
  -- The pullback of `π^*θ` is the pullback of `θ` composed with the projection to `E`.
  have hθ : mpullback 𝓘(ℝ, E × ℂ) (I.prod 𝓘(ℝ, ℂ)) (extChartAt (I.prod 𝓘(ℝ, ℂ)) (x₀, w₀)).symm
      (mpullback (I.prod 𝓘(ℝ, ℂ)) I Prod.fst θ) y =
      (mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm θ y.1).compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ E ℂ) := by
    -- The tangent spaces of `E × ℂ` and of `E` are these spaces themselves, but only up to
    -- unfolding `TangentSpace`, so the evaluation lemmas are applied with `erw`.
    refine ContinuousAlternatingMap.ext fun (v : Fin 2 → E × ℂ) ↦ ?_
    erw [ContinuousAlternatingMap.compContinuousLinearMap_apply, mpullback_apply, mpullback_apply,
      mpullback_apply]
    simp only [hD, mfderiv_fst]
    rfl
  rw [mpullback_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply']
  -- Read both pulled-back forms as alternating maps on the model `E × ℂ` rather than on its
  -- tangent space, the type in which `wedge_compContinuousLinearMap_fst_apply` is stated.
  change ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (mpullback 𝓘(ℝ, E × ℂ) (I.prod 𝓘(ℝ, ℂ)) (extChartAt (I.prod 𝓘(ℝ, ℂ)) (x₀, w₀)).symm T y :
        (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
      (mpullback 𝓘(ℝ, E × ℂ) (I.prod 𝓘(ℝ, ℂ)) (extChartAt (I.prod 𝓘(ℝ, ℂ)) (x₀, w₀)).symm
        (mpullback (I.prod 𝓘(ℝ, ℂ)) I Prod.fst θ) y : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
      ((b.prod Complex.basisOneI).reindex finSumFinEquiv) = _
  rw [hθ]
  -- `pairedWedge` with multiplication is the wedge product of real-valued forms.
  refine (DFunLike.congr_fun (ContinuousAlternatingMap.wedge_def (E := E × ℂ) _ _).symm _).trans
    ((wedge_compContinuousLinearMap_fst_apply b _ _).trans ?_)
  exact congrArg (· * _) (mpullback_extChartAt_prod_symm_apply_fiberFrame T x₀ w₀ hy)

variable [FiniteDimensional ℝ E]

/-- Over a point `a` of the chart target of `M`, the fibre integral of the chart coefficient of
`T ∧ π^*θ` on `M × ℂ` is the flux of `T` times the chart coefficient of `θ` on `M`, provided that
the flux is `m` over the support of `θ`. -/
private theorem integral_signAt_mul_mpullback_wedge_eq {k : ℕ}
    (l : Manifold.OrientationLift I M (Fin k)) (h2 : Fintype.card (Fin 2) = Module.finrank ℝ ℂ)
    (T : RoughForm (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) ℝ 2) (θ : RoughForm I M ℝ 2) (x₀ : M) {m : ℝ}
    (hm : ∀ x ∈ _root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) θ, RoughForm.fiberFlux T x = m)
    {a : E} (ha : a ∈ (extChartAt I x₀).target) (b : Module.Basis (Fin 2) ℝ E) :
    ∫ w : ℂ, ((l.prod (Manifold.OrientationLift.ofHasGroupoid (I := 𝓘(ℝ, ℂ)) (M := ℂ)
        Complex.orientation h2)).signAt (x₀, 0)
          ((extChartAt (I.prod 𝓘(ℝ, ℂ)) (x₀, 0)).symm (a, w)) : ℝ) *
        mpullback 𝓘(ℝ, E × ℂ) (I.prod 𝓘(ℝ, ℂ)) (extChartAt (I.prod 𝓘(ℝ, ℂ)) (x₀, 0)).symm
          (RoughForm.wedge T (mpullback (I.prod 𝓘(ℝ, ℂ)) I Prod.fst θ)) (a, w)
          ((b.prod Complex.basisOneI).reindex finSumFinEquiv) =
      m * ((l.signAt x₀ ((extChartAt I x₀).symm a) : ℝ) *
        mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm θ a b) := by
  -- Pointwise, the product chart sign is that of `M` and the coefficient splits.
  refine (integral_congr_ae (g := fun w ↦ (l.signAt x₀ ((extChartAt I x₀).symm a) : ℝ) *
      (T ((extChartAt I x₀).symm a, w) ![((0 : E), (1 : ℂ)), (0, Complex.I)] *
        mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm θ a b)) (ae_of_all _ fun w ↦
    congrArg₂ (fun (s : ℤˣ) t ↦ (s : ℝ) * t) (l.prod_ofHasGroupoid_signAt _ h2 _ _)
      (mpullback_extChartAt_prod_symm_wedge_apply T θ x₀ 0 (y := (a, w)) ha b))).trans ?_
  rw [integral_const_mul, integral_mul_const, ← RoughForm.fiberFlux_def]
  by_cases hθa : θ ((extChartAt I x₀).symm a) = 0
  · have h0 : mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm θ a b = 0 := by
      -- `b` is a frame of `E`, a tangent space of the model only up to unfolding.
      erw [mpullback_apply, hθa]
      rfl
    rw [h0]
    ring
  · rw [hm _ (subset_tsupport _ hθa)]
    ring

/-- **The pairing of a two-form with a pulled-back base form, in one chart of the base.** Let `T`
be a compactly supported smooth two-form on `M × ℂ` and `θ` a compactly supported smooth two-form
on a surface `M`, supported in the source of the chart at `x₀`. If the flux of `T` through the
fibre `{x} × ℂ` is `m` at every point `x` of the support of `θ`, then
`∫_{M × ℂ} T ∧ π^*θ = m ∫_M θ`, for the product of an orientation of `M` and the standard
orientation of `ℂ`. -/
theorem integralTopForm_wedge_mpullback_fst_of_tsupport_subset_chart
    (o : Manifold.Orientation I M (Fin 2)) {T : SmoothForm (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) ℝ 2}
    (hT : IsCompact (_root_.tsupport (α := (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) T.val))
    {θ : SmoothForm I M ℝ 2} {x₀ : M}
    (hθ : IsCompact (_root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) θ.val))
    (hθx : _root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) θ.val ⊆ (chartAt H x₀).source) {m : ℝ}
    (hm : ∀ x ∈ _root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) θ.val, RoughForm.fiberFlux T.val x = m) :
    integralTopForm (o.prod (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp [Complex.finrank_real_complex])))
      (RoughForm.wedge T.val (SmoothForm.mpullback Prod.fst contMDiff_fst θ).val) =
      m * integralTopForm o θ.val := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨l, rfl⟩ := o.exists_lift
  have h2 : Fintype.card (Fin 2) = Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
  let lC := Manifold.OrientationLift.ofHasGroupoid (I := 𝓘(ℝ, ℂ)) (M := ℂ) Complex.orientation h2
  rw [Manifold.Orientation.model_eq_mk, Manifold.Orientation.prod_mk, SmoothForm.coe_mpullback]
  -- Positive bases of `E` and of `E × ℂ`.
  let b := (Module.finBasisOfFinrankEq ℝ E (by simpa using l.card_eq.symm)).adjustToOrientation
    l.modelOrientation
  have hb : b.orientation = l.modelOrientation := Module.Basis.orientation_adjustToOrientation _ _
  let B := (b.prod Complex.basisOneI).reindex finSumFinEquiv
  have hB : B.orientation = (l.prod lC).modelOrientation := by
    rw [Manifold.OrientationLift.prod_modelOrientation,
      Manifold.OrientationLift.ofHasGroupoid_modelOrientation, ← hb]
    exact (Orientation.prod_basis_orientation b Complex.basisOneI _ _).symm
  set φ := RoughForm.wedge T.val (mpullback (I.prod 𝓘(ℝ, ℂ)) I Prod.fst θ.val) with hφ
  have hφs : IsSmoothForm (I.prod 𝓘(ℝ, ℂ)) 0 φ := by
    rw [hφ, ← SmoothForm.coe_mpullback (hf := contMDiff_fst), ← SmoothForm.coe_wedge]
    exact (SmoothForm.wedge T (SmoothForm.mpullback Prod.fst contMDiff_fst θ)).isSmoothForm.of_le
      (by simp)
  -- The support of `φ` is compact and lies in the product chart at `(x₀, 0)`.
  have hsupp := tsupport_wedge_mpullback_fst_subset (I := I) T.val θ.val
  have hc : IsCompact (_root_.tsupport (α := (E × ℂ) [⋀^Fin (2 + 2)]→L[ℝ] ℝ) φ) :=
    hT.of_isClosed_subset (isClosed_tsupport _) (hsupp.trans inter_subset_left)
  have hs : _root_.tsupport (α := (E × ℂ) [⋀^Fin (2 + 2)]→L[ℝ] ℝ) φ ⊆
      (chartAt (ModelProd H ℂ) (x₀, (0 : ℂ))).source := by
    refine hsupp.trans fun p hp ↦ ?_
    simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod,
      chartAt_self_eq, OpenPartialHomeomorph.refl_source, mem_univ, and_true] using hθx hp.2
  -- The product chart has target `target × ℂ`, with the product Haar measure.
  have htarget : (extChartAt (I.prod 𝓘(ℝ, ℂ)) (x₀, (0 : ℂ))).target =
      (extChartAt I x₀).target ×ˢ univ :=
    extChartAt_prod_modelSpace_target _
  have hmeas : B.addHaar = b.addHaar.prod (volume : Measure ℂ) := by
    simp only [B, Module.Basis.addHaar_reindex, Module.Basis.prod_addHaar,
      Complex.addHaar_basisOneI]
  have hint := ((l.prod lC).integrable_signedInChartAt_iff_mpullback φ B (x₀, 0) B.addHaar).mp
    ((l.prod lC).integrable_signedInChartAt hφs B (x₀, 0) hc
      (by simpa only [extChartAt_source] using hs))
  rw [htarget, hmeas] at hint
  -- Fubini's theorem in the product chart.
  rw [integralTopForm_of_tsupport_subset_chart (l.prod lC) hφs hc (x₀, 0) hs B hB,
    integralTopForm_of_tsupport_subset_chart l (θ.isSmoothForm.of_le (by simp)) hθ x₀ hθx b hb,
    htarget, hmeas, setIntegral_prod _ hint, ← integral_const_mul]
  refine setIntegral_congr_fun (isOpen_extChartAt_target x₀).measurableSet fun a ha ↦ ?_
  simpa only [Measure.restrict_univ] using
    integral_signAt_mul_mpullback_wedge_eq l h2 T.val θ.val x₀ hm ha b

end chart

section flux

variable [IsManifold I ∞ M] [I.Boundaryless]

/-- **The fibre flux of a closed form is constant.** Let `M` be a preconnected manifold without
boundary and `T` a closed smooth two-form on `M × ℂ` vanishing over `M × (ℂ \ K)` for a compact set
`K`, for instance a compactly supported closed form. Then the flux of `T` through the normal fibre
`{x} × ℂ` does not depend on `x`. -/
theorem SmoothForm.IsClosed.fiberFlux_eq_fiberFlux [PreconnectedSpace M]
    {T : SmoothForm (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) ℝ 2} (hT : T.IsClosed) {K : Set ℂ}
    (hK : IsCompact K) (hTK : ∀ x, ∀ w ∉ K, T.val (x, w) = 0) (x y : M) :
    RoughForm.fiberFlux T.val x = RoughForm.fiberFlux T.val y := by
  -- It suffices that the flux is locally constant. Near `x₀` it is the flux of `T` read in the
  -- product chart at `(x₀, 0)`, a closed smooth form on `e.target × ℂ` with compact support in the
  -- fibres, so it is constant over a ball around `e x₀`.
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun x₀ ↦ ?_).apply_eq_of_preconnectedSpace x y
  have hP : (extChartAt (I.prod 𝓘(ℝ, ℂ)) (x₀, (0 : ℂ))).target =
      (extChartAt I x₀).target ×ˢ univ :=
    extChartAt_prod_modelSpace_target _
  -- Over the fibre point `w`, the form read in the product chart vanishes with `T`.
  have hSK (a : E) (w : ℂ) (hw : w ∉ K) : TauCeti.mpullback 𝓘(ℝ, E × ℂ) (I.prod 𝓘(ℝ, ℂ))
      (extChartAt (I.prod 𝓘(ℝ, ℂ)) (x₀, (0 : ℂ))).symm T.val (a, w) = 0 := by
    have h0 : T.val ((extChartAt (I.prod 𝓘(ℝ, ℂ)) (x₀, (0 : ℂ))).symm (a, w)) = 0 := by
      rw [extChartAt_prod_symm_apply, extChartAt_model_space_eq_id]
      exact hTK _ _ hw
    exact mpullback_apply_eq_zero h0
  set e := extChartAt I x₀
  set P := extChartAt (I.prod 𝓘(ℝ, ℂ)) (x₀, (0 : ℂ))
  set S : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
    TauCeti.mpullback 𝓘(ℝ, E × ℂ) (I.prod 𝓘(ℝ, ℂ)) P.symm T.val
  have hPo : IsOpen P.target := isOpen_extChartAt_target _
  have hSc : ContDiffOn ℝ 1 S (e.target ×ˢ univ) :=
    hP ▸ (SmoothForm.contDiffOn_mpullback T hPo (contMDiffOn_extChartAt_symm _)).of_le (by simp)
  have hdS (p : E × ℂ) (hp : p ∈ e.target ×ˢ univ) : extDeriv S p = 0 :=
    hT.extDeriv_mpullback_eq_zero (((contMDiffOn_extChartAt_symm (n := ∞) _).contMDiffAt
      (hPo.mem_nhds (hP ▸ hp))).of_le (by simp))
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_extChartAt_target x₀) (e x₀) (mem_extChartAt_target x₀)
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀,
    (continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds (Metric.ball_mem_nhds (e x₀) hr)]
    with x hx hxr
  calc RoughForm.fiberFlux T.val x = RoughForm.fiberFlux T.val (e.symm (e x)) := by
        rw [e.left_inv hx]
    _ = sliceMoment S (fun _ ↦ 1) (e x) := fiberFlux_extChartAt_symm T.val x₀ (e.map_source hx)
    _ = sliceMoment S (fun _ ↦ 1) (e x₀) :=
      sliceMoment_const_eq_sliceMoment_const_of_isPreconnected hK Metric.isOpen_ball
        (convex_ball _ _).isPreconnected (hSc.mono (prod_mono hball subset_rfl))
        (fun a _ ↦ hSK a) (fun p hp ↦ hdS p ⟨hball hp.1, hp.2⟩) 1 hxr (Metric.mem_ball_self hr)
    _ = RoughForm.fiberFlux T.val (e.symm (e x₀)) :=
      (fiberFlux_extChartAt_symm T.val x₀ (mem_extChartAt_target x₀)).symm
    _ = RoughForm.fiberFlux T.val x₀ := by rw [e.left_inv (mem_extChartAt_source x₀)]

/-- **The flux of a closed form through the normal discs of a tube is constant.** Let `M` be a
preconnected manifold without boundary, `θ` a closed smooth two-form on `N` and `Φ : M × ℂ → N` a
smooth map such that the preimage `Φ⁻¹(supp θ)` lies over a compact set `K` of the fibre. Then the
integral of `θ` over the normal disc `w ↦ Φ (x, w)` does not depend on `x`. -/
theorem SmoothForm.IsClosed.integral_mpullback_eq [PreconnectedSpace M] {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {θ : SmoothForm I' N ℝ 2} (hθ : θ.IsClosed) {Φ : M × ℂ → N}
    (hΦ : ContMDiff (I.prod 𝓘(ℝ, ℂ)) I' ∞ Φ) {K : Set ℂ} (hK : IsCompact K)
    (hΦK : Φ ⁻¹' tsupport (α := E' [⋀^Fin 2]→L[ℝ] ℝ) θ.val ⊆ univ ×ˢ K) (x y : M) :
    ∫ w : ℂ, TauCeti.mpullback 𝓘(ℝ, ℂ) I' (fun w ↦ Φ (x, w)) θ.val w ![(1 : ℂ), Complex.I] =
      ∫ w : ℂ, TauCeti.mpullback 𝓘(ℝ, ℂ) I' (fun w ↦ Φ (y, w)) θ.val w ![(1 : ℂ), Complex.I] := by
  have hd (x : M) (w : ℂ) : MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) I' Φ (x, w) :=
    (hΦ.mdifferentiable (by simp)).mdifferentiableAt
  -- Off `M × K` the map `Φ` lands outside the support of `θ`.
  have hTK (x : M) (w : ℂ) (hw : w ∉ K) : (SmoothForm.mpullback Φ hΦ θ).val (x, w) = 0 := by
    rw [SmoothForm.coe_mpullback]
    exact mpullback_apply_eq_zero (image_eq_zero_of_notMem_tsupport fun h ↦ hw (hΦK h).2)
  have h := (hθ.mpullback Φ hΦ).fiberFlux_eq_fiberFlux hK hTK x y
  rwa [SmoothForm.coe_mpullback, RoughForm.fiberFlux_mpullback (hd x),
    RoughForm.fiberFlux_mpullback (hd y)] at h

end flux

section global

variable [IsManifold I ∞ M] [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M]

/-- **The pairing of a closed two-form with a pulled-back base form.** Let `M` be a σ-compact
preconnected oriented surface and `T` a compactly supported closed two-form on `M × ℂ`. Its flux
`m` through the fibre `{x} × ℂ` does not depend on `x`
(`TauCeti.SmoothForm.IsClosed.fiberFlux_eq_fiberFlux`), and `∫_{M × ℂ} T ∧ π^*β = m ∫_M β` for
every compactly supported two-form `β` on `M`, for the product of the orientation of `M` and the
standard orientation of `ℂ`. -/
theorem integralTopForm_wedge_mpullback_fst [SigmaCompactSpace M] [PreconnectedSpace M]
    (o : Manifold.Orientation I M (Fin 2)) {T : SmoothForm (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) ℝ 2}
    (hT : T ∈ compactlySupportedClosedForms (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) 2) (x₀ : M)
    {β : SmoothForm I M ℝ 2} (hβ : β ∈ compactlySupportedForms I M 2) :
    integralTopForm (o.prod (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp [Complex.finrank_real_complex])))
      (SmoothForm.wedge T (SmoothForm.mpullback Prod.fst contMDiff_fst β)).val =
      RoughForm.fiberFlux T.val x₀ * integralTopForm o β.val := by
  set oP := o.prod (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
    (by simp [Complex.finrank_real_complex]))
  obtain ⟨hTc, hTd⟩ := (mem_compactlySupportedClosedForms _).mp hT
  set m := RoughForm.fiberFlux T.val x₀
  -- The flux of `T` is constant, since `T` vanishes outside `M × K` for the compact projection `K`
  -- of its support to the fibre.
  have hm (x : M) : RoughForm.fiberFlux T.val x = m := by
    have hK := ((mem_compactlySupportedForms _).mp hTc).image continuous_snd
    exact (SmoothForm.mem_closedForms_iff_isClosed.mp hTd).fiberFlux_eq_fiberFlux hK
      (fun y w hw ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hw ⟨(y, w), h, rfl⟩) x x₀
  -- A bump form `θ` of integral one supported in the chart at `x₀`.
  obtain ⟨θ, hθx, hθ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o x₀
    (chart_source_mem_nhds H x₀)
  have hθc := ((mem_compactlySupportedClosedForms I).mp θ.prop).1
  -- `β - (∫ β) θ` has integral zero, so it is exact.
  set c := integralTopForm o β.val
  have hex : β - c • θ.val ∈ exactForms I M 2 := by
    refine exactCompactlySupportedForms_le_exactForms I 2
      ((mem_exactCompactlySupportedForms_iff_integralTopForm_eq_zero o
        (sub_mem hβ (Submodule.smul_mem _ c hθc))).mpr ?_)
    rw [integralTopForm_sub_of_mem_compactlySupportedForms o hβ (Submodule.smul_mem _ c hθc),
      Submodule.coe_smul, integralTopForm_smul, hθ, mul_one, sub_self]
  -- Its pullback is exact, so it pairs to zero with `T`.
  have h0 := integralTopForm_wedge_eq_zero_of_mem_exactForms oP
    (closedForms.mpullback_mem_exactForms (I := I.prod 𝓘(ℝ, ℂ)) (I' := I)
      (Prod.fst : M × ℂ → M) contMDiff_fst 2
      ⟨_, mem_closedForms_of_finrank_le I (by simp [o.card_eq.symm]) (β - c • θ.val)⟩ hex) hT
  rw [SmoothForm.wedge_comm_of_even even_two, closedForms.coe_mpullback, map_sub, map_smul,
    map_sub, map_smul] at h0
  set X := SmoothForm.wedge T (SmoothForm.mpullback Prod.fst contMDiff_fst β)
  set Y := SmoothForm.wedge T (SmoothForm.mpullback Prod.fst contMDiff_fst θ.val)
  -- The pairing of `T` with `π^*θ` is computed in the chart at `x₀`.
  have hY : integralTopForm oP Y.val = m := by
    rw [SmoothForm.coe_wedge, integralTopForm_wedge_mpullback_fst_of_tsupport_subset_chart o
      ((mem_compactlySupportedForms _).mp hTc) ((mem_compactlySupportedForms I).mp hθc) hθx
      (fun x _ ↦ hm x), hθ, mul_one]
  rw [integralTopForm_sub_of_mem_compactlySupportedForms oP
    (SmoothForm.wedge_mem_compactlySupportedForms_of_left_mem hTc _)
    (Submodule.smul_mem _ c (SmoothForm.wedge_mem_compactlySupportedForms_of_left_mem hTc _)),
    Submodule.coe_smul, integralTopForm_smul, hY] at h0
  linarith

/-- **The taming pairing of a closed current.** Let `M` be a σ-compact preconnected oriented
surface and `T` a compactly supported closed two-form on `M × ℂ`, whose flux `m` through the fibre
`{x} × ℂ` does not depend on `x` (`TauCeti.SmoothForm.IsClosed.fiberFlux_eq_fiberFlux`). For a
compactly supported two-form `β` on `M`, a one-form `η` on `M × ℂ` and a constant `K`, the two-form
`Ω = K π^*β + dη` pairs with `T` to

`∫_{M × ℂ} T ∧ (K π^*β + dη) = K m ∫_M β`,

for the product of the orientation of `M` and the standard orientation of `ℂ`. -/
theorem integralTopForm_wedge_smul_mpullback_fst_add_mextDerivₗ [SigmaCompactSpace M]
    [PreconnectedSpace M] (o : Manifold.Orientation I M (Fin 2))
    {T : SmoothForm (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) ℝ 2}
    (hT : T ∈ compactlySupportedClosedForms (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) 2) (x₀ : M) (K : ℝ)
    {β : SmoothForm I M ℝ 2} (hβ : β ∈ compactlySupportedForms I M 2)
    (η : SmoothForm (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) ℝ 1) :
    integralTopForm (o.prod (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp [Complex.finrank_real_complex])))
      (SmoothForm.wedge T (K • SmoothForm.mpullback Prod.fst contMDiff_fst β +
        mextDerivₗ (I.prod 𝓘(ℝ, ℂ)) (F := ℝ) 1 η)).val =
      K * RoughForm.fiberFlux T.val x₀ * integralTopForm o β.val := by
  have hTc := ((mem_compactlySupportedClosedForms _).mp hT).1
  set X := SmoothForm.wedge T (SmoothForm.mpullback Prod.fst contMDiff_fst β)
  set Y := SmoothForm.wedge T (mextDerivₗ (I.prod 𝓘(ℝ, ℂ)) (F := ℝ) 1 η) with hY
  rw [SmoothForm.wedge_comm_of_even even_two] at hY
  rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul,
    integralTopForm_add _ ((X.isSmoothForm.smul K).of_le (by simp)) (Y.isSmoothForm.of_le (by simp))
      ((mem_compactlySupportedForms _).mp (Submodule.smul_mem _ K
        (SmoothForm.wedge_mem_compactlySupportedForms_of_left_mem hTc _)))
      ((mem_compactlySupportedForms _).mp
        (SmoothForm.wedge_mem_compactlySupportedForms_of_left_mem hTc _)),
    integralTopForm_smul, integralTopForm_wedge_mpullback_fst o hT x₀ hβ,
    hY, integralTopForm_wedge_eq_zero_of_mem_exactForms _
      (by rw [exactForms_succ]; exact ⟨η, rfl⟩) hT]
  ring

/-- **The taming pairing of a pulled-back closed form.** Let `M` be a σ-compact preconnected
oriented surface, `θ` a closed smooth two-form on `N` and `Φ : M × ℂ → N` a smooth map such that
the preimage `Φ⁻¹(supp θ)` is compact, so that `Φ^*θ` is a compactly supported closed two-form
(`TauCeti.SmoothForm.mpullback_mem_compactlySupportedClosedForms`). For a compactly supported
two-form `β` on `M`, a one-form `η` on `M × ℂ` and a constant `K`,

`∫_{M × ℂ} Φ^*θ ∧ (K π^*β + dη) = K m ∫_M β`,

where `m` is the integral of `θ` over the normal disc `w ↦ Φ (x₀, w)` through any point `x₀`, for
the product of the orientation of `M` and the standard orientation of `ℂ`. -/
theorem SmoothForm.IsClosed.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ
    [SigmaCompactSpace M] [PreconnectedSpace M] {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] {θ : SmoothForm I' N ℝ 2} (hθ : θ.IsClosed)
    (o : Manifold.Orientation I M (Fin 2)) {Φ : M × ℂ → N}
    (hΦ : ContMDiff (I.prod 𝓘(ℝ, ℂ)) I' ∞ Φ)
    (hK : IsCompact (Φ ⁻¹' tsupport (α := E' [⋀^Fin 2]→L[ℝ] ℝ) θ.val)) (x₀ : M) (K : ℝ)
    {β : SmoothForm I M ℝ 2} (hβ : β ∈ compactlySupportedForms I M 2)
    (η : SmoothForm (I.prod 𝓘(ℝ, ℂ)) (M × ℂ) ℝ 1) :
    integralTopForm (o.prod (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp [Complex.finrank_real_complex])))
      (SmoothForm.wedge (SmoothForm.mpullback Φ hΦ θ)
        (K • SmoothForm.mpullback Prod.fst contMDiff_fst β +
          mextDerivₗ (I.prod 𝓘(ℝ, ℂ)) (F := ℝ) 1 η)).val =
      K * (∫ w : ℂ, TauCeti.mpullback 𝓘(ℝ, ℂ) I' (fun w ↦ Φ (x₀, w)) θ.val w
        ![(1 : ℂ), Complex.I]) * integralTopForm o β.val := by
  rw [integralTopForm_wedge_smul_mpullback_fst_add_mextDerivₗ o
    (SmoothForm.mpullback_mem_compactlySupportedClosedForms hθ hΦ hK) x₀ K hβ η,
    SmoothForm.coe_mpullback,
    RoughForm.fiberFlux_mpullback fun w ↦ (hΦ.mdifferentiable (by simp)).mdifferentiableAt]

end global

end TauCeti
