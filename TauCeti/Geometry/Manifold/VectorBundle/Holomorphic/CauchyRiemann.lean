/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Sections
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The Cauchy–Riemann operator of a holomorphic vector bundle

Let `V` be a holomorphic vector bundle over a complex manifold `M`: a complex vector bundle with
finite-dimensional model fibre `F` whose trivializations have holomorphic transition functions
(`ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)`). Its Cauchy–Riemann operator `∂bar` sends a section `σ`
to a `V`-valued `(0,1)`-form. At each point `x` it is defined as the flat real Cauchy–Riemann
operator of the frame of `trivializationAt F V x` (`TauCeti.dbarSection`). At a point `x` where `σ`
is real differentiable, in a trivialization `e` of the atlas, it is the `∂bar` of the coordinates
`z ↦ (e ⟨z, σ z⟩).2` read back into the fibre:

`∂bar σ = e.symmL ∘ ∂bar (e σ)`.

Two trivializations of the atlas differ by the holomorphic transition
`z ↦ e.coordChangeL ℂ e' z`, and `∂bar (z ↦ A z (g z)) = A ∘ ∂bar g` for a holomorphic family `A`
of complex linear maps
(`TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_clm_apply`), so for
sections real differentiable at `x` the same formula holds in every trivialization of the atlas
(`TauCeti.dbarSection_eq_symmL_comp_dbarFunction`). This is where holomorphy of the transitions is
used: for a merely smooth complex bundle the formula depends on the trivialization.

`∂bar` is a complex linear real Cauchy–Riemann operator on `V` for the almost complex structure of
`M` (`TauCeti.isRealCauchyRiemannOperator_dbarSection`,
`TauCeti.isComplexLinearOperator_dbarSection`). At a point where a section is real
differentiable, `∂bar` vanishes there exactly when the section is complex differentiable there
(`TauCeti.dbarSection_eq_zero_iff`). `∂bar` is smooth
(`TauCeti.contMDiffCovariantDerivativeOn_dbarSection`). On sections real differentiable at `x`,
it is the flat real Cauchy–Riemann operator of any local frame around `x`
(`TauCeti.dbarSection_eq_frameCauchyRiemannOperator`). On the trivial bundle, for functions real
differentiable at `x`, it is `∂bar` on functions (`TauCeti.dbarSection_trivial`).

This is the converse of the holomorphic structure of a complex linear Cauchy–Riemann operator on a
line bundle (`TauCeti.IsComplexCauchyRiemannLineOperator`): every holomorphic bundle, such as the
point twists `L(x)` of a holomorphic line bundle (`TauCeti.pointTwistCore`) and the divisor
bundles `𝒪(D)` (`TauCeti.divisorCore`), carries a smooth complex linear real Cauchy–Riemann
operator, so the Fredholm theory of real Cauchy–Riemann operators on closed Riemann surfaces
applies to it. Twisting at a point and comparing the indices of these operators is the induction
step of the Riemann–Roch formula for real Cauchy–Riemann operators (McDuff–Salamon,
Theorem C.1.10).

## Main definitions

* `TauCeti.dbarSection`: the Cauchy–Riemann operator `∂bar` of a holomorphic vector bundle.
* `TauCeti.dbarSmoothL`: over a complex curve, `∂bar` as a real linear map from smooth sections to
  smooth `(0,1)`-forms.
* `TauCeti.dbarSmoothComplexL`: the same operator as a complex linear map.

## Main results

* `TauCeti.dbarSection_eq_symmL_comp_dbarFunction`: `∂bar σ = e.symmL ∘ ∂bar (e σ)` at points
  where `σ` is real differentiable, in every trivialization `e` of the atlas.
* `TauCeti.isRealCauchyRiemannOperator_dbarSection` and
  `TauCeti.isComplexLinearOperator_dbarSection`: `∂bar` is a complex linear real Cauchy–Riemann
  operator.
* `TauCeti.dbarSection_eq_zero_iff`: at a point where a section is real differentiable, `∂bar`
  vanishes exactly when the section is complex differentiable at that point
  (`MDifferentiableAt.dbarSection_eq_zero` is the direction that needs only complex
  differentiability).
* `TauCeti.exists_contMDiff_dbarSection_eq_zero`: every vector is the value of a smooth section
  which is in the kernel of `∂bar` near the point.
* `TauCeti.contMDiffCovariantDerivativeOn_dbarSection`: `∂bar` sends `C^(n + 1)` sections to `C^n`
  one-forms.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Appendix C.1.
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 2.6
  (the operator `∂bar` of a holomorphic vector bundle).
-/

public section

open Bundle Filter Module Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

section Bundle

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] {σ : Π x : M, V x} {x : M}

variable [∀ x, IsScalarTower ℝ ℂ (V x)] [ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)]

/-- **Holomorphic transitions preserve `∂bar`.** For two trivializations of the atlas of a
holomorphic vector bundle, the `∂bar` of the coordinates of a section, read back into the bundle,
agree at common points of their base sets: the coordinates differ by the holomorphic transition
`z ↦ e.coordChangeL ℂ e' z`, whose variation has no `(0,1)`-part. -/
theorem _root_.Bundle.Trivialization.symmL_comp_dbarFunction_eq (e e' : Trivialization F (π F V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet)
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    (e'.symmL ℝ x).comp ((ofComplexManifold E M).dbarFunction (fun z ↦ (e' ⟨z, σ z⟩).2) x) =
      (e.symmL ℝ x).comp ((ofComplexManifold E M).dbarFunction (fun z ↦ (e ⟨z, σ z⟩).2) x) := by
  set C : M → F →L[ℂ] F := fun z ↦ (e.coordChangeL ℂ e' z : F →L[ℂ] F)
  have hU : e.baseSet ∩ e'.baseSet ∈ 𝓝 x :=
    (e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hx, hx'⟩
  have hC : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) C x :=
    ((contMDiffOn_coordChangeL (IB := 𝓘(ℂ, E)) (n := 1) e e').contMDiffAt hU).mdifferentiableAt
      one_ne_zero
  -- Near `x`, the coordinates in `e'` are the transition applied to the coordinates in `e`.
  have heq : (fun z ↦ C z ((e ⟨z, σ z⟩).2)) =ᶠ[𝓝 x] fun z ↦ (e' ⟨z, σ z⟩).2 :=
    eventually_of_mem hU fun z hz ↦ by
      simp only [C, ContinuousLinearEquiv.coe_coe, e.coordChangeL_apply e' hz,
        e.symm_apply_apply_mk hz.1]
  rw [← heq.dbarFunction_eq,
    dbarFunction_ofComplexManifold_clm_apply hC
      ((e.mdifferentiableAt_section_iff 𝓘(ℝ, E) σ hx).1 hσ)]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', C,
    ContinuousLinearEquiv.coe_coe, e.coordChangeL_apply e' ⟨hx, hx'⟩, e'.symmL_apply hx',
    e.symmL_apply hx, e'.symm_apply_apply_mk hx']

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]

variable [FiniteDimensional ℂ F]

variable (E F) in
/-- **The Cauchy–Riemann operator `∂bar` of a holomorphic vector bundle.** At each point `x` it is
the flat real Cauchy–Riemann operator of the frame of `trivializationAt F V x` for the basis
`Module.finBasis ℝ F`. Where the section is real differentiable at `x`, it is the `∂bar` of the
coordinates of the section in `trivializationAt F V x`, read back into the fibre `V x`
(`TauCeti.dbarSection_eq_symmL_comp_dbarFunction_trivializationAt`). Since the transitions of the
atlas are holomorphic, the same formula then holds in every trivialization of the atlas whose base
set contains `x` (`TauCeti.dbarSection_eq_symmL_comp_dbarFunction`). -/
def dbarSection (σ : Π x : M, V x) (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x :=
  Manifold.frameCauchyRiemannOperator (ofComplexManifold E M) (Module.finBasis ℝ F)
    (trivializationAt F V x) σ x

variable (E F) in
/-- At `x`, `∂bar` is the flat real Cauchy–Riemann operator of the frame of
`trivializationAt F V x` for the basis `Module.finBasis ℝ F`. -/
theorem dbarSection_def (σ : Π x : M, V x) (x : M) :
    dbarSection E F σ x = Manifold.frameCauchyRiemannOperator (ofComplexManifold E M)
      (Module.finBasis ℝ F) (trivializationAt F V x) σ x :=
  (rfl)

/-- At a point `x` where the section is real differentiable, `∂bar` is the `∂bar` of the
coordinates of the section in `trivializationAt F V x`, read back into the fibre. -/
theorem dbarSection_eq_symmL_comp_dbarFunction_trivializationAt
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    dbarSection E F σ x = ((trivializationAt F V x).symmL ℝ x).comp
      ((ofComplexManifold E M).dbarFunction (fun z ↦ (trivializationAt F V x ⟨z, σ z⟩).2) x) := by
  rw [dbarSection_def]
  exact Manifold.frameCauchyRiemannOperator_eq_symmL_comp_dbarFunction _ _
    (FiberBundle.mem_baseSet_trivializationAt' x) hσ

/-- `∂bar` of a holomorphic vector bundle is a real Cauchy–Riemann operator: at each point it is
the flat real Cauchy–Riemann operator of the frame of `trivializationAt F V x`. -/
theorem isRealCauchyRiemannOperator_dbarSection :
    IsRealCauchyRiemannOperator F (ofComplexManifold E M) (dbarSection E F (V := V)) where
  isZeroOneForm _ _ := Manifold.isZeroOneForm_frameCauchyRiemannOperator _
  add hσ hσ' := Manifold.frameCauchyRiemannOperator_add _
    (FiberBundle.mem_baseSet_trivializationAt' _) hσ hσ'
  leibniz hσ hg := Manifold.frameCauchyRiemannOperator_leibniz _
    (FiberBundle.mem_baseSet_trivializationAt' _) hσ hg

/-- `∂bar` of a holomorphic vector bundle is complex linear. -/
theorem isComplexLinearOperator_dbarSection :
    IsComplexLinearOperator F (dbarSection E F (V := V)) := by
  refine isRealCauchyRiemannOperator_dbarSection.isComplexLinearOperator fun σ x hσ ↦ ?_
  have hx : x ∈ (trivializationAt F V x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  -- On the base set, the coordinates of `i • σ` are `i` times those of `σ`.
  have hcoord : (fun z ↦ (trivializationAt F V x ⟨z, (Complex.I • σ) z⟩).2) =ᶠ[𝓝 x]
      Complex.I • fun z ↦ (trivializationAt F V x ⟨z, σ z⟩).2 :=
    eventually_of_mem ((trivializationAt F V x).open_baseSet.mem_nhds hx) fun z hz ↦ by
      have h := ((trivializationAt F V x).linearMapAt ℂ z).map_smul Complex.I (σ z)
      rw [(trivializationAt F V x).coe_linearMapAt_of_mem hz] at h
      exact h
  -- Multiplication by `i` is a real linear map of `F`, so it preserves real differentiability.
  have hIg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F)
      (Complex.I • fun z ↦ (trivializationAt F V x ⟨z, σ z⟩).2) x :=
    ((Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ).mdifferentiableAt.comp x
      (((trivializationAt F V x).mdifferentiableAt_section_iff 𝓘(ℝ, E) σ hx).1 hσ)
  have hIσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% (Complex.I • σ)) x :=
    ((trivializationAt F V x).mdifferentiableAt_section_iff 𝓘(ℝ, E) _ hx).2
      (hIg.congr_of_eventuallyEq hcoord)
  rw [dbarSection_eq_symmL_comp_dbarFunction_trivializationAt hσ,
    dbarSection_eq_symmL_comp_dbarFunction_trivializationAt hIσ, hcoord.dbarFunction_eq,
    dbarFunction_const_smul]
  ext v
  simp [(trivializationAt F V x).symmL_apply_smul hx]

/-- **The kernel of `∂bar` at a point.** At a point where a section is real differentiable,
`∂bar` vanishes there exactly when the section is complex differentiable there. -/
theorem dbarSection_eq_zero_iff
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    dbarSection E F σ x = 0 ↔
      MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% σ) x := by
  have hx : x ∈ (trivializationAt F V x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  rw [dbarSection_eq_symmL_comp_dbarFunction_trivializationAt hσ,
    (trivializationAt F V x).mdifferentiableAt_section_iff 𝓘(ℂ, E) σ hx,
    ← dbarFunction_ofComplexManifold_eq_zero_iff
      (((trivializationAt F V x).mdifferentiableAt_section_iff 𝓘(ℝ, E) σ hx).1 hσ)]
  -- `e.symmL ℝ x` is injective, with left inverse `e.continuousLinearMapAt ℝ x`.
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ContinuousLinearMap.comp_zero]⟩
  ext v
  have hv := congrArg ((trivializationAt F V x).continuousLinearMapAt ℝ x)
    (DFunLike.congr_fun h v)
  simpa [(trivializationAt F V x).continuousLinearMapAt_symmL hx] using hv

/-- `∂bar` of a section vanishes at every point where the section is complex differentiable. -/
theorem _root_.MDifferentiableAt.dbarSection_eq_zero
    (hσ : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% σ) x) :
    dbarSection E F σ x = 0 :=
  (dbarSection_eq_zero_iff (hσ.restrictScalars_section_modelWithCornersSelf ℝ)).2 hσ

/-- Every vector of a holomorphic vector bundle is the value of a smooth section which is in the
kernel of `∂bar` near the point. -/
theorem exists_contMDiff_dbarSection_eq_zero [FiniteDimensional ℂ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] (w : V x) :
    ∃ σ : Π y : M, V y, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% σ) ∧
      (∀ᶠ y in 𝓝 x, dbarSection E F σ y = 0) ∧ σ x = w := by
  -- Cut off the section which is constant in a holomorphic trivialization.
  have hc : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (T% (FiberBundle.contMDiffExtend 𝓘(ℝ, E) F w)) :=
    FiberBundle.contMDiff_contMDiffExtend 𝓘(ℝ, E) F w
  refine ⟨FiberBundle.contMDiffExtend 𝓘(ℝ, E) F w, hc, ?_,
    FiberBundle.contMDiffExtend_apply_self 𝓘(ℝ, E) F w⟩
  obtain ⟨s, hs, hd⟩ := FiberBundle.exists_mdifferentiableOn_extend 𝓘(ℂ, E) F w
  filter_upwards [(FiberBundle.eventually_contMDiffExtend_eq_extend 𝓘(ℝ, E) F w).eventually_nhds,
    eventually_mem_nhds_iff.2 hs] with y hy hys
  have hy' : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F))
      (T% (FiberBundle.contMDiffExtend 𝓘(ℝ, E) F w)) y :=
    (hd.mdifferentiableAt hys).congr_of_eventuallyEq
      (hy.mono fun z hz ↦ congrArg (TotalSpace.mk' F z) hz)
  exact (dbarSection_eq_zero_iff (hc.mdifferentiable (by simp) y)).2 hy'

/-- **`∂bar` in any trivialization.** On a holomorphic vector bundle, at a point `x` of the base
set of any trivialization `e` of the atlas where the section is real differentiable, `∂bar` is the
`∂bar` of the coordinates of the section in `e`, read back into the fibre. -/
theorem dbarSection_eq_symmL_comp_dbarFunction (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    dbarSection E F σ x =
      (e.symmL ℝ x).comp ((ofComplexManifold E M).dbarFunction (fun z ↦ (e ⟨z, σ z⟩).2) x) := by
  rw [dbarSection_eq_symmL_comp_dbarFunction_trivializationAt hσ,
    e.symmL_comp_dbarFunction_eq _ hx (FiberBundle.mem_baseSet_trivializationAt' x) hσ]

/-- **`∂bar` in any local frame.** On a holomorphic vector bundle, at a point `x` of the base set
of any trivialization `e` of the atlas where the section is real differentiable, `∂bar` is the flat
real Cauchy–Riemann operator of the frame of `e` and of any real basis of the model fibre. -/
theorem dbarSection_eq_frameCauchyRiemannOperator {ι : Type*} [Fintype ι] (b : Basis ι ℝ F)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    dbarSection E F σ x = Manifold.frameCauchyRiemannOperator (ofComplexManifold E M) b e σ x := by
  rw [dbarSection_eq_symmL_comp_dbarFunction e hx hσ,
    Manifold.frameCauchyRiemannOperator_eq_symmL_comp_dbarFunction b e hx hσ]

/-- **`∂bar` of a holomorphic vector bundle is smooth**: on a `C^k` holomorphic vector bundle with
`n + 1 ≤ k`, it sends `C^(n + 1)` sections to `C^n` one-forms. -/
theorem contMDiffCovariantDerivativeOn_dbarSection [FiniteDimensional ℂ E] {n k : ℕ∞ω}
    [hV : ContMDiffVectorBundle k F V 𝓘(ℂ, E)] (hn : n + 1 ≤ ∞) (hk : n + 1 ≤ k) :
    ContMDiffCovariantDerivativeOn F n (dbarSection E F (V := V)) univ := by
  have hn' : n ≤ ∞ := le_self_add.trans hn
  refine ⟨fun {σ} hσ x₀ _ ↦ ?_⟩
  have hx₀ : x₀ ∈ (trivializationAt F V x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x₀
  -- On the base set of `trivializationAt F V x₀`, `∂bar` is the flat operator of its frame.
  have hfr := ((Manifold.contMDiffCovariantDerivativeOn_frameCovariantDerivative
    (I := 𝓘(ℝ, E)) (Module.finBasis ℝ F) (e := trivializationAt F V x₀) hn hk).zeroOnePart
    (ofComplexManifold E M) hn').contMDiff (hσ.mono (subset_univ _))
  refine ((hfr.congr fun y hy ↦ ?_).contMDiffAt
    ((trivializationAt F V x₀).open_baseSet.mem_nhds hx₀)).contMDiffWithinAt
  have hσy : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) y :=
    ((hσ y (mem_univ y)).contMDiffAt univ_mem).mdifferentiableAt
      (by simp)
  rw [dbarSection_eq_frameCauchyRiemannOperator (Module.finBasis ℝ F) _ hy hσy,
    Manifold.frameCauchyRiemannOperator_apply]

end Bundle

section Curve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  [FiniteDimensional ℂ F] {V : X → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℂ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ)]

local instance instVectorBundleRealDbarSmoothL : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable (F V) in
/-- **`∂bar` on smooth sections.** On a holomorphic vector bundle over a complex curve, the
Cauchy–Riemann operator `TauCeti.dbarSection` as a real linear map from smooth sections to smooth
forms of type `(0,1)`. -/
def dbarSmoothL : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯ →ₗ[ℝ] smoothZeroOneSections F V :=
  isRealCauchyRiemannOperator_dbarSection.smoothL
    (contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl)

variable (F V) in
/-- `TauCeti.dbarSmoothL` is the action of the real Cauchy–Riemann operator `TauCeti.dbarSection` on
smooth sections. -/
theorem dbarSmoothL_def :
    dbarSmoothL F V = isRealCauchyRiemannOperator_dbarSection.smoothL
      (contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl) :=
  (rfl)

@[simp]
theorem _root_.ContMDiffSection.dbarSmoothL_apply (s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯) (x : X) :
    (dbarSmoothL F V s).val x = dbarSection ℂ F s x := by
  rw [dbarSmoothL_def, IsRealCauchyRiemannOperator.smoothL_apply]

variable (F V) in
/-- **`∂bar` on smooth sections, complex linearly.** The Cauchy–Riemann operator
`TauCeti.dbarSection` of a holomorphic vector bundle over a complex curve as a complex linear map
from smooth sections to smooth forms of type `(0,1)`. -/
def dbarSmoothComplexL : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯ →ₗ[ℂ] smoothZeroOneSections F V where
  __ := dbarSmoothL F V
  map_smul' c s := Subtype.ext <| ContMDiffSection.ext fun x ↦ by
    have hc := isComplexLinearOperator_dbarSection (E := ℂ).map_smul c
      ((s.contMDiff x).mdifferentiableAt (by simp))
    simpa using hc

@[simp]
theorem restrictScalars_dbarSmoothComplexL :
    (dbarSmoothComplexL F V).restrictScalars ℝ = dbarSmoothL F V :=
  (rfl)

@[simp]
theorem _root_.ContMDiffSection.dbarSmoothComplexL_apply (s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯) :
    dbarSmoothComplexL F V s = dbarSmoothL F V s :=
  (rfl)

end Curve

/-- **The trivial bundle.** On the trivial bundle `M × F`, whose sections are the functions
`M → F`, at a point `x` where the function is real differentiable, `∂bar` is the operator `∂bar` on
functions. -/
theorem dbarSection_trivial [FiniteDimensional ℂ F] {σ : M → F} {x : M}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) σ x) :
    dbarSection E F (V := Bundle.Trivial M F) σ x =
      (ofComplexManifold E M).dbarFunction σ x := by
  rw [dbarSection_eq_symmL_comp_dbarFunction_trivializationAt
    (Trivial.mdifferentiableAt_section_iff.2 hσ)]
  ext v
  simp [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]

end TauCeti
