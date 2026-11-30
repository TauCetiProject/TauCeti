/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.MomentMap
public import TauCeti.Geometry.Symplectic.Manifold.EquivariantDarboux
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# The quadratic model of a Hamiltonian action at a fixed point

Let a compact Lie group `G`, not necessarily commutative or connected, act smoothly on a
finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map
`μ : M → 𝔤*` (`d⟨μ, ξ⟩ = ι_{ξ_M} σ`), and let `p` be a fixed point of the action. At `p` the
isotropy algebra is all of `𝔤` (`TauCeti.isotropy_fundamental_eq_top_of_forall_smul_eq`), and
`ξ ∈ 𝔤` acts on `(T_p M, σ_p)` by the generator `A_ξ ∈ sp(T_p M, σ_p)` of the one-parameter group
`t ↦ d(exp (t ξ))_p` (`TauCeti.isotropyLinearization`,
`TauCeti.SmoothTwoForm.IsNondegenerate.isotropySkewAdjoint`). Its quadratic moment map is

`μ_V(v)(ξ) = ½ σ_p(A_ξ v, v)`,

the linear symplectic moment map `TauCeti.SymplecticForm.linearMomentMap` composed with `ξ ↦ A_ξ`.

This file proves that near `p` the action, the form and the moment map are those of this linear
model (`TauCeti.SmoothTwoForm.IsMomentMap.exists_quadraticModelChart`): there is a smooth chart of
`M` at `p` with values in `T_p M` and `p ↦ 0`, whose source is connected and `G`-invariant, such
that

* `g` acts in it by its differential `d(g • ·)_p`;
* it pulls the constant form `σ_p` back to `σ`;
* it sends the fundamental vector field `ξ_M` to the linear vector field `v ↦ A_ξ v`;
* the moment map is the quadratic model up to its value at `p`: `μ = μ(p) + μ_V ∘ chart`.

This is the local normal form of a Hamiltonian action at a fixed point, the case `H = K = G`,
`𝔪 = 𝔮 = 0` of the Marle–Guillemin–Sternberg model `G ×_H (𝔪* × V)`, in which the symplectic slice
`V` is all of `T_p M`. For a commutative `G` the further splitting of `(T_p M, σ_p)` into complex
lines by characters gives the weight normal form
`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`.

The chart is the equivariant Darboux chart with connected source
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_equivariant_darbouxChart_isPreconnected`).
Differentiating `chart (exp (t ξ) • x) = d(exp (t ξ))_p (chart x)` at `t = 0` shows that the chart
sends `ξ_M` to `A_ξ` (`TauCeti.mfderiv_fundamentalVectorField_eq_isotropyLinearization`). Both
`μ^ξ` and `μ_V^ξ ∘ chart` then have differential `σ_p(A_ξ (chart x), d chart_x ·)`, so their
difference is constant on the connected source, and it vanishes at `p`. Equivariance of `μ` is not
used.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.exists_quadraticModelChart`: the quadratic model of a
  Hamiltonian action of a compact Lie group at a fixed point.

## References

* V. Guillemin and S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics* (Jerusalem, 1982), Math. Phys. Stud. 6, Reidel, 1984,
  161–175.
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. 134
  (1991), 375–422, Section 2 (the quadratic moment map at a fixed point).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {p : M}

namespace SmoothTwoForm.IsMomentMap

variable [FiniteDimensional ℝ E'] [I.Boundaryless] [IsManifold I ∞ G] [IsTopologicalGroup G]
  [CompactSpace G] {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [T2Space G] [BoundarylessManifold I G] [I'.Boundaryless] [T2Space M] [I.Boundaryless]
  [IsManifold I ∞ G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Let `f : M → V` pull a constant symplectic form `ω` on `V` back to `σ` at `x`, and send
`ξ_M(x)` to `A (f x)` for some `A ∈ sp(V, ω)`. Then the component `μ^ξ` of a moment map and the
quadratic Hamiltonian `½ ω(A f(·), f(·))` have the same differential at `x`: both are
`ω(A (f x), d f_x ·)`. -/
private theorem mfderiv_sub_linearMomentMap_eq_zero
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) {f : M → E'} {x : M}
    (hf : MDifferentiableAt I' 𝓘(ℝ, E') f x) {ωₚ : SymplecticForm E'}
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = ωₚ (mvfderiv I' f x v) (mvfderiv I' f x w))
    (ξ : GroupLieAlgebra I G) (A : skewAdjointLieSubalgebra ωₚ.toBilinForm)
    (hgen : mfderiv I' 𝓘(ℝ, E') f x (fundamentalVectorField I' ξ x) =
      (A : Module.End ℝ E') (f x)) :
    MDifferentiableAt I' 𝓘(ℝ) ((fun y ↦ μ y ξ) - fun y ↦ ωₚ.linearMomentMap (f y) A) x ∧
      mfderiv I' 𝓘(ℝ) ((fun y ↦ μ y ξ) - fun y ↦ ωₚ.linearMomentMap (f y) A) x = 0 := by
  have hQ : Differentiable ℝ fun v : E' ↦ ωₚ.linearMomentMap v A :=
    (contMDiff_iff_contDiff.1 (ωₚ.isMomentMap_linearMomentMap.contMDiff A)).differentiable
      (by simp)
  have hWd : MDifferentiableAt I' 𝓘(ℝ) (fun y ↦ ωₚ.linearMomentMap (f y) A) x :=
    (hQ (f x)).comp_mdifferentiableAt hf
  refine ⟨(hμ.mdifferentiableAt ξ x).sub hWd, ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hμv : mvfderiv I' (fun y ↦ μ y ξ) x v =
      ωₚ ((A : Module.End ℝ E') (f x)) (mvfderiv I' f x v) := by
    rw [← hμ.eval₂_apply, InfinitesimalAction.fundamental_apply, hform,
      mvfderiv_apply_eq_mfderiv_apply f x (fundamentalVectorField I' ξ x), hgen]
  have hWv : mvfderiv I' (fun y ↦ ωₚ.linearMomentMap (f y) A) x v =
      ωₚ ((A : Module.End ℝ E') (f x)) (mvfderiv I' f x v) := by
    rw [show (fun y ↦ ωₚ.linearMomentMap (f y) A) = (fun v : E' ↦ ωₚ.linearMomentMap v A) ∘ f from
      rfl, mvfderiv_comp_apply x (hQ (f x)).mdifferentiableAt hf, mvfderiv_eq_fderiv_apply,
      mvfderiv_apply_eq_mfderiv_apply]
    exact ωₚ.fderiv_linearMomentMap_apply A (f x) _
  have h := DFunLike.congr_fun (mvfderiv_sub (hμ.mdifferentiableAt ξ x) hWd) v
  rw [sub_apply, hμv, hWv, sub_self] at h
  rw [← mvfderiv_apply_eq_mfderiv_apply]
  exact h

omit [T2Space G] [BoundarylessManifold I G] [I'.Boundaryless] [T2Space M] [I.Boundaryless]
  [IsManifold I ∞ G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Let a chart with preconnected source pull a constant symplectic form `ω` back to `σ` and send
`ξ_M` to the linear vector field of some `A ∈ sp(E', ω)`. Then on its source the component
`μ^ξ` of a moment map is its value at the point `y` sent to `0` plus the quadratic Hamiltonian
`½ ω(A chart(·), chart(·))`. -/
private theorem apply_eq_add_linearMomentMap
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    {chart : PartialDiffeomorph I' 𝓘(ℝ, E') M E' ∞} (hsrc : IsPreconnected chart.source)
    {ωₚ : SymplecticForm E'}
    (hform : ∀ x ∈ chart.source, ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = ωₚ (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    (ξ : GroupLieAlgebra I G) (A : skewAdjointLieSubalgebra ωₚ.toBilinForm)
    (hgen : ∀ x ∈ chart.source, mfderiv I' 𝓘(ℝ, E') chart x (fundamentalVectorField I' ξ x) =
      (A : Module.End ℝ E') (chart x))
    {x y : M} (hx : x ∈ chart.source) (hy : y ∈ chart.source) (hy0 : chart y = 0) :
    μ x ξ = μ y ξ + ωₚ.linearMomentMap (chart x) A := by
  set F : M → ℝ := (fun z ↦ μ z ξ) - fun z ↦ ωₚ.linearMomentMap (chart z) A
  have hF {z : M} (hz : z ∈ chart.source) :
      MDifferentiableAt I' 𝓘(ℝ) F z ∧ mfderiv I' 𝓘(ℝ) F z = 0 :=
    mfderiv_sub_linearMomentMap_eq_zero hμ (chart.mdifferentiableAt (by simp) hz) (hform z hz) ξ
      A (hgen z hz)
  have : PreconnectedSpace chart.source := isPreconnected_iff_preconnectedSpace.1 hsrc
  have hloc : IsLocallyConstant (chart.source.domRestrict F) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z ↦
      (continuous_subtypeVal.tendsto z).eventually
        (MDifferentiableOn.eventuallyEq_const_of_mfderiv_eq_zero
          (fun w hw ↦ (hF hw).1.mdifferentiableWithinAt) chart.open_source
          (fun w hw ↦ (hF hw).2) z.property)
  have h : F x = F y := hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩
  have h0 : ωₚ.linearMomentMap (chart y) A = 0 := by
    rw [hy0]
    simp
  simp only [F, Pi.sub_apply, h0, sub_zero] at h
  linarith

/-- **The quadratic model at a fixed point.** Let a compact Lie group `G` act smoothly on a
finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map
`μ`, and let `p` be a fixed point. Then there is a smooth chart of `M` at `p` with values in
`T_p M`, sending `p` to `0`, whose source is preconnected and `G`-invariant, such that

* `g` acts in it by its differential `d(g • ·)_p`;
* it pulls the constant form `σ_p` back to `σ`;
* its differential sends the fundamental vector field `ξ_M` to `A_ξ`, the generator of
  `t ↦ d(exp (t ξ))_p`;
* `μ = μ(p) + μ_V ∘ chart` on its source, for the quadratic moment map
  `μ_V(v)(ξ) = ½ σ_p(A_ξ v, v)` of the isotropy representation.

At `p` every `ξ` lies in the isotropy algebra (`isotropy_fundamental_eq_top_of_forall_smul_eq`). -/
theorem exists_quadraticModelChart
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hp : ∀ g : G, g • p = p) :
    ∃ chart : PartialDiffeomorph I' 𝓘(ℝ, E') M E' ∞,
      p ∈ chart.source ∧ chart p = 0 ∧ IsPreconnected chart.source ∧
      (∀ g : G, ∀ x ∈ chart.source,
        g • x ∈ chart.source ∧ chart (g • x) = mfderiv I' I' (g • ·) p (chart x)) ∧
      (∀ x ∈ chart.source, ∀ v w : TangentSpace I' x,
        σ.eval₂ x v w = hσ.isNondegenerate.symplecticFormAt p
          (mvfderiv I' chart x v) (mvfderiv I' chart x w)) ∧
      (∀ x ∈ chart.source, ∀ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p,
        mfderiv I' 𝓘(ℝ, E') chart x (fundamentalVectorField I' (ξ : GroupLieAlgebra I G) x) =
          isotropyLinearization I' p ξ (chart x)) ∧
      ∀ x ∈ chart.source, ∀ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p,
        μ x ξ = μ p ξ + (hσ.isNondegenerate.symplecticFormAt p).linearMomentMap (chart x)
          (hσ.isNondegenerate.isotropySkewAdjoint (fun g _ ↦ hG g) ξ) := by
  obtain ⟨chart, hpc, hcp, hsrc, hequiv, hform⟩ :=
    hσ.exists_equivariant_darbouxChart_isPreconnected (IG := I) hG hp
  -- The chart sends `ξ_M` to the linear vector field `v ↦ A_ξ v`.
  have hgen {x : M} (hx : x ∈ chart.source)
      (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p) :
      mfderiv I' 𝓘(ℝ, E') chart x (fundamentalVectorField I' (ξ : GroupLieAlgebra I G) x) =
        isotropyLinearization I' p ξ (chart x) :=
    mfderiv_fundamentalVectorField_eq_isotropyLinearization (chart.mdifferentiableAt (by simp) hx)
      (fun g ↦ (hequiv g x hx).2) ξ
  refine ⟨chart, hpc, hcp, hsrc, hequiv, hform, fun x hx ↦ hgen hx, fun x hx ξ ↦ ?_⟩
  -- `μ^ξ` and `μ_V^ξ ∘ chart` differ by a constant on the source, and `μ_V^ξ` vanishes at
  -- `chart p = 0`.
  have hA := hσ.isNondegenerate.coe_isotropySkewAdjoint_apply (fun g _ ↦ hG g) ξ
  exact apply_eq_add_linearMomentMap hμ hsrc hform ξ _
    (fun y hy ↦ (hgen hy ξ).trans (hA _).symm) hx hpc hcp

end SmoothTwoForm.IsMomentMap

end TauCeti
