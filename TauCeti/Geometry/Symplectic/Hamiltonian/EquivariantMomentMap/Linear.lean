/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The moment map of a linear symplectic representation

Let a Lie group `G` act smoothly and linearly on a finite-dimensional real symplectic vector space
`(V, ω)` by linear symplectomorphisms, `ω (g • u) (g • w) = ω u w`. Each element `ξ` of the Lie
algebra `𝔤` of `G` then acts on `V` by the linear vector field `ξ_V`
(`TauCeti.fundamentalLinearMap`), which lies in the symplectic Lie algebra `sp(V, ω)`
(`TauCeti.SymplecticForm.fundamentalLinearMap_mem_skewAdjointLieSubalgebra`). The **quadratic
moment map** of the representation is

`μ(v)(ξ) = ½ ω(ξ_V v, v)`

(`TauCeti.SymplecticForm.linearActionMomentMap`). Its component `μ_ξ` is the component
`μ_{ξ_V}` of the moment map `TauCeti.SymplecticForm.linearMomentMap` of `sp(V, ω)` itself
(`TauCeti.SymplecticForm.linearActionMomentMap_apply_eq_linearMomentMap`), so
`d μ_ξ = ι_{ξ_V} ω`. Every element of `G` acts by a symplectomorphism of the constant form `ω`,
and `μ` vanishes at the fixed point `0`, so `μ` is a coadjoint-equivariant group-level moment map
(`TauCeti.SymplecticForm.isEquivariantMomentMap_linearActionMomentMap`):

`μ (g • v) = Ad*_g (μ v)`.

For a commutative Lie group, such as a torus, the coadjoint action is trivial, so the quadratic
moment map is invariant, `μ (g • v) = μ v`, and the representation is a Hamiltonian torus action
(`TauCeti.SymplecticForm.hamiltonianTorusData_linearActionMomentMap`). For instance, the circle
acting on `ℂⁿ` with integer weights is the standard model of a torus action near a fixed point.

This is the model moment map on the symplectic slice of a Hamiltonian action: at a point `p`, the
stabilizer `G_p` acts linearly and symplectically on the symplectic normal space, and the local
normal form of the action near the orbit of `p` is built from this quadratic moment map.

## Main definitions

* `TauCeti.SymplecticForm.linearActionMomentMap I G ω`: the quadratic moment map
  `μ(v)(ξ) = ½ ω(ξ_V v, v)` of a linear action of `G` on `(V, ω)`.

## Main results

* `TauCeti.SymplecticForm.contDiff_linearActionMomentMap_comp`: `v ↦ μ(v) ∘ R` is smooth, for
  any linear action and any continuous linear map `R : X → 𝔤`.
* `TauCeti.SymplecticForm.continuous_linearActionMomentMap_apply`: each component `v ↦ μ(v)(ξ)` is
  continuous.
* `TauCeti.SymplecticForm.isClosed_setOf_linearActionMomentMap_eq_zero`: the zero level `μ⁻¹(0)`
  is closed.
* `TauCeti.SymplecticForm.fundamentalLinearMap_mem_skewAdjointLieSubalgebra`: for an action by
  linear symplectomorphisms, each `ξ_V` lies in `sp(V, ω)`.
* `TauCeti.SymplecticForm.fderiv_linearActionMomentMap_apply`,
  `TauCeti.SymplecticForm.hasFDerivAt_linearActionMomentMap_apply`: for an action by linear
  symplectomorphisms, the derivative of `v ↦ μ(v)(ξ)` at `x` is `ω(ξ_V x, ·)`.
* `TauCeti.SymplecticForm.mpullback_smul_constSmooth`: each element of `G` preserves the constant
  two-form `ω`.
* `TauCeti.SymplecticForm.isMomentMap_linearActionMomentMap`: `μ` is a moment map of the action of
  `𝔤` by fundamental vector fields.
* `TauCeti.SymplecticForm.isEquivariantMomentMap_linearActionMomentMap`: `μ` is a
  coadjoint-equivariant group-level moment map.
* `TauCeti.SymplecticForm.hamiltonianTorusData_linearActionMomentMap`,
  `TauCeti.SymplecticForm.linearActionMomentMap_smul`: for a commutative Lie group, `μ` is the
  invariant moment map of a Hamiltonian torus action.
* `TauCeti.SymplecticForm.linearActionMomentMap_eq_zero_of_mem_fixedPoints`: the vectors fixed by
  `G` lie on the zero level of the momentum map.
* `TauCeti.SymplecticForm.linearActionMomentMap_map`: an equivariant linear map carrying one form to
  the other intertwines the momentum maps, `μ_W(L v) = μ(v)`.
* `TauCeti.SymplecticForm.linearActionMomentMap_real_smul`: the momentum map is homogeneous of
  degree two, `μ(t v) = t² μ(v)`.
* `TauCeti.SymplecticForm.linearActionMomentMap_add_of_forall_fundamentalLinearMap_eq_zero`: adding
  a vector killed by every `ξ_V` does not change the momentum map.
* `TauCeti.SymplecticForm.linearActionMomentMap_add_smul_of_mem_fixedPoints`: along the cone
  `t ↦ u + t v` over a fixed vector `u`, `μ(u + t v) = t² μ(v)`.

## References

* V. Guillemin, S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Section 26 (the moment map of a linear symplectic action).
* E. Lerman, R. Sjamaar, *Stratified symplectic spaces and reduction*, Annals of Mathematics 134
  (1991), 375–422, Section 2 (the quadratic moment map on the symplectic slice).
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

namespace SymplecticForm

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]
  (ω : SymplecticForm V)

section Linear

variable [ContMDiffSMul I 𝓘(ℝ, V) 1 G V]

variable (I G) in
/-- The **quadratic moment map** of a linear action of a Lie group `G` on a symplectic vector space
`(V, ω)`: `μ(v)(ξ) = ½ ω(ξ_V v, v)`, where `ξ_V` is the linear fundamental vector field of `ξ`. -/
def linearActionMomentMap (v : V) : Module.Dual ℝ (GroupLieAlgebra I G) where
  toFun ξ := ω (fundamentalLinearMap I G V ξ v) v / 2
  map_add' ξ η := by simp [add_div]
  map_smul' c ξ := by simp [mul_div_assoc]

@[simp]
theorem linearActionMomentMap_apply (v : V) (ξ : GroupLieAlgebra I G) :
    linearActionMomentMap I G ω v ξ = ω (fundamentalLinearMap I G V ξ v) v / 2 :=
  (rfl)

/-- The quadratic moment map vanishes at the origin. -/
@[simp]
theorem linearActionMomentMap_zero : linearActionMomentMap I G ω 0 = 0 := by
  ext ξ
  simp

/-- A vector fixed by `G` lies on the zero level of the quadratic momentum map. -/
theorem linearActionMomentMap_eq_zero_of_mem_fixedPoints {u : V}
    (hu : u ∈ MulAction.fixedPoints G V) : linearActionMomentMap I G ω u = 0 := by
  ext ξ
  simp [fundamentalLinearMap_apply_eq_zero_of_mem_fixedPoints hu]

/-- **The quadratic momentum map is natural.** A `G`-equivariant continuous linear map `L : V → W`
carrying `ω_W` to `ω` intertwines the quadratic momentum maps: `μ_W(L v) = μ(v)`, since `L` carries
`ξ_V v` to `ξ_W (L v)`. -/
theorem linearActionMomentMap_map {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [DistribMulAction G W] [SMulCommClass G ℝ W] [ContMDiffSMul I 𝓘(ℝ, W) 1 G W]
    (ωW : SymplecticForm W) (L : V →L[ℝ] W) (hL : ∀ u w, ωW (L u) (L w) = ω u w)
    (hLG : ∀ (g : G) v, L (g • v) = g • L v) (v : V) :
    linearActionMomentMap I G ωW (L v) = linearActionMomentMap I G ω v := by
  ext ξ
  rw [linearActionMomentMap_apply, linearActionMomentMap_apply,
    ← L.map_fundamentalLinearMap hLG, hL]

variable [FiniteDimensional ℝ V]

/-- **The quadratic momentum map is smooth.** For a continuous linear map `R : X → 𝔤`, the map
`v ↦ μ(v) ∘ R` is smooth, for any linear action: each component `v ↦ ½ ω((R x)_V v, v)` is a
quadratic form in `v`. -/
theorem contDiff_linearActionMomentMap_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (R : X →L[ℝ] GroupLieAlgebra I G) :
    ContDiff ℝ (⊤ : ℕ∞) fun v ↦
      LinearMap.toContinuousLinearMap ((linearActionMomentMap I G ω v).comp R.toLinearMap) := by
  refine contDiff_clm_apply_iff.2 fun x ↦ ?_
  -- The component at `x` is `v ↦ ω(L v, v) / 2` for the linear map `L = (R x)_V`.
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap (fundamentalLinearMap I G V (R x))
  let B := ω.toBilinForm.toContinuousBilinearMap
  convert ((B.contDiff.comp L.contDiff).clm_apply contDiff_id).div_const 2 using 1
  funext v
  simp [B, L]

/-- Each component `v ↦ μ(v)(ξ)` of the quadratic moment map of a linear action is continuous. -/
@[fun_prop]
theorem continuous_linearActionMomentMap_apply (ξ : GroupLieAlgebra I G) :
    Continuous fun v ↦ linearActionMomentMap I G ω v ξ := by
  -- It is the smooth map `v ↦ μ(v) ∘ (t ↦ t ξ)` evaluated at `1`.
  simpa using (contDiff_linearActionMomentMap_comp ω
    (ContinuousLinearMap.toSpanSingleton ℝ ξ)).continuous.clm_apply
      (continuous_const (y := (1 : ℝ)))

variable (I G) in
/-- The zero level of the quadratic moment map of a linear action is closed. -/
theorem isClosed_setOf_linearActionMomentMap_eq_zero :
    IsClosed {v : V | linearActionMomentMap I G ω v = 0} := by
  have hset : {v : V | linearActionMomentMap I G ω v = 0} =
      ⋂ ξ : GroupLieAlgebra I G, {v | linearActionMomentMap I G ω v ξ = 0} := by
    ext v
    simp [LinearMap.ext_iff]
  rw [hset]
  exact isClosed_iInter fun ξ ↦
    isClosed_eq (continuous_linearActionMomentMap_apply ω ξ) continuous_const

/-- **Linear symplectic actions act infinitesimally through `sp(V, ω)`.** If every element of `G`
acts by a linear symplectomorphism of `(V, ω)`, then the fundamental vector field `ξ_V` of every
`ξ` is skew-adjoint for `ω`. -/
theorem fundamentalLinearMap_mem_skewAdjointLieSubalgebra
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) (ξ : GroupLieAlgebra I G) :
    fundamentalLinearMap I G V ξ ∈ skewAdjointLieSubalgebra ω.toBilinForm := by
  refine (LinearMap.mem_skewAdjointSubmodule _).2 fun u w ↦ ?_
  have h := ω.toBilinForm.toContinuousBilinearMap.apply_fundamentalLinearMap_left
    (fun g u w ↦ by simpa using hω g u w) ξ u w
  simp only [LinearMap.toContinuousBilinearMap_apply] at h
  rw [h, Pi.neg_apply, map_neg]

/-- The component `μ_ξ` of the quadratic moment map of a linear symplectic action is the component
`μ_{ξ_V}` of the moment map of the linear action of `sp(V, ω)`. -/
theorem linearActionMomentMap_apply_eq_linearMomentMap
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) (v : V) (ξ : GroupLieAlgebra I G) :
    linearActionMomentMap I G ω v ξ =
      ω.linearMomentMap v ⟨fundamentalLinearMap I G V ξ,
        ω.fundamentalLinearMap_mem_skewAdjointLieSubalgebra hω ξ⟩ := by
  rw [linearActionMomentMap_apply, linearMomentMap_apply]

/-- **The derivative of a component of the quadratic momentum map.** For an action by linear
symplectomorphisms, the derivative of `v ↦ μ(v)(ξ)` at `x` in the direction `w` is `ω(ξ_V x, w)`. -/
theorem fderiv_linearActionMomentMap_apply
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) (ξ : GroupLieAlgebra I G) (x w : V) :
    fderiv ℝ (fun y ↦ linearActionMomentMap I G ω y ξ) x w =
      ω (fundamentalLinearMap I G V ξ x) w := by
  simp only [linearActionMomentMap_apply_eq_linearMomentMap ω hω]
  exact ω.fderiv_linearMomentMap_apply _ x w

/-- **The derivative of a component of the quadratic momentum map**, as a `HasFDerivAt` statement.
For an action by linear symplectomorphisms, `v ↦ μ(v)(ξ)` has derivative `ω(ξ_V x, ·)` at `x`. -/
theorem hasFDerivAt_linearActionMomentMap_apply
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) (ξ : GroupLieAlgebra I G) (x : V) :
    HasFDerivAt (fun v ↦ linearActionMomentMap I G ω v ξ)
      (ω.toBilinForm.toContinuousBilinearMap (fundamentalLinearMap I G V ξ x)) x := by
  have hd : DifferentiableAt ℝ (fun v ↦ linearActionMomentMap I G ω v ξ) x := by
    simpa using (((contDiff_linearActionMomentMap_comp ω
      (ContinuousLinearMap.toSpanSingleton ℝ ξ)).differentiable (by simp)) x).clm_apply
        (differentiableAt_const (1 : ℝ))
  convert hd.hasFDerivAt using 1
  ext w
  rw [fderiv_linearActionMomentMap_apply ω hω, LinearMap.toContinuousBilinearMap_apply]

omit [FiniteDimensional ℝ V] in
/-- **The quadratic momentum map is homogeneous of degree two:** `μ(t v) = t² μ(v)`. -/
theorem linearActionMomentMap_real_smul (t : ℝ) (v : V) :
    linearActionMomentMap I G ω (t • v) = t ^ 2 • linearActionMomentMap I G ω v := by
  ext ξ
  simp only [linearActionMomentMap_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Translation by an infinitesimally fixed vector.** If every `ξ_V` kills `u`, then
`μ(u + v) = μ(v)` for the quadratic momentum map of a linear symplectic action. -/
theorem linearActionMomentMap_add_of_forall_fundamentalLinearMap_eq_zero
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) {u : V}
    (hu : ∀ ξ, fundamentalLinearMap I G V ξ u = 0) (v : V) :
    linearActionMomentMap I G ω (u + v) = linearActionMomentMap I G ω v := by
  ext ξ
  -- In the polarization `μ_ξ(u + v) = μ_ξ(u) + ω(ξ_V u, v) + μ_ξ(v)` the first two terms vanish.
  rw [linearActionMomentMap_apply_eq_linearMomentMap ω hω,
    linearActionMomentMap_apply_eq_linearMomentMap ω hω, linearMomentMap_add]
  simp [hu]

/-- **The momentum map along a cone over a fixed vector.** For a vector `u` fixed by `G` and any
real `t`, `μ(u + t v) = t² μ(v)`. -/
theorem linearActionMomentMap_add_smul_of_mem_fixedPoints
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) {u : V}
    (hu : u ∈ MulAction.fixedPoints G V) (t : ℝ) (v : V) :
    linearActionMomentMap I G ω (u + t • v) = t ^ 2 • linearActionMomentMap I G ω v := by
  rw [ω.linearActionMomentMap_add_of_forall_fundamentalLinearMap_eq_zero hω
    (fundamentalLinearMap_apply_eq_zero_of_mem_fixedPoints hu), linearActionMomentMap_real_smul]

end Linear

section Smooth

variable [FiniteDimensional ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) (⊤ : ℕ∞) G V]

variable (I) in
/-- **Linear symplectic actions preserve the constant symplectic form.** If `g` acts by a linear
symplectomorphism of `(V, ω)`, then it pulls the constant two-form `ω` on `V` back to itself. -/
theorem mpullback_smul_constSmooth {g : G} (hg : ∀ u w : V, ω (g • u) (g • w) = ω u w) :
    SmoothForm.mpullback (fun v : V ↦ g • v) (ContMDiffSMul.contMDiff_const_smul (I := I) g)
      ω.constSmooth = ω.constSmooth := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap (DistribSMul.toLinearMap ℝ V g)
  -- `mvfderiv` sees the action of `g` in its eta-reduced form `HSMul.hSMul g`.
  have hL : (HSMul.hSMul g : V → V) = L := by
    ext v
    simp [L]
  refine SmoothBundleForm.ext_eval₂ fun p v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, eval₂_constSmooth_mfderiv_eq, fromTangentSpace_constSmooth_apply,
    hL, mvfderiv_eq_fderiv, L.fderiv]
  exact hg v w

variable [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G]

/-- The fundamental vector fields only need a `C¹` action. -/
local instance contMDiffSMulOne : ContMDiffSMul I 𝓘(ℝ, V) 1 G V :=
  ContMDiffSMul.of_le (M := V) ENat.LEInfty.out

/-- **The quadratic moment map is a moment map.** For a linear action of `G` on `(V, ω)` by linear
symplectomorphisms, `μ(v)(ξ) = ½ ω(ξ_V v, v)` is a moment map of the action of the Lie algebra by
fundamental vector fields: `d μ_ξ = ι_{ξ_V} ω`. -/
theorem isMomentMap_linearActionMomentMap
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) :
    ω.constSmooth.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, V) V)
      (linearActionMomentMap I G ω) := by
  have hlin := ω.isMomentMap_linearMomentMap
  refine ⟨fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · simpa only [linearActionMomentMap_apply_eq_linearMomentMap ω hω] using
      hlin.contMDiff ⟨_, ω.fundamentalLinearMap_mem_skewAdjointLieSubalgebra hω ξ⟩
  · -- The fundamental vector field of `ξ` is the linear vector field of `ξ_V ∈ sp(V, ω)`.
    have hX : (InfinitesimalAction.fundamental I G 𝓘(ℝ, V) V ξ :
          (v : V) → TangentSpace 𝓘(ℝ, V) v) =
        ((InfinitesimalAction.linear V).comp (skewAdjointLieSubalgebra ω.toBilinForm).incl
          ⟨_, ω.fundamentalLinearMap_mem_skewAdjointLieSubalgebra hω ξ⟩ :
            (v : V) → TangentSpace 𝓘(ℝ, V) v) := by
      funext v
      rw [InfinitesimalAction.fundamental_apply, InfinitesimalAction.comp_apply,
        LieSubalgebra.coe_incl, InfinitesimalAction.linear_apply,
        fundamentalLinearMap_apply_eq_fundamentalVectorField, NormedSpace.fromTangentSpace_apply]
    simp only [linearActionMomentMap_apply_eq_linearMomentMap ω hω]
    rw [hX]
    exact hlin.isHamiltonianVectorField _

/-- **The quadratic moment map is equivariant.** For a linear action of a Lie group `G` on
`(V, ω)` by linear symplectomorphisms, `μ(v)(ξ) = ½ ω(ξ_V v, v)` is a coadjoint-equivariant
group-level moment map: `μ (g • v) = Ad*_g (μ v)`. -/
theorem isEquivariantMomentMap_linearActionMomentMap
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) :
    ω.constSmooth.IsEquivariantMomentMap (linearActionMomentMap I G ω) := by
  -- An action by symplectomorphisms of the connected space `V` is equivariant once it is so at
  -- one point; at the fixed point `0` both sides vanish.
  refine ((ω.isMomentMap_linearActionMomentMap hω).isEquivariantMomentMap_iff
    (fun g ↦ ω.mpullback_smul_constSmooth I (hω g)) 0).2 fun g ↦ ?_
  rw [smul_zero, linearActionMomentMap_zero, map_zero]

variable {T : Type*} [TopologicalSpace T] [ChartedSpace H T] [CommGroup T]
  [LieGroup I (minSmoothness ℝ 3) T] [DistribMulAction T V] [SMulCommClass T ℝ V]
  [ContMDiffSMul I 𝓘(ℝ, V) (⊤ : ℕ∞) T V]

/-- **Linear symplectic representations of tori are Hamiltonian torus actions.** For a linear
action of a commutative Lie group `T` on `(V, ω)` by linear symplectomorphisms, the quadratic
moment map `μ(v)(ξ) = ½ ω(ξ_V v, v)` is the moment map of Hamiltonian torus data for the
constant form `ω`. -/
theorem hamiltonianTorusData_linearActionMomentMap
    (hω : ∀ (g : T) (u w : V), ω (g • u) (g • w) = ω u w) :
    ω.constSmooth.HamiltonianTorusData (linearActionMomentMap I T ω) where
  toIsEquivariantMomentMap := ω.isEquivariantMomentMap_linearActionMomentMap hω
  mpullback_smul g := ω.mpullback_smul_constSmooth I (hω g)

/-- **The quadratic moment map of a torus representation is invariant.** For a linear action of
a commutative Lie group by linear symplectomorphisms, `μ (g • v) = μ v`. -/
theorem linearActionMomentMap_smul (hω : ∀ (g : T) (u w : V), ω (g • u) (g • w) = ω u w)
    (g : T) (v : V) : linearActionMomentMap I T ω (g • v) = linearActionMomentMap I T ω v :=
  (ω.hamiltonianTorusData_linearActionMomentMap hω).apply_smul_eq g v

end Smooth

end SymplecticForm

end TauCeti
