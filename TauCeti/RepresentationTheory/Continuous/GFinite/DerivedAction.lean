/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.RepresentationTheory.Continuous.GFinite.Algebraic
import TauCeti.Geometry.Lie.Representation

/-!
# The derived action of a Lie group on a locally finite representation

Let `ρ` be a continuous locally finite representation of a real Lie group `G` on a vector space `V`
over `ℝ` or `ℂ` with no topology (`Representation.IsContinuousGFinite`). Every orbit lies in a
finite-dimensional invariant subspace, and continuous finite-dimensional representations of `G` are
smooth. So the matrix coefficients `g ↦ f (ρ g v)` are smooth, and the Lie algebra of `G` acts on
`V` by differentiation at the identity: `X · v` is the unique vector with
`f (X · v) = d/dg f (ρ g v)` at `g = 1` in the direction `X`, for every linear functional `f`.

The scalars of the Lie algebra are extended to `𝕜`, since `V` carries no real structure of its own.
In a compatible `(𝔤, K)`-module this is the action of the Lie algebra of `K` through `𝔤`.

## Main definitions

* `Representation.IsContinuousGFinite.derivedAction`: the derived action, with scalars extended to
  `𝕜`, as a homomorphism of Lie algebras `𝕜 ⊗ Lie G → End V` over `𝕜`.

## Main statements

* `Representation.IsContinuousGFinite.contMDiff_dual_apply`: the matrix coefficients are smooth.
* `Representation.IsContinuousGFinite.dual_derivedAction_tmul_apply`,
  `Representation.IsContinuousGFinite.derivedAction_one_tmul_apply_eq_iff`: the defining property,
  and that it determines `X · v`.
* `Representation.IsContinuousGFinite.derivedAction_one_tmul_apply_of_intertwines`: along an
  intertwiner from a finite-dimensional normed representation `π` the action of `X` is the
  derivative of `π`.
* `Representation.IsContinuousGFinite.map_derivedAction`: naturality in the representation.
* `Representation.IsContinuousGFinite.apply_derivedAction_tmul`: covariance for the adjoint action.

## References

* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold TensorProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Representation.IsContinuousGFinite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {𝕜 V W : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
  {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W}

section Model

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] {π : ContRepresentation 𝕜 G F}

/-- The functional `A ↦ f (T (A x))` on the operators of a finite-dimensional space. -/
private def evalFunctional (T : F →ₗ[𝕜] V) (f : Module.Dual 𝕜 V) (x : F) :
    (F →L[𝕜] F) →L[ℝ] 𝕜 :=
  (((f ∘ₗ T).toContinuousLinearMap).comp (ContinuousLinearMap.apply 𝕜 F x)).restrictScalars ℝ

private theorem evalFunctional_apply (T : F →ₗ[𝕜] V) (f : Module.Dual 𝕜 V) (x : F)
    (A : F →L[𝕜] F) : evalFunctional T f x A = f (T (A x)) := by
  simp [evalFunctional]

omit [TopologicalSpace G] in
private theorem dual_apply_eq_evalFunctional {T : F →ₗ[𝕜] V} (hT : ∀ g x, T (π g x) = ρ g (T x))
    (f : Module.Dual 𝕜 V) (x : F) : (fun g ↦ f (ρ g (T x))) = evalFunctional T f x ∘ π := by
  funext g
  simp [evalFunctional_apply, hT]

private theorem contMDiff_dual_map (hπ : Continuous π) {T : F →ₗ[𝕜] V}
    (hT : ∀ g x, T (π g x) = ρ g (T x)) (f : Module.Dual 𝕜 V) (x : F) :
    ContMDiff I 𝓘(ℝ, 𝕜) ∞ fun g ↦ f (ρ g (T x)) := by
  rw [dual_apply_eq_evalFunctional hT]
  exact (evalFunctional T f x).contMDiff.comp (π.contMDiff hπ)

private theorem dual_map_mvfderiv (hπ : Continuous π) {T : F →ₗ[𝕜] V}
    (hT : ∀ g x, T (π g x) = ρ g (T x)) (f : Module.Dual 𝕜 V) (x : F) (X : GroupLieAlgebra I G) :
    f (T (mvfderiv I π 1 X x)) = mvfderiv I (fun g ↦ f (ρ g (T x))) 1 X := by
  rw [dual_apply_eq_evalFunctional hT, ContinuousLinearMap.mvfderiv_comp_apply _
    ((π.contMDiff hπ).mdifferentiable (by simp) 1), evalFunctional_apply]

end Model

/-- **The matrix coefficients** of a continuous locally finite representation of a Lie group **are
smooth.** -/
theorem contMDiff_dual_apply (hρ : ρ.IsContinuousGFinite) (f : Module.Dual 𝕜 V) (v : V) :
    ContMDiff I 𝓘(ℝ, 𝕜) ∞ fun g ↦ f (ρ g v) := by
  obtain ⟨n, π, hπ, T, hT, x, rfl⟩ := hρ.exists_model v
  exact contMDiff_dual_map hπ hT f x

private theorem exists_dual_apply_eq_mvfderiv (hρ : ρ.IsContinuousGFinite)
    (X : GroupLieAlgebra I G) (v : V) :
    ∃ u : V, ∀ f : Module.Dual 𝕜 V, f u = mvfderiv I (fun g ↦ f (ρ g v)) 1 X := by
  obtain ⟨n, π, hπ, T, hT, x, rfl⟩ := hρ.exists_model v
  exact ⟨_, fun f ↦ dual_map_mvfderiv hπ hT f x X⟩

/-- The derivative at `1` of the orbit of `v`, bundled below as `derivedAction`. -/
private def derivedVector (hρ : ρ.IsContinuousGFinite) (X : GroupLieAlgebra I G) (v : V) : V :=
  (hρ.exists_dual_apply_eq_mvfderiv X v).choose

private theorem derivedVector_eq_iff (hρ : ρ.IsContinuousGFinite) {X : GroupLieAlgebra I G}
    {v u : V} : hρ.derivedVector X v = u ↔
      ∀ f : Module.Dual 𝕜 V, f u = mvfderiv I (fun g ↦ f (ρ g v)) 1 X := by
  have h := (hρ.exists_dual_apply_eq_mvfderiv X v).choose_spec
  refine ⟨?_, fun hu ↦ Module.eval_apply_injective 𝕜 <| LinearMap.ext fun f ↦ ?_⟩
  · rintro rfl
    exact h
  · rw [Module.Dual.eval_apply, Module.Dual.eval_apply, hu, ← h f, derivedVector]

private theorem derivedVector_map (hρ : ρ.IsContinuousGFinite) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
    {π : ContRepresentation 𝕜 G F} (hπ : Continuous π) {T : F →ₗ[𝕜] V}
    (hT : ∀ g x, T (π g x) = ρ g (T x)) (X : GroupLieAlgebra I G) (x : F) :
    hρ.derivedVector X (T x) = T (mvfderiv I π 1 X x) :=
  hρ.derivedVector_eq_iff.2 fun f ↦ dual_map_mvfderiv hπ hT f x X

private theorem dual_derivedVector (hρ : ρ.IsContinuousGFinite) (X : GroupLieAlgebra I G) (v : V)
    (f : Module.Dual 𝕜 V) :
    f (hρ.derivedVector X v) = mvfderiv I (fun g ↦ f (ρ g v)) 1 X :=
  hρ.derivedVector_eq_iff.1 rfl f

private theorem mdifferentiableAt_dual_apply (hρ : ρ.IsContinuousGFinite) (f : Module.Dual 𝕜 V)
    (v : V) : MDifferentiableAt I 𝓘(ℝ, 𝕜) (fun g ↦ f (ρ g v)) 1 :=
  (hρ.contMDiff_dual_apply f v).mdifferentiable (by simp) 1

/-- The derived action of the real Lie algebra. It is a homomorphism of real Lie algebras, which can
only be said once `V` is a real vector space; `derivedAction` below does not need this. -/
private def realDerivedAction [Module ℝ V] [IsScalarTower ℝ 𝕜 V] (hρ : ρ.IsContinuousGFinite) :
    GroupLieAlgebra I G →ₗ⁅ℝ⁆ Module.End 𝕜 V where
  toFun X :=
    { toFun := hρ.derivedVector X
      map_add' v w := hρ.derivedVector_eq_iff.2 fun f ↦ by
        simp only [map_add, dual_derivedVector]
        exact (DFunLike.congr_fun (mvfderiv_add (hρ.mdifferentiableAt_dual_apply f v)
          (hρ.mdifferentiableAt_dual_apply f w)) X).symm
      map_smul' c v := hρ.derivedVector_eq_iff.2 fun f ↦ by
        simpa using hρ.dual_derivedVector X v (c • f) }
  map_add' X Y := LinearMap.ext fun v ↦ hρ.derivedVector_eq_iff.2 fun f ↦ by
    simp [dual_derivedVector]
  map_smul' c X := LinearMap.ext fun v ↦ hρ.derivedVector_eq_iff.2 fun f ↦ by
    simp [dual_derivedVector]
  map_lie' {X Y} := LinearMap.ext fun v ↦ by
    obtain ⟨n, π, hπ, T, hT, x, rfl⟩ := hρ.exists_model v
    simp [derivedVector_map hρ hπ hT, π.mvfderiv_lie, LieRing.of_associative_ring_bracket]

variable (I) in
/-- **The derived action** of the Lie algebra of `G`, with scalars extended to `𝕜`, on a continuous
locally finite representation: `(1 ⊗ X) · v` is the derivative of the orbit map `g ↦ ρ g v` at `1`
in the direction `X`. The derivative is characterized by its pairing with linear functionals,
`Representation.IsContinuousGFinite.derivedAction_one_tmul_apply_eq_iff`. -/
def derivedAction (hρ : ρ.IsContinuousGFinite) :
    𝕜 ⊗[ℝ] GroupLieAlgebra I G →ₗ⁅𝕜⁆ Module.End 𝕜 V :=
  letI : Module ℝ V := Module.compHom V (algebraMap ℝ 𝕜)
  haveI : IsScalarTower ℝ 𝕜 V := .of_algebraMap_smul fun _ _ ↦ rfl
  hρ.realDerivedAction.liftBaseChange 𝕜

private theorem derivedAction_tmul_eq (hρ : ρ.IsContinuousGFinite) (c : 𝕜)
    (X : GroupLieAlgebra I G) (v : V) :
    hρ.derivedAction I (c ⊗ₜ X) v = c • hρ.derivedVector X v := by
  let _ : Module ℝ V := Module.compHom V (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 V := .of_algebraMap_smul fun _ _ ↦ rfl
  exact congr($(LieHom.liftBaseChange_tmul 𝕜 hρ.realDerivedAction c X) v)

/-- The derived action is `𝕜`-linear in the first tensor factor. -/
theorem derivedAction_tmul_apply (hρ : ρ.IsContinuousGFinite) (c : 𝕜) (X : GroupLieAlgebra I G)
    (v : V) : hρ.derivedAction I (c ⊗ₜ X) v = c • hρ.derivedAction I (1 ⊗ₜ X) v := by
  rw [derivedAction_tmul_eq, derivedAction_tmul_eq, one_smul]

/-- **The derived action is the derivative of the orbit maps**, tested against linear
functionals. -/
theorem dual_derivedAction_tmul_apply (hρ : ρ.IsContinuousGFinite) (c : 𝕜)
    (X : GroupLieAlgebra I G) (v : V) (f : Module.Dual 𝕜 V) :
    f (hρ.derivedAction I (c ⊗ₜ X) v) = c * mvfderiv I (fun g ↦ f (ρ g v)) 1 X := by
  rw [derivedAction_tmul_eq, map_smul, dual_derivedVector, smul_eq_mul]

/-- **The derived action is characterized by its pairings** with linear functionals: `(1 ⊗ X) · v`
is the only vector `u` such that `f u` is the derivative of `g ↦ f (ρ g v)` at `1` in the direction
`X`, for every `f`. -/
theorem derivedAction_one_tmul_apply_eq_iff (hρ : ρ.IsContinuousGFinite) {X : GroupLieAlgebra I G}
    {v u : V} : hρ.derivedAction I (1 ⊗ₜ X) v = u ↔
      ∀ f : Module.Dual 𝕜 V, f u = mvfderiv I (fun g ↦ f (ρ g v)) 1 X := by
  rw [derivedAction_tmul_eq, one_smul, derivedVector_eq_iff]

/-- **The derived action on a finite-dimensional model** `π` is the derivative of `π`: for `T`
intertwining `π` with `ρ`, `(1 ⊗ X) · T x = T (dπ X x)`. -/
theorem derivedAction_one_tmul_apply_of_intertwines (hρ : ρ.IsContinuousGFinite) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
    [FiniteDimensional 𝕜 F] {π : ContRepresentation 𝕜 G F} (hπ : Continuous π) {T : F →ₗ[𝕜] V}
    (hT : ∀ g x, T (π g x) = ρ g (T x)) (X : GroupLieAlgebra I G) (x : F) :
    hρ.derivedAction I (1 ⊗ₜ X) (T x) = T (mvfderiv I π 1 X x) :=
  hρ.derivedAction_one_tmul_apply_eq_iff.2 fun f ↦ dual_map_mvfderiv hπ hT f x X

/-- **Naturality**: intertwiners commute with the derived action. -/
theorem map_derivedAction (hρ : ρ.IsContinuousGFinite) (hσ : σ.IsContinuousGFinite)
    (φ : ρ.IntertwiningMap σ) (y : 𝕜 ⊗[ℝ] GroupLieAlgebra I G) (v : V) :
    φ (hρ.derivedAction I y v) = hσ.derivedAction I y (φ v) := by
  induction y with
  | tmul c X =>
    rw [derivedAction_tmul_apply, hσ.derivedAction_tmul_apply, map_smul]
    congr 1
    refine .symm <| hσ.derivedAction_one_tmul_apply_eq_iff.2 fun f ↦ ?_
    simpa [φ.isIntertwining] using
      hρ.dual_derivedAction_tmul_apply 1 X v (f ∘ₗ φ.toLinearMap)
  | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]

/-- **Covariance** of the derived action for the adjoint action:
`g · (X · v) = Ad g X · (g · v)`. -/
theorem apply_derivedAction_tmul (hρ : ρ.IsContinuousGFinite) (g : G) (c : 𝕜)
    (X : GroupLieAlgebra I G) (v : V) :
    ρ g (hρ.derivedAction I (c ⊗ₜ X) v) =
      hρ.derivedAction I (c ⊗ₜ TauCeti.Lie.adjointContinuousLinearMap (I := I) g X) (ρ g v) := by
  obtain ⟨n, π, hπ, T, hT, x, rfl⟩ := hρ.exists_model v
  rw [derivedAction_tmul_apply, hρ.derivedAction_tmul_apply c, map_smul, ← hT,
    hρ.derivedAction_one_tmul_apply_of_intertwines hπ hT,
    hρ.derivedAction_one_tmul_apply_of_intertwines hπ hT, ← hT,
    π.mvfderiv_adjointContinuousLinearMap]
  have hx : π g⁻¹ (π g x) = x := π.toRepresentation.inv_self_apply g x
  simp [hx]

end Representation.IsContinuousGFinite
