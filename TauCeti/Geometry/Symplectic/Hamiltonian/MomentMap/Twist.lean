/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Section
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree

/-!
# Moment twists of Hamiltonian torus actions

Let a commutative Lie group `G` with Lie algebra `𝔤 = E` act on a manifold `M` with a closed
two-form `σ`, preserving it, with moment map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData`), with the convention `ι_{ξ_M} σ = dμ_ξ`. For a map
`k : 𝔤* → 𝔤`, the **moment twist**

`φ_k x = exp (k (μ x)) • x`

(`TauCeti.torusTwist`) moves each point by the group element that `k` assigns to its moment value.
Since `G` is commutative and `μ` is invariant, moment twists preserve `μ`, commute with the action
and compose by adding, `φ_k ∘ φ_k' = φ_(k + k')`, so each is a bijection with inverse `φ_(-k)`.

**Moment twists by gradients are symplectic.** The differential of a moment twist is
`dφ_k v = d(g •) v + (dk (dμ v))_M`, for `g = exp (k (μ x))` (`TauCeti.mfderiv_torusTwist`). The
element `g` preserves `σ`, the orbits are isotropic and `σ(ξ_M, d(g •) v) = dμ(v)(ξ)`, so `φ_k`
pulls `σ` back to

`σ(v, w) + b' (dk b) - b (dk b')`, where `b = dμ(v)` and `b' = dμ(w)`

(`eval₂_mfderiv_torusTwist`). Hence `φ_k` preserves `σ` wherever `dk` is symmetric
(`eval₂_mfderiv_torusTwist_of_symm`), for instance when `k` is the gradient of a function
`F : 𝔤* → ℝ`, with `dF_c = (b ↦ b (k c))` (`eval₂_mfderiv_torusTwist_of_hasFDerivAt`).

**Conversely, near free points of maximal rank these are all.** Let `σ` be symplectic,
`dim M = 2 dim G`, `G` connected and the action free near `x₀`. If `Φ` is smooth, preserves `σ`,
commutes with the action and preserves `μ` near `x₀`, and moves `x₀` within its orbit, then near
`x₀` it is the moment twist by the gradient of a smooth function `F` on a neighbourhood of `μ x₀`
(`exists_hasFDerivAt_eventually_eq_torusTwist`). The proof uses the angle coordinates
`Ψ(X, c) = exp X • s c` of an isotropic section `s` through `x₀` (`TauCeti.torusAngleMap`). Since
`Φ` keeps the action coordinate, `Φ (s c) = exp (k c) • s c` for a smooth `k`, and equivariance
gives `Φ = φ_k` near `x₀`. The section `Φ ∘ s` is isotropic like `s`, while moving `s` by `k` adds
`b' (dk b) - b (dk b')` to its pulled back form
(`eval₂_mfderiv_torusAngleMap_section`), so `dk` is symmetric and `k` is a gradient on a ball
(`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`, in the root namespace).

For a symplectic toric manifold the action is free over the interior of the moment polytope, and
each fibre of the moment map is a single orbit (`apply_eq_apply_iff_exists_smul_eq`), so this
applies to every equivariant symplectomorphism preserving the moment map over that interior. In the
uniqueness half of Delzant's classification, local equivariant symplectomorphisms between two toric
manifolds over the faces of the polytope are glued, and over the interior two of them differ by
such an automorphism.

Unqualified names above are in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

## Main definitions

* `TauCeti.torusTwist I G μ k`: the moment twist `x ↦ exp (k (μ x)) • x`.

## Main results

* `TauCeti.mfderiv_torusTwist`: the differential of a moment twist.
* `TauCeti.torusTwist_smul`, `TauCeti.torusTwist_torusTwist`: moment twists of an invariant
  moment map are equivariant and compose by adding.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.eval₂_mfderiv_torusTwist`: the pullback of `σ` by a
  moment twist.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.eval₂_mfderiv_torusTwist_of_hasFDerivAt`: moment
  twists by gradients are symplectic.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_hasFDerivAt_eventually_eq_torusTwist`: near
  free points of maximal rank, equivariant symplectomorphisms preserving the moment map are moment
  twists by gradients.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (uniqueness by gluing local models
  over the faces of the polytope).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 18.4 and 28–29.
-/

public section

noncomputable section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

variable (I G) in
/-- The **moment twist** `x ↦ exp (k (μ x)) • x` of a map `k : 𝔤* → 𝔤`, for an action of a
commutative Lie group `G` with Lie algebra `𝔤 = E` on `M` with moment map `μ : M → 𝔤*`: each point
is moved by the group element that `k` assigns to its moment value. -/
def torusTwist (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) (k : StrongDual ℝ E → E) (x : M) :
    M :=
  mulInvariantExp (I := I) (G := G)
    (k (LinearMap.toContinuousLinearMap (μ x)) : GroupLieAlgebra I G) • x

omit [TopologicalSpace M] in
/-- The moment twist of `k` moves `x` by `exp (k (μ x))`. -/
@[simp]
theorem torusTwist_apply (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) (k : StrongDual ℝ E → E)
    (x : M) :
    torusTwist I G μ k x = mulInvariantExp (I := I) (G := G)
      (k (LinearMap.toContinuousLinearMap (μ x)) : GroupLieAlgebra I G) • x :=
  (rfl)

omit [TopologicalSpace M] in
/-- The moment twist of the zero map is the identity. -/
@[simp]
theorem torusTwist_zero (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) :
    torusTwist I G μ 0 = id := by
  funext x
  -- The zero of `E` is the zero of the Lie algebra `𝔤 = E`.
  exact (congrArg (· • x) (mulInvariantExp_zero (I := I) (G := G))).trans (one_smul G x)

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] in
/-- **The differential of the exponential orbit map.** The map `X ↦ exp X • y` from `𝔤 = E` to `M`
has differential `Y ↦ Y_M (exp X • y)` at `X`. -/
theorem mfderiv_mulInvariantExp_smul (y : M) (X Y : E) :
    mfderiv 𝓘(ℝ, E) I' (fun X : E ↦ mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G) • y)
        X Y =
      fundamentalVectorField (I := I) (G := G) I' (Y : GroupLieAlgebra I G)
        (mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G) • y) := by
  -- The map is the angle map of the constant section `y`, along the line `X ↦ (X, 0)`.
  have hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I' ∞ (fun _ : StrongDual ℝ E ↦ y) univ :=
    contMDiffOn_const
  have hι : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E × StrongDual ℝ E)
      (fun X : E ↦ ((X, 0) : E × StrongDual ℝ E)) X
      ((ContinuousLinearMap.id ℝ E).prod 0) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id X).prodMk (hasFDerivAt_const 0 X))
  have hf : (fun X : E ↦ mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G) • y) =
      torusAngleMap I G (fun _ ↦ y) ∘ fun X : E ↦ ((X, 0) : E × StrongDual ℝ E) :=
    funext fun X ↦ (torusAngleMap_apply (I := I) (G := G) (fun _ ↦ y) X 0).symm
  rw [hf, ((mdifferentiableAt_torusAngleMap (I := I) (G := G) isOpen_univ hs (mem_univ 0)
    X).hasMFDerivAt.comp X hι).mfderiv]
  have h := mfderiv_torusAngleMap_inl (I := I) (G := G) isOpen_univ hs (mem_univ 0) X Y
  rw [torusAngleMap_apply] at h
  exact h

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] in
/-- The moment twist of a map `k` is smooth at `x` when the moment map is smooth at `x` and `k` is
smooth at `μ x`. -/
theorem contMDiffAt_torusTwist {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    {k : StrongDual ℝ E → E} {x : M} {n : ℕ∞}
    (hμ : ContMDiffAt I' 𝓘(ℝ, StrongDual ℝ E) n
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x)
    (hk : ContDiffAt ℝ n k (LinearMap.toContinuousLinearMap (μ x))) :
    ContMDiffAt I' I' n (torusTwist I G μ k) x := by
  have hexp : ContMDiffAt I' I n (fun y ↦ mulInvariantExp (I := I) (G := G)
      (k (LinearMap.toContinuousLinearMap (μ y)) : GroupLieAlgebra I G)) x :=
    ((contMDiff_mulInvariantExp (I := I) (G := G)).of_le (by simp)).contMDiffAt.comp x
      ((contMDiffAt_iff_contDiffAt.2 hk).comp x hμ)
  exact ((contMDiff_smul (I := I) (I' := I') (n := ∞)).of_le (by simp)).contMDiffAt.comp x
    (hexp.prodMk contMDiffAt_id)

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] in
/-- **The differential of a moment twist.** If the moment map `μ`, read in `𝔤*`, is differentiable
at `x` and `k` is differentiable at `μ x`, the moment twist `φ x = exp (k (μ x)) • x` has
differential

`dφ_x v = d(g •)_x v + (dk (dμ_x v))_M (φ x)`, where `g = exp (k (μ x))`.

The first term moves `v` by the group element `g`, and the second is the fundamental vector field
of the variation of the twisting angle. -/
theorem mfderiv_torusTwist {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    {k : StrongDual ℝ E → E} {x : M}
    (hμ : MDifferentiableAt I' 𝓘(ℝ, StrongDual ℝ E)
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x)
    (hk : DifferentiableAt ℝ k (LinearMap.toContinuousLinearMap (μ x))) (v : TangentSpace I' x) :
    mfderiv I' I' (torusTwist I G μ k) x v =
      mfderiv I' I' (fun y : M ↦ mulInvariantExp (I := I) (G := G)
          (k (LinearMap.toContinuousLinearMap (μ x)) : GroupLieAlgebra I G) • y) x v +
        fundamentalVectorField (I := I) (G := G) I'
          (fderiv ℝ k (LinearMap.toContinuousLinearMap (μ x))
            (mfderiv I' 𝓘(ℝ, StrongDual ℝ E)
              (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x v) :
            GroupLieAlgebra I G)
          (mulInvariantExp (I := I) (G := G)
            (k (LinearMap.toContinuousLinearMap (μ x)) : GroupLieAlgebra I G) • x) := by
  -- The twist is `A ∘ ι` for the action map `A (X, y) = exp X • y` and `ι y = (k (μ y), y)`.
  set c : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  set A : E × M → M := fun p ↦ mulInvariantExp (I := I) (G := G) (p.1 : GroupLieAlgebra I G) • p.2
  set ι : M → E × M := fun y ↦ (k (c y), y)
  have hA : MDifferentiableAt (𝓘(ℝ, E).prod I') I' A (ι x) :=
    ((contMDiff_smul (I := I) (I' := I') (n := ∞)).comp
      ((contMDiff_mulInvariantExp (I := I) (G := G)).prodMap contMDiff_id)).mdifferentiableAt
        (by simp)
  have hkc : MDifferentiableAt I' 𝓘(ℝ, E) (k ∘ c) x := hk.mdifferentiableAt.comp x hμ
  have hι : MDifferentiableAt I' (𝓘(ℝ, E).prod I') ι x := hkc.prodMk mdifferentiableAt_id
  have hιd : mfderiv I' (𝓘(ℝ, E).prod I') ι x =
      (mfderiv I' 𝓘(ℝ, E) (k ∘ c) x).prod (mfderiv I' I' id x) :=
    hkc.mfderiv_prod mdifferentiableAt_id
  have hφ : torusTwist I G μ k = A ∘ ι := funext fun y ↦ torusTwist_apply μ k y
  have h1 : (mfderiv I' (𝓘(ℝ, E).prod I') ι x v).1 =
      fderiv ℝ k (c x) (mfderiv I' 𝓘(ℝ, StrongDual ℝ E) c x v) := by
    rw [hιd, mfderiv_comp x hk.mdifferentiableAt hμ, mfderiv_eq_fderiv]
    -- The first component of `(L₁.prod L₂) v` is `L₁ v`, by definition of `prod`.
    rfl
  have h2 : (mfderiv I' (𝓘(ℝ, E).prod I') ι x v).2 = v := by
    rw [hιd, mfderiv_id]
    -- The second component of `(L₁.prod id) v` is `v`, by definition of `prod`.
    rfl
  rw [hφ, mfderiv_comp x hA hι, ContinuousLinearMap.comp_apply, mfderiv_prod_eq_add_apply hA,
    add_comm, h1, h2]
  congr 1
  exact mfderiv_mulInvariantExp_smul (I := I) (G := G) x _ _

section Invariant

variable {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [TopologicalSpace M] in
/-- A moment twist preserves an invariant moment map. -/
theorem apply_torusTwist (hμ : ∀ (g : G) (x : M), μ (g • x) = μ x) (k : StrongDual ℝ E → E)
    (x : M) : μ (torusTwist I G μ k x) = μ x :=
  hμ _ x

omit [TopologicalSpace M] in
/-- **Moment twists are equivariant** for an invariant moment map, since the group is
commutative. -/
theorem torusTwist_smul (hμ : ∀ (g : G) (x : M), μ (g • x) = μ x) (k : StrongDual ℝ E → E)
    (g : G) (x : M) : torusTwist I G μ k (g • x) = g • torusTwist I G μ k x := by
  rw [torusTwist_apply, torusTwist_apply, hμ, smul_smul, smul_smul, mul_comm]

omit [TopologicalSpace M] in
/-- **Moment twists compose by adding their maps**: `φ_k ∘ φ_k' = φ_(k + k')` for an invariant
moment map. -/
theorem torusTwist_torusTwist (hμ : ∀ (g : G) (x : M), μ (g • x) = μ x)
    (k k' : StrongDual ℝ E → E) (x : M) :
    torusTwist I G μ k (torusTwist I G μ k' x) = torusTwist I G μ (k + k') x := by
  rw [torusTwist_apply, apply_torusTwist hμ, torusTwist_apply, torusTwist_apply, smul_smul,
    Pi.add_apply]
  -- The sum in `E` is the sum in the Lie algebra `𝔤 = E`.
  exact congrArg (· • x) (GroupLieAlgebra.mulInvariantExp_add (I := I) (G := G) _ _).symm

omit [TopologicalSpace M] in
/-- For an invariant moment map, the moment twist of `-k` inverts the moment twist of `k`. -/
theorem torusTwist_neg_torusTwist (hμ : ∀ (g : G) (x : M), μ (g • x) = μ x)
    (k : StrongDual ℝ E → E) (x : M) : torusTwist I G μ (-k) (torusTwist I G μ k x) = x := by
  rw [torusTwist_torusTwist hμ, neg_add_cancel, torusTwist_zero, id]

omit [TopologicalSpace M] in
/-- For an invariant moment map, a moment twist is a bijection of `M`, with inverse the moment
twist of `-k`. -/
theorem bijective_torusTwist (hμ : ∀ (g : G) (x : M), μ (g • x) = μ x)
    (k : StrongDual ℝ E → E) : Bijective (torusTwist I G μ k) :=
  bijective_iff_has_inverse.2 ⟨torusTwist I G μ (-k), torusTwist_neg_torusTwist hμ k,
    fun x ↦ by simpa using torusTwist_neg_torusTwist hμ (-k) x⟩

end Invariant

/-! ### Moment twists of Hamiltonian torus actions -/

namespace SmoothTwoForm.HamiltonianTorusData

variable {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The symplectic form under a moment twist.** If `k` is differentiable at `μ x`, the moment
twist `φ` pulls `σ` back at `x` to

`(φ^* σ)(v, w) = σ(v, w) + b' (dk b) - b (dk b')`, where `b = dμ_x(v)` and `b' = dμ_x(w)` are
read in `𝔤*`.

The group element `exp (k (μ x))` preserves `σ`, the orbits are isotropic, and the orbit
directions pair with the moved vectors through the differential of the moment map. -/
theorem eval₂_mfderiv_torusTwist (h : σ.HamiltonianTorusData μ) {k : StrongDual ℝ E → E}
    {x : M} (hk : DifferentiableAt ℝ k (LinearMap.toContinuousLinearMap (μ x)))
    (v w : TangentSpace I' x) :
    SmoothBundleForm.eval₂ σ (torusTwist I G μ k x) (mfderiv I' I' (torusTwist I G μ k) x v)
        (mfderiv I' I' (torusTwist I G μ k) x w) =
      SmoothBundleForm.eval₂ σ x v w +
        (LinearMap.toContinuousLinearMap (h.toIsMomentMap.differential x w) : StrongDual ℝ E)
          (fderiv ℝ k (LinearMap.toContinuousLinearMap (μ x))
            (LinearMap.toContinuousLinearMap (h.toIsMomentMap.differential x v) :
              StrongDual ℝ E)) -
        (LinearMap.toContinuousLinearMap (h.toIsMomentMap.differential x v) : StrongDual ℝ E)
          (fderiv ℝ k (LinearMap.toContinuousLinearMap (μ x))
            (LinearMap.toContinuousLinearMap (h.toIsMomentMap.differential x w) :
              StrongDual ℝ E)) := by
  -- Write `g = exp (k (μ x))`, `A u = d(g •)_x u`, `b = dμ_x v`, `b' = dμ_x w`.
  set c : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  set g := mulInvariantExp (I := I) (G := G) (k (c x) : GroupLieAlgebra I G)
  have hμ : MDifferentiableAt I' 𝓘(ℝ, StrongDual ℝ E) c x :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.mdifferentiableAt (by simp)
  set A := mfderiv I' I' (fun y : M ↦ g • y) x
  set η : GroupLieAlgebra I G :=
    fderiv ℝ k (c x)
      (LinearMap.toContinuousLinearMap (h.toIsMomentMap.differential x v) : StrongDual ℝ E)
  set ζ : GroupLieAlgebra I G :=
    fderiv ℝ k (c x)
      (LinearMap.toContinuousLinearMap (h.toIsMomentMap.differential x w) : StrongDual ℝ E)
  have hpres : SmoothBundleForm.eval₂ σ (g • x) (A v) (A w) = SmoothBundleForm.eval₂ σ x v w :=
    (SmoothForm.eval₂_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ x _
      _).symm.trans (by rw [h.mpullback_smul])
  have horb : SmoothBundleForm.eval₂ σ (g • x) (fundamentalVectorField I' η (g • x))
      (fundamentalVectorField I' ζ (g • x)) = 0 :=
    h.eval₂_fundamentalVectorField_fundamentalVectorField _ _ _
  have hcross₁ : SmoothBundleForm.eval₂ σ (g • x) (fundamentalVectorField I' η (g • x)) (A w) =
      h.toIsMomentMap.differential x w η :=
    h.eval₂_fundamentalVectorField_mfderiv_smul g x η w
  have hcross₂ : SmoothBundleForm.eval₂ σ (g • x) (A v) (fundamentalVectorField I' ζ (g • x)) =
      -h.toIsMomentMap.differential x v ζ := by
    rw [SmoothBundleForm.eval₂_swap]
    exact congrArg Neg.neg (h.eval₂_fundamentalVectorField_mfderiv_smul g x ζ v)
  rw [mfderiv_torusTwist hμ hk, mfderiv_torusTwist hμ hk,
    h.toIsMomentMap.mfderiv_toContinuousLinearMap_apply,
    h.toIsMomentMap.mfderiv_toContinuousLinearMap_apply]
  -- The base point `torusTwist I G μ k x` is `g • x` by `torusTwist_apply`; `rw` cannot rewrite it,
  -- since the tangent vectors in the goal have types depending on it.
  change SmoothBundleForm.eval₂ σ (g • x) (A v + fundamentalVectorField I' η (g • x))
    (A w + fundamentalVectorField I' ζ (g • x)) = _
  rw [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_add_right, hpres, hcross₁, hcross₂, horb]
  -- `μ x` takes values in `Module.Dual ℝ 𝔤`, not syntactically `E →ₗ[ℝ] ℝ`, so `simp` cannot use
  -- `LinearMap.coe_toContinuousLinearMap'`; we apply it directly.
  have e (u : TangentSpace I' x) (ξ : GroupLieAlgebra I G) :
      (LinearMap.toContinuousLinearMap (h.toIsMomentMap.differential x u) : StrongDual ℝ E) ξ =
        h.toIsMomentMap.differential x u ξ :=
    congrFun (LinearMap.coe_toContinuousLinearMap' (h.toIsMomentMap.differential x u)) ξ
  rw [e, e]
  ring

/-- **Moment twists with symmetric differential are symplectic.** If `k` is differentiable at `μ x`
with `b' (dk b) = b (dk b')` for all covectors `b` and `b'`, then the moment twist of `k` pulls `σ`
back to itself at `x`. -/
theorem eval₂_mfderiv_torusTwist_of_symm (h : σ.HamiltonianTorusData μ)
    {k : StrongDual ℝ E → E} {x : M}
    (hk : DifferentiableAt ℝ k (LinearMap.toContinuousLinearMap (μ x)))
    (hsym : ∀ b b' : StrongDual ℝ E, b' (fderiv ℝ k (LinearMap.toContinuousLinearMap (μ x)) b) =
      b (fderiv ℝ k (LinearMap.toContinuousLinearMap (μ x)) b'))
    (v w : TangentSpace I' x) :
    SmoothBundleForm.eval₂ σ (torusTwist I G μ k x) (mfderiv I' I' (torusTwist I G μ k) x v)
        (mfderiv I' I' (torusTwist I G μ k) x w) =
      SmoothBundleForm.eval₂ σ x v w := by
  rw [h.eval₂_mfderiv_torusTwist hk,
    hsym (LinearMap.toContinuousLinearMap (h.toIsMomentMap.differential x v) : StrongDual ℝ E),
    add_sub_cancel_right]

/-- **Moment twists by gradients are symplectic.** Let `F : 𝔤* → ℝ` have differential
`dF_c = (b ↦ b (k c))` near `μ x`, so that `k` is the gradient of `F` read in `𝔤 = 𝔤**`, and let
`k` be differentiable at `μ x`. Then the moment twist `x ↦ exp (dF (μ x)) • x` pulls `σ` back to
itself at `x`. -/
theorem eval₂_mfderiv_torusTwist_of_hasFDerivAt (h : σ.HamiltonianTorusData μ)
    {k : StrongDual ℝ E → E} {F : StrongDual ℝ E → ℝ} {x : M}
    (hF : ∀ᶠ c in 𝓝 (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E),
      HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c)
    (hk : DifferentiableAt ℝ k (LinearMap.toContinuousLinearMap (μ x)))
    (v w : TangentSpace I' x) :
    SmoothBundleForm.eval₂ σ (torusTwist I G μ k x) (mfderiv I' I' (torusTwist I G μ k) x v)
        (mfderiv I' I' (torusTwist I G μ k) x w) =
      SmoothBundleForm.eval₂ σ x v w := by
  refine h.eval₂_mfderiv_torusTwist_of_symm hk (fun b b' ↦ ?_) v w
  -- The second derivative of `F` is `(b, b') ↦ b' (dk b)`, which is symmetric.
  have hk' : HasFDerivAt (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k c))
      ((NormedSpace.inclusionInDoubleDual ℝ E).comp
        (fderiv ℝ k (LinearMap.toContinuousLinearMap (μ x))))
      (LinearMap.toContinuousLinearMap (μ x)) :=
    (NormedSpace.inclusionInDoubleDual ℝ E).hasFDerivAt.comp _ hk.hasFDerivAt
  simpa using second_derivative_symmetric_of_eventually_of_real hF hk' b b'

/-! ### Local classification over free points -/

/-- **Moving a section by a map preserving the moment map.** Let `s` be an isotropic section of the
moment map over an open set `U`, with `dim M = 2 dim G`, and let `Φ` be smooth and preserve the
moment map near `s c₀`, with `Φ (s c₀) = exp X₀ • s c₀`. Then near `c₀` there is a smooth map `k`
with `Φ (s c) = exp (k c) • s c`: the angle map identifies a neighbourhood of `Φ (s c₀)` with angle
and action coordinates, and `Φ` keeps the action coordinate. -/
private theorem exists_eventually_apply_eq_torusAngleMap (h : σ.HamiltonianTorusData μ)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) {s : StrongDual ℝ E → M} {U : Set (StrongDual ℝ E)}
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I' ∞ s U)
    (hμs : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ (s c)) : StrongDual ℝ E) = c)
    (hL : ∀ c ∈ U, ∀ b b' : StrongDual ℝ E, SmoothBundleForm.eval₂ σ (s c)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b') = 0)
    {c₀ : StrongDual ℝ E} (hc₀ : c₀ ∈ U) {Φ : M → M}
    (hΦ : ∀ᶠ x in 𝓝 (s c₀), ContMDiffAt I' I' ∞ Φ x) (hμΦ : ∀ᶠ x in 𝓝 (s c₀), μ (Φ x) = μ x)
    {X₀ : E} (hX₀ : Φ (s c₀) = torusAngleMap I G s (X₀, c₀)) :
    ∃ k : StrongDual ℝ E → E, ∀ᶠ c in 𝓝 c₀,
      ContDiffAt ℝ ∞ k c ∧ Φ (s c) = torusAngleMap I G s (k c, c) := by
  -- Invert the angle map near `(X₀, c₀)`, and read off the angle of `Φ (s c)`.
  have hΨ := h.isLocalDiffeomorphAt_torusAngleMap hdim hU hs hμs hc₀ (hL c₀ hc₀) X₀
  set ψ := hΨ.localInverse
  have hsc : ContinuousAt s c₀ := (hs.contMDiffAt (hU.mem_nhds hc₀)).continuousAt
  have hΦs : ContinuousAt (Φ ∘ s) c₀ := hΦ.self_of_nhds.continuousAt.comp hsc
  have hsrc : ∀ᶠ c in 𝓝 c₀, Φ (s c) ∈ ψ.source := hΦs.preimage_mem_nhds
    (by rw [comp_apply, hX₀]; exact ψ.open_source.mem_nhds hΨ.localInverse_mem_source)
  have hψ₀ : ψ (Φ (s c₀)) = (X₀, c₀) := by
    rw [hX₀]
    exact hΨ.localInverse_left_inv hΨ.localInverse_mem_target
  have hψc : ContinuousAt (fun c ↦ ψ (Φ (s c))) c₀ :=
    hΨ.continuousAt_localInverse.comp_of_eq hΦs hX₀
  have hsnd : ∀ᶠ c in 𝓝 c₀, (ψ (Φ (s c))).2 ∈ U := by
    have h₀ : ∀ᶠ p in 𝓝 (ψ (Φ (s c₀))), p.2 ∈ U := by
      rw [hψ₀]
      exact continuousAt_snd.preimage_mem_nhds (hU.mem_nhds hc₀)
    exact hψc.eventually h₀
  refine ⟨fun c ↦ (ψ (Φ (s c))).1, ?_⟩
  filter_upwards [hU.mem_nhds hc₀, hsrc, hsnd, hsc.eventually (hΦ.and hμΦ)] with c hcU hcs hc'U
    ⟨hΦc, hμΦc⟩
  refine ⟨contDiffAt_fst.comp c (contMDiffAt_iff_contDiffAt.1
    ((ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hcs)).comp c
      (hΦc.comp c (hs.contMDiffAt (hU.mem_nhds hcU))))), ?_⟩
  -- The action coordinate of `ψ (Φ (s c))` is `μ (Φ (s c)) = μ (s c) = c`.
  have hr : torusAngleMap I G s (ψ (Φ (s c))) = Φ (s c) := hΨ.localInverse_right_inv hcs
  generalize ψ (Φ (s c)) = p at hr hc'U ⊢
  obtain ⟨X, c'⟩ := p
  have hμr := congrArg (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) hr
  simp only [torusAngleMap_apply, h.apply_smul_eq, hμΦc, hμs _ hc'U, hμs c hcU] at hμr
  subst hμr
  exact hr.symm

/-- **The angle function of a symplectic map is a gradient.** Let `s` be an isotropic section of
the moment map over an open set `U`, and let `Φ` be differentiable at `s c` and preserve `σ` there,
with `Φ (s c') = exp (k c') • s c'` for `c'` near `c`. Then `b' (dk b) = b (dk b')` at `c`: the
moved section `Φ ∘ s` is isotropic like `s`, while moving `s` by `k` adds `b' (dk b) - b (dk b')`
to the pulled back form. -/
private theorem apply_fderiv_eq_of_eventually_apply_eq_torusAngleMap
    (h : σ.HamiltonianTorusData μ) {s : StrongDual ℝ E → M} {U : Set (StrongDual ℝ E)}
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I' ∞ s U)
    (hμs : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ (s c)) : StrongDual ℝ E) = c)
    (hL : ∀ c ∈ U, ∀ b b' : StrongDual ℝ E, SmoothBundleForm.eval₂ σ (s c)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b') = 0)
    {c : StrongDual ℝ E} (hc : c ∈ U) {Φ : M → M} {k : StrongDual ℝ E → E}
    (hk : DifferentiableAt ℝ k c) (hΦ : MDifferentiableAt I' I' Φ (s c))
    (hΦσ : ∀ v w : TangentSpace I' (s c), SmoothBundleForm.eval₂ σ (Φ (s c))
      (mfderiv I' I' Φ (s c) v) (mfderiv I' I' Φ (s c) w) = SmoothBundleForm.eval₂ σ (s c) v w)
    (hΦk : ∀ᶠ c' in 𝓝 c, Φ (s c') = torusAngleMap I G s (k c', c')) (b b' : StrongDual ℝ E) :
    b' (fderiv ℝ k c b) = b (fderiv ℝ k c b') := by
  have hsd : MDifferentiableAt 𝓘(ℝ, StrongDual ℝ E) I' s c :=
    (hs.contMDiffAt (hU.mem_nhds hc)).mdifferentiableAt (by simp)
  -- `Φ ∘ s` is isotropic at `c`.
  have hiso : SmoothBundleForm.eval₂ σ ((Φ ∘ s) c) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' (Φ ∘ s) c b)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' (Φ ∘ s) c b') = 0 := by
    rw [mfderiv_comp c hΦ hsd]
    exact (hΦσ _ _).trans (hL c hc b b')
  have hmove := h.eval₂_mfderiv_torusAngleMap_section hU hs hμs hc hk b b'
  have hfun : (Φ ∘ s) =ᶠ[𝓝 c] fun c' ↦ torusAngleMap I G s (k c', c') := hΦk
  -- Both maps have the same differential at `c`, between the same tangent spaces.
  have hd : HasMFDerivAt 𝓘(ℝ, StrongDual ℝ E) I' (fun c' ↦ torusAngleMap I G s (k c', c')) c
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' (Φ ∘ s) c) :=
    (hΦ.comp c hsd).hasMFDerivAt.congr_of_eventuallyEq_abuse hfun.symm
  rw [hd.mfderiv, ← hfun.eq_of_nhds, hiso, hL c hc b b', add_zero] at hmove
  linarith

/-- **Extending from the section to a neighbourhood.** If `Φ (s c) = exp (k c) • s c` and `Φ`
commutes with the action at `s c` for `c` near `c₀`, along an isotropic section `s` through `x₀`
with `dim M = 2 dim G`, then `Φ` is the moment twist of `k` near `x₀`: every point near `x₀` is
`exp X • s c` for some `X` and `c` near `c₀`. -/
private theorem eventually_eq_torusTwist_of_eventually (h : σ.HamiltonianTorusData μ)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) {s : StrongDual ℝ E → M} {U : Set (StrongDual ℝ E)}
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I' ∞ s U)
    (hμs : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ (s c)) : StrongDual ℝ E) = c)
    (hL : ∀ c ∈ U, ∀ b b' : StrongDual ℝ E, SmoothBundleForm.eval₂ σ (s c)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b') = 0)
    {x₀ : M} (hc₀ : (LinearMap.toContinuousLinearMap (μ x₀) : StrongDual ℝ E) ∈ U)
    (hs₀ : s (LinearMap.toContinuousLinearMap (μ x₀)) = x₀) {Φ : M → M} {k : StrongDual ℝ E → E}
    (hΦ : ∀ᶠ c in 𝓝 (LinearMap.toContinuousLinearMap (μ x₀) : StrongDual ℝ E), c ∈ U ∧
      Φ (s c) = torusAngleMap I G s (k c, c) ∧ ∀ g : G, Φ (g • s c) = g • Φ (s c)) :
    ∀ᶠ x in 𝓝 x₀, Φ x = torusTwist I G μ k x := by
  set c₀ : StrongDual ℝ E := LinearMap.toContinuousLinearMap (μ x₀)
  -- Invert the angle map near `(0, c₀)`, which it sends to `x₀`.
  have hΨ := h.isLocalDiffeomorphAt_torusAngleMap hdim hU hs hμs hc₀ (hL c₀ hc₀) 0
  set ψ := hΨ.localInverse
  have hx₀ : torusAngleMap I G s (0, c₀) = x₀ := (torusAngleMap_zero s c₀).trans hs₀
  have hψ₀ : ψ (torusAngleMap I G s (0, c₀)) = (0, c₀) :=
    hΨ.localInverse_left_inv hΨ.localInverse_mem_target
  have hgood : ∀ᶠ x in 𝓝 (torusAngleMap I G s (0, c₀)), x ∈ ψ.source ∧ ((ψ x).2 ∈ U ∧
      Φ (s (ψ x).2) = torusAngleMap I G s (k (ψ x).2, (ψ x).2) ∧
      ∀ g : G, Φ (g • s (ψ x).2) = g • Φ (s (ψ x).2)) := by
    have hnear : ∀ᶠ p in 𝓝 (ψ (torusAngleMap I G s (0, c₀))), p.2 ∈ U ∧
        Φ (s p.2) = torusAngleMap I G s (k p.2, p.2) ∧ ∀ g : G, Φ (g • s p.2) = g • Φ (s p.2) := by
      rw [hψ₀]
      exact (continuousAt_snd (p := ((0, c₀) : E × StrongDual ℝ E))).eventually hΦ
    exact (ψ.open_source.eventually_mem hΨ.localInverse_mem_source).and
      (hΨ.continuousAt_localInverse.eventually hnear)
  rw [hx₀] at hgood
  filter_upwards [hgood] with x ⟨hxs, hcU, hΦs, hΦg⟩
  -- Write `x = exp X • s c`; then `Φ x = exp X • exp (k c) • s c` and `μ x = c`.
  have hr : torusAngleMap I G s (ψ x) = x := hΨ.localInverse_right_inv hxs
  generalize ψ x = p at hr hcU hΦs hΦg
  obtain ⟨X, c⟩ := p
  rw [torusAngleMap_apply] at hr hΦs
  rw [← hr, torusTwist_apply, h.apply_smul_eq, hμs c hcU, hΦg, hΦs, smul_smul, smul_smul, mul_comm]

/-- **Equivariant symplectomorphisms preserving the moment map are moment twists by gradients.**
Let a connected commutative Lie group `G` act on a symplectic manifold `(M, σ)` of dimension
`2 dim G`, preserving `σ`, with moment map `μ`, and let the action be free near `x₀`. Let `Φ` be
smooth near `x₀`, preserve `σ`, commute with the action and preserve the moment map near `x₀`, and
move `x₀` within its orbit. Then there are an open set `V ∋ μ x₀` of `𝔤*` and a smooth function
`F` on `V` with differential `dF_c = (b ↦ b (k c))` for a smooth `k : 𝔤* → 𝔤`, such that near `x₀`

`Φ x = exp (k (μ x)) • x`,

the moment twist by the gradient of `F`. -/
theorem exists_hasFDerivAt_eventually_eq_torusTwist [I'.Boundaryless] [T2Space M]
    [PreconnectedSpace G] (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) {x₀ : M}
    (hfree : ∀ᶠ y in 𝓝 x₀, MulAction.stabilizer G y = ⊥) {Φ : M → M}
    (hΦ : ∀ᶠ x in 𝓝 x₀, ContMDiffAt I' I' ∞ Φ x)
    (hΦσ : ∀ᶠ x in 𝓝 x₀, ∀ v w : TangentSpace I' x, SmoothBundleForm.eval₂ σ (Φ x)
      (mfderiv I' I' Φ x v) (mfderiv I' I' Φ x w) = SmoothBundleForm.eval₂ σ x v w)
    (hΦg : ∀ᶠ x in 𝓝 x₀, ∀ g : G, Φ (g • x) = g • Φ x)
    (hμΦ : ∀ᶠ x in 𝓝 x₀, μ (Φ x) = μ x) (hx₀ : Φ x₀ ∈ MulAction.orbit G x₀) :
    ∃ V : Set (StrongDual ℝ E), IsOpen V ∧
      (LinearMap.toContinuousLinearMap (μ x₀) : StrongDual ℝ E) ∈ V ∧
      ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ k V ∧
        ContDiffOn ℝ ∞ F V ∧
        (∀ c ∈ V, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
        ∀ᶠ x in 𝓝 x₀, Φ x = torusTwist I G μ k x := by
  set c₀ : StrongDual ℝ E := LinearMap.toContinuousLinearMap (μ x₀)
  -- An isotropic section `s` through `x₀`, and the angle `X₀` with `Φ x₀ = exp X₀ • x₀`.
  obtain ⟨U, hU, hc₀U, s, hs₀, hs, hμs, -, hL⟩ :=
    h.exists_contMDiffOn_section_eval₂_mfderiv_eq_zero hσ hfree
  obtain ⟨g₀, hg₀⟩ := hx₀
  obtain ⟨X₀, hX₀⟩ := mulInvariantExpAddMonoidHom_surjective (I := I) (G := G) (Additive.ofMul g₀)
  rw [mulInvariantExpAddMonoidHom_apply, Additive.ofMul.injective.eq_iff] at hX₀
  have hΦx₀ : Φ (s c₀) = torusAngleMap I G s (X₀, c₀) := by
    rw [torusAngleMap_apply, hs₀, ← hg₀]
    exact congrArg (· • x₀) hX₀.symm
  rw [← hs₀] at hΦ hΦσ hΦg hμΦ
  obtain ⟨k, hk⟩ := exists_eventually_apply_eq_torusAngleMap h hdim hU hs hμs hL hc₀U hΦ hμΦ hΦx₀
  -- Along the section near `c₀`, `Φ (s c) = exp (k c) • s c` with `dk` symmetric.
  have hsc : ContinuousAt s c₀ := (hs.contMDiffAt (hU.mem_nhds hc₀U)).continuousAt
  have hgood : ∀ᶠ c in 𝓝 c₀, c ∈ U ∧ ContDiffAt ℝ ∞ k c ∧
      Φ (s c) = torusAngleMap I G s (k c, c) ∧ (∀ g : G, Φ (g • s c) = g • Φ (s c)) ∧
      ∀ b b' : StrongDual ℝ E, b' (fderiv ℝ k c b) = b (fderiv ℝ k c b') := by
    filter_upwards [hU.mem_nhds hc₀U, hk, eventually_eventually_nhds.2 hk,
      hsc.eventually (hΦ.and (hΦσ.and hΦg))] with c hcU hkc hkc' ⟨hΦc, hΦσc, hΦgc⟩
    exact ⟨hcU, hkc.1, hkc.2, hΦgc, apply_fderiv_eq_of_eventually_apply_eq_torusAngleMap h hU hs hμs
      hL hcU (hkc.1.differentiableAt (by simp)) (hΦc.mdifferentiableAt (by simp)) hΦσc
      (hkc'.mono fun _ h ↦ h.2)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hgood
  -- On the ball `V`, the symmetric map `k` is the gradient of a smooth function `F`.
  have hkV : ContDiffOn ℝ ∞ k (Metric.ball c₀ ε) :=
    fun c hc ↦ (hball hc).2.1.contDiffWithinAt
  have hLV : ContDiffOn ℝ ∞ (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k c))
      (Metric.ball c₀ ε) :=
    -- Test the evaluations: `c ↦ b (k c)` is smooth for every covector `b`.
    contDiffOn_clm_apply.2 fun b ↦ by
      simpa [Function.comp_def] using b.contDiff.comp_contDiffOn hkV
  obtain ⟨F, hF, hdF⟩ := ((convex_ball c₀ ε).starConvex (Metric.mem_ball_self hε))
    |>.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric Metric.isOpen_ball (r := ⊤) le_top
      hLV fun c hc v w ↦ by
        have hL' : HasFDerivAt (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k c))
            ((NormedSpace.inclusionInDoubleDual ℝ E).comp (fderiv ℝ k c)) c :=
          (NormedSpace.inclusionInDoubleDual ℝ E).hasFDerivAt.comp c
            ((hball hc).2.1.differentiableAt (by simp)).hasFDerivAt
        rw [hL'.fderiv]
        simpa using (hball hc).2.2.2.2 v w
  refine ⟨Metric.ball c₀ ε, Metric.isOpen_ball, Metric.mem_ball_self hε, k, F, hkV,
    hF.of_le le_self_add, hdF, ?_⟩
  refine eventually_eq_torusTwist_of_eventually h hdim hU hs hμs hL hc₀U hs₀ ?_
  filter_upwards [hgood] with c hc
  exact ⟨hc.1, hc.2.2.1, hc.2.2.2.1⟩

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
