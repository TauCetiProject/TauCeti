/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Section
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.SimplyConnected
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Fiber
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Interior
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Vertex
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Twist

/-!
# Moment twists of Hamiltonian torus actions

Let a commutative Lie group `G` with Lie algebra `𝔤 = E` act on a manifold `M` with a closed
two-form `σ`, preserving it, with moment map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData`), with the convention `ι_{ξ_M} σ = dμ_ξ`. For a map
`k : 𝔤* → 𝔤`, the **moment twist**

`φ_k x = exp (k (μ x)) • x`

(`TauCeti.momentTwist`) moves each point by the group element that `k` assigns to its moment value.
Since `G` is commutative and `μ` is invariant, moment twists preserve `μ`, commute with the action
and compose by adding, `φ_k ∘ φ_k' = φ_(k + k')`, so each is a bijection with inverse `φ_(-k)`.

**Moment twists by gradients are symplectic.** The differential of a moment twist is
`dφ_k v = d(g •) v + (dk (dμ v))_M`, for `g = exp (k (μ x))` (`TauCeti.mfderiv_momentTwist`). The
element `g` preserves `σ`, the orbits are isotropic and `σ(ξ_M, d(g •) v) = dμ(v)(ξ)`, so `φ_k`
pulls `σ` back to

`σ(v, w) + b' (dk b) - b (dk b')`, where `b = dμ(v)` and `b' = dμ(w)`

(`eval₂_mfderiv_momentTwist`). Hence `φ_k` preserves `σ` wherever `dk` is symmetric
(`eval₂_mfderiv_momentTwist_of_symm`), for instance when `k` is the gradient of a function
`F : 𝔤* → ℝ`, with `dF_c = (b ↦ b (k c))` (`eval₂_mfderiv_momentTwist_of_hasFDerivAt`).

**Conversely, near free points of maximal rank these are all.** Let `σ` be symplectic,
`dim M = 2 dim G`, `G` connected and the action free near `x₀`. If `Φ` is smooth, preserves `σ`,
commutes with the action and preserves `μ` near `x₀`, and moves `x₀` within its orbit, then near
`x₀` it is the moment twist by the gradient of a smooth function `F` on a neighbourhood of `μ x₀`
(`exists_hasFDerivAt_eventually_eq_momentTwist`). The proof uses the angle coordinates
`Ψ(X, c) = exp X • s c` of an isotropic section `s` through `x₀` (`TauCeti.torusAngleMap`). Since
`Φ` keeps the action coordinate, `Φ (s c) = exp (k c) • s c` for a smooth `k`, and equivariance
gives `Φ = φ_k` near `x₀`. The section `Φ ∘ s` is isotropic like `s`, while moving `s` by `k` adds
`b' (dk b) - b (dk b')` to its pulled back form
(`eval₂_mfderiv_torusAngleMap_section`), so `dk` is symmetric and `k` is a gradient on a ball
(`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`, in the root namespace).

**Globally over star-convex sets of free orbits.** Let `U` be an open star-convex set of moment
values, all attained, such that the action is free over `U` and every fibre of `μ` over `U` is a
single orbit. Then every smooth `Φ` over `U` which preserves `σ` and `μ` and commutes with the
action is the moment twist by the gradient of a smooth function on all of `U`
(`exists_hasFDerivAt_eqOn_momentTwist`). Since `Φ` preserves the fibres, which are orbits, and
commutes with the commutative group `G`, it moves each point `x` by a group element `γ (μ x)`
depending only on `μ x`. By the local result `γ` is near each point `exp ∘ k'` for a smooth `k'`
with symmetric derivative, so `γ` is continuous. As `U` is simply connected and `exp : 𝔤 → G` is a
covering map, `γ = exp ∘ k` for a continuous `k` on `U`
(`TauCeti.exists_continuous_mulInvariantExp_eq`). Near each point `k - k'` is a continuous map into
the discrete kernel of `exp`, hence constant, so `k` is smooth with symmetric derivative, and on the
star-convex set `U` it is the gradient of a smooth function.

For a symplectic toric manifold the action is free over the interior of the moment polytope, each
fibre of the moment map is a single orbit (`apply_eq_apply_iff_exists_smul_eq`), and the polytope is
the image of the moment map. So over every open star-convex subset of the interior of the
polytope, every equivariant symplectomorphism preserving the moment map is a moment twist by a
gradient (`exists_hasFDerivAt_eqOn_momentTwist_of_subset_interior_convexHull_range`). In the
uniqueness half of Delzant's classification, local equivariant symplectomorphisms between two toric
manifolds over the faces of the polytope are glued, and over the interior two of them differ by
such an automorphism.

**Near the fixed points of a symplectic toric manifold.** The same holds near a fixed point `p`,
where the action is not free: if `Φ` is smooth, preserves `σ`, commutes with the action and
preserves `μ` near `p`, and fixes `p`, then near `p` it is the moment twist by the gradient of a
smooth function on a neighbourhood of `μ p`
(`exists_hasFDerivAt_eventually_eq_momentTwist_of_mem_fixedPoints`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`). In a weight chart at `p`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`) the torus acts by rotating the
coordinates of `ℂⁿ` by its characters, the form is the standard one and `μ = μ p + μ_α` for the
moment map `μ_α` of the weight model, whose weights `α` form a basis of `𝔤*`
(`TauCeti.bijective_pi_of_mfderiv_eq`). Read in this chart, `Φ` is an automorphism of the weight
model, hence a rotation by the gradient of a smooth function of `μ_α`
(`TauCeti.exists_hasFDerivAt_eq_weightRotation_weightMomentMap`), and rotations in the chart are
the action of `exp` of the corresponding element of `𝔤`. These are the automorphisms of the local
models at the vertices of the moment polytope, which govern the comparison of local isomorphisms
of toric manifolds near the vertices.

Unqualified names above are in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

## Main definitions

* `TauCeti.momentTwist I G μ k`: the moment twist `x ↦ exp (k (μ x)) • x`.

## Main results

* `TauCeti.mfderiv_momentTwist`: the differential of a moment twist.
* `TauCeti.momentTwist_smul`, `TauCeti.momentTwist_momentTwist`: moment twists of an invariant
  moment map are equivariant and compose by adding.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.eval₂_mfderiv_momentTwist`: the pullback of `σ` by a
  moment twist.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.eval₂_mfderiv_momentTwist_of_hasFDerivAt`: moment
  twists by gradients are symplectic.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_hasFDerivAt_eventually_eq_momentTwist`: near
  free points of maximal rank, equivariant symplectomorphisms preserving the moment map are moment
  twists by gradients.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_hasFDerivAt_eqOn_momentTwist`: over an open
  star-convex set of moment values with free orbits as fibres, they are moment twists by gradients
  on the whole set.
* `exists_hasFDerivAt_eqOn_momentTwist_of_subset_interior_convexHull_range`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`: on a symplectic toric manifold, this holds over
  every open star-convex subset of the interior of the moment polytope.
* `TauCeti.contDiffOn_and_hasFDerivAt_comp_sub`: translating the argument of a gradient `k = ∇F`
  gives the gradient of the translate of `F`.
* `exists_hasFDerivAt_eq_smul_of_weightChart`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`: read in a weight chart, automorphisms over an open set of
  moment values are moment twists by gradients near every point of the chart.
* `exists_hasFDerivAt_eventually_eq_momentTwist_of_mem_fixedPoints`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`: near a fixed point of a symplectic toric manifold,
  equivariant symplectomorphisms preserving the moment map and fixing the point are moment twists
  by gradients.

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
def momentTwist (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) (k : StrongDual ℝ E → E) (x : M) :
    M :=
  mulInvariantExp (I := I) (G := G)
    (k (LinearMap.toContinuousLinearMap (μ x)) : GroupLieAlgebra I G) • x

omit [TopologicalSpace M] in
/-- The moment twist of `k` moves `x` by `exp (k (μ x))`. -/
@[simp]
theorem momentTwist_apply (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) (k : StrongDual ℝ E → E)
    (x : M) :
    momentTwist I G μ k x = mulInvariantExp (I := I) (G := G)
      (k (LinearMap.toContinuousLinearMap (μ x)) : GroupLieAlgebra I G) • x :=
  (rfl)

omit [TopologicalSpace M] in
/-- The moment twist of `k` fixes every point `x` at whose moment value `k` vanishes. -/
theorem momentTwist_apply_of_eq_zero {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    {k : StrongDual ℝ E → E} {x : M} (hx : k (LinearMap.toContinuousLinearMap (μ x)) = 0) :
    momentTwist I G μ k x = x := by
  rw [momentTwist_apply, hx]
  -- The zero of `E` is the zero of the Lie algebra `𝔤 = E`.
  exact (congrArg (· • x) (mulInvariantExp_zero (I := I) (G := G))).trans (one_smul G x)

omit [TopologicalSpace M] in
/-- The moment twist of the zero map is the identity. -/
@[simp]
theorem momentTwist_zero (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) :
    momentTwist I G μ 0 = id :=
  funext fun _ ↦ momentTwist_apply_of_eq_zero rfl

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] in
/-- The moment twist of a map `k` is smooth at `x` when the moment map is smooth at `x` and `k` is
smooth at `μ x`. -/
theorem contMDiffAt_momentTwist {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    {k : StrongDual ℝ E → E} {x : M} {n : ℕ∞}
    (hμ : ContMDiffAt I' 𝓘(ℝ, StrongDual ℝ E) n
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x)
    (hk : ContDiffAt ℝ n k (LinearMap.toContinuousLinearMap (μ x))) :
    ContMDiffAt I' I' n (momentTwist I G μ k) x := by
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
theorem mfderiv_momentTwist {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    {k : StrongDual ℝ E → E} {x : M}
    (hμ : MDifferentiableAt I' 𝓘(ℝ, StrongDual ℝ E)
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x)
    (hk : DifferentiableAt ℝ k (LinearMap.toContinuousLinearMap (μ x))) (v : TangentSpace I' x) :
    mfderiv I' I' (momentTwist I G μ k) x v =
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
  have hφ : momentTwist I G μ k = A ∘ ι := funext fun y ↦ momentTwist_apply μ k y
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
  exact mfderiv_mulInvariantExp_smul_const (I := I) (G := G) x _ _

section Invariant

variable {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [TopologicalSpace M] in
/-- A moment twist preserves an invariant moment map. -/
theorem apply_momentTwist_eq (hμ : ∀ (g : G) (x : M), μ (g • x) = μ x) (k : StrongDual ℝ E → E)
    (x : M) : μ (momentTwist I G μ k x) = μ x :=
  hμ _ x

omit [TopologicalSpace M] in
/-- **Moment twists are equivariant** for an invariant moment map, since the group is
commutative. -/
theorem momentTwist_smul (hμ : ∀ (g : G) (x : M), μ (g • x) = μ x) (k : StrongDual ℝ E → E)
    (g : G) (x : M) : momentTwist I G μ k (g • x) = g • momentTwist I G μ k x := by
  rw [momentTwist_apply, momentTwist_apply, hμ, smul_smul, smul_smul, mul_comm]

omit [TopologicalSpace M] in
/-- **Moment twists compose by adding their maps**: `φ_k ∘ φ_k' = φ_(k + k')` for an invariant
moment map. -/
theorem momentTwist_momentTwist (hμ : ∀ (g : G) (x : M), μ (g • x) = μ x)
    (k k' : StrongDual ℝ E → E) (x : M) :
    momentTwist I G μ k (momentTwist I G μ k' x) = momentTwist I G μ (k + k') x := by
  rw [momentTwist_apply, apply_momentTwist_eq hμ, momentTwist_apply, momentTwist_apply, smul_smul,
    Pi.add_apply]
  -- The sum in `E` is the sum in the Lie algebra `𝔤 = E`.
  exact congrArg (· • x) (GroupLieAlgebra.mulInvariantExp_add (I := I) (G := G) _ _).symm

omit [TopologicalSpace M] in
/-- For an invariant moment map, the moment twist of `-k` inverts the moment twist of `k`. -/
theorem momentTwist_neg_momentTwist (hμ : ∀ (g : G) (x : M), μ (g • x) = μ x)
    (k : StrongDual ℝ E → E) (x : M) : momentTwist I G μ (-k) (momentTwist I G μ k x) = x := by
  rw [momentTwist_momentTwist hμ, neg_add_cancel, momentTwist_zero, id]

omit [TopologicalSpace M] in
/-- For an invariant moment map, a moment twist is a bijection of `M`, with inverse the moment
twist of `-k`. -/
theorem momentTwist_bijective (hμ : ∀ (g : G) (x : M), μ (g • x) = μ x)
    (k : StrongDual ℝ E → E) : Bijective (momentTwist I G μ k) :=
  bijective_iff_has_inverse.2 ⟨momentTwist I G μ (-k), momentTwist_neg_momentTwist hμ k,
    fun x ↦ by simpa using momentTwist_neg_momentTwist hμ (-k) x⟩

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
theorem eval₂_mfderiv_momentTwist (h : σ.HamiltonianTorusData μ) {k : StrongDual ℝ E → E}
    {x : M} (hk : DifferentiableAt ℝ k (LinearMap.toContinuousLinearMap (μ x)))
    (v w : TangentSpace I' x) :
    SmoothBundleForm.eval₂ σ (momentTwist I G μ k x) (mfderiv I' I' (momentTwist I G μ k) x v)
        (mfderiv I' I' (momentTwist I G μ k) x w) =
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
    SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq (I := I) h.mpullback_smul g x v w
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
  rw [mfderiv_momentTwist hμ hk, mfderiv_momentTwist hμ hk,
    h.toIsMomentMap.mfderiv_toContinuousLinearMap_apply,
    h.toIsMomentMap.mfderiv_toContinuousLinearMap_apply]
  -- The base point `momentTwist I G μ k x` is `g • x` by `momentTwist_apply`; `rw` cannot rewrite
  -- it, since the tangent vectors in the goal have types depending on it.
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
theorem eval₂_mfderiv_momentTwist_of_symm (h : σ.HamiltonianTorusData μ)
    {k : StrongDual ℝ E → E} {x : M}
    (hk : DifferentiableAt ℝ k (LinearMap.toContinuousLinearMap (μ x)))
    (hsym : ∀ b b' : StrongDual ℝ E, b' (fderiv ℝ k (LinearMap.toContinuousLinearMap (μ x)) b) =
      b (fderiv ℝ k (LinearMap.toContinuousLinearMap (μ x)) b'))
    (v w : TangentSpace I' x) :
    SmoothBundleForm.eval₂ σ (momentTwist I G μ k x) (mfderiv I' I' (momentTwist I G μ k) x v)
        (mfderiv I' I' (momentTwist I G μ k) x w) =
      SmoothBundleForm.eval₂ σ x v w := by
  rw [h.eval₂_mfderiv_momentTwist hk,
    hsym (LinearMap.toContinuousLinearMap (h.toIsMomentMap.differential x v) : StrongDual ℝ E),
    add_sub_cancel_right]

/-- **Moment twists by gradients are symplectic.** Let `F : 𝔤* → ℝ` have differential
`dF_c = (b ↦ b (k c))` near `μ x`, so that `k` is the gradient of `F` read in `𝔤 = 𝔤**`, and let
`k` be differentiable at `μ x`. Then the moment twist `x ↦ exp (dF (μ x)) • x` pulls `σ` back to
itself at `x`. -/
theorem eval₂_mfderiv_momentTwist_of_hasFDerivAt (h : σ.HamiltonianTorusData μ)
    {k : StrongDual ℝ E → E} {F : StrongDual ℝ E → ℝ} {x : M}
    (hF : ∀ᶠ c in 𝓝 (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E),
      HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c)
    (hk : DifferentiableAt ℝ k (LinearMap.toContinuousLinearMap (μ x)))
    (v w : TangentSpace I' x) :
    SmoothBundleForm.eval₂ σ (momentTwist I G μ k x) (mfderiv I' I' (momentTwist I G μ k) x v)
        (mfderiv I' I' (momentTwist I G μ k) x w) =
      SmoothBundleForm.eval₂ σ x v w := by
  refine h.eval₂_mfderiv_momentTwist_of_symm hk (fun b b' ↦ ?_) v w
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
private theorem eventually_eq_momentTwist_of_eventually (h : σ.HamiltonianTorusData μ)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) {s : StrongDual ℝ E → M} {U : Set (StrongDual ℝ E)}
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I' ∞ s U)
    (hμs : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ (s c)) : StrongDual ℝ E) = c)
    (hL : ∀ c ∈ U, ∀ b b' : StrongDual ℝ E, SmoothBundleForm.eval₂ σ (s c)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b') = 0)
    {x₀ : M} (hc₀ : (LinearMap.toContinuousLinearMap (μ x₀) : StrongDual ℝ E) ∈ U)
    (hs₀ : s (LinearMap.toContinuousLinearMap (μ x₀)) = x₀) {Φ : M → M} {k : StrongDual ℝ E → E}
    (hΦ : ∀ᶠ c in 𝓝 (LinearMap.toContinuousLinearMap (μ x₀) : StrongDual ℝ E), c ∈ U ∧
      Φ (s c) = torusAngleMap I G s (k c, c) ∧ ∀ g : G, Φ (g • s c) = g • Φ (s c)) :
    ∀ᶠ x in 𝓝 x₀, Φ x = momentTwist I G μ k x := by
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
  rw [← hr, momentTwist_apply, h.apply_smul_eq, hμs c hcU, hΦg, hΦs, smul_smul, smul_smul, mul_comm]

/-- **Equivariant symplectomorphisms preserving the moment map are moment twists by gradients.**
Let a connected commutative Lie group `G` act on a symplectic manifold `(M, σ)` of dimension
`2 dim G`, preserving `σ`, with moment map `μ`, and let the action be free near `x₀`. Let `Φ` be
smooth near `x₀`, preserve `σ`, commute with the action and preserve the moment map near `x₀`, and
move `x₀` within its orbit. Then there are an open set `V ∋ μ x₀` of `𝔤*` and a smooth function
`F` on `V` with differential `dF_c = (b ↦ b (k c))` for a smooth `k : 𝔤* → 𝔤`, such that near `x₀`

`Φ x = exp (k (μ x)) • x`,

the moment twist by the gradient of `F`. -/
theorem exists_hasFDerivAt_eventually_eq_momentTwist [I'.Boundaryless] [T2Space M]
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
        ∀ᶠ x in 𝓝 x₀, Φ x = momentTwist I G μ k x := by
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
  refine eventually_eq_momentTwist_of_eventually h hdim hU hs hμs hL hc₀U hs₀ ?_
  filter_upwards [hgood] with c hc
  exact ⟨hc.1, hc.2.2.1, hc.2.2.2.1⟩

/-! ### Global classification over star-convex sets of free orbits -/

omit [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [TopologicalSpace M] in
/-- **The angle function of an equivariant map preserving the moment map.** Over a set `U` of
moment values whose fibres are orbits, a map `Φ` which preserves `μ` and commutes with the action
moves every point by a group element `γ (μ x)` depending only on its moment value. -/
private theorem exists_forall_eq_smul_apply {U : Set (StrongDual ℝ E)}
    (horb : ∀ x y : M, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      μ x = μ y → ∃ g : G, g • x = y) {Φ : M → M}
    (hΦg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      ∀ g : G, Φ (g • x) = g • Φ x)
    (hμΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U → μ (Φ x) = μ x) :
    ∃ γ : StrongDual ℝ E → G, ∀ x,
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
        Φ x = γ (LinearMap.toContinuousLinearMap (μ x)) • x := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨1, fun x ↦ isEmptyElim x⟩
  -- `Φ y = g y • y`, and `r c` is a point over each moment value `c` that is attained.
  choose! g hg using fun y (hy : (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ U) ↦
    horb y (Φ y) hy (hμΦ y hy).symm
  choose! r hr using fun c (hc : ∃ y : M, (LinearMap.toContinuousLinearMap (μ y) :
    StrongDual ℝ E) = c) ↦ hc
  refine ⟨fun c ↦ g (r c), fun x hx ↦ ?_⟩
  -- `x = a • y` for the chosen point `y` over `μ x`, and `Φ` commutes with `a`.
  set y := r (LinearMap.toContinuousLinearMap (μ x))
  have hy : (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) =
      LinearMap.toContinuousLinearMap (μ x) := hr _ ⟨x, rfl⟩
  have hyU : (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ U := hy ▸ hx
  have hμ : μ y = μ x := by
    refine LinearMap.toContinuousLinearMap.injective ?_
    exact hy
  obtain ⟨a, ha⟩ := horb y x hyU hμ
  have hΦx : Φ x = g y • x := by
    rw [← ha, hΦg y hyU, ← hg y hyU, smul_smul, smul_smul, mul_comm]
  exact hΦx

/-- **The angle function is locally the exponential of a gradient.** Let `Φ` move each point `x`
over an open set `U` of moment values by `γ (μ x)`, preserve `σ` and `μ` and commute with the
action, which is free over `U`. Near every value `μ x₁ ∈ U`, `γ = exp ∘ k` for a smooth `k` whose
derivative is symmetric, read in `𝔤**`. -/
private theorem exists_eventually_eq_mulInvariantExp [I'.Boundaryless] [T2Space M]
    [PreconnectedSpace G] (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) {U : Set (StrongDual ℝ E)} (hU : IsOpen U)
    (hfree : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      MulAction.stabilizer G x = ⊥) {Φ : M → M}
    (hΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      ContMDiffAt I' I' ∞ Φ x)
    (hΦσ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      ∀ v w : TangentSpace I' x, SmoothBundleForm.eval₂ σ (Φ x)
        (mfderiv I' I' Φ x v) (mfderiv I' I' Φ x w) = SmoothBundleForm.eval₂ σ x v w)
    (hΦg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      ∀ g : G, Φ (g • x) = g • Φ x)
    (hμΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U → μ (Φ x) = μ x)
    {γ : StrongDual ℝ E → G}
    (hγ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      Φ x = γ (LinearMap.toContinuousLinearMap (μ x)) • x)
    {x₁ : M} (hx₁ : (LinearMap.toContinuousLinearMap (μ x₁) : StrongDual ℝ E) ∈ U) :
    ∃ k : StrongDual ℝ E → E,
      ∀ᶠ c in 𝓝 (LinearMap.toContinuousLinearMap (μ x₁) : StrongDual ℝ E), ContDiffAt ℝ ∞ k c ∧
        (∀ v w : StrongDual ℝ E,
          fderiv ℝ (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k c)) c v w =
            fderiv ℝ (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k c)) c w v) ∧
        γ c = mulInvariantExp (I := I) (G := G) (k c : GroupLieAlgebra I G) := by
  have hnear : ∀ᶠ x in 𝓝 x₁, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hx₁)
  have hfree₁ : ∀ᶠ y in 𝓝 x₁, MulAction.stabilizer G y = ⊥ := hnear.mono hfree
  -- Near `x₁`, `Φ` is the moment twist of a gradient `k = ∇F`.
  obtain ⟨V, hV, hx₁V, k, F, hk, -, hF, hΦk⟩ := h.exists_hasFDerivAt_eventually_eq_momentTwist hσ
    hdim hfree₁ (hnear.mono hΦ) (hnear.mono hΦσ) (hnear.mono hΦg) (hnear.mono hμΦ)
    ⟨γ (LinearMap.toContinuousLinearMap (μ x₁)), (hγ x₁ hx₁).symm⟩
  -- A section `s` of `μ` through `x₁` reaches every moment value near `μ x₁`.
  obtain ⟨W, hW, hx₁W, s, hs₁, hs, hμs, hsfree, -⟩ :=
    h.exists_contMDiffOn_section_eval₂_mfderiv_eq_zero hσ hfree₁
  have hΦs : ∀ᶠ c in 𝓝 (LinearMap.toContinuousLinearMap (μ x₁) : StrongDual ℝ E),
      Φ (s c) = momentTwist I G μ k (s c) :=
    (hs.contMDiffAt (hW.mem_nhds hx₁W)).continuousAt.eventually (by rw [hs₁]; exact hΦk)
  refine ⟨k, ?_⟩
  filter_upwards [hV.mem_nhds hx₁V, hW.mem_nhds hx₁W, hU.mem_nhds hx₁, hΦs] with c hcV hcW hcU hΦc
  have hkc : ContDiffAt ℝ ∞ k c := hk.contDiffAt (hV.mem_nhds hcV)
  refine ⟨hkc, fun v w ↦ ?_, ?_⟩
  · -- `k` is the gradient of `F` near `c`, so its derivative is a second derivative.
    have hL : DifferentiableAt ℝ (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k c)) c :=
      (NormedSpace.inclusionInDoubleDual ℝ E).differentiableAt.comp c
        (hkc.differentiableAt (by simp))
    exact second_derivative_symmetric_of_eventually_of_real
      (eventually_of_mem (hV.mem_nhds hcV) hF) hL.hasFDerivAt v w
  · -- At `s c`, `Φ` moves by both `γ c` and `exp (k c)`, and the stabilizer of `s c` is trivial.
    have h₁ : Φ (s c) = γ c • s c := by
      rw [hγ (s c) (by rw [hμs c hcW]; exact hcU), hμs c hcW]
    have h₂ : Φ (s c) = mulInvariantExp (I := I) (G := G) (k c : GroupLieAlgebra I G) • s c := by
      rw [hΦc, momentTwist_apply, hμs c hcW]
    have hmem : (mulInvariantExp (I := I) (G := G) (k c : GroupLieAlgebra I G))⁻¹ * γ c ∈
        MulAction.stabilizer G (s c) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← h₁, h₂, inv_smul_smul]
    rw [hsfree c hcW, Subgroup.mem_bot, inv_mul_eq_one] at hmem
    exact hmem.symm

/-- **Continuous lifts of locally smooth lifts are smooth.** Let `k` be continuous on a
neighbourhood `U` of `c₁`, and near `c₁` let `exp ∘ k = exp ∘ k₁` for a smooth `k₁` whose
derivative is symmetric, read in `𝔤**`. Then `k` is smooth at `c₁` with symmetric derivative: near
`c₁`, `k - k₁` is a continuous map into the discrete kernel of `exp`, hence constant. -/
private theorem contDiffAt_and_fderiv_symmetric_of_eventually {U : Set (StrongDual ℝ E)}
    {k k₁ : StrongDual ℝ E → E} (hkc : ContinuousOn k U) {c₁ : StrongDual ℝ E}
    (hU : ∀ᶠ c in 𝓝 c₁, c ∈ U)
    (hk₁ : ∀ᶠ c in 𝓝 c₁, ContDiffAt ℝ ∞ k₁ c ∧
      (∀ v w : StrongDual ℝ E,
        fderiv ℝ (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k₁ c)) c v w =
          fderiv ℝ (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k₁ c)) c w v) ∧
      mulInvariantExp (I := I) (G := G) (k c : GroupLieAlgebra I G) =
        mulInvariantExp (I := I) (G := G) (k₁ c : GroupLieAlgebra I G)) :
    ContDiffAt ℝ ∞ k c₁ ∧ ∀ v w : StrongDual ℝ E,
      fderiv ℝ (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k c)) c₁ v w =
        fderiv ℝ (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k c)) c₁ w v := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hU.and hk₁)
  have hconst (c : StrongDual ℝ E) (hc : c ∈ Metric.ball c₁ ε) : k c - k₁ c = k c₁ - k₁ c₁ :=
    (convex_ball c₁ ε).isPreconnected.constant_of_mapsTo
      (SetLike.isDiscrete_iff_discreteTopology.mpr
        (discreteTopology_ker_mulInvariantExpAddMonoidHom (I := I) (G := G)))
      ((hkc.mono fun _ h ↦ (hball h).1).sub
        fun c' hc' ↦ (hball hc').2.1.continuousAt.continuousWithinAt)
      (fun c' hc' ↦ by
        rw [SetLike.mem_coe, AddMonoidHom.mem_ker, Pi.sub_apply, map_sub,
          mulInvariantExpAddMonoidHom_apply, mulInvariantExpAddMonoidHom_apply,
          (hball hc').2.2.2, sub_self])
      hc (Metric.mem_ball_self hε)
  have heq : k =ᶠ[𝓝 c₁] fun c ↦ k₁ c + (k c₁ - k₁ c₁) :=
    eventually_of_mem (Metric.ball_mem_nhds c₁ hε) fun c hc ↦ by
      dsimp only
      rw [← hconst c hc, add_sub_cancel]
  refine ⟨(hk₁.self_of_nhds.1.add contDiffAt_const).congr_of_eventuallyEq heq, fun v w ↦ ?_⟩
  -- Both `k` and `k₁`, read in `𝔤**`, have the derivative of `k₁` at `c₁`.
  have hk₁d := (hk₁.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have hD₁ : HasFDerivAt (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k₁ c))
      ((NormedSpace.inclusionInDoubleDual ℝ E).comp (fderiv ℝ k₁ c₁)) c₁ :=
    (NormedSpace.inclusionInDoubleDual ℝ E).hasFDerivAt.comp c₁ hk₁d
  have hD : HasFDerivAt (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k c))
      ((NormedSpace.inclusionInDoubleDual ℝ E).comp (fderiv ℝ k₁ c₁)) c₁ :=
    ((NormedSpace.inclusionInDoubleDual ℝ E).hasFDerivAt.comp c₁
      (hk₁d.add_const (k c₁ - k₁ c₁))).congr_of_eventuallyEq
      (heq.fun_comp (NormedSpace.inclusionInDoubleDual ℝ E))
  rw [hD.fderiv, ← hD₁.fderiv]
  exact hk₁.self_of_nhds.2.1 v w

/-- **Equivariant symplectomorphisms preserving the moment map over a star-convex set of free
orbits are moment twists by gradients.** Let a connected commutative Lie group `G` act on a
symplectic manifold `(M, σ)` of dimension `2 dim G`, preserving `σ`, with moment map `μ`. Let `U`
be an open star-convex set of moment values, all attained, such that the action is free over `U`
and the fibre of `μ` over each point of `U` is a single orbit. Let `Φ` be smooth over `U`, preserve
`σ` and `μ` there and commute with the action. Then there are smooth `k : 𝔤* → 𝔤` and `F` on `U`
with `dF_c = (b ↦ b (k c))` such that over `U`

`Φ x = exp (k (μ x)) • x`,

the moment twist by the gradient of `F`. -/
theorem exists_hasFDerivAt_eqOn_momentTwist [I'.Boundaryless] [T2Space M] [PreconnectedSpace G]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    {U : Set (StrongDual ℝ E)} (hU : IsOpen U) {c₀ : StrongDual ℝ E} (hUc : StarConvex ℝ c₀ U)
    (hUμ : U ⊆ range fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    (hfree : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      MulAction.stabilizer G x = ⊥)
    (horb : ∀ x y : M, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      μ x = μ y → ∃ g : G, g • x = y) {Φ : M → M}
    (hΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      ContMDiffAt I' I' ∞ Φ x)
    (hΦσ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      ∀ v w : TangentSpace I' x, SmoothBundleForm.eval₂ σ (Φ x)
        (mfderiv I' I' Φ x v) (mfderiv I' I' Φ x w) = SmoothBundleForm.eval₂ σ x v w)
    (hΦg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      ∀ g : G, Φ (g • x) = g • Φ x)
    (hμΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U → μ (Φ x) = μ x) :
    ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ k U ∧
      ContDiffOn ℝ ∞ F U ∧
      (∀ c ∈ U, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
      EqOn Φ (momentTwist I G μ k)
        ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' U) := by
  obtain ⟨γ, hγ⟩ := exists_forall_eq_smul_apply horb hΦg hμΦ
  have hloc (c₁ : StrongDual ℝ E) (hc₁ : c₁ ∈ U) : ∃ k₁ : StrongDual ℝ E → E,
      ∀ᶠ c in 𝓝 c₁, ContDiffAt ℝ ∞ k₁ c ∧
        (∀ v w : StrongDual ℝ E,
          fderiv ℝ (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k₁ c)) c v w =
            fderiv ℝ (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k₁ c)) c w v) ∧
        γ c = mulInvariantExp (I := I) (G := G) (k₁ c : GroupLieAlgebra I G) := by
    obtain ⟨x₁, rfl⟩ := hUμ hc₁
    exact exists_eventually_eq_mulInvariantExp h hσ hdim hU hfree hΦ hΦσ hΦg hμΦ hγ hc₁
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, contDiffOn_empty, contDiffOn_empty, by simp, by simp⟩
  -- `γ` is continuous on the simply connected set `U`, so it lifts through the exponential.
  have hexp := (isCoveringMap_mulInvariantExp (I := I) (G := G)).continuous
  have hγc : ContinuousOn γ U := fun c hc ↦ by
    obtain ⟨k₁, hk₁⟩ := hloc c hc
    exact ((hexp.continuousAt.comp hk₁.self_of_nhds.1.continuousAt).congr
      (hk₁.mono fun _ h ↦ h.2.2.symm)).continuousWithinAt
  have : ContractibleSpace U := hUc.contractibleSpace hne
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨k₀, hk₀c, hk₀⟩ :=
    exists_continuous_mulInvariantExp_eq (I := I) (G := G) (f := U.domRestrict γ) hγc.domRestrict
  classical
  set k : StrongDual ℝ E → E := fun c ↦ if hc : c ∈ U then k₀ ⟨c, hc⟩ else 0
  have hkU (c : StrongDual ℝ E) (hc : c ∈ U) : k c = k₀ ⟨c, hc⟩ := dite_eq_left hc
  have hγk (c : StrongDual ℝ E) (hc : c ∈ U) :
      γ c = mulInvariantExp (I := I) (G := G) (k c : GroupLieAlgebra I G) := by
    rw [hkU c hc, hk₀, domRestrict_apply]
  have hkc : ContinuousOn k U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hk₀c.congr fun c ↦ (hkU c c.property).symm
  have hksmooth (c₁ : StrongDual ℝ E) (hc₁ : c₁ ∈ U) : ContDiffAt ℝ ∞ k c₁ ∧
      ∀ v w : StrongDual ℝ E,
        fderiv ℝ (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k c)) c₁ v w =
          fderiv ℝ (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k c)) c₁ w v := by
    obtain ⟨k₁, hk₁⟩ := hloc c₁ hc₁
    exact contDiffAt_and_fderiv_symmetric_of_eventually hkc (hU.eventually_mem hc₁)
      ((hk₁.and (hU.eventually_mem hc₁)).mono fun c ⟨hc, hcU⟩ ↦
        ⟨hc.1, hc.2.1, (hγk c hcU).symm.trans hc.2.2⟩)
  have hkU' : ContDiffOn ℝ ∞ k U := fun c hc ↦ (hksmooth c hc).1.contDiffWithinAt
  have hLU : ContDiffOn ℝ ∞ (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k c)) U :=
    -- Test the evaluations: `c ↦ b (k c)` is smooth for every covector `b`.
    contDiffOn_clm_apply.2 fun b ↦ by
      simpa [Function.comp_def] using b.contDiff.comp_contDiffOn hkU'
  -- On the star-convex set `U`, the symmetric map `k` is the gradient of a smooth function `F`.
  obtain ⟨F, hF, hdF⟩ := hUc.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric hU
    (r := ⊤) le_top hLU fun c hc v w ↦ (hksmooth c hc).2 v w
  refine ⟨k, F, hkU', hF.of_le le_self_add, hdF, fun x hx ↦ ?_⟩
  rw [hγ x hx, hγk _ hx, momentTwist_apply]

/-! ### Symplectic toric manifolds over the interior of the moment polytope -/

section Toric

variable [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N] [T2Space N]
  [CompactSpace N] [PreconnectedSpace N] [MulAction G N] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G N]
  [FaithfulSMul G N] {θ : SmoothTwoForm 𝓘(ℝ, E') N}
  {ν : N → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Automorphisms of a symplectic toric manifold over the interior of its moment polytope are
moment twists by gradients.** Let a torus `G` act smoothly and effectively on a compact connected
symplectic manifold `(N, θ)` without boundary, preserving `θ`, with moment map `ν`, and with
`dim N = 2 dim G`. Let `U` be an open star-convex subset of the interior of the moment polytope
`conv ν(N)`, and let `Φ` be smooth over `U`, preserve `θ` and `ν` there and commute with the
action. Then there are smooth `k : 𝔤* → 𝔤` and `F` on `U` with `dF_c = (b ↦ b (k c))` such that
`Φ x = exp (k (ν x)) • x` over `U`. -/
theorem exists_hasFDerivAt_eqOn_momentTwist_of_subset_interior_convexHull_range
    (h : θ.HamiltonianTorusData ν) (hθ : θ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    {U : Set (StrongDual ℝ E)} (hU : IsOpen U) {c₀ : StrongDual ℝ E} (hUc : StarConvex ℝ c₀ U)
    (hUΔ : U ⊆ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (ν y) : StrongDual ℝ E)))) {Φ : N → N}
    (hΦ : ∀ x, (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ E) ∈ U →
      ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ Φ x)
    (hΦθ : ∀ x, (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ E) ∈ U →
      ∀ v w : TangentSpace 𝓘(ℝ, E') x, SmoothBundleForm.eval₂ θ (Φ x)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') Φ x v) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') Φ x w) =
          SmoothBundleForm.eval₂ θ x v w)
    (hΦg : ∀ x, (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ E) ∈ U →
      ∀ g : G, Φ (g • x) = g • Φ x)
    (hνΦ : ∀ x, (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ E) ∈ U → ν (Φ x) = ν x) :
    ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ k U ∧
      ContDiffOn ℝ ∞ F U ∧
      (∀ c ∈ U, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
      EqOn Φ (momentTwist I G ν k)
        ((fun x ↦ (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ E)) ⁻¹' U) := by
  -- The moment polytope is the image of `ν`, the action is free over its interior, and the
  -- fibres of `ν` are orbits.
  have hΔ := (h.toIsMomentMap.convex_range_toContinuousLinearMap hθ h.mpullback_smul).convexHull_eq
  refine h.exists_hasFDerivAt_eqOn_momentTwist hθ hdim hU hUc
    (fun c hc ↦ hΔ ▸ interior_subset (hUΔ hc))
    (fun x hx ↦ h.toIsMomentMap.stabilizer_eq_bot_of_mem_interior_convexHull_range hθ
      h.mpullback_smul hdim.le (hUΔ hx))
    (fun x y _ hxy ↦ (h.apply_eq_apply_iff_exists_smul_eq hθ hdim x y).1 hxy) hΦ hΦθ hΦg hνΦ

end Toric

end SmoothTwoForm.HamiltonianTorusData

omit [FiniteDimensional ℝ E] in
/-- **Translating a gradient.** If `k = ∇F` is smooth on `V`, then `c ↦ k (c - d)` is smooth and
is the gradient of the smooth function `c ↦ F (c - d)` on every set `W` mapped into `V` by
`c ↦ c - d`. -/
theorem contDiffOn_and_hasFDerivAt_comp_sub {V W : Set (StrongDual ℝ E)} {d : StrongDual ℝ E}
    (hWV : MapsTo (fun c ↦ c - d) W V) {k : StrongDual ℝ E → E} {F : StrongDual ℝ E → ℝ}
    (hk : ContDiffOn ℝ ∞ k V) (hF : ContDiffOn ℝ ∞ F V)
    (hkF : ∀ c ∈ V, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) :
    ContDiffOn ℝ ∞ (fun c ↦ k (c - d)) W ∧ ContDiffOn ℝ ∞ (fun c ↦ F (c - d)) W ∧
      ∀ c ∈ W, HasFDerivAt (fun c ↦ F (c - d))
        (NormedSpace.inclusionInDoubleDual ℝ E (k (c - d))) c :=
  ⟨hk.comp (contDiff_id.sub contDiff_const).contDiffOn hWV,
    hF.comp (contDiff_id.sub contDiff_const).contDiffOn hWV,
    fun _ hc ↦ (hasFDerivAt_comp_sub d).2 (hkF _ (hWV hc))⟩

/-! ### Local classification at the fixed points of symplectic toric manifolds -/

namespace SmoothTwoForm.IsMomentMap

variable {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {n : ℕ}
  {chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {Φ : M → M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [T2Space G]
  [FiniteDimensional ℝ E'] [ContMDiffSMul I I' ∞ G M] in
/-- A map `Φ` preserving `σ` at `chart⁻¹ z`, read in a chart pulling the standard symplectic form
back to `σ`, preserves the standard symplectic form at `z`. -/
private theorem stdSymplecticForm_fderiv_comp_symm
    (hform : ∀ x ∈ chart.source, ∀ v w : TangentSpace I' x, SmoothBundleForm.eval₂ σ x v w =
      stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ chart.target)
    (hΦz : Φ (chart.symm z) ∈ chart.source) (hΦd : MDifferentiableAt I' I' Φ (chart.symm z))
    (hΦσ : ∀ v w : TangentSpace I' (chart.symm z), SmoothBundleForm.eval₂ σ (Φ (chart.symm z))
      (mfderiv I' I' Φ (chart.symm z) v) (mfderiv I' I' Φ (chart.symm z) w) =
        SmoothBundleForm.eval₂ σ (chart.symm z) v w)
    (v w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    stdSymplecticForm (fderiv ℝ ((chart ∘ Φ) ∘ chart.symm) z v)
      (fderiv ℝ ((chart ∘ Φ) ∘ chart.symm) z w) = stdSymplecticForm v w := by
  have hy : chart.symm z ∈ chart.source := chart.map_target hz
  have hcd := chart.mdifferentiableAt (by simp) hΦz
  have hsd := chart.symm.mdifferentiableAt (by simp) hz
  -- The differential of `chart ∘ Φ ∘ chart⁻¹` is `d chart ∘ dΦ ∘ d chart⁻¹`.
  have hd (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ ((chart ∘ Φ) ∘ chart.symm) z u = mvfderiv I' chart (Φ (chart.symm z))
        (mfderiv I' I' Φ (chart.symm z) (mfderiv _ I' chart.symm z u)) :=
    (mvfderiv_eq_fderiv_apply _ z u).symm.trans
      ((mvfderiv_comp_apply z (hcd.comp _ hΦd) hsd u).trans (mvfderiv_comp_apply _ hcd hΦd _))
  -- `d chart ∘ d chart⁻¹` is the identity.
  have hid (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      mvfderiv I' chart (chart.symm z) (mfderiv 𝓘(ℝ, _) I' chart.symm z u) = u :=
    ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ _).trans
      (NormedSpace.fromTangentSpace_apply _ _)).trans
        (chart.mfderiv_apply_mfderiv_symm_apply (by simp) hz u)
  rw [hd, hd, ← hform _ hΦz, hΦσ, hform _ hy, hid, hid]

omit [FiniteDimensional ℝ E'] [ContMDiffSMul I I' ∞ G M] in
/-- **Automorphisms read in a weight chart.** Let `chart` be a chart of `M` with values in `ℂⁿ`,
for weights `α` mapping `𝔤` onto `ℝⁿ`, in which `exp ξ` acts by the rotation by the angles
`α_k(ξ)`, which pulls the standard symplectic form back to `σ`, and in which `μ = c₀ + μ_α` for
the moment map `μ_α` of the weight model. Let `U` be open with `μ_α⁻¹ U` inside the chart, and at
the points `chart⁻¹ z` for `z ∈ μ_α⁻¹ U` let `Φ` be smooth, preserve `σ` and `μ`, commute with the
action, and stay in the chart. Then near every `z₀ ∈ μ_α⁻¹ U` there are an open set
`V ∋ μ_α z₀` and a smooth `k = ∇F` on `V` such that `Φ x = exp (k (μ_α (chart x))) • x` at the
points `x` of the chart with `μ_α (chart x) ∈ V`. -/
theorem exists_hasFDerivAt_eq_smul_of_weightChart {α : Fin n → StrongDual ℝ E}
    (hα : Function.Surjective (LinearMap.pi fun j ↦ (α j : E →ₗ[ℝ] ℝ))) {c₀ : StrongDual ℝ E}
    (hrot : ∀ (ξ : E), ∀ y ∈ chart.source, mulInvariantExp (I := I) (G := G) ξ • y ∈ chart.source ∧
      chart (mulInvariantExp (I := I) (G := G) ξ • y) = weightRotation (fun k ↦ α k ξ) (chart y))
    (hμc : ∀ x ∈ chart.source,
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c₀ + weightMomentMap α (chart x))
    (hform : ∀ x ∈ chart.source, ∀ v w : TangentSpace I' x, SmoothBundleForm.eval₂ σ x v w =
      stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    {U : Set (StrongDual ℝ E)} (hU : IsOpen U)
    (hUt : weightMomentMap α ⁻¹' U ⊆ chart.target)
    (hB : ∀ y ∈ chart.source, weightMomentMap α (chart y) ∈ U → Φ y ∈ chart.source ∧
      ContMDiffAt I' I' ∞ Φ y ∧
      (∀ v w : TangentSpace I' y, SmoothBundleForm.eval₂ σ (Φ y)
        (mfderiv I' I' Φ y v) (mfderiv I' I' Φ y w) = SmoothBundleForm.eval₂ σ y v w) ∧
      (∀ g : G, Φ (g • y) = g • Φ y) ∧ μ (Φ y) = μ y)
    {z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz₀ : weightMomentMap α z₀ ∈ U) :
    ∃ (V : Set (StrongDual ℝ E)) (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), IsOpen V ∧
      weightMomentMap α z₀ ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ k V ∧ ContDiffOn ℝ ∞ F V ∧
      (∀ c ∈ V, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
      ∀ x ∈ chart.source, weightMomentMap α (chart x) ∈ V →
        Φ x = mulInvariantExp (I := I) (G := G) (k (weightMomentMap α (chart x))) • x := by
  -- `chart⁻¹` below is read as the inverse of the underlying partial equivalence, through
  -- `PartialDiffeomorph.symm_toPartialEquiv`, the form of `PartialEquiv.left_inv` and `right_inv`.
  replace hB (z) (hz : z ∈ weightMomentMap α ⁻¹' U) :=
    (⟨hUt hz, hB _ (chart.map_target (hUt hz)) (by rw [chart.right_inv (hUt hz)]; exact hz)⟩ :
      z ∈ chart.target ∧ _)
  -- Read in the chart, `Φ` is an automorphism of the weight model over `U`.
  have hcd : ContDiffOn ℝ ∞ ((chart ∘ Φ) ∘ chart.symm) (weightMomentMap α ⁻¹' U) := fun z hz ↦ by
    obtain ⟨hzt, hΦs, hcm, -⟩ := hB z hz
    exact (contMDiffAt_iff_contDiffAt.1 (((chart.contMDiffOn.contMDiffAt
      (chart.open_source.mem_nhds hΦs)).comp _ hcm).comp z
        (chart.symm.contMDiffOn.contMDiffAt (chart.open_target.mem_nhds hzt)))).contDiffWithinAt
  have hcrot (ξ : E) (z) (hz : z ∈ weightMomentMap α ⁻¹' U) :
      ((chart ∘ Φ) ∘ chart.symm) (weightRotation (fun k ↦ α k ξ) z) =
        weightRotation (fun k ↦ α k ξ) (((chart ∘ Φ) ∘ chart.symm) z) := by
    obtain ⟨hzt, hΦs, -, -, hg, -⟩ := hB z hz
    have hys := chart.map_target hzt
    have hRz : weightRotation (fun k ↦ α k ξ) z =
        chart (mulInvariantExp (I := I) (G := G) ξ • chart.toPartialEquiv.symm z) := by
      rw [(hrot ξ _ hys).2, chart.right_inv hzt]
    simp only [Function.comp_apply, PartialDiffeomorph.symm_toPartialEquiv]
    rw [hRz, chart.left_inv (hrot ξ _ hys).1, hg, (hrot ξ _ hΦs).2]
  have hcμ (z) (hz : z ∈ weightMomentMap α ⁻¹' U) :
      weightMomentMap α (((chart ∘ Φ) ∘ chart.symm) z) = weightMomentMap α z := by
    obtain ⟨hzt, hΦs, -, -, -, hμy⟩ := hB z hz
    have h' := hμc _ hΦs
    rw [hμy, hμc _ (chart.map_target hzt), chart.right_inv hzt] at h'
    simp only [Function.comp_apply, PartialDiffeomorph.symm_toPartialEquiv]
    exact (add_left_cancel h').symm
  obtain ⟨V, k, F, hV, h0V, hVU, hk, hF, hkF, hΦk⟩ :=
    exists_hasFDerivAt_eq_weightRotation_weightMomentMap hα hU hcd hcrot hcμ
      (fun z hz v w ↦ by
        obtain ⟨hzt, hΦs, hcm, hσy, -⟩ := hB z hz
        exact stdSymplecticForm_fderiv_comp_symm hform hzt hΦs (hcm.mdifferentiableAt (by simp))
          hσy v w) hz₀
  refine ⟨V, k, F, hV, h0V, hVU, hk, hF, hkF, fun x hx hxV ↦ ?_⟩
  -- `Φ` and `exp (k (μ_α (chart x)))` have the same image `chart (Φ x)` in the chart.
  obtain ⟨-, hΦs, -⟩ := hB (chart x) (hVU hxV)
  have key := hΦk (chart x) hxV
  simp only [Function.comp_apply, PartialDiffeomorph.symm_toPartialEquiv, chart.left_inv hx]
    at key hΦs
  have hR := hrot (k (weightMomentMap α (chart x))) x hx
  rw [← hR.2] at key
  exact chart.toPartialEquiv.injOn hΦs hR.1 key

variable [IsTopologicalGroup G] [CompactSpace G] [I'.Boundaryless] [T2Space M]
  [PreconnectedSpace M] [FaithfulSMul G M]

/-- **Equivariant symplectomorphisms preserving the moment map are moment twists by gradients near
the fixed points of a symplectic toric manifold.** Let a compact commutative Lie group `G` act
smoothly and effectively on a connected symplectic manifold `(M, σ)` without boundary, preserving
`σ`, with moment map `μ`, and with `dim M = 2 dim G`, and let `p` be a fixed point. Let `Φ` be
smooth near `p`, preserve `σ`, commute with the action and preserve the moment map near `p`, and
fix `p`. Then there are an open set `V ∋ μ p` of `𝔤*` and a smooth function `F` on `V` with
differential `dF_c = (b ↦ b (k c))` for a smooth `k : 𝔤* → 𝔤`, such that near `p`

`Φ x = exp (k (μ x)) • x`,

the moment twist by the gradient of `F`. -/
theorem exists_hasFDerivAt_eventually_eq_momentTwist_of_mem_fixedPoints
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) {p : M} (hp : p ∈ MulAction.fixedPoints G M)
    (hΦ : ∀ᶠ x in 𝓝 p, ContMDiffAt I' I' ∞ Φ x)
    (hΦσ : ∀ᶠ x in 𝓝 p, ∀ v w : TangentSpace I' x, SmoothBundleForm.eval₂ σ (Φ x)
      (mfderiv I' I' Φ x v) (mfderiv I' I' Φ x w) = SmoothBundleForm.eval₂ σ x v w)
    (hΦg : ∀ᶠ x in 𝓝 p, ∀ g : G, Φ (g • x) = g • Φ x)
    (hμΦ : ∀ᶠ x in 𝓝 p, μ (Φ x) = μ x) (hΦp : Φ p = p) :
    ∃ V : Set (StrongDual ℝ E), IsOpen V ∧
      (LinearMap.toContinuousLinearMap (μ p) : StrongDual ℝ E) ∈ V ∧
      ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ k V ∧
        ContDiffOn ℝ ∞ F V ∧
        (∀ c ∈ V, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
        ∀ᶠ x in 𝓝 p, Φ x = momentTwist I G μ k x := by
  obtain ⟨n, χ, α, chart, -, hχ, -, hpc, hcp, -, -, hequiv, hform, hgen, hμc⟩ :=
    h.exists_weightModelChart hσ hG (MulAction.mem_fixedPoints.1 hp)
  set c₀ : StrongDual ℝ E := LinearMap.toContinuousLinearMap (μ p)
  -- In the chart, `exp ξ` acts by the rotation by the angles `α_k(ξ)`, and `μ = c₀ + μ_α`.
  have hrot (ξ : GroupLieAlgebra I G) (y : M) (hy : y ∈ chart.source) :
      mulInvariantExp (I := I) ξ • y ∈ chart.source ∧ chart (mulInvariantExp (I := I) ξ • y) =
        weightRotation (fun k ↦ α k ξ) (chart y) := by
    refine ⟨(hequiv _ y hy).1, (hequiv _ y hy).2.trans ?_⟩
    simp only [hχ, weightRotation_arg_circleExp]
  have hμc' (x : M) (hx : x ∈ chart.source) :
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c₀ + weightMomentMap α (chart x) :=
    ContinuousLinearMap.ext fun ξ ↦ hμc x hx ξ
  -- Near `p` the hypotheses on `Φ` hold and `Φ` stays in the chart; so they hold at `chart⁻¹ z`
  -- for `z` in the preimage under `μ_α` of an open set `U ∋ 0`.
  have hgood : ∀ᶠ y in 𝓝 p, Φ y ∈ chart.source ∧ ContMDiffAt I' I' ∞ Φ y ∧
      (∀ v w : TangentSpace I' y, SmoothBundleForm.eval₂ σ (Φ y)
        (mfderiv I' I' Φ y v) (mfderiv I' I' Φ y w) = SmoothBundleForm.eval₂ σ y v w) ∧
      (∀ g : G, Φ (g • y) = g • Φ y) ∧ μ (Φ y) = μ y := by
    filter_upwards [hΦ.self_of_nhds.continuousAt.preimage_mem_nhds
      (hΦp ▸ chart.open_source.mem_nhds hpc), hΦ, hΦσ, hΦg, hμΦ] with y h1 h2 h3 h4 h5
      using ⟨h1, h2, h3, h4, h5⟩
  have h0t : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ chart.target :=
    hcp ▸ chart.map_source hpc
  have h0 : chart.symm 0 = p := hcp ▸ chart.left_inv hpc
  -- The weights `α` span `𝔤*`: `ξ ↦ (α_k(ξ))_k` maps `𝔤` onto `ℝⁿ`.
  have hα := (bijective_pi_of_mfderiv_eq hgen hpc hdim).2
  obtain ⟨U, hU, hU0, hUN⟩ := exists_isOpen_preimage_weightMomentMap_subset (𝔱 := E)
    hα (inter_mem (chart.open_target.mem_nhds h0t)
      ((chart.symm.contMDiffOn.contMDiffAt (chart.open_target.mem_nhds h0t)).continuousAt
        |>.preimage_mem_nhds (h0 ▸ hgood)))
  obtain ⟨V, k, F, hV, h0V, -, hk, hF, hkF, hΦk⟩ :=
    exists_hasFDerivAt_eq_smul_of_weightChart (E := E) hα hrot hμc' hform hU
      (fun z hz ↦ (hUN hz).1) (fun y hy hyU ↦ by
        simpa only [Set.mem_preimage, Set.mem_ofPred_eq, PartialDiffeomorph.symm_toPartialEquiv,
          chart.left_inv hy] using (hUN hyU).2) (z₀ := 0) (by simpa using hU0)
  -- Translate from `μ_α = μ - c₀` back to `μ`.
  obtain ⟨hk', hF', hkF'⟩ :=
    contDiffOn_and_hasFDerivAt_comp_sub (mapsTo_preimage (fun c ↦ c - c₀) V) hk hF hkF
  refine ⟨(fun c ↦ c - c₀) ⁻¹' V, hV.preimage (continuous_id.sub continuous_const),
    by simpa using h0V, fun c ↦ k (c - c₀), fun c ↦ F (c - c₀), hk', hF', hkF', ?_⟩
  have hcont : ContinuousAt (fun x ↦ weightMomentMap α (chart x)) p :=
    (continuous_weightMomentMap α).continuousAt.comp
      (chart.contMDiffOn.contMDiffAt (chart.open_source.mem_nhds hpc)).continuousAt
  filter_upwards [chart.open_source.mem_nhds hpc, hcont.preimage_mem_nhds
    (hV.mem_nhds (by simpa [hcp] using h0V))] with x hx hxV
  rw [momentTwist_apply, hμc' x hx, add_sub_cancel_left]
  exact hΦk x hx hxV

end SmoothTwoForm.IsMomentMap

end TauCeti
