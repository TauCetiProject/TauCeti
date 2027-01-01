/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Determinant
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Form
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Gauge
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor

/-!
# Changing the determinant connection of a `Spinᶜ` structure

Let `s` be a smooth `Spinᶜ` structure on a Riemannian vector bundle `E → B` of rank `n`, with
principal `Spinᶜ(n)`-bundle `P` and determinant circle bundle `Q`. A connection form `A` on the
orthonormal frames of `E` and a connection form `A'` on `Q` give the `Spinᶜ` connection form
`ω(A, A')` on `P` (`TauCeti.SpinCStructure.connectionForm`), and with it a covariant derivative
`∇^(A')` on every bundle `P ×_{Spinᶜ(n)} V` associated with a representation `V`
(`TauCeti.AssociatedBundle.covariantDerivative`); this is how the `Spinᶜ` connection of a
connection on the determinant line acts on spinors. This file computes how `∇^(A')` changes when
the circle connection `A'` is translated by a one-form `a` on `B` with values in the Lie algebra
`u(1)` of the circle, pulled back to `Q`.

**The weight formula.** Write `z_a(v) ∈ i ℝ` for the complex number the tangent vector `a(v)` of the
circle at `1` represents, its image under the differential of `Circle → ℂ`. If the central circle
`z ↦ [1, z]` of `Spinᶜ(n)` acts on `V` with weight `k`, then

`∇^(A' + a)_v σ = ∇^(A')_v σ + (k z_a(v) / 2) σ(x)`

(`TauCeti.SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply`). The factor
`1 / 2` comes from the `Spinᶜ` connection form, which changes by half of `a` in the central
direction because the determinant `[g, z] ↦ z²` doubles the central circle
(`TauCeti.SpinCStructure.connectionForm_add_mpullback_proj`). It is not put in by hand.

**Half-spinors and the determinant line.** The central circle acts on the half-spinors with weight
one and on the determinant model with weight two. So translating the circle connection by `a`
changes the `Spinᶜ` connection on the half-spinor bundles `W^ε` by `z_a / 2`, by
`SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_halfSpinorBundle`
and the connection it induces on the determinant line `L` of `s` by `z_a` itself, by
`SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_determinantLine`.
This is the law `∇_(A + a) = ∇_A + (a / 2) Id` of the `Spinᶜ` connection on spinors, for the
translate `a` of the connection that the `Spinᶜ` connection induces on `L`.

**Real one-forms and gauge covariance.** For a real one-form `θ` on `B`, write `i θ` for the
`u(1)`-valued one-form `θ ξ`, where `ξ` is the generator of `t ↦ exp (i t)`. Translating the circle
connection by `i θ` changes the `Spinᶜ` connection on the half-spinor bundles by `i θ / 2`
(`covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle`),
as translating the `Spinᶜ` connection form by the central lift of `θ` does. For a smooth
`u : B → U(1)` with `u⁻¹ du = i λ_u`, the central gauge covariance of
`TauCeti.Geometry.Manifold.VectorBundle.SpinC.Gauge` therefore holds for the circle connection:
translating `A'` by `-2 u⁻¹ du = i (-2 λ_u)` intertwines multiplication by `u` on half-spinors,

`∇^(A' - 2 u⁻¹ du)_v (u ψ) = u(x) ∇^(A')_v ψ`

(`SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_circleLogDeriv_smul`).

**Hermitian.** The half-spin representation is unitary, so the `Spinᶜ` connection on the
half-spinor bundles is compatible with their Hermitian metric,
`d⟪ψ, φ⟫ v = ⟪∇_v ψ, φ⟫ + ⟪ψ, ∇_v φ⟫`
(`TauCeti.SpinCStructure.mvfderiv_inner_eq_halfSpinorBundle`).

## Main results

* `TauCeti.SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply`: on a
  representation of central weight `k`, translating the circle connection by `a` changes the
  induced covariant derivative by `k z_a / 2`.
* `SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_halfSpinorBundle`:
  the `Spinᶜ` connection on the half-spinors changes by `z_a / 2`.
* `SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_determinantLine`:
  the connection induced on the determinant line changes by `z_a`.
* `covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle`:
  translating the circle connection by `i θ` changes the `Spinᶜ` connection on the half-spinors by
  `i θ / 2`.
* `covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_eq_addOneForm`: the same law as
  an equation of connections, `∇^(A' + i θ) = ∇^(A') + (θ / 2) ⊗ J`, for `J` multiplication by `i`.
* `SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_circleLogDeriv_smul`: gauge
  covariance `∇^(A' - 2 u⁻¹ du) (u ψ) = u ∇^(A') ψ` on the half-spinors.
* `TauCeti.SpinCStructure.mvfderiv_inner_eq_halfSpinorBundle`: the `Spinᶜ` connection on the
  half-spinor bundles is Hermitian.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants and the Van de Ven conjecture*, 1995, §1.
-/

public section

noncomputable section

open Bundle Manifold CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hpos(" n ")" =>
  QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]

/-! ### Representations of central weight `k` -/

section Weight

variable {n : ℕ} [NeZero n]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hpos(n)) s.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0) hpos(n)) (F' := EuclideanOrthogonal(n))
      s.frameFiber))
  (A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n hpos(n) s.P)) (EuclideanSpace ℝ (Fin 1)) 1)

/-- **Changing the circle connection on a representation of central weight `k`.** Let the central
circle of `Spinᶜ(n)` act on `V` with weight `k`, `[1, z] • w = z ^ k • w`. Translating the
connection form `A'` on the determinant circle bundle by the pullback of a `u(1)`-valued one-form
`a` changes the covariant derivative induced on `P ×_{Spinᶜ(n)} V` by the `Spinᶜ` connection form by
`k / 2` times the imaginary number `z_a(v)` that `a(v)` represents in `ℂ`:

`∇^(A' + a)_v σ = ∇^(A')_v σ + (k z_a(v) / 2) σ(x)`. -/
theorem covariantDerivative_connectionForm_add_mpullback_proj_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℝ V] [DistribMulAction (spinCGroup (realCliffordForm n 0) hpos(n)) V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hpos(n)) ℝ V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hpos(n)) ℂ V]
    [ContinuousSMul (spinCGroup (realCliffordForm n 0) hpos(n)) V]
    [ContMDiffSMul IC(n) 𝓘(ℝ, V) 1 (spinCGroup (realCliffordForm n 0) hpos(n)) V] (k : ℤ)
    (hk : ∀ (z : Circle) (w : V), ofCircle _ hpos(n) z • w = ((z : ℂ) ^ k) • w)
    (a : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1)
    (σ : ∀ y, AssociatedBundle (spinCGroup (realCliffordForm n 0) hpos(n)) s.P V y) {x : B}
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (s.connectionForm hs A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) a))
        σ x v =
      AssociatedBundle.covariantDerivative (s.connectionForm hs A A') σ x v +
        ((k : ℂ) / 2 * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 (a.val x ![v])) • σ x := by
  -- The coefficient map of `connectionForm_add_mpullback_proj`, read between the model spaces.
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] realSpinLieModel n × EuclideanSpace ℝ (Fin 1) :=
    (2 : ℝ)⁻¹ • (ofCircle (realCliffordForm n 0) hpos(n)).groupLieAlgebraMap (𝓡 1) IC(n)
  have h : s.connectionForm hs A
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) a) =
      s.connectionForm hs A A' + SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_proj ∞ _ s.P IB _) (SmoothForm.mapCoeff L a) := by
    rw [SmoothForm.mpullback_mapCoeff]
    exact connectionForm_add_mpullback_proj s hs A A' a
  rw [h]
  refine AssociatedBundle.covariantDerivative_add_mpullback_proj_apply _ _ σ v fun w ↦ ?_
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  generalize (a : RoughForm IB B (EuclideanSpace ℝ (Fin 1)) 1) x ![v] = ξ
  -- `L` sends `ξ` to `ι_* ξ / 2`, which acts with the weight `k` of the representation. The value
  -- `ξ` of `a` is a tangent vector of the circle only up to unfolding, so the computation is done
  -- for a tangent vector of the circle and then applied.
  have key : ∀ η : GroupLieAlgebra (𝓡 1) Circle,
      fundamentalLinearMap IC(n) _ V (((2 : ℝ)⁻¹ •
        (ofCircle (realCliffordForm n 0) hpos(n)).groupLieAlgebraMap (𝓡 1) IC(n)) η) w =
        ((k : ℂ) / 2 * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 η) • w := by
    intro η
    have hc : ((2⁻¹ : ℝ) : ℂ) * ((k : ℂ) * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 η) =
        (k : ℂ) / 2 * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 η := by
      push_cast
      ring
    rw [_root_.smul_apply, map_smul, LinearMap.smul_apply, MonoidHom.groupLieAlgebraMap_apply,
      fundamentalLinearMap_mfderiv_ofCircle n _ k hk, ← smul_assoc, Complex.real_smul, hc]
  exact key ξ

end Weight

/-! ### The determinant line -/

section DeterminantLine

variable {n : ℕ} [NeZero n]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hpos(n)) s.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0) hpos(n)) (F' := EuclideanOrthogonal(n))
      s.frameFiber))
  (A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n hpos(n) s.P)) (EuclideanSpace ℝ (Fin 1)) 1)

/-- **The connection on the determinant line changes by `a`.** Translating the circle connection
`A'` by the pullback of a `u(1)`-valued one-form `a` changes the covariant derivative that the
`Spinᶜ` connection form induces on the determinant line `L` of `s` by the imaginary number `z_a(v)`
that `a(v)` represents: `∇^(A' + a)_v λ = ∇^(A')_v λ + z_a(v) λ(x)`. The central circle acts on `L`
with weight two, which cancels the factor `1 / 2` of the `Spinᶜ` connection form. -/
theorem covariantDerivative_connectionForm_add_mpullback_proj_apply_determinantLine
    (a : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1) (σ : ∀ y, s.determinantLine y) {x : B}
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (s.connectionForm hs A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) a))
        σ x v =
      AssociatedBundle.covariantDerivative (s.connectionForm hs A A') σ x v +
        mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 (a.val x ![v]) • σ x := by
  rw [covariantDerivative_connectionForm_add_mpullback_proj_apply s hs A A' 2
    (fun z w ↦ by rw [DeterminantModel.ofCircle_smul, zpow_ofNat]) a σ v, Int.cast_ofNat,
    div_self two_ne_zero, one_mul]

end DeterminantLine

/-! ### The half-spinor bundles -/

section HalfSpinor

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Module.finrank ℝ F)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}
  (s : SpinCStructure F E 4)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm 4 0) hpos(4)) s.P IB IC(4)]
  (hs : ContMDiff (IB.prod IC(4)) (IB.prod IO(4)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm 4 0) hpos(4)) (F' := EuclideanOrthogonal(4))
      s.frameFiber))
  (A : SmoothForm (IB.prod IO(4))
    (ManifoldTotalSpace EuclideanOrthogonal(4)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin 4)))) OrthogonalLieAlgebra(4) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos(4) s.P)) (EuclideanSpace ℝ (Fin 1)) 1)

/-- **The `Spinᶜ` connection on the half-spinors changes by half.** Translating the circle
connection `A'` by the pullback of a `u(1)`-valued one-form `a`, which changes the connection on the
determinant line by `z_a`, as in
`SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_determinantLine`
changes the `Spinᶜ` connection on the half-spinor bundle `W^ε` by half of it:

`∇^(A' + a)_v ψ = ∇^(A')_v ψ + (z_a(v) / 2) ψ(x)`. -/
theorem covariantDerivative_connectionForm_add_mpullback_proj_apply_halfSpinorBundle
    (a : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1)
    (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y) {x : B} (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (s.connectionForm hs A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) a))
        ψ x v =
      AssociatedBundle.covariantDerivative (s.connectionForm hs A A') ψ x v +
        (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 (a.val x ![v]) / 2) • ψ x := by
  rw [covariantDerivative_connectionForm_add_mpullback_proj_apply s hs A A' 1
    (fun z w ↦ by rw [Orientation.HalfSpinModel.ofCircle_smul, zpow_one]) a ψ v, Int.cast_one,
    one_div_mul_eq_div]

/-- **The `Spinᶜ` connection on the half-spinors is Hermitian.** For connection forms `A` on the
orthonormal frames of `E` and `A'` on the determinant circle bundle, the `Spinᶜ` connection on the
half-spinor bundle `W^ε` is compatible with its Hermitian metric: for sections `ψ` and `φ`
differentiable at `x`,

`d⟪ψ, φ⟫ v = ⟪∇_v ψ, φ⟫ + ⟪ψ, ∇_v φ⟫`. -/
theorem mvfderiv_inner_eq_halfSpinorBundle (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    {ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x)
    (hφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (φ y)) x)
    (v : TangentSpace IB x) :
    mvfderiv IB (fun y ↦ ⟪ψ y, φ y⟫_ℂ) x v =
      ⟪AssociatedBundle.covariantDerivative (s.connectionForm hs A A') ψ x v, φ x⟫_ℂ +
        ⟪ψ x, AssociatedBundle.covariantDerivative (s.connectionForm hs A A') φ x v⟫_ℂ :=
  AssociatedBundle.mvfderiv_inner_eq (s.isConnectionForm_connectionForm hs A A' hA hA') hψ hφ v

/-- **The `Spinᶜ` connection on the half-spinors changes by `i θ / 2`.** For a real one-form `θ`
on `B`, translating the circle connection `A'` by the pullback of the `u(1)`-valued one-form
`i θ = θ ξ`, `ξ` the generator of `t ↦ exp (i t)`, which changes the connection on the determinant
line by `i θ`, changes the `Spinᶜ` connection on the half-spinor bundle `W^ε` by half of it:
`∇^(A' + i θ)_v ψ = ∇^(A')_v ψ + (i θ(v) / 2) ψ(x)`. -/
theorem covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle
    (θ : SmoothForm IB B ℝ 1) (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y) {x : B}
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (s.connectionForm hs A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra θ))) ψ x v =
      AssociatedBundle.covariantDerivative (s.connectionForm hs A A') ψ x v +
        ((θ.val x ![v] : ℂ) / 2 * Complex.I) • ψ x := by
  rw [covariantDerivative_connectionForm_add_mpullback_proj_apply_halfSpinorBundle]
  congr 2
  -- Read in `ℂ`, the value `θ(v) ξ` of `i θ` is `θ(v) i`.
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, mvfderiv_coe_realToCircleLieAlgebra]
  ring

open CovariantDerivative in
/-- **The `Spinᶜ` connection on the half-spinors is twisted by `(θ / 2) ⊗ J`.** Translating the
circle connection `A'` by the pullback of `i θ`, for a real one-form `θ` on `B`, twists the `Spinᶜ`
connection on the half-spinor bundle `W^ε` by the scalar one-form `θ / 2`, acting through the
multiplication `J` by `i`: `∇^(A' + i θ) = ∇^(A') + (θ / 2) ⊗ J`. -/
theorem covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_eq_addOneForm
    (θ : SmoothForm IB B ℝ 1)
    {J : Π x, s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ ε x}
    (hJ : ∀ x ψ, J x ψ = Complex.I • ψ) :
    AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε) (s.connectionForm hs A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra θ))) =
      (AssociatedBundle.covariantDerivative (s.connectionForm hs A A')).addOneForm
        (smulRightOneForm ((2 : ℝ)⁻¹ • θ) J) := by
  ext ψ x v
  rw [covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle,
    addOneForm_smulRightOneForm_apply]
  simp [hJ, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, div_eq_inv_mul]

/-- **Gauge covariance of the `Spinᶜ` connection on the half-spinors.** For a smooth map
`u : B → U(1)`, with `u⁻¹ du = i λ_u`, translating the circle connection `A'` by the pullback of
`-2 u⁻¹ du = i (-2 λ_u)`, which changes the connection on the determinant line by `-2 u⁻¹ du`,
intertwines multiplication by `u` on sections of the half-spinor bundle `W^ε`:
`∇^(A' - 2 u⁻¹ du)_v (u ψ) = u(x) ∇^(A')_v ψ` for a section `ψ` differentiable at `x`. -/
theorem covariantDerivative_connectionForm_add_mpullback_proj_circleLogDeriv_smul
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (s.connectionForm hs A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra ((-2 : ℝ) • u.circleLogDeriv))))
        (fun y ↦ (u y : ℂ) • ψ y) x v =
      (u x : ℂ) • AssociatedBundle.covariantDerivative (s.connectionForm hs A A') ψ x v := by
  -- Translating the `Spinᶜ` connection form by the central lift of `-2 λ_u` intertwines `u`
  -- (`covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul`), and it
  -- changes the connection on half-spinors by the same `-i λ_u` as translating `A'` by
  -- `i (-2 λ_u)`.
  have hk : ∀ (z : Circle) (w : o.HalfSpinModel hQ b ρ hρ ε),
      ofCircle _ hpos(4) z • w = ((z : ℂ) ^ (1 : ℤ)) • w := fun z w ↦ by
    rw [Orientation.HalfSpinModel.ofCircle_smul, zpow_one]
  have h := covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul 1 hk
    (s.isConnectionForm_connectionForm hs A A' hA hA') u hψ v
  rw [AssociatedBundle.covariantDerivative_add_mpullback_proj_apply _ _ _ v
    (fundamentalLinearMap_realDetLiftForm_apply 4 hpos(4) 1 hk _ x ![v])] at h
  simp only [zpow_one] at h
  rw [covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle, ← h]
  congr 2
  push_cast
  ring

end HalfSpinor

end TauCeti.SpinCStructure
