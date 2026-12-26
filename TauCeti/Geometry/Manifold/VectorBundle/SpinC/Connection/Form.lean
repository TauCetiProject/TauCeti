/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Orthogonal
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.SpinC
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.SpinC
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic

/-!
# The `Spinᶜ` connection form of a smooth `Spinᶜ` structure

Let `E → B` be a smooth Riemannian vector bundle of rank `n` over a manifold `B`, with smooth
orthonormal frame bundle `Fr(E)`, the principal bundle
`TauCeti.OrthonormalFrameBundle.Fiber ℝ F E ℝⁿ` with structure group the orthogonal group
`O(n) = unitary (ℝⁿ →L[ℝ] ℝⁿ)`. A `Spinᶜ` structure `s` on `E` (`TauCeti.SpinCStructure`) is a
principal `Spinᶜ(n)`-bundle `P` with a map to the orthonormal frames of `E`, equivariant along the
rotation part `[s, z] ↦ π(s)` of `Spinᶜ(n)`.

**Smoothness of the frame map.** The frame of a point `p` of `P` over `b` is a point of the fibre
of `Fr(E)` over `b` (`TauCeti.OrthonormalFrameLift.frameFiber`), for any lift of the orthonormal
frame bundle. On charted total spaces this map is `C^k`, for `k ≤ ∞`, exactly when, for every
vector `v` of `ℝⁿ`, the map `p ↦ (frame of p) v` into the total space of `E` is `C^k`
(`TauCeti.OrthonormalFrameLift.contMDiff_fiberwiseMap_frameFiber_iff`, in
`TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame`). A *smooth* `Spinᶜ`
structure is one whose principal bundle `P` is a smooth principal bundle and whose frame map is
smooth in this sense. For a `Spinᶜ` structure the frame map is equivariant along
`Spinᶜ(n) → SO(n) ⊆ O(n)` (`TauCeti.SpinCStructure.frameFiber_op_smul`).

**The map to `Fr(E) ×_B Q`.** With the determinant circle bundle `Q = P ×_det U(1)`
(`TauCeti.PrincipalBundle.spinCDetCircleBundle`), the map `p ↦ (frame of p, [p, 1])`
(`TauCeti.PrincipalBundle.spinCToProdDetCircle`) is smooth exactly when the frame map is
(`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_spinCToProdDetCircle_iff`), and it is
equivariant along the smooth homomorphism `[s, z] ↦ (π(s), z²) : Spinᶜ(n) → O(n) × U(1)`
(`TauCeti.PrincipalBundle.fiberwiseMap_spinCToProdDetCircle_op_smul`, for a map equivariant along
any homomorphism to the structure group), whose differential at the identity is the isomorphism
`e : spinᶜ(n) ≃ o(n) × u(1)`
(`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetGroupLieAlgebraEquiv`); it sends the central
circle `[1, z]` to `(1, z²)` (`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetSmooth_ofCircle`).

**The `Spinᶜ` connection form.** A connection form `A` on `Fr(E)`, for instance the connection
form of a metric connection on `E`, and a connection form `A'` on `Q`, a unitary connection on
the determinant line, therefore lift to the **`Spinᶜ` connection form**

`ω = e⁻¹ ∘ f^* (A, A')`

on `P` (`TauCeti.SpinCStructure.connectionForm`). It is the `Spinᶜ` connection form
`TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm` of an abstract principal bundle along a
given map, instantiated at the orthogonal group, the orthonormal frame bundle of `E` (the bundle on
which the Levi-Civita connection of a Riemannian manifold is a connection form) and the map built
from the `Spinᶜ` structure itself. Hence it is a connection form
(`TauCeti.SpinCStructure.isConnectionForm_connectionForm`), and changing `A'` to `A' + π_Q^* a`
changes `ω` by `a / 2` in the central direction
(`TauCeti.SpinCStructure.connectionForm_add_mpullback_proj`), the factor being the inverse of the
derivative `2` of `z ↦ z²`. The rotation and determinant parts of its curvature, under `e`, are
the pullbacks of the curvatures of `A` and of `A'`
(`TauCeti.SpinCStructure.mapCoeff_fst_comp_gaugeCurvature_connectionForm` and
`TauCeti.SpinCStructure.mapCoeff_snd_comp_gaugeCurvature_connectionForm`).

## Main definitions

* `TauCeti.SpinCStructure.connectionForm`: the `Spinᶜ` connection form of a smooth `Spinᶜ`
  structure, an `O(n)`-connection on the frame bundle and a `U(1)`-connection on the determinant
  circle bundle.

## Main results

* `TauCeti.SpinCStructure.frameFiber_op_smul`: equivariance of the frame map along
  `Spinᶜ(n) → SO(n) ⊆ O(n)`.
* `TauCeti.SpinCStructure.mpullback_fiberwiseMap_frameFiber_eq_mpullback_mpullback`: pulling a form
  back along the frame map is pulling it back along the first projection of `Fr(E) ×_B Q` and then
  along the map to `Fr(E) ×_B Q`.
* `TauCeti.SpinCStructure.isConnectionForm_connectionForm`: the `Spinᶜ` connection form is a
  connection form.
* `TauCeti.SpinCStructure.connectionForm_add_mpullback_proj`: the `½` law for changing the
  connection on the determinant line.
* `TauCeti.SpinCStructure.mapCoeff_fst_comp_gaugeCurvature_connectionForm`,
  `TauCeti.SpinCStructure.mapCoeff_snd_comp_gaugeCurvature_connectionForm`: the rotation and
  determinant parts of the curvature of the `Spinᶜ` connection form.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  {n : ℕ}

/-! ### `Spinᶜ` structures -/

namespace SpinCStructure

variable [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- **Equivariance of the frame map of a `Spinᶜ` structure**: the frame of `p • g` is the frame of
`p` acted on by the rotation part of `g`, included in `O(n)`. The rotation part
`Spinᶜ(n) → SO(n) ⊆ O(n)` is written as a monoid homomorphism, the form in which equivariance along
a homomorphism is stated for maps of principal bundles. -/
theorem frameFiber_op_smul (s : SpinCStructure F E n) (b : B) (p : s.P b)
    (g : spinCGroup (realCliffordForm n 0) hQ) :
    s.frameFiber b (op g • p) =
      op (((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom g) • s.frameFiber b p :=
  OrthonormalFrameLift.frameFiber_op_smul s
    (fun g _ ↦ coe_realCliffordSpecialOrthogonalToOrthogonal_realToSpecialOrthogonalRange_apply
      n hQ g _) b p g

/-! ### The `Spinᶜ` connection form -/

section Connection

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [IsManifold IB ∞ B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]

section Form

variable (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      (F' := EuclideanOrthogonal(n)) s.frameFiber))

/-- **Pullback along the frame map factors through `Fr(E) ×_B Q`.** For a form `θ` on the
orthonormal frame bundle, the pullback of `θ` along the frame map of `s` is the pullback
`f^* pr₁^* θ` along `f : p ↦ (frame of p, [p, 1])` into `Fr(E) ×_B Q`, where `Q` is the determinant
circle bundle. -/
theorem mpullback_fiberwiseMap_frameFiber_eq_mpullback_mpullback {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}
    (θ : SmoothForm (IB.prod IO(n))
      (ManifoldTotalSpace EuclideanOrthogonal(n)
        (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) G k) :
    SmoothForm.mpullback _ hs θ =
      SmoothForm.mpullback _
        ((contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs)
        (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_fst θ) := by
  rw [SmoothForm.mpullback_mpullback]
  refine SmoothForm.mpullback_congr _ _ ?_ _
  rw [← ManifoldTotalSpace.fiberwiseMap_comp]
  exact congrArg fiberwiseMap (funext fun b ↦ funext fun p ↦
    (fst_spinCToProdDetCircle n hQ s.frameFiber b p).symm)

/-- The **`Spinᶜ` connection form** of a smooth `Spinᶜ` structure `s`, of a connection form `A` on
the orthonormal frame bundle `Fr(E)` and of a connection form `A'` on the determinant circle bundle
`Q` of `s`: the `Spinᶜ` connection form `e⁻¹ ∘ f^* (A, A')`
(`TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm`) along `f : p ↦ (frame of p, [p, 1])` into
`Fr(E) ×_B Q`, through the isomorphism `e : spinᶜ(n) ≃ o(n) × u(1)`, the differential at the
identity of `[s, z] ↦ (π(s), z²)`. Here `hs` is the smoothness of the frame map of `s`. For `A` the
Levi-Civita connection form of `E = TB` this is the `Spinᶜ` connection of `A'`. -/
def connectionForm
    (A : SmoothForm (IB.prod IO(n))
      (ManifoldTotalSpace EuclideanOrthogonal(n)
        (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)
    (A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle (spinCDetCircleBundle n hQ s.P))
      (EuclideanSpace ℝ (Fin 1)) 1) :
    SmoothForm (IB.prod IC(n)) (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) s.P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1 :=
  FiberProd.spinCConnectionForm (realToOrthogonalProdDetSmooth n hQ)
    (isLocalDiffeomorph_realToOrthogonalProdDetSmooth n hQ 1)
    ((contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs) A A'

variable
  (A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) s.P))
    (EuclideanSpace ℝ (Fin 1)) 1)

theorem connectionForm_def :
    s.connectionForm hs A A' =
      FiberProd.spinCConnectionForm (realToOrthogonalProdDetSmooth n hQ)
        (isLocalDiffeomorph_realToOrthogonalProdDetSmooth n hQ 1)
        ((contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs) A A' :=
  (rfl)

/-- **The `Spinᶜ` connection form is a lift.** The `Spinᶜ` connection form of `A` and `A'` is the
lift `e⁻¹ ∘ f^* (pr₁^* A, pr₂^* A')` of the pair along `f : p ↦ (frame of p, [p, 1])`, through the
isomorphism `e : spinᶜ(n) ≃ o(n) × u(1)`. -/
theorem connectionForm_eq_liftForm :
    s.connectionForm hs A A' =
      FiberProd.liftForm ((contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs)
        (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ) A A' :=
  (connectionForm_def s hs A A').trans ((FiberProd.spinCConnectionForm_def _ _ _ A A').trans
    (by rw [realToOrthogonalProdDetGroupLieAlgebraEquiv_def]))

/-- **The `Spinᶜ` connection form is a connection form**, for connection forms `A` on the
orthonormal frame bundle and `A'` on the determinant circle bundle. -/
theorem isConnectionForm_connectionForm (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    IsConnectionForm (s.connectionForm hs A A') := by
  refine IsConnectionForm.spinCConnectionForm _ _ hA hA' _ fun g x ↦ ?_
  rw [realToOrthogonalProdDetSmooth_apply]
  exact fiberwiseMap_spinCToProdDetCircle_op_smul n hQ
    (ψ := ((realCliffordSpecialOrthogonalToOrthogonal n).comp
      (realToSpecialOrthogonalRange n hQ)).toMonoidHom) s.frameFiber_op_smul g x

/-- **Changing the connection on the determinant line changes the `Spinᶜ` connection by half.**
Replacing the circle connection `A'` by `A' + π_Q^* a` adds to the `Spinᶜ` connection form half of
the pullback `π_P^* a`, read in the central direction through the differential `ι_*` of the
central circle `ι z = [1, z]`:

`ω_(A' + a) = ω_(A') + (1 / 2) ι_* (π_P^* a)`.

The factor `1 / 2` is the inverse of the derivative `2` of the determinant `z ↦ z²` on the central
circle (`CliffordAlgebra.spinCGroup.groupLieAlgebraEquivOfIsLocalDiffeomorphAt_symm_zero_prod`). -/
theorem connectionForm_add_mpullback_proj (a : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1) :
    s.connectionForm hs A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) a) =
      s.connectionForm hs A A' +
        SmoothForm.mapCoeff
          ((2 : ℝ)⁻¹ • (spinCGroup.ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1)
            IC(n))
          (SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ _ s.P IB _) a) :=
  FiberProd.spinCConnectionForm_add_mpullback_proj _ _ _ A A'
    (realToOrthogonalProdDetSmooth_ofCircle n hQ)
    (fun x ↦ by
      simp only [ManifoldTotalSpace.proj, ManifoldTotalSpace.homeomorph_symm_fiberwiseMap]) a

/-! ### The curvature of the `Spinᶜ` connection form -/

variable
  {βK : realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
    realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      realSpinLieModel n × EuclideanSpace ℝ (Fin 1)}
  {β : OrthogonalLieAlgebra(n) →L[ℝ] OrthogonalLieAlgebra(n) →L[ℝ] OrthogonalLieAlgebra(n)}
  {β' : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}

/-- **The rotation part of the curvature of the `Spinᶜ` connection form.** The `o(n)`-component,
under `e : spinᶜ(n) ≃ o(n) × u(1)`, of the curvature of the `Spinᶜ` connection form of `A` and
`A'` is the pullback `f^* pr₁^* F_A` of the curvature of `A` along `f : p ↦ (frame of p, [p, 1])`.
Here `βK` and `β` are the brackets of `spinᶜ(n)` and `o(n)`, read on the model spaces. -/
theorem mapCoeff_fst_comp_gaugeCurvature_connectionForm
    (hβK : ∀ a b : GroupLieAlgebra IC(n) (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ : ∀ a b : OrthogonalLieAlgebra(n), β a b = ⁅a, b⁆) :
    SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        ((ContinuousLinearMap.fst ℝ _ _).comp
          (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ).toContinuousLinearMap)
        (gaugeCurvature βK (s.connectionForm hs A A')) =
      SmoothForm.mpullback _
        ((contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs)
        (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_fst (gaugeCurvature β A)) := by
  rw [connectionForm_def, realToOrthogonalProdDetGroupLieAlgebraEquiv_def]
  exact FiberProd.mapCoeff_fst_comp_gaugeCurvature_spinCConnectionForm _ _ _ A A' hβK hβ

/-- **The determinant part of the curvature of the `Spinᶜ` connection form.** The
`u(1)`-component, under `e : spinᶜ(n) ≃ o(n) × u(1)`, of the curvature of the `Spinᶜ` connection
form of `A` and `A'` is the pullback `f^* pr₂^* F_A'` of the curvature of `A'` along
`f : p ↦ (frame of p, [p, 1])`. Here `βK` and `β'` are the brackets of `spinᶜ(n)` and `u(1)`, read
on the model spaces. -/
theorem mapCoeff_snd_comp_gaugeCurvature_connectionForm
    (hβK : ∀ a b : GroupLieAlgebra IC(n) (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β' a b = ⁅a, b⁆) :
    SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        (G := EuclideanSpace ℝ (Fin 1))
        ((ContinuousLinearMap.snd ℝ _ _).comp
          (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ).toContinuousLinearMap)
        (gaugeCurvature βK (s.connectionForm hs A A')) =
      SmoothForm.mpullback _
        ((contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs)
        (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_snd (gaugeCurvature β' A')) := by
  rw [connectionForm_def, realToOrthogonalProdDetGroupLieAlgebraEquiv_def]
  exact FiberProd.mapCoeff_snd_comp_gaugeCurvature_spinCConnectionForm _ _ _ A A' hβK hβ'

end Form

end Connection

end SpinCStructure

end TauCeti
