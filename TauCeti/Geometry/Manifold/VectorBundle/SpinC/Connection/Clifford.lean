/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Principal
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Equivariant
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.Connection.Associated
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Form

/-!
# `Spinᶜ` connections are compatible with the frame connection and Clifford multiplication

Let `E → B` be a smooth Riemannian vector bundle of rank `n`, with orthonormal frame bundle
`Fr(E)` and structure group `O(n)`, and let `s` be a smooth `Spinᶜ` structure on `E`, a principal
`Spinᶜ(n)`-bundle `P` with a smooth frame map `P → Fr(E)` equivariant along the rotation part
`π : Spinᶜ(n) → SO(n) ⊆ O(n)`. A connection form `A` on `Fr(E)` and a connection form `A'` on the
determinant circle bundle give the `Spinᶜ` connection form `ω` on `P`
(`TauCeti.SpinCStructure.connectionForm`).

**The rotation part of `ω`.** Reading `ω` through the differential `dπ` of the rotation part
gives the pullback of `A` along the frame map
(`TauCeti.SpinCStructure.mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm`): `ω` and
`A` are related by the frame map, whatever `A'` is.

**Vectors.** Consequently, for every representation `W` of `O(n)`, on which `Spinᶜ(n)` acts
through `π`, the frame map identifies `P ×_{Spinᶜ(n)} W` with `Fr(E) ×_{O(n)} W`, and the covariant
derivatives induced by `ω` and by `A` agree under this identification
(`TauCeti.SpinCStructure.covariantDerivative_equivOfEquivariant_connectionForm`). For the defining
representation `W = ℝⁿ`, `Fr(E) ×_{O(n)} ℝⁿ` is `E` itself, and when `A` is the connection form of
a metric connection `∇` on `E`, for instance the Levi-Civita connection of a Riemannian manifold
with `E = TB`, the connection induced by `A` is `∇`. So, writing `Ψ_x : E x ≃ P ×_{Spinᶜ(n)} ℝⁿ`
for the composite identification, the connection that `ω` induces on vectors is `∇`:

`∇^ω_X (Ψ Y) = Ψ (∇_X Y)`

(`TauCeti.SpinCStructure.covariantDerivative_connectionForm_orthonormalFrameConnectionForm`).
The identification `Ψ` is smooth as a map of total spaces, since the frame map is
(`TauCeti.SpinCStructure.contMDiff_totalSpace_equivOfEquivariant_symm`).

**Clifford compatibility.** Let `β : ℝⁿ × S → S` be a `Spinᶜ(n)`-equivariant bilinear map, such as
Clifford multiplication of vectors on spinors, and `c(Y) ψ = β(Ψ Y, ψ)` the Clifford multiplication
it induces on `P ×_{Spinᶜ(n)} S`. Then the `Spinᶜ` connection on `P ×_{Spinᶜ(n)} S` satisfies the
Leibniz rule

`∇^ω_X (c(Y) ψ) = c(∇_X Y) ψ + c(Y) ∇^ω_X ψ`

(`TauCeti.SpinCStructure.covariantDerivative_bilinearMap_connectionForm`): the `Spinᶜ` connection is
compatible with Clifford multiplication and with the Levi-Civita connection. This holds for every
connection `A'` on the determinant line: the central circle of `Spinᶜ(n)`, through which `A'`
enters, acts trivially on vectors.

## Main results

* `TauCeti.SpinCStructure.mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm`: the
  rotation part of the `Spinᶜ` connection form is the pullback of the frame connection.
* `TauCeti.SpinCStructure.covariantDerivative_equivOfEquivariant_connectionForm`: the `Spinᶜ`
  connection and the frame connection induce the same covariant derivative on representations of
  `O(n)`.
* `TauCeti.SpinCStructure.contMDiff_totalSpace_equivOfEquivariant_symm`: the identification of
  `E` with `P ×_{Spinᶜ(n)} ℝⁿ` is smooth.
* `TauCeti.SpinCStructure.covariantDerivative_connectionForm_orthonormalFrameConnectionForm`: for
  the connection form of a metric connection `∇`, the `Spinᶜ` connection induces `∇` on vectors.
* `TauCeti.SpinCStructure.covariantDerivative_bilinearMap_connectionForm`: the `Spinᶜ` connection
  is compatible with Clifford multiplication.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, Theorem 4.14 and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti.SpinCStructure

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- The rotation part `π : Spinᶜ(n) → SO(n) ⊆ O(n)`, along which the frame map of a `Spinᶜ`
structure is equivariant. -/
local notation "rot(" n ")" =>
  ContinuousMonoidHom.toMonoidHom (ContinuousMonoidHom.comp
    (realCliffordSpecialOrthogonalToOrthogonal n) (realToSpecialOrthogonalRange n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))))

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [IsManifold IB ∞ B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      (F' := EuclideanOrthogonal(n)) s.frameFiber))
  (A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) s.P))
    (EuclideanSpace ℝ (Fin 1)) 1)

/-- **The rotation part of the `Spinᶜ` connection form is the frame connection.** The `Spinᶜ`
connection form `ω` of `A` and `A'`, read through the differential `dπ` of the rotation part
`π : Spinᶜ(n) → O(n)`, is the pullback of `A` along the frame map `f` of `s`:

`f^* A = dπ ∘ ω`.

So `ω` and `A` are related by `f` in the sense of
`TauCeti.AssociatedBundle.covariantDerivative_equivOfEquivariant`. -/
theorem mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm :
    SmoothForm.mpullback _ hs A =
      SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        (G := OrthogonalLieAlgebra(n)) (rot(n).groupLieAlgebraMap IC(n) IO(n))
        (s.connectionForm hs A A') := by
  have hf := (contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs
  -- The first component of `e ∘ ω` is the pullback of `A` along `f : p ↦ (frame of p, [p, 1])`
  -- followed by the first projection, which is the frame map.
  have h₁ : SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
      ((ContinuousLinearMap.fst ℝ _ _).comp
        (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ).toContinuousLinearMap)
      (s.connectionForm hs A A') =
        SmoothForm.mpullback _ hf
          (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_fst A) := by
    exact (congrArg _ (s.connectionForm_eq_liftForm hs A A')).trans
      (FiberProd.mapCoeff_fst_comp_liftForm hf _ A A')
  have h₂ : SmoothForm.mpullback _ hs A =
      SmoothForm.mpullback _ hf
        (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_fst A) := by
    rw [SmoothForm.mpullback_mpullback]
    refine SmoothForm.mpullback_congr _ _ ?_ _
    rw [← ManifoldTotalSpace.fiberwiseMap_comp]
    exact congrArg fiberwiseMap (funext fun b ↦ funext fun p ↦
      (fst_spinCToProdDetCircle n hQ s.frameFiber b p).symm)
  -- `dπ` is the first component of `e` (`rw [h₁]` fails: the coefficient map `pr₁ ∘ e` lands in
  -- `o(n)` read as a factor of the Lie algebra of `O(n) × U(1)`, which is the model space only up
  -- to unfolding).
  exact h₂.trans (h₁.symm.trans (congrArg (fun L ↦ SmoothForm.mapCoeff L
    (s.connectionForm hs A A')) (groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp
      n hQ).symm))

section Representation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [DistribMulAction (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) W]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ W]
  [ContinuousSMul (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) W]
  [ContMDiffSMul IC(n) 𝓘(ℝ, W) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) W]
  [DistribMulAction EuclideanOrthogonal(n) W] [SMulCommClass EuclideanOrthogonal(n) ℝ W]
  [ContinuousSMul EuclideanOrthogonal(n) W] [ContMDiffSMul IO(n) 𝓘(ℝ, W) 1 EuclideanOrthogonal(n) W]

/-- **The `Spinᶜ` connection induces the frame connection.** Let `W` be a representation of `O(n)`
on which `Spinᶜ(n)` acts through its rotation part `π`. The frame map `f` of `s` identifies
`P ×_{Spinᶜ(n)} W` with `Fr(E) ×_{O(n)} W`, `[p, w] ↦ [f p, w]`
(`TauCeti.AssociatedBundle.equivOfEquivariant`). For connection forms `A` on `Fr(E)` and `A'` on
the determinant circle bundle, with `Spinᶜ` connection form `ω`, and a section `σ` of
`P ×_{Spinᶜ(n)} W` differentiable at `x`,

`∇^A_X (f_* σ) = f_* (∇^ω_X σ)`. -/
theorem covariantDerivative_equivOfEquivariant_connectionForm
    (hW : ∀ (g : spinCGroup (realCliffordForm n 0) hQ) (w : W), g • w = rot(n) g • w)
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    {σ : ∀ y, AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) s.P W y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, W)) (fun y ↦ TotalSpace.mk' W y (σ y)) x)
    (X : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative A
        (fun y ↦ AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hW y
          (σ y)) x X =
      AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hW x
        (AssociatedBundle.covariantDerivative (s.connectionForm hs A A') σ x X) :=
  AssociatedBundle.covariantDerivative_equivOfEquivariant rot(n)
    ((contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange
      n hQ).mdifferentiableAt (by simp)) s.frameFiber s.frameFiber_op_smul hs hW
    (s.isConnectionForm_connectionForm hs A A' hA hA') hA
    (s.mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm hs A A') hσ X

end Representation

/-! ### Vectors and Clifford multiplication -/

section Vector

variable [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [DistribMulAction (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
    (EuclideanSpace ℝ (Fin n))]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ
    (EuclideanSpace ℝ (Fin n))]
  [ContinuousSMul (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
    (EuclideanSpace ℝ (Fin n))]
  [ContMDiffSMul IC(n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
    (EuclideanSpace ℝ (Fin n))]
  (hV : ∀ (g : spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
    (v : EuclideanSpace ℝ (Fin n)), g • v = rot(n) g • v)

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ
    (EuclideanSpace ℝ (Fin n))]
  [ContMDiffSMul IC(n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
    (EuclideanSpace ℝ (Fin n))] in
include hs in
/-- **The vectors as a smooth bundle map.** The identification `Ψ_y : E y ≃ P ×_{Spinᶜ(n)} ℝⁿ`,
through `Fr(E) ×_{O(n)} ℝⁿ` and the frame map, is smooth as a map of total spaces
`v ↦ Ψ_{π v} v`. -/
theorem contMDiff_totalSpace_equivOfEquivariant_symm :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun v : TotalSpace F E ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) v.proj
        ((AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV
          v.proj).symm
          ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) v.proj).symm
            v.snd))) := by
  have hs' : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
      (fun x ↦ ManifoldTotalSpace.homeomorph EuclideanOrthogonal(n)
        (Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))
        ⟨((ManifoldTotalSpace.homeomorph (spinCGroup (realCliffordForm n 0) hQ) s.P).symm x).proj,
          s.frameFiber _
            ((ManifoldTotalSpace.homeomorph (spinCGroup (realCliffordForm n 0) hQ) s.P).symm
              x).snd⟩) := by
    rw [← ManifoldTotalSpace.fiberwiseMap_eq]
    exact hs
  -- Along `E ≃ Fr(E) ×_{O(n)} ℝⁿ`, then across to the charts through the fibre, then along the
  -- inverse of the smooth comparison `P ×_{Spinᶜ(n)} ℝⁿ ≃ Fr(E) ×_{O(n)} ℝⁿ`, and back.
  have h := (ManifoldTotalSpace.contMDiff_homeomorph_symm ∞ (EuclideanSpace ℝ (Fin n)) _ IB).comp
    ((AssociatedBundle.diffeomorphOfEquivariant (IF := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) rot(n)
      s.frameFiber s.frameFiber_op_smul hs' hV).symm.contMDiff.comp
      ((ManifoldTotalSpace.contMDiff_homeomorph ∞ (EuclideanSpace ℝ (Fin n)) _ IB).comp
        (associatedBundleDiffeomorph ∞ IB F E (EuclideanSpace ℝ (Fin n))).symm.contMDiff))
  refine h.congr fun v ↦ ?_
  simp only [Function.comp_apply, associatedBundleDiffeomorph_symm_apply,
    AssociatedBundle.homeomorph_symm_diffeomorphOfEquivariant_symm_apply]
  -- The base point occurs in the type of the fibre component, so `simp` cannot rewrite it.
  rw [Homeomorph.symm_apply_apply]

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ
    (EuclideanSpace ℝ (Fin n))]
  [ContMDiffSMul IC(n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
    (EuclideanSpace ℝ (Fin n))] in
include hs in
/-- A section `Y` of `E` differentiable at `x` gives the section `Ψ Y` of `P ×_{Spinᶜ(n)} ℝⁿ`
differentiable at `x`, where `Ψ` identifies `E` with `Fr(E) ×_{O(n)} ℝⁿ` and then with
`P ×_{Spinᶜ(n)} ℝⁿ` through the frame map. -/
private theorem mdifferentiableAt_equivOfEquivariant_symm {Y : ∀ y, E y} {x : B}
    (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt IB (IB.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
        ((AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV y).symm
          ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) y).symm (Y y)))) x :=
  ((contMDiff_totalSpace_equivOfEquivariant_symm s hs hV).mdifferentiableAt (by simp)).comp x hY

variable (cov : CovariantDerivative IB F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- **The `Spinᶜ` connection induces the metric connection on vectors.** Let `∇` be a metric
connection on `E` with connection form `A` on `Fr(E)`, such as the Levi-Civita connection of a
Riemannian manifold with `E = TB`, and let `ω` be the `Spinᶜ` connection form of `A` and of a
connection form `A'` on the determinant circle bundle. Let `Ψ_y : E y ≃ P ×_{Spinᶜ(n)} ℝⁿ`
identify `E` with `Fr(E) ×_{O(n)} ℝⁿ`, `φ v ↤ [φ, v]`, and then with `P ×_{Spinᶜ(n)} ℝⁿ` through the
frame map. For a section `Y` of `E` differentiable at `x`,

`∇^ω_X (Ψ Y) = Ψ (∇_X Y)`. -/
theorem covariantDerivative_connectionForm_orthonormalFrameConnectionForm
    (hcov : cov.IsMetricCompatible) (hA' : IsConnectionForm A') {Y : ∀ y, E y} {x : B}
    (hY : MDiffAt (T% Y) x) (X : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative
        (s.connectionForm hs
          (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin n)) hcov) A')
        (fun y ↦ (AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV
          y).symm ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) y).symm (Y y)))
        x X =
      (AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV x).symm
        ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) x).symm (cov Y x X)) := by
  rw [Equiv.eq_symm_apply, ← covariantDerivative_equivOfEquivariant_connectionForm s hs _ A' hV
    (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA'
    (mdifferentiableAt_equivOfEquivariant_symm s hs hV hY) X]
  simp only [Equiv.apply_symm_apply]
  exact cov.covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm _
    hcov hY X

variable {S₁ S₂ : Type*}
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [DistribMulAction (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) S₁]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ S₁]
  [ContinuousSMul (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) S₁]
  [ContMDiffSMul IC(n) 𝓘(ℝ, S₁) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [DistribMulAction (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) S₂]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ S₂]
  [ContinuousSMul (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) S₂]
  [ContMDiffSMul IC(n) 𝓘(ℝ, S₂) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) S₂]

/-- **The `Spinᶜ` connection is compatible with Clifford multiplication.** Let
`β : ℝⁿ × S₁ → S₂` be a continuous bilinear map, equivariant for `Spinᶜ(n)`, such as Clifford
multiplication of vectors on spinors, and let `c(Y) ψ = β(Ψ Y, ψ)` be the multiplication it
induces from sections `Y` of `E` and `ψ` of `P ×_{Spinᶜ(n)} S₁` to sections of
`P ×_{Spinᶜ(n)} S₂`, where `Ψ` identifies `E` with `P ×_{Spinᶜ(n)} ℝⁿ`. For a metric connection
`∇` on `E` with connection form `A`, such as the Levi-Civita connection, and the `Spinᶜ` connection
form `ω` of `A` and `A'`, the Leibniz rule

`∇^ω_X (c(Y) ψ) = c(∇_X Y) ψ + c(Y) ∇^ω_X ψ`

holds for sections `Y` and `ψ` differentiable at `x`. -/
theorem covariantDerivative_bilinearMap_connectionForm (hcov : cov.IsMetricCompatible)
    (hA' : IsConnectionForm A') (β : EuclideanSpace ℝ (Fin n) →L[ℝ] S₁ →L[ℝ] S₂)
    (hβ : ∀ (g : spinCGroup (realCliffordForm n 0) hQ) v w, β (g • v) (g • w) = g • β v w)
    {Y : ∀ y, E y} {ψ : ∀ y, AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) s.P S₁ y}
    {x : B} (hY : MDiffAt (T% Y) x)
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, S₁)) (fun y ↦ TotalSpace.mk' S₁ y (ψ y)) x)
    (X : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative
        (s.connectionForm hs
          (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin n)) hcov) A')
        (fun y ↦ AssociatedBundle.bilinearMap β hβ y
          ((AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV y).symm
            ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) y).symm (Y y)))
          (ψ y)) x X =
      AssociatedBundle.bilinearMap β hβ x
          ((AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV x).symm
            ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) x).symm
              (cov Y x X))) (ψ x) +
        AssociatedBundle.bilinearMap β hβ x
          ((AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV x).symm
            ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) x).symm (Y x)))
          (AssociatedBundle.covariantDerivative
            (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin n))
              hcov) A') ψ x X) := by
  rw [AssociatedBundle.covariantDerivative_bilinearMap _ β hβ
    (mdifferentiableAt_equivOfEquivariant_symm s hs hV hY) hψ X,
    covariantDerivative_connectionForm_orthonormalFrameConnectionForm s hs A' hV cov hcov hA' hY X]

end Vector

end TauCeti.SpinCStructure
