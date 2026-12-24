/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCliffordMul
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Clifford
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Orthogonal.Basic
import TauCeti.Geometry.Lie.FundamentalVectorField.Orthogonal

/-!
# The `Spinᶜ` connection on the half-spinor bundles is Clifford compatible

Clifford multiplication is also shown to be a smooth bundle map.

Let `E → X` be a smooth Riemannian vector bundle of rank four with a smooth `Spinᶜ` structure `s`,
whose principal `Spinᶜ(4)`-bundle `P` carries a smooth frame map to the orthonormal frames of `E`.
A metric connection `∇` on `E`, such as the Levi-Civita connection of a Riemannian four-manifold
with `E = TX`, and a connection form `A'` on the determinant circle bundle give the `Spinᶜ`
connection form `ω` on `P` (`TauCeti.SpinCStructure.connectionForm`), which induces a covariant
derivative `∇^ω` on each half-spinor bundle `W^ε = P ×_{Spinᶜ(4)} S^ε`
(`TauCeti.SpinCStructure.halfSpinorBundle`). This file proves that `∇^ω` is compatible with
Clifford multiplication `c(v) : W^ε → W^{-ε}` of the vectors of `E`
(`TauCeti.SpinCStructure.cliffordMul`): for sections `Y` of `E` and `ψ` of `W^ε`,

`∇^ω_X (c(Y) ψ) = c(∇_X Y) ψ + c(Y) ∇^ω_X ψ`

(`TauCeti.SpinCStructure.covariantDerivative_cliffordMul_connectionForm`).

The same identification of the vectors of `E` with `P ×_{Spinᶜ(4)} ℝ⁴`, which is smooth through the
frame map (`TauCeti.SpinCStructure.contMDiff_totalSpace_equivOfEquivariant_symm`), shows that
Clifford multiplication `x ↦ c_x` is a smooth section of `Hom(E, Hom(W^ε, W^{-ε}))`
(`TauCeti.SpinCStructure.contMDiff_cliffordMulL`). This is the smoothness of the symbol that the
calculus of the Dirac operator `∑ᵢ c(eᵢ) ∇^ω_{eᵢ}` asks of Clifford multiplication.

This is the rank-four case of the Clifford compatibility of `Spinᶜ` connections in every rank,
`TauCeti.SpinCStructure.covariantDerivative_bilinearMap_connectionForm`, which is stated for vectors
modelled on `ℝⁿ` with `Spinᶜ(n)` acting through its rotation part `π : Spinᶜ(n) → O(n)`. The
half-spinor bundles instead model vectors on an oriented Euclidean four-space `V` with an
orthonormal basis `b`, on which `Spinᶜ(4)` acts by the rotation `π(g)` read through `b`
(`TauCeti.SpinCStructure.vectorRepresentation`). The coordinates of `b` intertwine the two actions
(`TauCeti.SpinCStructure.vectorRepresentation_apply_repr_symm`), so model Clifford multiplication
read in these coordinates is an equivariant bilinear map on `ℝ⁴ × S^ε`, and in each frame `p` of `P`
the bundle Clifford multiplication by `v ∈ E x` is the descent of this map evaluated on the class
of `v` in `P ×_{Spinᶜ(4)} ℝ⁴`.

## Main results

* `TauCeti.SpinCStructure.vectorRepresentation_apply_repr_symm`: the vector representation of
  `Spinᶜ(4)` on `V` is the rotation part `π : Spinᶜ(4) → O(4)` read in the coordinates of `b`.
* `TauCeti.SpinCStructure.VectorModel.instContMDiffSMul`,
  `TauCeti.SpinCStructure.VectorModel.toVector_fundamentalLinearMap`: `Spinᶜ(4)` acts smoothly on
  the model vectors, and `ξ ∈ spinᶜ(4)` acts infinitesimally by the infinitesimal rotation of `V`
  given by the first component of `e(ξ) ∈ o(4) × u(1)`
  (`OrthonormalBasis.orthogonalLieAlgebraEnd`).
* `TauCeti.SpinCStructure.covariantDerivative_cliffordMul_connectionForm`: the `Spinᶜ` connection
  on the half-spinor bundles satisfies the Leibniz rule for Clifford multiplication by the vectors
  of `E` and the metric connection on `E`.
* `TauCeti.SpinCStructure.contMDiff_cliffordMulL`: Clifford multiplication is a smooth section of
  `Hom(E, Hom(W^ε, W^{-ε}))`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, Theorem 4.14 and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-- The rotation part `π : Spinᶜ(4) → SO(4) ⊆ O(4)`, along which the frame map of a `Spinᶜ`
structure is equivariant. -/
local notation "rot" =>
  ContinuousMonoidHom.toMonoidHom (ContinuousMonoidHom.comp
    (realCliffordSpecialOrthogonalToOrthogonal 4) (realToSpecialOrthogonalRange 4 hpos))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}

/-! ### The vector representation in coordinates -/

omit [Fact (finrank ℝ V = 4)] in
/-- **The vector representation in the coordinates of `b`.** The rotation `π(g)` of `V` by
`g ∈ Spinᶜ(4)`, read through the orthonormal basis `b`, is the rotation part
`π : Spinᶜ(4) → O(4)` of `g` acting on the coordinates: `π(g) (b⁻¹ w) = b⁻¹ (π(g) w)`. -/
theorem vectorRepresentation_apply_repr_symm (g : SpinC) (w : EuclideanSpace ℝ (Fin 4)) :
    vectorRepresentation hQ b g (b.repr.symm w) =
      b.repr.symm ((rot g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w) := by
  have h := b.toSpecialOrthogonal_realSpinCGroupHom_apply hQ hpos (b.ne_zero_of_neg_norm_sq hQ) g
    w.ofLp
  rw [OrthonormalBasis.negRealCliffordFormIsometryEquiv_apply_eq_repr_symm,
    OrthonormalBasis.negRealCliffordFormIsometryEquiv_apply_eq_repr_symm, WithLp.toLp_ofLp] at h
  simp [coe_realCliffordSpecialOrthogonalToOrthogonal_realToSpecialOrthogonalRange_apply,
    vectorRepresentation_apply, h]

/-! ### The action of `Spinᶜ(4)` on the model vectors -/

namespace VectorModel

omit [Fact (finrank ℝ V = 4)] in
/-- In the coordinates of `b`, `g ∈ Spinᶜ(4)` acts on the model vectors by its rotation part
`π(g) ∈ O(4)`. -/
theorem repr_toVector_smul (g : SpinC) (v : VectorModel hQ b) :
    b.repr (toVector (g • v)) =
      (rot g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (b.repr (toVector v)) := by
  rw [toVector_smul, ← b.repr.symm_apply_apply (toVector v), vectorRepresentation_apply_repr_symm,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- `Spinᶜ(4)` acts smoothly on the model vectors, through its rotation part. -/
instance instContMDiffSMul :
    ContMDiffSMul IC 𝓘(ℝ, VectorModel hQ b) ∞ SpinC (VectorModel hQ b) where
  contMDiff_smul := by
    let L : VectorModel hQ b ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      ((toVector (hQ := hQ) (b := b)).trans b.repr).toContinuousLinearEquiv
    have hrot : ContMDiff IC 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) ∞
        fun g : SpinC ↦ (rot g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
      Unitary.contMDiff_val.comp
        (contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange 4
          hpos)
    have h := (L.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] VectorModel hQ b).contMDiff.comp
      ((hrot.comp contMDiff_fst).clm_apply
        ((L : VectorModel hQ b →L[ℝ] EuclideanSpace ℝ (Fin 4)).contMDiff.comp contMDiff_snd))
    refine h.congr fun p ↦ ?_
    apply L.injective
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact repr_toVector_smul p.1 p.2

omit [Fact (finrank ℝ V = 4)] in
/-- **The infinitesimal action on the model vectors.** An element `ξ` of `spinᶜ(4)` acts on the
model vectors by the infinitesimal rotation of `V` given by the first component of
`e(ξ) ∈ o(4) × u(1)` (`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetGroupLieAlgebraEquiv`),
read through the orthonormal basis `b`: the derivative at the identity of the action by the
rotation part. -/
theorem toVector_fundamentalLinearMap (ξ : GroupLieAlgebra IC SpinC) (v : VectorModel hQ b) :
    toVector (fundamentalLinearMap IC SpinC (VectorModel hQ b) ξ v) =
      b.orthogonalLieAlgebraEnd (realToOrthogonalProdDetGroupLieAlgebraEquiv 4 hpos ξ).1
        (toVector v) := by
  let L : VectorModel hQ b →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((toVector (hQ := hQ) (b := b)).trans b.repr).toContinuousLinearEquiv
  have hrot : MDifferentiableAt IC IO (rot : SpinC → EuclideanOrthogonal) 1 :=
    (contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange 4
      hpos).mdifferentiableAt (by simp)
  have h := MonoidHom.map_fundamentalLinearMap_groupLieAlgebraMap rot hrot L
    (fun g v ↦ by
      simp only [L, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.trans_apply, repr_toVector_smul, Submonoid.smul_def,
        ContinuousLinearMap.smul_def]) ξ v
  rw [groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp,
    fundamentalLinearMap_unitary_apply] at h
  apply b.repr.injective
  -- `h` reads the first component as `(ContinuousLinearMap.fst ∘L e) ξ`, where `fst` acts on the
  -- product of the model spaces rather than on the Lie algebra of the product group;
  -- `ContinuousLinearMap.comp_apply` and `ContinuousLinearMap.coe_fst'` do not rewrite across this
  -- type wrapper, so it is identified with `(e ξ).1` by unfolding.
  exact h.trans (b.repr_orthogonalLieAlgebraEnd _ _).symm

end VectorModel

/-! ### Clifford multiplication in the coordinates of the frames -/

section Connection

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε ε' : ℂ}

/-- `Spinᶜ(4)` acts on `ℝ⁴` through its rotation part `π : Spinᶜ(4) → O(4)`: the action for which
the frame map of a `Spinᶜ` structure identifies `P ×_{Spinᶜ(4)} ℝ⁴` with the vectors. -/
private local instance rotationAction : DistribMulAction SpinC (EuclideanSpace ℝ (Fin 4)) :=
  DistribMulAction.compHom _ rot

private local instance : SMulCommClass SpinC ℝ (EuclideanSpace ℝ (Fin 4)) where
  smul_comm g c v := smul_comm (rot g) c v

private local instance : ContMDiffSMul IC 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 1 SpinC
    (EuclideanSpace ℝ (Fin 4)) :=
  MulAction.contMDiffSMul_compHom (f := rot)
    ((contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange 4
      hpos).of_le (by simp))

private local instance : ContinuousSMul SpinC (EuclideanSpace ℝ (Fin 4)) :=
  ContMDiffSMul.continuousSMul (I := IC) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) 1

omit [Fact (finrank ℝ V = 4)] in
/-- The coordinates `ℝ⁴ ≃ V` of the orthonormal basis `b`, read into the model vectors, are
equivariant for the rotation part of `Spinᶜ(4)`. -/
private theorem repr_symm_smul (g : SpinC) (w : EuclideanSpace ℝ (Fin 4)) :
    ((VectorModel.toVector (hQ := hQ) (b := b)).trans b.repr).symm (g • w) =
      g • ((VectorModel.toVector (hQ := hQ) (b := b)).trans b.repr).symm w := by
  apply (VectorModel.toVector (hQ := hQ) (b := b)).injective
  rw [VectorModel.toVector_smul]
  simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact (vectorRepresentation_apply_repr_symm g w).symm

variable (o hQ b ρ hρ) in
/-- Model Clifford multiplication `c(b⁻¹ w) ψ` of the coordinates `w ∈ ℝ⁴` of a vector in the
basis `b` on the model half-spinors, as a continuous real-bilinear map. -/
private def cliffordMulCoord (hε : ε' = -ε) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε' :=
  (Orientation.HalfSpinModel.cliffordMulL o hQ b ρ hρ hε).comp
    (((VectorModel.toVector (hQ := hQ) (b := b)).trans b.repr).symm.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] VectorModel hQ b)

private theorem cliffordMulCoord_apply_apply (hε : ε' = -ε) (w : EuclideanSpace ℝ (Fin 4))
    (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    cliffordMulCoord o hQ b ρ hρ hε w ψ =
      Orientation.HalfSpinModel.cliffordMul hε (b.repr.symm w) ψ := by
  simp only [cliffordMulCoord, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Orientation.HalfSpinModel.cliffordMulL_apply_apply, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Model Clifford multiplication in coordinates is `Spinᶜ(4)`-equivariant. -/
private theorem cliffordMulCoord_smul_smul (hε : ε' = -ε) (g : SpinC)
    (w : EuclideanSpace ℝ (Fin 4)) (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    cliffordMulCoord o hQ b ρ hρ hε (g • w) (g • ψ) = g • cliffordMulCoord o hQ b ρ hρ hε w ψ := by
  simp only [cliffordMulCoord, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, repr_symm_smul,
    Orientation.HalfSpinModel.cliffordMulL_smul_smul]

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ F)]
  (s : SpinCStructure F E 4)

omit [T2Space B] [SigmaCompactSpace B] in
/-- In the frames of `s`, Clifford multiplication by `v ∈ E y` is the descent of model Clifford
multiplication in coordinates, evaluated on the class of `v` in `P ×_{Spinᶜ(4)} ℝ⁴`. -/
private theorem cliffordMul_eq_bilinearMap (hε : ε' = -ε) {y : B} (v : E y)
    (φ : s.halfSpinorBundle o hQ b ρ hρ ε y) :
    s.cliffordMul o hQ b ρ hρ hε y v φ =
      AssociatedBundle.bilinearMap (cliffordMulCoord o hQ b ρ hρ hε)
        (cliffordMulCoord_smul_smul hε) y
        ((AssociatedBundle.equivOfEquivariant rot s.frameFiber s.frameFiber_op_smul
          (fun _ _ ↦ rfl) y).symm
          ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin 4)) y).symm v)) φ := by
  obtain ⟨p, φ, rfl⟩ := AssociatedBundle.exists_mk φ
  have hv : (AssociatedBundle.equivOfEquivariant rot s.frameFiber s.frameFiber_op_smul
      (fun _ _ ↦ rfl) y).symm
        ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin 4)) y).symm v) =
      AssociatedBundle.mk SpinC p ((s.frameAt p).symm v) := by
    rw [Equiv.symm_apply_eq, AssociatedBundle.equivOfEquivariant_mk]
    apply (associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin 4)) y).injective
    rw [(associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin 4)) y).apply_symm_apply v,
      associatedLinearIsometryEquiv_mk, OrthonormalFrameLift.frame_frameFiber,
      LinearIsometryEquiv.apply_symm_apply]
  rw [hv, AssociatedBundle.bilinearMap_mk, cliffordMul_mk, cliffordMulCoord_apply_apply,
    vectorFrame_apply_eq_repr_symm]

variable [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
  (cov : CovariantDerivative IB F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- **The `Spinᶜ` connection on the half-spinor bundles is Clifford compatible.** Let `∇` be a
metric connection on the rank-four Riemannian bundle `E`, such as the Levi-Civita connection of a
Riemannian four-manifold, and let `∇^ω` be the covariant derivative induced on the half-spinor
bundles `W^ε` of `s` by the `Spinᶜ` connection form `ω` of `∇` and of a connection form `A'` on the
determinant circle bundle. For Clifford multiplication `c(v) : W^ε → W^{-ε}` by the vectors of `E`,
and sections `Y` of `E` and `ψ` of `W^ε` differentiable at `x`,

`∇^ω_X (c(Y) ψ) = c(∇_X Y) ψ + c(Y) ∇^ω_X ψ`. -/
theorem covariantDerivative_cliffordMul_connectionForm (hcov : cov.IsMetricCompatible)
    (hA' : IsConnectionForm A') (hε : ε' = -ε) {Y : ∀ y, E y}
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B} (hY : MDiffAt (T% Y) x)
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x)
    (X : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative
        (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
          A') (fun y ↦ s.cliffordMul o hQ b ρ hρ hε y (Y y) (ψ y)) x X =
      s.cliffordMul o hQ b ρ hρ hε x (cov Y x X) (ψ x) +
        s.cliffordMul o hQ b ρ hρ hε x (Y x)
          (AssociatedBundle.covariantDerivative
            (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4))
              hcov) A') ψ x X) := by
  have h := covariantDerivative_bilinearMap_connectionForm s hs A' (fun _ _ ↦ rfl) cov hcov hA'
    (cliffordMulCoord o hQ b ρ hρ hε) (cliffordMulCoord_smul_smul hε) hY hψ X
  rw [← cliffordMul_eq_bilinearMap, ← cliffordMul_eq_bilinearMap] at h
  rwa [funext fun y ↦ cliffordMul_eq_bilinearMap s hε (Y y) (ψ y)]


omit [SigmaCompactSpace B] in
include hs in
/-- **Clifford multiplication is a smooth bundle map.** For a smooth `Spinᶜ` structure on the
smooth Riemannian bundle `E`, Clifford multiplication `x ↦ c_x`, `c_x(v) ψ = c(v) ψ` for `v ∈ E x`
and `ψ ∈ W^ε_x` (`TauCeti.SpinCStructure.cliffordMulL`), is a smooth section of the bundle
`Hom(E, Hom(W^ε, W^{ε'}))`, `ε' = -ε`. -/
theorem contMDiff_cliffordMulL (hε : ε' = -ε) :
    ContMDiff IB
      (IB.prod 𝓘(ℝ, F →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε')) ∞
      (fun x ↦ TotalSpace.mk'
        (F →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε')
        (E := fun y ↦ E y →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ ε y →L[ℝ]
          s.halfSpinorBundle o hQ b ρ hρ ε' y) x (s.cliffordMulL o hQ b ρ hρ hε x)) := by
  have := AssociatedBundle.contMDiffVectorBundle (n := ∞) (IB := IB) (𝕜 := ℝ) (G := SpinC) IC
    (P := s.P) (F := o.HalfSpinModel hQ b ρ hρ ε)
  have := AssociatedBundle.contMDiffVectorBundle (n := ∞) (IB := IB) (𝕜 := ℝ) (G := SpinC) IC
    (P := s.P) (F := o.HalfSpinModel hQ b ρ hρ ε')
  rw [TauCeti.Manifold.contMDiff_hom_iff]
  intro Y hY
  -- `c(Y) = β(Ψ Y, -)` for the descent of model Clifford multiplication `β` in coordinates, and
  -- `Ψ Y` is a smooth section of `P ×_{Spinᶜ(4)} ℝ⁴`.
  have hΨ : ContMDiff IB (IB.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) y
        ((AssociatedBundle.equivOfEquivariant rot s.frameFiber s.frameFiber_op_smul
          (fun _ _ ↦ rfl) y).symm
          ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin 4)) y).symm (Y y)))) :=
    (contMDiff_totalSpace_equivOfEquivariant_symm s hs (fun _ _ ↦ rfl)).comp hY
  refine (hΨ.associatedBundleBilinearMapLeft (cliffordMulCoord o hQ b ρ hρ hε)
    (cliffordMulCoord_smul_smul hε)).congr fun y ↦ ?_
  congr 1
  ext φ
  rw [cliffordMulL_apply_apply, cliffordMul_eq_bilinearMap]

end Connection

end TauCeti.SpinCStructure
