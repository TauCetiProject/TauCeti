/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.DifferentialOperator
public import TauCeti.Geometry.Manifold.FiberBundle.Associated.EquivariantMap
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.ConjugateDeterminant

/-!
# Charge conjugation intertwines the `Spinᶜ` Dirac operators

Let `s` be a `Spinᶜ` structure on a Riemannian four-manifold `B`, with half-spinor bundles
`W^ε(s)`, and let `s' = s.chargeConj` be its charge conjugate. A conjugate-linear isometric
equivalence `j : W ≃ W'` of the model Hermitian Clifford modules commuting with Clifford
multiplication, such as the quaternionic structure of the spinors, gives charge conjugation of
spinors `Θ : W^ε(s) ≃ W'^ε'(s')`, `ψ ↦ j ψ`, with `ε' = conj ε`
(`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv`). In frames it is
`[p, ψ] ↦ [[p, 1], j ψ]`, the map of associated bundles of the canonical map
`ι_χ : p ↦ [p, 1]` (`TauCeti.SpinCStructure.chargeConjInl`) and the model map `j`, which is
equivariant along charge conjugation `χ` of `Spinᶜ(4)`.

Let `∇` be a metric connection on `TB`, `A'` a unitary connection on the determinant line of `s`,
and `A''` the conjugate connection on the determinant line of `s'`: its pullback along
`p ↦ [[p, 1], 1]` is minus the pullback of `A'` along `p ↦ [p, 1]`. The `Spinᶜ` connection form
of `s'` built from `∇` and `A''` is then related by `ι_χ` to the one of `s` built from `∇` and `A'`
(`TauCeti.SpinCStructure.mpullback_fiberwiseMap_chargeConjInl_connectionForm`), so the induced
covariant derivatives on the half-spinor bundles are intertwined by `Θ`. Writing `∇^{A'}` and
`∇^{A''}` for the covariant derivatives of the `Spinᶜ` connections built from `∇` and `A'`, and from
`∇` and `A''`,

`∇^{A''}_v (Θ ψ) = Θ (∇^{A'}_v ψ)`

(`TauCeti.SpinCStructure.covariantDerivative_halfSpinorBundleChargeConjEquiv`). Since `Θ` also
commutes with Clifford multiplication
(`TauCeti.SpinCStructure.cliffordMul_halfSpinorBundleChargeConjEquiv`), it intertwines the chiral
Dirac operators, the Dirac intertwining law of charge conjugation `(A', ψ) ↦ (A'', j ψ)`:

`D_{A''} (Θ ψ) = Θ (D_{A'} ψ)`

(`TauCeti.SpinCStructure.halfSpinorDiracOperator_chargeConj_halfSpinorBundleChargeConjEquiv`).
With the pointwise identity `q(j ψ) = -q(ψ)`
(`TauCeti.SpinCStructure.quadraticTwoForm_halfSpinorBundleChargeConjEquiv`), this is what makes
`(A', ψ, η) ↦ (A'', j ψ, -η)` carry the Seiberg–Witten equations of `s` to those of `s'`.

## Main definitions

* `TauCeti.SpinCStructure.halfSpinorChargeConjSection`: charge conjugation `Θ` of smooth spinors.

## Main results

* `TauCeti.SpinCStructure.halfSpinorDiracOperator_chargeConj_halfSpinorBundleChargeConjEquiv`:
  `D_{A''} (Θ ψ) = Θ (D_{A'} ψ)`.
* `TauCeti.SpinCStructure.halfSpinorDiracSection_chargeConj_conjDetConnection`: the same law
  `D_Ā (Θ ψ) = Θ (D_A ψ)` for smooth spinors and the conjugate connection `Ā`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8 (charge
  conjugation `(A, ψ) ↦ (Ā, j ψ)` of Seiberg–Witten configurations).
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

/-- Charge conjugation of `Spinᶜ(4)` as a homomorphism. -/
local notation "χ" => MonoidHom.ofClass (spinCGroup.chargeConj (realCliffordForm 4 0) hpos)

/-- Charge conjugation of `Spinᶜ(4)` is continuous. -/
local notation "hχ" => spinCGroup.continuous_chargeConj (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  {hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)}
  {j : W ≃ₗᵢ⋆[ℂ] W'} {hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)} {ε ε' : ℂ}

/-! ### Charge conjugation of smooth spinors -/

section Section

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  (s : SpinCStructure F E 4)

/-- The inverse of charge conjugation of spinors is the map of associated bundles over the canonical
map `[p, h] ↦ p · χ(h)` from the charge conjugate back to `s` and the model map `j⁻¹`. -/
private theorem halfSpinorBundleChargeConjEquiv_symm_mk_eq (hε : starRingEnd ℂ ε = ε') {x : X}
    (q : s.chargeConj.P x) (φ : o.HalfSpinModel hQ b ρ' hρ' ε') :
    (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).symm
        (AssociatedBundle.mk SpinC q φ) =
      AssociatedBundle.mk SpinC (s.ofChargeConj x q)
        ((Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε).symm φ) := by
  obtain ⟨p, h, rfl⟩ := Extend.exists_mk (P := s.P) (ρ := χ) (hρ := hχ) (b := x) q
  -- `j⁻¹ (h φ) = χ(h) (j⁻¹ φ)`.
  have hj' : (Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε).symm (h • φ) =
      spinCGroup.chargeConj (realCliffordForm 4 0) hpos h •
        (Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε).symm φ := by
    rw [LinearIsometryEquiv.symm_apply_eq, Orientation.HalfSpinModel.conjEquiv_smul,
      spinCGroup.chargeConj_chargeConj, LinearIsometryEquiv.apply_symm_apply]
  refine (s.halfSpinorBundleChargeConjEquiv_symm_mk o hQ b hρ hρ' j hj hε p h φ).trans ?_
  rw [ofChargeConj_mk, AssociatedBundle.mk_smul, hj']

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]

variable (o hQ b hρ hρ' j hj) in
/-- **Charge conjugation of smooth spinors** `ψ ↦ Θ ψ`, from the smooth sections of the half-spinor
bundle `W^ε(s)` of a `Spinᶜ` structure of rank four to those of `W'^ε'(s')` of its charge
conjugate, `ε' = conj ε`, as a real-linear equivalence. -/
def halfSpinorChargeConjSection (hε : starRingEnd ℂ ε = ε') :
    Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯ ≃ₗ[ℝ]
      Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ' hρ' ε',
        s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' ε'⟯ where
  toFun ψ := ⟨fun x ↦ s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x (ψ x),
    ContMDiff.associatedBundle_of_apply_mk_eq_mk
      (f := Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε)
      (Ψ := fun x ↦ s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x)
      s.contMDiff_fiberwiseMap_chargeConjInl
      (Orientation.HalfSpinModel.contDiff_conjEquiv hρ hρ' j hj hε)
      (fun _ p φ ↦ s.halfSpinorBundleChargeConjEquiv_mk o hQ b hρ hρ' j hj hε p φ) ψ.contMDiff⟩
  invFun ψ := ⟨fun x ↦ (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).symm (ψ x),
    ContMDiff.associatedBundle_of_apply_mk_eq_mk
      (f := (Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε).symm)
      (Ψ := fun x ↦ (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).symm)
      s.contMDiff_fiberwiseMap_ofChargeConj
      (Orientation.HalfSpinModel.contDiff_conjEquiv_symm hρ hρ' j hj hε)
      (fun _ q φ ↦ s.halfSpinorBundleChargeConjEquiv_symm_mk_eq hε q φ) ψ.contMDiff⟩
  map_add' _ _ := ContMDiffSection.ext fun x ↦
    (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).map_add _ _
  map_smul' c ψ := ContMDiffSection.ext fun x ↦
    map_real_smul (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x)
      (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).continuous c (ψ x)
  left_inv _ := ContMDiffSection.ext fun x ↦
    (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).symm_apply_apply _
  right_inv _ := ContMDiffSection.ext fun x ↦
    (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).apply_symm_apply _

/-- Charge conjugation of smooth spinors is taken pointwise. -/
@[simp]
theorem halfSpinorChargeConjSection_apply (hε : starRingEnd ℂ ε = ε')
    (ψ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯) (x : X) :
    s.halfSpinorChargeConjSection o hQ b hρ hρ' j hj hε ψ x =
      s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x (ψ x) :=
  (rfl)

/-- The inverse of charge conjugation of smooth spinors is taken pointwise. -/
@[simp]
theorem halfSpinorChargeConjSection_symm_apply (hε : starRingEnd ℂ ε = ε')
    (ψ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ' hρ' ε',
      s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' ε'⟯) (x : X) :
    (s.halfSpinorChargeConjSection o hQ b hρ hρ' j hj hε).symm ψ x =
      (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).symm (ψ x) :=
  (rfl)

end Section

/-! ### The Dirac intertwining law -/

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
  (A'' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.chargeConj.P))
    (EuclideanSpace ℝ (Fin 1)) 1)
  (cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- **The Dirac intertwining law of charge conjugation.** Let `A''` be the connection on the
determinant line of the charge conjugate `s'` conjugate to the connection `A'` on that of `s`: its
pullback along `p ↦ [[p, 1], 1]` is minus the pullback of `A'` along `p ↦ [p, 1]`. Then charge
conjugation of spinors `Θ`, `ψ ↦ j ψ`, intertwines the chiral Dirac operator `D_{A'}` of `s` and
`A'` with the chiral Dirac operator `D_{A''}` of `s'` and `A''`, for the same metric connection on
`TB`:
for a section `ψ` of `W^ε(s)` differentiable at `x`,

`D_{A''} (Θ ψ) = Θ (D_{A'} ψ)`. -/
theorem halfSpinorDiracOperator_chargeConj_halfSpinorBundleChargeConjEquiv {δ δ' : ℂ}
    (hε : starRingEnd ℂ ε = ε') (hδ : δ = -ε) (hδ' : δ' = -ε')
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') (hA'' : IsConnectionForm A'')
    (hA'A'' : SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.chargeConj.P) 4 hpos).comp (s.contMDiff_fiberwiseMap_chargeConjInl)) A'' =
      -SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) 4 hpos)
        A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x) :
    s.chargeConj.halfSpinorDiracOperator o hQ b ρ' hρ'
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) A'' cov hδ' hcov
        (fun y ↦ s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε y (ψ y)) x =
      s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj
        (by rw [hδ, hδ', map_neg, hε]) x
        (s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hδ hcov ψ x) := by
  -- Read both operators in one orthonormal frame of `T_x B`.
  let e := stdOrthonormalBasis ℝ (TangentSpace IB x)
  rw [halfSpinorDiracOperator_eq_sum _ _ _ _ _ _ _ _ e,
    halfSpinorDiracOperator_eq_sum _ _ _ _ _ _ _ _ e, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [s.covariantDerivative_halfSpinorBundleChargeConjEquiv hs
      (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A' A'' hε
      (by apply CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm) hA' hA''
      hA'A'' hψ,
    cliffordMul_halfSpinorBundleChargeConjEquiv]

variable {A'} in
/-- **Charge conjugation intertwines the Dirac operators of smooth spinors**:
`D_{Ā'} (Θ ψ) = Θ (D_{A'} ψ)` for the conjugate `Ā'` of the determinant connection `A'`. -/
theorem halfSpinorDiracSection_chargeConj_conjDetConnection {δ δ' : ℂ}
    (hε : starRingEnd ℂ ε = ε') (hδ : δ = -ε) (hδ' : δ' = -ε')
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A')
    (ψ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯) :
    s.chargeConj.halfSpinorDiracSection o hQ b ρ' hρ'
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) cov hδ' hcov
        (s.isConnectionForm_conjDetConnection hA')
        (s.halfSpinorChargeConjSection o hQ b hρ hρ' j hj hε ψ) =
      s.halfSpinorChargeConjSection o hQ b hρ hρ' j hj (by rw [hδ, hδ', map_neg, hε])
        (s.halfSpinorDiracSection o hQ b ρ hρ hs cov hδ hcov hA' ψ) := by
  ext x : 1
  rw [halfSpinorDiracSection_apply, halfSpinorChargeConjSection_apply, halfSpinorDiracSection_apply]
  simp only [funext (s.halfSpinorChargeConjSection_apply hε ψ)]
  exact s.halfSpinorDiracOperator_chargeConj_halfSpinorBundleChargeConjEquiv hs A' _ cov hε hδ hδ'
    hcov hA' (s.isConnectionForm_conjDetConnection hA')
    (s.mpullback_conjDetConnection_inl_chargeConjInl hA') (ψ.contMDiff.mdifferentiable (by simp) x)

end TauCeti.SpinCStructure
