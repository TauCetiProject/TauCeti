/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.CliffordRestriction
public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Orthogonal
public import TauCeti.Geometry.Lie.FundamentalVectorField.Orthogonal
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor
public import TauCeti.Topology.VectorBundle.SpinStructure.Vector
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.QuadraticTwoForm
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCliffordMul
import TauCeti.Analysis.PDE.SeibergWitten.QuadraticTwoForm
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Contraction
import TauCeti.LinearAlgebra.Eigenspace.Involution

/-!
# The infinitesimal half-spin representation

Let `S^ε` be the model half-spinors of an oriented Euclidean four-space `V` with orthonormal basis
`b` (`Orientation.HalfSpinModel`), on which `Spinᶜ(4)` acts by the half-spin representation, and
let `e : spinᶜ(4) ≃ o(4) × u(1)` be the differential at the identity of `[s, z] ↦ (π(s), z²)`
(`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetGroupLieAlgebraEquiv`), the isomorphism
through which the `Spinᶜ` connection form of a metric connection and a determinant connection is
defined (`TauCeti.SpinCStructure.connectionForm`). This file computes the action of the spin Lie
algebra on the half-spinors: when the positive half-spinors `W⁺` have complex dimension two, an
element `ξ ∈ o(4)`, with infinitesimal rotation `A` of `V`
(`OrthonormalBasis.orthogonalLieAlgebraEnd`), acts on `S^ε`, for every `ε`, through `e⁻¹(ξ, 0)`
by the Clifford action of the spin lift of `A`,

`e⁻¹(ξ, 0) ψ = ¼ ∑ₖ c(bₖ) c(A bₖ) ψ`

(`Orientation.HalfSpinModel.`
`fundamentalLinearMap_realToOrthogonalProdDetGroupLieAlgebraEquiv_symm_prod_zero`). This is the
identification `ρ_*(ξ) = ¼ ∑ₖ c(eₖ) c(ξ eₖ)` through which the curvature `ρ_*(R) + (F_A / 2) Id`
of a `Spinᶜ` connection on the half-spinor bundles is read as Clifford multiplication by the
curvature of the metric connection, as in `TauCeti.spinCurvature`.

**Proof.** Differentiating the Clifford equivariance `g (c(v) ψ) = c(π(g) v) (g ψ)` at the identity
gives the Leibniz rule `ξ (c(v) ψ) = c(A v) ψ + c(v) (ξ ψ)`
(`Orientation.HalfSpinModel.fundamentalLinearMap_cliffordMul`), while the spin lift `y` satisfies
`[y, c(v)] = c(A v)` (`TauCeti.sum_ι_mul_ι_lie_ι`). So `ξ - ρ(y)` intertwines Clifford
multiplication, and on `S⁺` it is a complex endomorphism commuting with the Clifford action of
every two-form. When `S⁺` has complex dimension two it is a homothety by Schur's lemma
(`TauCeti.SeibergWitten.exists_eq_smul_one_of_forall_commute_cliffordRestriction`, proved with the
operators `C(i q(ψ)) = ψψ* - (‖ψ‖² / 2) Id` of `TauCeti.SeibergWitten.quadraticTwoForm`). It is
also trace free: `y` is a two-form, and by Jacobi's formula the trace of `ξ` is the derivative of
the determinant of the half-spin representation, which is the determinant character, whose
differential is the second component of `e` and so vanishes on `e⁻¹(ξ, 0)`. Hence `ξ = ρ(y)` on
`S⁺`, and also on `S⁻`, which Clifford multiplication by a unit vector carries onto `S⁺`.

## Main results

* `TauCeti.SpinCStructure.VectorModel.toVector_fundamentalLinearMap`: `ξ ∈ spinᶜ(4)` acts on the
  model vectors by the infinitesimal rotation of `V` given by the first component of
  `e(ξ) ∈ o(4) × u(1)` (`OrthonormalBasis.orthogonalLieAlgebraEnd`).
* `Orientation.HalfSpinModel.fundamentalLinearMap_cliffordMul`: the infinitesimal Clifford
  equivariance of the model half-spinors.
* `Orientation.HalfSpinModel.`
  `fundamentalLinearMap_realToOrthogonalProdDetGroupLieAlgebraEquiv_symm_prod_zero`: when `W⁺`
  has complex dimension two, `e⁻¹(ξ, 0)` acts on the model half-spinors by `¼ ∑ₖ c(bₖ) c(A bₖ)`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter I, §6 (the Lie algebra of the spin group) and Chapter II, §4 (spin connections).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
-/

public section

noncomputable section

open Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti TauCeti.CliffordAlgebra
  TauCeti.SpinCStructure TauCeti.SeibergWitten
open scoped ContDiff Manifold InnerProductSpace

namespace Orientation.HalfSpinModel

attribute [local instance] finrank_real_complex_fact'

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
local notation "eO" => realToOrthogonalProdDetGroupLieAlgebraEquiv 4 hpos

/-- The rotation part `π : Spinᶜ(4) → SO(4) ⊆ O(4)`, through which `Spinᶜ(4)` acts on the model
vectors. -/
local notation "rot" =>
  ContinuousMonoidHom.toMonoidHom (ContinuousMonoidHom.comp
    (realCliffordSpecialOrthogonalToOrthogonal 4) (realToSpecialOrthogonalRange 4 hpos))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε ε' : ℂ}

/-- The positive half-spinors, as the `1`-eigenspace of the chirality operator on which the model
half-spinors `S⁺` are built. -/
local notation "SPos" => Module.End.eigenspace (ρ (chirality Q o)) 1

omit [Fact (finrank ℝ V = 4)] in
/-- **The infinitesimal action on the model vectors.** An element `ξ` of `spinᶜ(4)` acts on the
model vectors by the infinitesimal rotation of `V` given by the first component of
`e(ξ) ∈ o(4) × u(1)` (`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetGroupLieAlgebraEquiv`),
read through the orthonormal basis `b`: the derivative at the identity of the action by the
rotation part. -/
theorem _root_.TauCeti.SpinCStructure.VectorModel.toVector_fundamentalLinearMap
    (ξ : GroupLieAlgebra IC SpinC) (v : VectorModel hQ b) :
    VectorModel.toVector (fundamentalLinearMap IC SpinC (VectorModel hQ b) ξ v) =
      b.orthogonalLieAlgebraEnd (eO ξ).1 (VectorModel.toVector v) := by
  let L : VectorModel hQ b →L[ℝ] E4 :=
    ((VectorModel.toVector (hQ := hQ) (b := b)).trans b.repr).toContinuousLinearEquiv
  have hrot : MDifferentiableAt IC IO (rot : SpinC → EuclideanOrthogonal) 1 :=
    (contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange 4
      hpos).mdifferentiableAt (by simp)
  have h := MonoidHom.map_fundamentalLinearMap_groupLieAlgebraMap rot hrot L
    (fun g v ↦ by
      simp only [L, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.trans_apply, VectorModel.repr_toVector_smul, Submonoid.smul_def,
        ContinuousLinearMap.smul_def]) ξ v
  rw [fundamentalLinearMap_unitary_apply,
    groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp_apply] at h
  apply b.repr.injective
  exact h.trans (b.repr_orthogonalLieAlgebraEnd _ _).symm

/-- **The infinitesimal Clifford equivariance of the model half-spinors.** An element `ξ` of
`spinᶜ(4)` acts on Clifford products by the Leibniz rule
`ξ (c(v) ψ) = c(A v) ψ + c(v) (ξ ψ)`, where `A` is the infinitesimal rotation of `V` given by the
first component of `e(ξ) ∈ o(4) × u(1)`: the derivative at the identity of the Clifford
equivariance `g (c(v) ψ) = c(π(g) v) (g ψ)`. -/
theorem fundamentalLinearMap_cliffordMul (hε : ε' = -ε) (ξ : GroupLieAlgebra IC SpinC) (v : V)
    (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    fundamentalLinearMap IC SpinC (o.HalfSpinModel hQ b ρ hρ ε') ξ (cliffordMul hε v ψ) =
      cliffordMul hε (b.orthogonalLieAlgebraEnd (eO ξ).1 v) ψ +
        cliffordMul hε v (fundamentalLinearMap IC SpinC (o.HalfSpinModel hQ b ρ hρ ε) ξ ψ) := by
  have h := ContinuousLinearMap.fundamentalLinearMap_apply_apply_eq_add
    (cliffordMulL o hQ b ρ hρ hε) (cliffordMulL_smul_smul hε) ξ
    ((VectorModel.toVector (hQ := hQ) (b := b)).symm v) ψ
  rwa [cliffordMulL_apply_apply, cliffordMulL_apply_apply, cliffordMulL_apply_apply,
    VectorModel.toVector_fundamentalLinearMap, LinearIsometryEquiv.apply_symm_apply] at h

/-- **Jacobi's formula for the half-spin representation.** The infinitesimal action on `W⁺` of an
element `X` of `spinᶜ(4)` whose determinant component in `o(4) × u(1)` vanishes is trace free: the
half-spin representation has determinant the determinant character. -/
private theorem trace_mvfderiv_realSpinCHalfSpinSmoothHom
    (h₂ : finrank ℂ (SPos) = 2) (X : GroupLieAlgebra IC SpinC)
    (hX : (eO X).2 = 0) :
    LinearMap.trace ℂ (SPos)
      (mvfderiv IC (realSpinCHalfSpinSmoothHom o hQ b ρ 1) 1 X :
        SPos →ₗ[ℂ] SPos) = 0 := by
  set R := realSpinCHalfSpinSmoothHom o hQ b ρ 1
  have hR : MDifferentiableAt IC 𝓘(ℝ, SPos →L[ℂ] SPos) R 1 :=
    R.contMDiff_toFun.mdifferentiableAt (by simp)
  have hdetR : HasFDerivAt
      (fun f : SPos →L[ℂ] SPos ↦
        LinearMap.det (f : SPos →ₗ[ℂ] SPos))
      ((TauCeti.traceCLM ℂ (SPos)).restrictScalars ℝ) (R 1) := by
    rw [map_one]
    exact (ContinuousLinearMap.hasFDerivAt_det_one (𝕜 := ℂ)
      (E := SPos)).restrictScalars ℝ
  have h₁ := mvfderiv_comp_apply_of_differentiableAt hdetR.differentiableAt hR X
  rw [hdetR.fderiv] at h₁
  -- The determinant of the half-spin representation is the determinant character.
  have hcomp : (fun f : SPos →L[ℂ] SPos ↦
      LinearMap.det (f : SPos →ₗ[ℂ] SPos)) ∘ R =
        (fun z : Circle ↦ (z : ℂ)) ∘ spinCGroup.det (realCliffordForm 4 0) hpos :=
    funext fun g ↦ det_realSpinCHalfSpinSmoothHom o hQ b ρ 1 h₂ g
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ))
      (spinCGroup.det (realCliffordForm 4 0) hpos 1) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hd : mfderiv IC (𝓡 1) (spinCGroup.det (realCliffordForm 4 0) hpos) 1 X = 0 := by
    rw [← MonoidHom.groupLieAlgebraMap_apply, groupLieAlgebraMap_det_apply]
    exact hX
  rw [hcomp, mvfderiv_comp_apply 1 hcoe ((contMDiff_realDet 4 hpos).mdifferentiableAt (by simp)) X,
    hd, map_zero,
    ContinuousLinearMap.coe_restrictScalars', TauCeti.traceCLM_apply] at h₁
  exact h₁.symm

/-! ### The spin lift of an infinitesimal rotation -/

section SpinLift

variable (Q) in
/-- The spin lift `y = ¼ ∑ₖ c(bₖ) c(A bₖ)` of the infinitesimal rotation `A` of `V` given by
`ξ ∈ o(4)`. -/
private def spinLift (b : OrthonormalBasis (Fin 4) ℝ V)
    (ξ : GroupLieAlgebra IO EuclideanOrthogonal) : CliffordAlgebra Q :=
  (4 : ℝ)⁻¹ • ∑ k, ι Q (b k) * ι Q (b.orthogonalLieAlgebraEnd ξ (b k))

omit [Fact (finrank ℝ V = 4)] in
variable (hQ) in
include hQ in
/-- The spin lift generates its infinitesimal rotation: `[y, c(v)] = c(A v)`. -/
private theorem spinLift_mul_ι_sub (ξ : GroupLieAlgebra IO EuclideanOrthogonal) (v : V) :
    spinLift Q b ξ * ι Q v - ι Q v * spinLift Q b ξ = ι Q (b.orthogonalLieAlgebraEnd ξ v) := by
  have h := sum_ι_mul_ι_lie_ι hQ b (A := (b.orthogonalLieAlgebraEnd ξ : V →ₗ[ℝ] V))
    (fun p q ↦ b.inner_orthogonalLieAlgebraEnd_left ξ p q) v
  simp only [ContinuousLinearMap.coe_coe, Ring.lie_def] at h
  rw [spinLift, smul_mul_assoc, mul_smul_comm, ← smul_sub, h, map_smul, smul_smul]
  norm_num

omit [Fact (finrank ℝ V = 4)] in
/-- The spin lift is the Clifford image of the two-form `¼ ∑ₖ bₖ ∧ A bₖ`, by
`sum_ι_mul_ι_eq_bivectorExterior`. -/
private theorem spinLift_eq_bivectorExterior (ξ : GroupLieAlgebra IO EuclideanOrthogonal) :
    spinLift Q b ξ = bivectorExterior Q ((4 : ℝ)⁻¹ •
      ∑ k, exteriorPower.ιMulti ℝ 2 ![b k, b.orthogonalLieAlgebraEnd ξ (b k)]) := by
  rw [spinLift, map_smul]
  exact congrArg _ (sum_ι_mul_ι_eq_bivectorExterior b
    (A := (b.orthogonalLieAlgebraEnd ξ : V →ₗ[ℝ] V)) (b.inner_orthogonalLieAlgebraEnd_left ξ))

end SpinLift

/-! ### The infinitesimal half-spin representation -/

section Infinitesimal

/-- The infinitesimal action on the model half-spinors is the derivative at the identity of the
half-spin representation, applied to the underlying eigenvector. -/
private theorem toEigenspace_fundamentalLinearMap (X : GroupLieAlgebra IC SpinC)
    (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    toEigenspace (fundamentalLinearMap IC SpinC (o.HalfSpinModel hQ b ρ hρ ε) X ψ) =
      mvfderiv IC (realSpinCHalfSpinSmoothHom o hQ b ρ ε) 1 X (toEigenspace ψ) := by
  have hR : MDifferentiableAt IC
      𝓘(ℝ, Module.End.eigenspace (ρ (chirality Q o)) ε →L[ℂ]
        Module.End.eigenspace (ρ (chirality Q o)) ε)
      (realSpinCHalfSpinSmoothHom o hQ b ρ ε) 1 :=
    (realSpinCHalfSpinSmoothHom o hQ b ρ ε).contMDiff_toFun.mdifferentiableAt (by simp)
  have horbit := (ContMDiffSMul.contMDiff_smul_const (I := IC)
    (I' := 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) (n := 1) ψ).mdifferentiableAt one_ne_zero
      (x := (1 : SpinC))
  let L : o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] Module.End.eigenspace (ρ (chirality Q o)) ε :=
    ((toEigenspace (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ)
      (ε := ε)).toContinuousLinearEquiv : o.HalfSpinModel hQ b ρ hρ ε →L[ℂ] _).restrictScalars ℝ
  let E : (Module.End.eigenspace (ρ (chirality Q o)) ε →L[ℂ]
      Module.End.eigenspace (ρ (chirality Q o)) ε) →L[ℝ]
        Module.End.eigenspace (ρ (chirality Q o)) ε :=
    (ContinuousLinearMap.apply ℂ _ (toEigenspace ψ)).restrictScalars ℝ
  -- Through `toEigenspace`, the orbit map of `ψ` is the half-spin representation applied to `ψ`.
  have h₁ := L.mvfderiv_comp_apply horbit X
  have hcomp : L ∘ (fun g : SpinC ↦ g • ψ) = E ∘ realSpinCHalfSpinSmoothHom o hQ b ρ ε :=
    funext fun g ↦ toEigenspace_smul g ψ
  rw [hcomp, E.mvfderiv_comp_apply hR X] at h₁
  simp only [L, E, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearMap.apply_apply] at h₁
  rw [fundamentalLinearMap_apply]
  exact h₁.symm

/-- The defect `ξ ψ - ρ(y) ψ ∈ W` between the infinitesimal action of `e⁻¹(ξ, 0)` on `S^ε` and
the Clifford action of the spin lift `y` of `ξ`. -/
private def defect (ξ : GroupLieAlgebra IO EuclideanOrthogonal)
    (ψ : o.HalfSpinModel hQ b ρ hρ ε) : W :=
  (toEigenspace (fundamentalLinearMap IC SpinC (o.HalfSpinModel hQ b ρ hρ ε) ((eO).symm (ξ, 0))
    ψ) : W) - ρ (spinLift Q b ξ) (toEigenspace ψ : W)

private theorem defect_def (ξ : GroupLieAlgebra IO EuclideanOrthogonal)
    (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    defect ξ ψ = (toEigenspace (fundamentalLinearMap IC SpinC (o.HalfSpinModel hQ b ρ hρ ε)
      ((eO).symm (ξ, 0)) ψ) : W) - ρ (spinLift Q b ξ) (toEigenspace ψ : W) :=
  (rfl)

/-- The defect intertwines Clifford multiplication: `D (c(v) ψ) = c(v) D ψ`, since both the
infinitesimal action and the commutator with the spin lift act on `c(v)` by `c(A v)`. -/
private theorem defect_cliffordMul (hε : ε' = -ε) (ξ : GroupLieAlgebra IO EuclideanOrthogonal)
    (v : V) (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    defect ξ (cliffordMul hε v ψ) = ρ (ι Q v) (defect ξ ψ) := by
  have h := congrArg (fun a ↦ ρ a (toEigenspace ψ : W)) (spinLift_mul_ι_sub hQ (b := b) ξ v)
  simp only [map_sub, map_mul, LinearMap.sub_apply, mul_apply_eq_comp] at h
  have hξ : (eO ((eO).symm (ξ, 0))).1 = ξ := congrArg Prod.fst ((eO).apply_symm_apply _)
  rw [defect_def, defect_def, fundamentalLinearMap_cliffordMul, hξ, map_add, Submodule.coe_add,
    coe_toEigenspace_cliffordMul, coe_toEigenspace_cliffordMul, coe_toEigenspace_cliffordMul,
    map_sub, ← h]
  abel

/-- An endomorphism of the positive half-spinors computing the defect commutes with the Clifford
action `C(iα)` of every two-form, since the defect intertwines Clifford multiplication. -/
private theorem commute_cliffordRestriction (ξ : GroupLieAlgebra IO EuclideanOrthogonal)
    {T : Module.End ℂ (positiveHalfSpinors o ρ)}
    (hT : ∀ ψ : o.HalfSpinModel hQ b ρ hρ 1,
      (T (toPositiveHalfSpinors o hQ b ρ hρ ψ) : W) = defect ξ ψ) (z : ⋀[ℝ]^2 V) :
    Commute T (cliffordRestriction o ρ z : Module.End ℂ (positiveHalfSpinors o ρ)) := by
  induction exteriorPower.mem_span_ιMulti z using Submodule.span_induction with
  | mem z hz =>
    -- On `a ∧ c`, the Clifford action is `(c(a) c(c) - c(c) c(a)) / 2`.
    obtain ⟨v, rfl⟩ := hz
    obtain ⟨a, c, rfl⟩ : ∃ a c, v = ![a, c] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
    refine LinearMap.ext fun φ ↦ Subtype.ext ?_
    obtain ⟨ψ, rfl⟩ := (toPositiveHalfSpinors o hQ b ρ hρ).surjective φ
    have h₁ : (-1 : ℂ) = -1 := rfl
    have h₁' : (1 : ℂ) = -(-1) := by norm_num
    have hsplit : cliffordRestriction o ρ (exteriorPower.ιMulti ℝ 2 ![a, c])
        (toPositiveHalfSpinors o hQ b ρ hρ ψ) = Complex.I • (⅟2 : ℝ) •
          (toPositiveHalfSpinors o hQ b ρ hρ (cliffordMul h₁' a (cliffordMul h₁ c ψ)) -
            toPositiveHalfSpinors o hQ b ρ hρ (cliffordMul h₁' c (cliffordMul h₁ a ψ))) := by
      apply Subtype.ext
      simp [bivectorExterior_apply_ιMulti, bivector_def, mul_apply_eq_comp]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.coe_coe, hsplit, map_smul,
      LinearMap.map_smul_of_tower, map_sub, Submodule.coe_smul, Submodule.coe_smul_of_tower,
      Submodule.coe_sub, hT, hT, defect_cliffordMul, defect_cliffordMul, defect_cliffordMul,
      defect_cliffordMul, coe_cliffordRestriction_apply, hT, bivectorExterior_apply_ιMulti,
      bivector_def]
    simp [mul_apply_eq_comp]
  | zero => simp
  | add z z' _ _ hz hz' =>
    rw [map_add, ContinuousLinearMap.toLinearMap_add]
    exact hz.add_right hz'
  | smul r z _ hz =>
    rw [map_smul, ContinuousLinearMap.toLinearMap_smul]
    exact hz.smul_right r

/-- On the positive half-spinors the defect vanishes: `ξ - ρ(y)` is a complex endomorphism of `S⁺`
commuting with all two-forms, hence a homothety by Schur's lemma, and it is trace free. -/
private theorem defect_eq_zero_of_eq_one (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (ξ : GroupLieAlgebra IO EuclideanOrthogonal) (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    defect ξ ψ = 0 := by
  have hS : finrank ℂ SPos = 2 := by
    rw [← positiveHalfSpinors_eq_eigenspace o ρ]
    exact h₂
  obtain ⟨x, hx⟩ : ∃ x, spinLift Q b ξ = bivectorExterior Q x :=
    ⟨_, spinLift_eq_bivectorExterior ξ⟩
  let e : SPos ≃ₗ[ℂ] positiveHalfSpinors o ρ :=
    (toEigenspace.symm.trans (toPositiveHalfSpinors o hQ b ρ hρ)).toLinearEquiv
  -- The Clifford action `ρ(y)` of the two-form `x` is `-i C(ix)`.
  let T : Module.End ℂ (positiveHalfSpinors o ρ) :=
    e.conj (mvfderiv IC (realSpinCHalfSpinSmoothHom o hQ b ρ 1) 1 ((eO).symm (ξ, 0)) :
      SPos →ₗ[ℂ] SPos) + Complex.I • (cliffordRestriction o ρ x : Module.End ℂ _)
  have hT (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
      (T (toPositiveHalfSpinors o hQ b ρ hρ ψ) : W) = defect ξ ψ := by
    rw [defect_def, toEigenspace_fundamentalLinearMap, hx]
    simp [T, e, LinearEquiv.conj_apply, smul_smul, sub_eq_add_neg]
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_forall_commute_cliffordRestriction o hQ hρ h₂
    (commute_cliffordRestriction ξ hT)
  have htrace : LinearMap.trace ℂ _ T = 0 := by
    rw [map_add, LinearMap.trace_conj', trace_mvfderiv_realSpinCHalfSpinSmoothHom hS _
      (congrArg Prod.snd ((eO).apply_symm_apply _)), map_smul,
      trace_cliffordRestriction o ρ hQ x, smul_zero, add_zero]
  rw [hc, map_smul, LinearMap.trace_one, h₂, smul_eq_mul, mul_eq_zero] at htrace
  have hT0 : T = 0 := by
    rw [hc, htrace.resolve_right (by norm_num), zero_smul]
  rw [← hT, hT0, LinearMap.zero_apply, Submodule.coe_zero]

/-- The defect vanishes on every model half-spinor space: on `S⁻` because Clifford multiplication
by a unit vector is invertible and carries `S⁻` to `S⁺`, and the other eigenspaces are zero. -/
private theorem defect_eq_zero (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (ξ : GroupLieAlgebra IO EuclideanOrthogonal) (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    defect ξ ψ = 0 := by
  rcases eq_or_ne ε 1 with rfl | h1
  · exact defect_eq_zero_of_eq_one h₂ ξ ψ
  rcases eq_or_ne ε (-1) with rfl | hm1
  · -- On `S⁻`, `c(b₀) c(b₀) ψ = -ψ` with `c(b₀) ψ ∈ S⁺`.
    have h₁ : (1 : ℂ) = -(-1) := by norm_num
    have h₁' : (-1 : ℂ) = -1 := rfl
    have hψ : cliffordMul h₁' (b 0) (cliffordMul h₁ (b 0) ψ) = -ψ := by
      rw [cliffordMul_cliffordMul, b.norm_eq_one]
      simp
    have h := defect_cliffordMul h₁' ξ (b 0) (cliffordMul h₁ (b 0) ψ)
    rw [hψ, defect_eq_zero_of_eq_one h₂ ξ, map_zero, defect_def] at h
    simp only [map_neg, Submodule.coe_neg] at h
    rw [defect_def, ← neg_eq_zero, ← h]
    abel
  · -- Otherwise `S^ε = 0`, since `Γ` is an involution and `ε * ε ≠ 1`.
    have hne : ε * ε - 1 ≠ 0 := by
      have h : ε * ε - 1 = (ε - 1) * (ε + 1) := by ring
      rw [h]
      exact mul_ne_zero (sub_ne_zero.mpr h1) fun h ↦ hm1 (by linear_combination h)
    have hbot := Module.End.eigenspace_eq_bot_of_involutive (map_chirality_involutive o hQ ρ)
      (IsSMulRegular.of_ne_zero (M := W) hne)
    have hψ : ψ = 0 := by
      apply toEigenspace.injective
      apply Subtype.ext
      rw [map_zero, Submodule.coe_zero, ← Submodule.mem_bot ℂ, ← hbot]
      exact (toEigenspace ψ).property
    subst hψ
    simp [defect_def]

/-- **The infinitesimal half-spin representation.** Let `ξ ∈ o(4)`, with infinitesimal rotation
`A` of `V` read through the orthonormal basis `b` (`OrthonormalBasis.orthogonalLieAlgebraEnd`).
When the positive half-spinors `W⁺` have complex dimension two, the element `e⁻¹(ξ, 0)` of
`spinᶜ(4)`, the lift of `ξ` through the isomorphism `e : spinᶜ(4) ≃ o(4) × u(1)` with no
determinant component, acts on the model half-spinor space `S^ε`, for every `ε`, by the Clifford
action of the spin lift of `A`:

`e⁻¹(ξ, 0) ψ = ¼ ∑ₖ c(bₖ) c(A bₖ) ψ`.

This is the identification of the action `ρ_*` of the spin Lie algebra on spinors used to read
the curvature `ρ_*(R) + (F_A / 2) Id` of a `Spinᶜ` connection as Clifford multiplication. -/
theorem fundamentalLinearMap_realToOrthogonalProdDetGroupLieAlgebraEquiv_symm_prod_zero
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ξ : GroupLieAlgebra IO EuclideanOrthogonal)
    (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    (toEigenspace (fundamentalLinearMap IC SpinC (o.HalfSpinModel hQ b ρ hρ ε) ((eO).symm (ξ, 0))
        ψ) : W) =
      ρ ((4 : ℝ)⁻¹ • ∑ k, ι Q (b k) * ι Q (b.orthogonalLieAlgebraEnd ξ (b k)))
        (toEigenspace ψ : W) :=
  sub_eq_zero.mp (defect_eq_zero h₂ ξ ψ)

end Infinitesimal

end Orientation.HalfSpinModel
