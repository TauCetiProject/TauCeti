/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Character
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor
import TauCeti.Algebra.Lie.ExteriorPower

/-!
# The trace of the infinitesimal half-spin action of `Spinᶜ(4)`

`Spinᶜ(4)` acts on the half-spinors `S^ε` (`Orientation.HalfSpinModel`), and on the determinant
model `ℂ` (`TauCeti.SpinCStructure.DeterminantModel`) through its determinant character
`det [s, z] = z²`. When `S^ε` has complex dimension two, `Spinᶜ(4)` acts on it with determinant
`det`. This file differentiates that statement: an element `ξ` of the Lie algebra of `Spinᶜ(4)` acts
on `S^ε` with complex trace `i Im (ι_* (d det ξ))`, where `ξ ↦ Im (ι_* (d det ξ))` is the real
weight of `det` (`ContinuousMonoidHom.groupLieAlgebraWeight`). The proof applies the Leibniz rule to
the equivariant pairing `(ψ, φ) ↦ ω(ψ, φ)` of a top-degree form `ω` on `S^ε`
(`TauCeti.SpinCStructure.halfSpinorDetPairing`), on which an endomorphism acts by its trace.

For a `Spinᶜ` connection this identifies the trace of the curvature of a half-spinor bundle with the
curvature of the determinant connection.

## Main results

* `TauCeti.SpinCStructure.fundamentalLinearMap_determinantModel_apply`: the infinitesimal action of
  `Spinᶜ(4)` on the determinant model.
* `TauCeti.SpinCStructure.trace_fundamentalEnd_halfSpinModel`: the trace of the infinitesimal
  action of `Spinᶜ(4)` on the half-spinors.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Manifold Module Module.End CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-- The real weight `ξ ↦ Im (ι_* (d det ξ))` of the determinant character of `Spinᶜ(4)`. -/
local notation "detWeight" => ContinuousMonoidHom.groupLieAlgebraWeight IC
  (detContinuousMonoidHom (realCliffordForm 4 0) hpos)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}

/-- **The infinitesimal action on the determinant model**: `ξ` acts by multiplication by `i` times
the real weight `Im (ι_* (d det ξ))` of the determinant character. -/
theorem fundamentalLinearMap_determinantModel_apply (ξ : GroupLieAlgebra IC SpinC)
    (z : DeterminantModel 4) :
    fundamentalLinearMap IC SpinC (DeterminantModel 4) ξ z = detWeight ξ • Complex.I • z :=
  ContinuousMonoidHom.fundamentalLinearMap_apply_eq_groupLieAlgebraWeight_smul _
    (fun g w ↦ by rw [DeterminantModel.smul_eq_det_smul, detContinuousMonoidHom_apply]) ξ z

/-- **The trace of the infinitesimal action on the half-spinors is the differential of the
determinant.** When `S^ε` has complex dimension two, an element `ξ` of the Lie algebra of
`Spinᶜ(4)` acts on it with complex trace `i Im (ι_* (d det ξ))`. -/
theorem trace_fundamentalEnd_halfSpinModel
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (ξ : GroupLieAlgebra IC SpinC) :
    LinearMap.trace ℂ (o.HalfSpinModel hQ b ρ hρ ε)
        (fundamentalEnd IC SpinC (o.HalfSpinModel hQ b ρ hρ ε) ℂ ξ) =
      detWeight ξ * Complex.I := by
  set T := fundamentalEnd IC SpinC (o.HalfSpinModel hQ b ρ hρ ε) ℂ ξ with hT
  have h₂' : finrank ℂ (o.HalfSpinModel hQ b ρ hρ ε) = 2 :=
    Orientation.HalfSpinModel.toEigenspace.toLinearEquiv.finrank_eq.trans h₂
  let e : Basis (Fin 2) ℂ (o.HalfSpinModel hQ b ρ hρ ε) := finBasisOfFinrankEq ℂ _ h₂'
  -- The determinant pairing `(ψ, φ) ↦ ω(ψ, φ)` is equivariant, so `ξ` acts on it by the Leibniz
  -- rule, which on a top-degree form is multiplication by the trace.
  have hleib : fundamentalLinearMap IC SpinC (DeterminantModel 4) ξ
      (halfSpinorDetPairing e.det (e 0) (e 1)) =
        halfSpinorDetPairing e.det (T (e 0)) (e 1) +
          halfSpinorDetPairing e.det (e 0) (T (e 1)) := by
    rw [hT, fundamentalEnd_apply, fundamentalEnd_apply]
    exact ContinuousLinearMap.fundamentalLinearMap_apply_apply_eq_add
      (I := IC) (G := SpinC) ((halfSpinorDetPairing e.det).bilinearRestrictScalars ℝ ℝ)
      (halfSpinorDetPairing_smul_smul h₂ e.det) ξ (e 0) (e 1)
  -- `alternatingDerivation_eq_trace_smul` is stated for forms on `Fin (finrank ℂ _)`, while `e.det`
  -- is a form on `Fin 2`; generalising the dimension to `n` transports it along `h₂'`.
  have htop : ∀ (n : ℕ), finrank ℂ (o.HalfSpinModel hQ b ρ hρ ε) = n →
      ∀ f : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin n]→ₗ[ℂ] ℂ,
        T.alternatingDerivation f = LinearMap.trace ℂ _ T • f := by
    rintro _ rfl f
    exact T.alternatingDerivation_eq_trace_smul f
  have htr := congrArg (fun f ↦ f e) (htop 2 h₂' e.det)
  have hu₀ : Function.update e 0 (T (e 0)) = ![T (e 0), e 1] := by
    ext i; fin_cases i <;> rfl
  have hu₁ : Function.update e 1 (T (e 1)) = ![e 0, T (e 1)] := by
    ext i; fin_cases i <;> rfl
  have he : ![e 0, e 1] = e := by ext i; fin_cases i <;> rfl
  simp only [LinearMap.alternatingDerivation_apply, Fin.sum_univ_two, hu₀, hu₁,
    smul_apply, Basis.det_self, smul_eq_mul, mul_one] at htr
  simp only [halfSpinorDetPairing_apply, he, Basis.det_self,
    fundamentalLinearMap_determinantModel_apply, ← map_add, htr] at hleib
  have h := congrArg DeterminantModel.toComplex hleib
  rw [LinearIsometryEquiv.apply_symm_apply, ← Complex.coe_smul, _root_.map_smul,
    _root_.map_smul,
    LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul, mul_one] at h
  exact h.symm

end TauCeti.SpinCStructure
