/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Unitary

/-!
# Logarithms of unitary maps of an orthogonal complex structure

Let `J` be an orthogonal complex structure on a finite-dimensional real inner product space `V`.
A real-linear isometry `C` of `V` commuting with `J` is a unitary map of the Hermitian space
`(V, J)`, so it has a logarithm in the unitary Lie algebra: `C = exp L` for a skew-adjoint `L`
commuting with `J` (`TauCeti.AlmostComplexStructure.exists_exp_eq_of_commute`). It is the
real-linear map underlying `i H` for the self-adjoint logarithm `H` of `C`
(`Unitary.exp_I_smul_borelArg`), on the complex inner product space `J.complexInnerProductSpace`.

A map `C` commuting with `J` and preserving the form `⟪J ·, ·⟫` is such an isometry
(`TauCeti.AlmostComplexStructure.norm_map_of_commute`, in
`TauCeti/Geometry/Symplectic/Complex/InnerProductSpace.lean`). The maps `exp (t L)` of a
skew-adjoint `L` are isometries (`LinearMap.IsSkewAdjoint.apply_exp_apply_exp`, for the
inner product as a bilinear form), commuting with `J` when `L` does, and joining `1` to `C`.
Correcting a path of complex frames by them removes a unitary monodromy `C`, which is how unitary
frames along a periodic orbit are made compatible with the return map
(`TauCeti.exists_unitary_frame`).

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition, Springer GTM 222,
  2015, Chapter 2 (the matrix exponential and the unitary group).
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace AlmostComplexStructure

/-- **Unitary logarithm.** For an orthogonal complex structure `J` on a finite-dimensional real
inner product space, every isometry `C` commuting with `J` is `exp L` for a skew-adjoint real
map `L` commuting with `J`. -/
theorem exists_exp_eq_of_commute (J : AlmostComplexStructure V) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    {C : V →L[ℝ] V} (hC : ∀ v, ‖C v‖ = ‖v‖) (hCJ : ∀ v, C (J v) = J (C v)) :
    ∃ L : V →L[ℝ] V, (∀ v, L (J v) = J (L v)) ∧ (∀ v w, ⟪L v, w⟫ = -⟪v, L w⟫) ∧
      NormedSpace.exp L = C := by
  let := J.complexInnerProductSpace hJ
  have := J.complexInnerProductSpace_isScalarTower hJ
  have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
  have hI (v : V) : Complex.I • v = J v := by
    rw [J.complexInnerProductSpace_smul_def hJ]
    simp
  have hre (v w : V) : ⟪v, w⟫ = (inner ℂ v w).re := by
    simp [J.complexInnerProductSpace_inner hJ]
  -- `C` is complex linear, hence a unitary map of the Hermitian space `(V, J)`.
  let Cc : V →ₗᵢ[ℂ] V :=
    { toFun := C
      map_add' := C.map_add
      map_smul' := fun z v => by
        simp only [J.complexInnerProductSpace_smul_def hJ, map_add, map_smul, hCJ, RingHom.id_apply]
      norm_map' := hC }
  let u : unitary (V →L[ℂ] V) := Unitary.linearIsometryEquiv.symm (Cc.toLinearIsometryEquiv rfl)
  have hu (v : V) : (u : V →L[ℂ] V) v = C v := by
    simp [u, Cc, LinearIsometry.toLinearIsometryEquiv_apply]
  set Lc : V →L[ℂ] V := Complex.I • (Unitary.borelArg u : V →L[ℂ] V)
  have hLc : ContinuousLinearMap.adjoint Lc = -Lc := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul,
      (Unitary.borelArg u).property.star_eq]
    simp [Lc]
  -- Restricting scalars is a continuous ring homomorphism, so it commutes with `exp`.
  let f : (V →L[ℂ] V) →+* (V →L[ℝ] V) :=
    { toFun := ContinuousLinearMap.restrictScalars ℝ
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Continuous f := (ContinuousLinearMap.restrictScalarsIsometry ℂ V V ℝ ℝ).continuous
  refine ⟨Lc.restrictScalars ℝ, fun v => ?_, fun v w => ?_, ?_⟩
  · rw [ContinuousLinearMap.coe_restrictScalars', ← hI, ← hI, map_smul]
  · rw [ContinuousLinearMap.coe_restrictScalars', hre, hre,
      ← ContinuousLinearMap.adjoint_inner_right, hLc]
    simp
  · let +nondep : NormedAlgebra ℚ (V →L[ℂ] V) := .restrictScalars ℚ ℂ _
    let +nondep : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
    refine (NormedSpace.map_exp f hf Lc).symm.trans ?_
    rw [Unitary.exp_I_smul_borelArg]
    ext v
    -- `f` is `restrictScalars ℝ` by construction.
    change (u : V →L[ℂ] V).restrictScalars ℝ v = C v
    rw [ContinuousLinearMap.coe_restrictScalars', hu]

end AlmostComplexStructure

end TauCeti
