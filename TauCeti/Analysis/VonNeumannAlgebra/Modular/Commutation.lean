/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Modular.StandardOrbit
public import TauCeti.Analysis.InnerProductSpace.ConjOperator
import TauCeti.Analysis.VonNeumannAlgebra.Basic

/-!
# The commutant equality from the transported inclusion

Let an antiunitary `J` take the closed self-adjoint orbit of `Ω` for `M` into the
symplectic complement of the corresponding orbit of `J Ω` for `N`. If `Ω` separates
`M`, then the inclusion `J M′ J⁻¹ ⊆ N` is an equality. Symplectic orthogonality
allows us to exchange the two operators in a vector coefficient. Both test vectors
can then range over the dense orbit `J (M′ Ω)`.

If a unitary `V` on the target space and its inverse also carry `J M′ J⁻¹` into `N`
by conjugation, then `V N V⁻¹ = N`. For a modular unitary group, these three inclusions
are the transported inclusion at times zero, `t` and `-t`. Neither result requires
`J` to be an involution or to fix the vector.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Lemma 4.9 and Theorem 4.2.
-/

open StarSubalgebra
open scoped ComplexStarModule InnerProductSpace

namespace VonNeumannAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {Ω : H} {J : H ≃ₗᵢ⋆[ℂ] K}

private theorem inner_conjOperator_apply_comm (M : VonNeumannAlgebra H)
    (geo : ∀ v ∈ M.selfAdjointOrbitClosure Ω, J v ∈ (N.selfAdjointOrbitClosure (J Ω)).symplComp)
    {x : H →L[ℂ] H} {y : K →L[ℂ] K} (hx : x ∈ M) (hy : y ∈ N) :
    ⟪J Ω, J.conjOperator x (y (J Ω))⟫_ℂ = ⟪J Ω, y (J.conjOperator x (J Ω))⟫_ℂ := by
  have sa (a : H →L[ℂ] H) (ha : a ∈ M) (sa : IsSelfAdjoint a)
      (b : K →L[ℂ] K) (hb : b ∈ N) (sb : IsSelfAdjoint b) :
      ⟪J Ω, J.conjOperator a (b (J Ω))⟫_ℂ = ⟪J Ω, b (J.conjOperator a (J Ω))⟫_ℂ := by
    have h := mem_symplComp_selfAdjointOrbitClosure_iff.mp
      (geo _ (mem_selfAdjointOrbitClosure (M := M.toStarSubalgebra) ha sa)) b hb sb
    have s : IsSelfAdjoint (J.conjOperator a) := by
      rw [isSelfAdjoint_iff, ← J.conjOperator_star, sa.star_eq]
    rw [← (J.conjOperator a).adjoint_inner_left, s.adjoint_eq]
    conv_rhs => rw [← b.adjoint_inner_left, sb.adjoint_eq]
    rw [J.conjOperator_apply, J.symm_apply_apply]
    exact (inner_conj_symm _ _).symm.trans (Complex.conj_eq_iff_im.mpr h)
  have one (a : H →L[ℂ] H) (ha : a ∈ M) (s : IsSelfAdjoint a) :
      ⟪J Ω, J.conjOperator a (y (J Ω))⟫_ℂ = ⟪J Ω, y (J.conjOperator a (J Ω))⟫_ℂ := by
    rw [← realPart_add_I_smul_imaginaryPart y]
    simp only [add_apply, smul_apply, map_add, map_smul, inner_add_right, inner_smul_right,
      sa a ha s _ (realPart_mem hy) (ℜ y).property,
      sa a ha s _ (imaginaryPart_mem hy) (ℑ y).property]
  rw [← realPart_add_I_smul_imaginaryPart x]
  simp only [map_add, map_smulₛₗ, add_apply, smul_apply, RingHom.id_apply, inner_add_right,
    inner_smul_right, one _ (realPart_mem hx) (ℜ x).property,
    one _ (imaginaryPart_mem hx) (ℑ x).property]

/-- If `J` takes the closed self-adjoint orbit into the symplectic complement of the
target orbit, then `J M′ J⁻¹ ⊆ N` forces equality. Only the source vector must separate
its algebra. -/
public theorem IsSeparating.conjOperator_mem_iff (hs : M.IsSeparating Ω)
    (geo : ∀ v ∈ M.selfAdjointOrbitClosure Ω, J v ∈ (N.selfAdjointOrbitClosure (J Ω)).symplComp)
    (incl : ∀ y ∈ M.commutant, J.conjOperator y ∈ N) (y : H →L[ℂ] H) :
    J.conjOperator y ∈ N ↔ y ∈ M.commutant := by
  refine ⟨fun hy => mem_commutant_iff.mpr fun x hx => ?_, incl y⟩
  have hc : DenseRange (fun c : M.commutant => c.val Ω) :=
    ((M.isSeparating_iff_isCyclic_commutant Ω).mp hs).dense
  have dense : DenseRange (fun c : M.commutant => J.conjOperator c.val (J Ω)) := by
    simp only [LinearIsometryEquiv.conjOperator_apply, J.symm_apply_apply]
    exact J.surjective.denseRange.comp hc J.continuous
  have comm (c : H →L[ℂ] H) (hc : c ∈ M.commutant) (v : K) :
      J.conjOperator x (J.conjOperator c v) = J.conjOperator c (J.conjOperator x v) := by
    have h : Commute x c := mem_commutant_iff.mp hc x hx
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, (J.commute_conjOperator_iff.mpr h).eq]
  apply J.conjOperator.injective
  rw [J.conjOperator_mul, J.conjOperator_mul]
  refine ContinuousLinearMap.ext (congrFun (dense.equalizer (by fun_prop) (by fun_prop) ?_))
  funext d
  apply dense.eq_of_inner_right ℂ
  intro c
  -- Insert the two test operators into the coefficient before exchanging the factors.
  have h := inner_conjOperator_apply_comm M geo hx
    (mul_mem (mul_mem (star_mem (incl _ c.property)) hy) (incl _ d.property))
  have hc' := comm _ (star_mem c.property)
  rw [J.conjOperator_star] at hc'
  simp only [Function.comp_apply, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, comm _ d.property]
  simp only [mul_apply_eq_comp, hc'] at h
  exact h

/-- Under the orbit and inclusion hypotheses of `IsSeparating.conjOperator_mem_iff`,
a unitary `V` preserves `N` by conjugation if both `V` and `V⁻¹` conjugate `J M′ J⁻¹` into `N`. -/
public theorem IsSeparating.conjStarAlgEquiv_mem_iff (hs : M.IsSeparating Ω)
    (geo : ∀ v ∈ M.selfAdjointOrbitClosure Ω, J v ∈ (N.selfAdjointOrbitClosure (J Ω)).symplComp)
    (incl : ∀ y ∈ M.commutant, J.conjOperator y ∈ N) (V : K ≃ₗᵢ[ℂ] K)
    (hV : ∀ y ∈ M.commutant, V.conjStarAlgEquiv (J.conjOperator y) ∈ N)
    (hinv : ∀ y ∈ M.commutant, V.symm.conjStarAlgEquiv (J.conjOperator y) ∈ N)
    (x : K →L[ℂ] K) : V.conjStarAlgEquiv x ∈ N ↔ x ∈ N := by
  have maps (U : K ≃ₗᵢ[ℂ] K)
      (hU : ∀ y ∈ M.commutant, U.conjStarAlgEquiv (J.conjOperator y) ∈ N)
      (z : K →L[ℂ] K) (hz : z ∈ N) : U.conjStarAlgEquiv z ∈ N := by
    obtain ⟨y, rfl⟩ := J.conjOperator.surjective z
    exact hU y ((hs.conjOperator_mem_iff geo incl y).mp hz)
  refine ⟨fun hx => ?_, maps V hV x⟩
  simpa only [← V.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply] using
    maps V.symm hinv _ hx

end VonNeumannAlgebra
