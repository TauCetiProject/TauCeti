/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Modular.StandardOrbit
public import TauCeti.Analysis.InnerProductSpace.ConjOperator
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Logic.Equiv.Set

/-!
# The commutant equality from the transported inclusion

Let `M` be a concrete von Neumann algebra and `N` a complex star subalgebra of bounded
operators on a possibly different Hilbert space. No topological closure of `N` is assumed.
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

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : StarSubalgebra ℂ (K →L[ℂ] K)} {Ω : H} {J : H ≃ₗᵢ⋆[ℂ] K}

namespace StarSubalgebra

private theorem inner_conjOperator_apply_comm (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (geo : ∀ v ∈ M.selfAdjointOrbitClosure Ω, J v ∈ (N.selfAdjointOrbitClosure (J Ω)).symplComp)
    (x : M) (y : N) :
    ⟪J Ω, J.conjOperator (M.subtype x) (N.subtype y (J Ω))⟫_ℂ =
      ⟪J Ω, N.subtype y (J.conjOperator (M.subtype x) (J Ω))⟫_ℂ := by
  have sa (a : selfAdjoint M) (b : selfAdjoint N) :
      ⟪J Ω, J.conjOperator (M.subtype a) (N.subtype b (J Ω))⟫_ℂ =
        ⟪J Ω, N.subtype b (J.conjOperator (M.subtype a) (J Ω))⟫_ℂ := by
    have ha := a.property.map M.subtype
    have hb := b.property.map N.subtype
    have h := mem_symplComp_selfAdjointOrbitClosure_iff.mp
      (geo _ (mem_selfAdjointOrbitClosure (Subtype.property _) ha)) _ (Subtype.property _) hb
    have s : IsSelfAdjoint (J.conjOperator (M.subtype a)) := by
      rw [isSelfAdjoint_iff, ← J.conjOperator_star, ha.star_eq]
    rw [← s.isSymmetric.apply_clm (J Ω), ← hb.isSymmetric.apply_clm (J Ω)]
    rw [J.conjOperator_apply, J.symm_apply_apply]
    exact (inner_conj_symm _ _).symm.trans (Complex.conj_eq_iff_im.mpr h)
  have one (a : selfAdjoint M) :
      ⟪J Ω, J.conjOperator (M.subtype a) (N.subtype y (J Ω))⟫_ℂ =
        ⟪J Ω, N.subtype y (J.conjOperator (M.subtype a) (J Ω))⟫_ℂ := by
    rw [← realPart_add_I_smul_imaginaryPart y]
    simp only [map_add, map_smul, add_apply, smul_apply, inner_add_right, inner_smul_right,
      sa a (ℜ y), sa a (ℑ y)]
  rw [← realPart_add_I_smul_imaginaryPart x]
  simp only [map_add, map_smulₛₗ, add_apply, smul_apply, RingHom.id_apply, inner_add_right,
    inner_smul_right, one (ℜ x), one (ℑ x)]

end StarSubalgebra

namespace VonNeumannAlgebra

variable {M : VonNeumannAlgebra H}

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
    exact (J.commute_conjOperator_iff.mpr h).apply_apply v
  rw [← commute_iff_eq, ← J.commute_conjOperator_iff, commute_iff_eq]
  refine ContinuousLinearMap.ext (congrFun (dense.equalizer (by fun_prop) (by fun_prop) ?_))
  funext d
  apply dense.eq_of_inner_right ℂ
  intro c
  -- Insert the two test operators into the coefficient before exchanging the factors.
  have h := inner_conjOperator_apply_comm M.toStarSubalgebra geo ⟨x, hx⟩
    ⟨_, mul_mem (mul_mem (star_mem (incl _ c.property)) hy) (incl _ d.property)⟩
  have hc' := comm _ (star_mem c.property)
  rw [J.conjOperator_star] at hc'
  simp only [Function.comp_apply, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, comm _ d.property]
  simp only [StarSubalgebra.subtype_apply, mul_apply_eq_comp, hc'] at h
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
      (hU : ∀ y ∈ M.commutant, U.conjStarAlgEquiv (J.conjOperator y) ∈ N) :
      Set.MapsTo U.conjStarAlgEquiv (N : Set _) (N : Set _) := by
    intro z hz
    obtain ⟨y, rfl⟩ := J.conjOperator.surjective z
    exact hU y ((hs.conjOperator_mem_iff geo incl y).mp hz)
  have h := Equiv.forall_apply_mem_iff_iff_mapsTo
    (V.conjStarAlgEquiv.toAlgEquiv : (K →L[ℂ] K) ≃ (K →L[ℂ] K)) (N : Set _) (N : Set _)
  simp only [AlgEquiv.symm_toEquiv_eq_symm, AlgEquiv.coe_toEquiv, StarAlgEquiv.coe_toAlgEquiv,
    StarAlgEquiv.coe_symm_toAlgEquiv, V.symm_conjStarAlgEquiv] at h
  exact h.mpr ⟨maps V hV, maps V.symm hinv⟩ x

end VonNeumannAlgebra
