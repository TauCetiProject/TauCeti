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

For a conjugation fixing the vector and `N = M`, the inclusion at time zero gives
`J M J = M′`. Transporting the inclusion at opposite times gives invariance under
the modular unitaries, without any continuity assumption.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Lemma 4.9 and Theorem 4.2.
-/

open StarSubalgebra
open scoped InnerProductSpace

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
    obtain ⟨b, c, hb, sb, hc, sc, rfl⟩ := exists_isSelfAdjoint_add_smul hy
    simp only [add_apply, smul_apply, map_add, map_smul, inner_add_right, inner_smul_right,
      sa a ha s b hb sb, sa a ha s c hc sc]
  obtain ⟨a, b, ha, sa, hb, sb, rfl⟩ := exists_isSelfAdjoint_add_smul hx
  simp only [map_add, map_smulₛₗ, add_apply, smul_apply, RingHom.id_apply, inner_add_right,
    inner_smul_right, one a ha sa, one b hb sb]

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

/-- Under the same orbit condition for an involutive antiunitary, the inclusion
`U t (J M′ J) (U t)⁻¹ ⊆ N` at all times gives `J N J = M′` and invariance of `N`.
The family only needs to start at the identity and take opposite times to inverses. -/
public theorem IsSeparating.commutant_and_stabilizes {G : Type*} [Zero G] [Neg G]
    {N : VonNeumannAlgebra H} {J : H ≃ₗᵢ⋆[ℂ] H} (hs : M.IsSeparating Ω)
    (hj : Function.Involutive J)
    (geo : ∀ v ∈ M.selfAdjointOrbitClosure Ω, J v ∈ (N.selfAdjointOrbitClosure (J Ω)).symplComp)
    (U : G → H ≃ₗᵢ[ℂ] H) (hzero : ∀ v, U 0 v = v)
    (hinv : ∀ t, U (-t) = (U t).symm)
    (ht : ∀ t y, y ∈ M.commutant → (U t).conjStarAlgEquiv (J.conjOperator y) ∈ N) :
    (∀ y : H →L[ℂ] H, y ∈ M.commutant ↔ ∃ x ∈ N, ∀ v, y v = J (x (J v))) ∧
    (∀ (t : G) (y : H →L[ℂ] H), y ∈ N ↔ ∃ x ∈ N, ∀ v, y v = U t (x (U (-t) v))) := by
  have hJ : J.symm = J := LinearIsometryEquiv.ext fun v => J.symm_apply_eq.mpr (hj v).symm
  have incl (y) (hy : y ∈ M.commutant) : J.conjOperator y ∈ N := by
    have h0 : U 0 = .refl ℂ H := LinearIsometryEquiv.ext hzero
    simpa only [h0, LinearIsometryEquiv.conjStarAlgEquiv_refl, StarAlgEquiv.coe_refl, id_eq]
      using ht 0 y hy
  have eq := hs.conjOperator_mem_iff geo incl
  have stable (t : G) (x) (hx : x ∈ N) : (U t).conjStarAlgEquiv x ∈ N := by
    obtain ⟨y, rfl⟩ := J.conjOperator.surjective x
    exact ht t y ((eq y).mp hx)
  constructor
  · intro y
    refine ⟨fun hy => ⟨_, incl y hy, fun v => ?_⟩, ?_⟩
    · simp only [J.conjOperator_apply, J.symm_apply_apply, hj _]
    · rintro ⟨x, hx, e⟩
      apply (eq y).mp
      have he : J.conjOperator y = x := by
        ext v
        simp only [J.conjOperator_apply, hJ, e, hj _]
      rwa [he]
  · intro t y
    refine ⟨fun hy => ⟨_, stable (-t) y hy, fun v => ?_⟩, ?_⟩
    · simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hinv,
        LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    · rintro ⟨x, hx, e⟩
      have he : y = (U t).conjStarAlgEquiv x := by
        ext v
        rw [e, hinv, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
      exact he.symm ▸ stable t x hx

end VonNeumannAlgebra
