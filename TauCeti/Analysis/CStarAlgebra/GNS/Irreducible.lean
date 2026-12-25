/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible
public import TauCeti.Analysis.CStarAlgebra.State.Space
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Analysis.CStarAlgebra.GNS.VectorFunctional
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# The GNS representation of a pure state is irreducible

Let `φ` be a pure state of a unital C⋆-algebra `A`, that is, an extreme point of the state space.
The GNS representation of `φ` is irreducible
(`TauCeti.isIrreducible_gnsNonUnitalStarAlgHom_of_mem_extremePoints_stateSpace`).

Let `Ω` be the cyclic vector and `P` the projection onto a closed invariant subspace. `P` lies in
the commutant of the representation, so `a ↦ ⟪Ω, P (a Ω)⟫` and `a ↦ ⟪Ω, (1 - P) (a Ω)⟫` are positive
functionals with sum `φ`. If neither vanishes, `φ` lies strictly between their normalizations, so
the first is `t • φ` with `0 < t < 1`. An operator of the commutant is determined by its functional,
so `P = t • 1`, which is not a projection.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.4.8.
-/

public section

open WeakDual
open scoped ComplexOrder InnerProductSpace

namespace TauCeti

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The vector functional of a projection `P` takes the value `‖P Ω‖ ^ 2` at `1`, where `Ω` is the
cyclic vector. -/
private theorem gnsVectorFunctional_one_of_isStarProjection (f : A →ₚ[ℂ] ℂ)
    {P : f.GNS →L[ℂ] f.GNS} (hP : IsStarProjection P) :
    f.gnsVectorFunctional P 1 = ((‖P f.gnsVector‖ ^ 2 : ℝ) : ℂ) := by
  have h : ⟪f.gnsVector, P f.gnsVector⟫_ℂ = ⟪P f.gnsVector, P f.gnsVector⟫_ℂ := by
    conv_lhs => rw [← hP.isIdempotentElem.eq, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hP.isSelfAdjoint.star_eq]
  rw [PositiveLinearMap.gnsVectorFunctional_apply, map_one, one_apply_eq_self, h,
    inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The normalized vector functional of a projection in the commutant that does not kill the cyclic
vector is a state. -/
private theorem toWeakDual_smul_gnsVectorFunctional_mem_stateSpace (f : A →ₚ[ℂ] ℂ)
    {P : f.GNS →L[ℂ] f.GNS} (hP : IsStarProjection P)
    (hcomm : P ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) (h₀ : P f.gnsVector ≠ 0) :
    StrongDual.toWeakDual ((‖P f.gnsVector‖ ^ 2 : ℝ)⁻¹ • f.gnsVectorFunctional P) ∈
      stateSpace A := by
  have hpos : (0 : ℝ) < ‖P f.gnsVector‖ ^ 2 := by positivity
  refine mem_stateSpace_iff_map_one.mpr ⟨fun a ha ↦ ?_, ?_⟩
  · exact smul_nonneg (inv_nonneg.mpr hpos.le) (f.gnsVectorFunctional_nonneg hcomm
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hP.nonneg) ha)
  · rw [StrongDual.toWeakDual_apply, smul_apply, gnsVectorFunctional_one_of_isStarProjection f hP,
      Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

/-- For a projection `P` in the commutant of the GNS representation of a pure state with cyclic
vector `Ω`, either `P Ω = 0` or `P Ω = Ω`. -/
private theorem apply_gnsVector_eq_zero_or_eq_self {φ : WeakDual ℂ A}
    (hφ : φ ∈ (stateSpace A).extremePoints ℝ) {f : A →ₚ[ℂ] ℂ} (hf : ∀ a, f a = φ a)
    {P : f.GNS →L[ℂ] f.GNS} (hP : IsStarProjection P)
    (hcomm : P ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) :
    P f.gnsVector = 0 ∨ P f.gnsVector = f.gnsVector := by
  have hf₁ : f 1 = 1 := (hf 1).trans (map_one_of_mem_stateSpace hφ.1)
  set Ω := f.gnsVector
  have hΩ : ‖Ω‖ = 1 := f.norm_gnsVector hf₁
  have hcomm' : 1 - P ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom) :=
    fun x hx ↦ by rw [mul_sub, sub_mul, mul_one, one_mul, hcomm x hx]
  have hsum (a : A) : f.gnsVectorFunctional P a + f.gnsVectorFunctional (1 - P) a = φ a := by
    rw [f.gnsVectorFunctional_sub, sub_apply, add_sub_cancel, f.gnsVectorFunctional_one, hf]
  by_cases h₀ : P Ω = 0
  · exact .inl h₀
  by_cases h₁ : (1 - P) Ω = 0
  · exact .inr (sub_eq_zero.mp h₁).symm
  exfalso
  have hadd : ‖P Ω‖ ^ 2 + ‖(1 - P) Ω‖ ^ 2 = 1 := by
    have h := hsum 1
    rw [gnsVectorFunctional_one_of_isStarProjection f hP,
      gnsVectorFunctional_one_of_isStarProjection f hP.one_sub, map_one_of_mem_stateSpace hφ.1] at h
    exact_mod_cast h
  have ht : (0 : ℝ) < ‖P Ω‖ ^ 2 := by positivity
  have ht' : (0 : ℝ) < ‖(1 - P) Ω‖ ^ 2 := by positivity
  have hseg : φ ∈ openSegment ℝ
      (StrongDual.toWeakDual ((‖P Ω‖ ^ 2 : ℝ)⁻¹ • f.gnsVectorFunctional P))
      (StrongDual.toWeakDual ((‖(1 - P) Ω‖ ^ 2 : ℝ)⁻¹ • f.gnsVectorFunctional (1 - P))) := by
    refine ⟨_, _, ht, ht', hadd, DFunLike.ext _ _ fun a ↦ ?_⟩
    rw [← hsum a]
    exact congrArg₂ (· + ·) (smul_inv_smul₀ ht.ne' (f.gnsVectorFunctional P a))
      (smul_inv_smul₀ ht'.ne' (f.gnsVectorFunctional (1 - P) a))
  have heq := ((mem_extremePoints.mp hφ).2 _
    (toWeakDual_smul_gnsVectorFunctional_mem_stateSpace f hP hcomm h₀) _
    (toWeakDual_smul_gnsVectorFunctional_mem_stateSpace f hP.one_sub hcomm' h₁) hseg).1
  -- so `P` and the scalar `‖P Ω‖ ^ 2` have the same functional
  have hscalar : P = ((‖P Ω‖ ^ 2 : ℝ) : ℂ) • (1 : f.GNS →L[ℂ] f.GNS) := by
    refine f.eq_of_gnsVectorFunctional_eq hcomm
      (fun S _ ↦ by rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
      (ContinuousLinearMap.ext fun a ↦ ?_)
    have ha := DFunLike.congr_fun heq a
    rw [f.gnsVectorFunctional_smul, smul_apply, f.gnsVectorFunctional_one, hf, ← ha]
    exact (smul_inv_smul₀ ht.ne' (f.gnsVectorFunctional P a)).symm
  -- a scalar projection of norm `< 1` at `Ω` vanishes there
  have hnorm : ‖P Ω‖ = ‖P Ω‖ ^ 2 := by
    conv_lhs => rw [hscalar]
    rw [smul_apply, one_apply_eq_self, norm_smul, hΩ, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
  have h : ‖P Ω‖ = 1 := by
    have h' : ‖P Ω‖ ≠ 0 := norm_ne_zero_iff.mpr h₀
    exact mul_left_cancel₀ h' (by rw [mul_one, ← sq, ← hnorm])
  rw [h] at hadd
  linarith

/-- **The GNS representation of a pure state is irreducible** (Blackadar II.6.4.8). -/
theorem isIrreducible_gnsNonUnitalStarAlgHom_of_mem_extremePoints_stateSpace {φ : stateSpace A}
    (hφ : (φ : WeakDual ℂ A) ∈ (stateSpace A).extremePoints ℝ) :
    (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom.IsIrreducible := by
  set f := StateSpace.toPositiveLinearMap φ with hf
  have hf₁ : f 1 = 1 := by simpa [hf] using map_one_of_mem_stateSpace φ.property
  have hΩ : f.gnsVector ≠ 0 := norm_ne_zero_iff.mp (by simp [f.norm_gnsVector hf₁])
  refine ⟨⟨1, fun h ↦ hΩ ?_⟩, fun S hS hinv ↦ ?_⟩
  · rw [← one_apply_eq_self (F := f.GNS →L[ℂ] f.GNS) f.gnsVector, ← map_one f.gnsStarAlgHom]
    exact DFunLike.congr_fun h f.gnsVector
  · have := hS.completeSpace_coe
    have hcomm : S.starProjection ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom) := by
      rintro _ ⟨a, rfl⟩
      exact (NonUnitalStarAlgHom.commute_starProjection_of_forall_apply_mem hinv a).eq.symm
    refine (apply_gnsVector_eq_zero_or_eq_self hφ (fun a ↦ by simp [hf])
      isStarProjection_starProjection hcomm).imp (fun h ↦ ?_) fun h ↦ ?_
    · have h' := f.eq_zero_of_apply_gnsVector_eq_zero hcomm h
      rwa [← Submodule.starProjection_bot, Submodule.starProjection_inj] at h'
    · have h' := f.eq_of_apply_gnsVector_eq hcomm (Set.one_mem_centralizer) (h.trans rfl)
      rwa [← Submodule.starProjection_top', Submodule.starProjection_inj] at h'

end TauCeti
