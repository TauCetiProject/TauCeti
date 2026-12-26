/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.TraceKernel
public import TauCeti.RingTheory.Idempotents.Basis

/-!
# Positive functionals from weights on a basis of idempotents

Let `A` be a unital C⋆-algebra with a finite basis `b` of orthogonal idempotents, so that `A` is
commutative and finite-dimensional. Then every `b i` is a projection
(`OrthogonalIdempotents.isStarProjection_basis`). An element is nonnegative exactly when its
coordinates are, so positive functionals `ψ` correspond to families of nonnegative *weights*
`ψ (b i)`. A positive functional is faithful exactly when all its
weights are positive, and it is a state exactly when they have sum `1`.

## Main declarations

* `OrthogonalIdempotents.nonneg_iff_basis_repr_nonneg`: an element is nonnegative exactly when its
  coordinates are;
* `PositiveContinuousLinearMap.ofWeights`: the positive functional with given nonnegative weights;
* `PositiveContinuousLinearMap.ext_basis`: positive functionals with equal weights are equal;
* `PositiveContinuousLinearMap.eq_ofWeights`: every positive functional is given by its weights;
* `PositiveContinuousLinearMap.isFaithfulTrace_iff_forall_basis_pos`: faithfulness is positivity of
  the weights;
* `PositiveContinuousLinearMap.opNorm_eq_one_iff_sum_eq_one`: a positive functional has norm
  one exactly when its weights have sum `1`.
-/

public section

open Module
open scoped ComplexOrder NNReal

variable {A ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {b : Basis ι ℂ A}

/-- In a unital C⋆-algebra with a finite basis of orthogonal idempotents, an element is nonnegative
exactly when all its coordinates are. -/
theorem OrthogonalIdempotents.nonneg_iff_basis_repr_nonneg [Finite ι]
    (hb : OrthogonalIdempotents b) {a : A} :
    0 ≤ a ↔ ∀ i, 0 ≤ b.repr a i := by
  have := Fintype.ofFinite ι
  have hnonneg (i : ι) : 0 ≤ b i := (hb.isStarProjection_basis i).nonneg
  refine ⟨fun ha i ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    -- The coordinate of `star x` at `i` is the conjugate of that of `x`.
    have hx : b.repr (star x) i = star (b.repr x i) := by
      have h := congrArg star (hb.basis_mul x i)
      rw [star_mul, star_smul, (hb.isStarProjection_basis i).isSelfAdjoint.star_eq,
        hb.mul_basis] at h
      simpa using congrArg (b.repr · i) h
    rw [hb.basis_repr_mul, hx]
    exact star_mul_self_nonneg _
  · rw [← b.sum_repr a]
    exact Finset.sum_nonneg fun i _ ↦ smul_nonneg (h i) (hnonneg i)

namespace PositiveContinuousLinearMap

/-- Two positive continuous linear maps which agree on a basis are equal. -/
theorem ext_basis {R E F ι : Type*} [Semiring R]
    [AddCommMonoid E] [PartialOrder E] [TopologicalSpace E] [Module R E]
    [AddCommMonoid F] [PartialOrder F] [TopologicalSpace F] [Module R F]
    (b : Basis ι R E) {f g : E →P[R] F} (h : ∀ i, f (b i) = g (b i)) : f = g :=
  ext <| LinearMap.congr_fun <| b.ext (f₁ := (f : E →ₗ[R] F)) (f₂ := (g : E →ₗ[R] F)) h

section OfWeights

variable [Fintype ι] (hb : OrthogonalIdempotents b) (w : ι → ℝ≥0)

/-- The positive functional on a unital C⋆-algebra with a finite basis `b` of orthogonal idempotents
whose value at `b i` is `w i`. -/
noncomputable def ofWeights : A →P[ℂ] ℂ :=
  .ofClass <| PositiveLinearMap.mk₀ (∑ i, (w i : ℂ) • b.coord i) fun a ha ↦ by
    simpa using Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by simp) ((hb.nonneg_iff_basis_repr_nonneg).mp ha i)

/-- The value of the functional with weights `w` is the weighted sum of the coordinates. -/
theorem ofWeights_apply (a : A) : ofWeights hb w a = ∑ i, (w i : ℂ) * b.repr a i := by
  -- Mathlib has no evaluation lemma for `PositiveLinearMap.mk₀`; it evaluates as the linear map.
  have h : ofWeights hb w a = (∑ i, (w i : ℂ) • b.coord i) a := rfl
  simp [h]

/-- The functional with weights `w` takes the value `w i` at `b i`. -/
@[simp]
theorem ofWeights_basis (i : ι) : ofWeights hb w (b i) = w i := by
  classical
  simp [ofWeights_apply, Finsupp.single_apply]

/-- Every positive functional is the functional whose weights are its values, which are nonnegative
real numbers, at the members of the basis. -/
theorem eq_ofWeights (ψ : A →P[ℂ] ℂ) :
    ψ = ofWeights hb fun i ↦ (ψ (b i)).re.toNNReal :=
  ext_basis b fun i ↦ by
    have h : 0 ≤ ψ (b i) := map_nonneg ψ (hb.isStarProjection_basis i).nonneg
    rw [ofWeights_basis, Real.coe_toNNReal _ (Complex.nonneg_iff.mp h).1]
    exact Complex.eq_re_of_ofReal_le h

end OfWeights

variable {ψ : A →P[ℂ] ℂ}

/-- A positive functional on a unital C⋆-algebra with a finite basis of orthogonal idempotents is
faithful exactly when its value at every member of the basis is positive. -/
theorem isFaithfulTrace_iff_forall_basis_pos [Finite ι] (hb : OrthogonalIdempotents b) :
    ψ.IsFaithfulTrace ↔ ∀ i, 0 < ψ (b i) := by
  have := Fintype.ofFinite ι
  have hnonneg (i : ι) : 0 ≤ b i := (hb.isStarProjection_basis i).nonneg
  refine ⟨fun h i ↦ isFaithfulTrace_iff_map_pos.mp h _ ((hnonneg i).lt_of_ne' (b.ne_zero i)),
    fun h ↦ isFaithfulTrace_iff_eq_zero_of_nonneg.mpr fun a ha hψ ↦ ?_⟩
  have hc := (hb.nonneg_iff_basis_repr_nonneg).mp ha
  rw [← b.sum_repr a, map_sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
    simpa using mul_nonneg (hc i) (h i).le] at hψ
  refine b.ext_elem fun i ↦ ?_
  simpa [(h i).ne'] using hψ i (Finset.mem_univ i)

/-- A positive functional on a unital C⋆-algebra has norm one exactly when its values at a complete
orthogonal family of idempotents have sum `1`. -/
theorem opNorm_eq_one_iff_sum_eq_one [Fintype ι] {e : ι → A}
    (he : CompleteOrthogonalIdempotents e) :
    ‖(ψ : A →L[ℂ] ℂ)‖ = 1 ↔ ∑ i, ψ (e i) = 1 := by
  rw [← map_sum, he.complete, ← ofReal_opNorm_eq_map_one]
  exact_mod_cast Iff.rfl

end PositiveContinuousLinearMap
