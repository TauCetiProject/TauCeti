/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Coefficients
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Isometry

/-!
# Recovering vectors measurably from their Gram matrix

The Gram matrix `(⟪h i, h j⟫)` of a sequence `h` in an inner product space `E` determines the
sequence up to a linear isometry. Here such a sequence is computed from the matrix by *measurable*
functions: for a fixed infinite-dimensional Hilbert space `F`, there are measurable functions `y l`
of the matrix such that, for every separable inner product space `E` and every sequence `h` in `E`,
a linear isometry `E → F` takes `h l` to `y l` of the Gram matrix of `h`, for all `l` at once.

The computation is the Gram–Schmidt process. The inner products of the Gram–Schmidt vectors of `h`
with the terms of `h` are obtained recursively from the Gram matrix, by sums, products and
quotients; this includes linearly dependent sequences, for which some of the vectors vanish. The
diagonal ones among them are the squared norms of the Gram–Schmidt vectors. The coefficients of the
sequence in `F`, with respect to one half of an orthonormal sequence in `F`, are these inner
products divided by the norms of the Gram–Schmidt vectors, and zero where the vector vanishes. The
other half is left free, so that the isometry can be defined on the whole of `E`, and not only on
the closed span of `h`.

## Main results

* `TauCeti.exists_measurable_inner_gramSchmidt`: the inner products `⟪gramSchmidt 𝕜 h k, h l⟫` are
  measurable functions of the Gram matrix of `h`.
* `TauCeti.exists_measurable_linearIsometry_apply_eq`: measurable recovery of a sequence from its
  Gram matrix, up to a linear isometry.
-/

public section

open Finset InnerProductSpace TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti

/-- The inner products of the Gram–Schmidt vectors of a family `h` with the terms of `h` are
measurable functions of the Gram matrix of `h`. The functions do not depend on `h`, nor on the
space that contains it, and `h` may be linearly dependent. -/
theorem exists_measurable_inner_gramSchmidt (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [WellFoundedLT ι] (k : ι) :
    ∃ c : ι → (ι × ι → 𝕜) → 𝕜, (∀ l, Measurable (c l)) ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (h : ι → E) (l : ι),
        c l (fun p ↦ ⟪h p.1, h p.2⟫_𝕜) = ⟪gramSchmidt 𝕜 h k, h l⟫_𝕜 := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    choose! c hc hcE using ih
    refine ⟨fun l G ↦ G (k, l) -
      ∑ i ∈ Iio k, (starRingEnd 𝕜) (c i k G / c i i G) * c i l G, fun l ↦ ?_, fun h l ↦ ?_⟩
    · refine (measurable_pi_apply _).sub (Finset.measurable_sum _ fun i hi ↦ ?_)
      have := hc i (mem_Iio.1 hi)
      exact (RCLike.continuous_conj.measurable.comp ((this k).div (this i))).mul (this l)
    · have hk : gramSchmidt 𝕜 h k = h k - ∑ i ∈ Iio k,
          (⟪gramSchmidt 𝕜 h i, h k⟫_𝕜 / (‖gramSchmidt 𝕜 h i‖ : 𝕜) ^ 2) • gramSchmidt 𝕜 h i :=
        eq_sub_of_add_eq (gramSchmidt_def'' 𝕜 h k).symm
      conv_rhs => rw [hk]
      rw [inner_sub_left, sum_inner]
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [hcE i (mem_Iio.1 hi), inner_gramSchmidt_eq_norm_sq, inner_smul_left]

/-- **Measurable recovery of a sequence from its Gram matrix.** Let `F` be an infinite-dimensional
Hilbert space. There are measurable functions `y l`, with values in `F`, of a matrix indexed by `ℕ`,
such that every sequence `h` in a separable inner product space `E` is mapped by some linear
isometry `E → F` to the sequence `y l` computed from the Gram matrix of `h`. -/
theorem exists_measurable_linearIsometry_apply_eq {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] (hF : ¬ FiniteDimensional 𝕜 F) :
    ∃ y : ℕ → (ℕ × ℕ → 𝕜) → F, (∀ l, Measurable (y l)) ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
        [SeparableSpace E] (h : ℕ → E), ∃ U : E →ₗᵢ[𝕜] F, ∀ l,
          U (h l) = y l fun p ↦ ⟪h p.1, h p.2⟫_𝕜 := by
  -- An orthonormal family with two halves, the first for the Gram–Schmidt vectors.
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 F
  have : Infinite w := b.infinite_iff_not_finiteDimensional.2 hF
  let e : ℕ ↪ w := Infinite.natEmbedding w
  let ε : ℕ ⊕ ℕ → F := fun i ↦ b (e (Equiv.natSumNatEquivNat i))
  have hε : Orthonormal 𝕜 ε :=
    b.orthonormal.comp _ (e.injective.comp Equiv.natSumNatEquivNat.injective)
  choose c hc hcE using exists_measurable_inner_gramSchmidt 𝕜 (ι := ℕ)
  refine ⟨fun l G ↦ ∑ k ∈ Iic l, (c k l G / c k k G * √(RCLike.re (c k k G))) • ε (.inl k),
    fun l ↦ ?_, fun {E} _ _ _ h ↦ ?_⟩
  · -- A linear combination of fixed vectors is a continuous function of the coefficients.
    have hsum : Continuous fun a : ℕ → 𝕜 ↦ ∑ k ∈ Iic l, a k • ε (.inl k) := by fun_prop
    refine hsum.measurable.comp (Measurable.of_eval fun k ↦ ?_)
    exact ((hc k l).div (hc k k)).mul (RCLike.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (RCLike.continuous_re.measurable.comp (hc k k))))
  · obtain ⟨U, hU⟩ := (gramSchmidtNormed_orthonormal' h).exists_linearIsometry_apply_eq
      (hε.comp (Sum.map Subtype.val id) (Subtype.val_injective.sumMap Function.injective_id))
    -- The isometry `U` takes the `k`-th Gram–Schmidt vector to a multiple of `ε (.inl k)`.
    have hUk (k : ℕ) : U (gramSchmidt 𝕜 h k) = (‖gramSchmidt 𝕜 h k‖ : 𝕜) • ε (.inl k) := by
      by_cases hk : gramSchmidt 𝕜 h k = 0
      · simp [hk]
      have hk' : gramSchmidtNormed 𝕜 h k ≠ 0 := by simpa [gramSchmidtNormed] using hk
      have h1 : U (gramSchmidtNormed 𝕜 h k) = ε (.inl k) := hU ⟨k, hk'⟩
      rw [← h1, ← map_smul, gramSchmidtNormed, smul_inv_smul₀ (by simpa using hk)]
    refine ⟨U, fun l ↦ ?_⟩
    conv_lhs => rw [eq_sum_gramSchmidtCoeffs_smul (𝕜 := 𝕜) h l]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hre : √(RCLike.re ((‖gramSchmidt 𝕜 h k‖ : 𝕜) ^ 2)) = ‖gramSchmidt 𝕜 h k‖ := by
      rw [← RCLike.ofReal_pow, RCLike.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
    have hc' : c k k (fun p ↦ ⟪h p.1, h p.2⟫_𝕜) = (‖gramSchmidt 𝕜 h k‖ : 𝕜) ^ 2 := by
      rw [hcE, inner_gramSchmidt_eq_norm_sq]
    rw [hcE, hc', hre]
    rw [map_smul, hUk, smul_smul, gramSchmidtCoeffs_apply]

end TauCeti
