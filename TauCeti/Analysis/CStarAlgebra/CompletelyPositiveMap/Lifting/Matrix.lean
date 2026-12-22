/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Choi
import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.CompletelyPositive
import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Matrix
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Cutdown
import TauCeti.Analysis.CStarAlgebra.GNS.FiniteDimensional
import TauCeti.Analysis.CStarAlgebra.State.Space

/-!
# Completely positive liftings from matrix algebras

Let `q : B → C` be a surjective `⋆`-homomorphism of (possibly nonunital) C⋆-algebras, for instance
the quotient map `B → B ⧸ J` by a closed ideal. A *completely positive contractive lifting* of a
completely positive contraction `φ : A → C` is a completely positive contraction `ψ : A → B` with
`q ∘ ψ = φ`. This file constructs one when `A` is a matrix algebra `M_n(ℂ)`, or any
finite-dimensional unital C⋆-algebra.

By Choi's criterion, `φ` corresponds to the positive matrix `x = [φ(e_ij)]` over `C`. If `x = w⋆w`
and `z` lifts `w` entrywise, then `z⋆z` is a positive lift of `x` and defines a completely positive
lift of `φ`. Its value `s = ∑ (z⋆z)ᵢᵢ` at `1` lifts `φ 1` but may have norm larger than `1`. Let
`u = g(s)` for a continuous function `g` that vanishes on `[0, 1]`, which contains the spectrum of
`φ 1 = q s`. Then `q u = 0`, so replacing `z` by `z (1 - u)` keeps it a lift of `w`, and it
replaces `s` by `(1 - u) s (1 - u)`. For `g t = 1 - 1 / √(max 1 t)` this has norm at most `1`.

## Main statements

* `CompletelyPositiveMap.exists_lift_of_cstarMatrix`: completely positive contractions out of
  `M_n(ℂ)` lift to completely positive contractions.
* `CompletelyPositiveMap.exists_lift_of_finiteDimensional`: the same for a finite-dimensional
  unital C⋆-algebra.
* `CompletelyPositiveMap.exists_unital_lift`: a completely positive lifting of a unital map, on a
  nonzero unital C⋆-algebra, can be changed into a unital one.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*,
  Encyclopaedia of Mathematical Sciences 122, Springer (2006), IV.3.2.16–IV.3.2.17.
-/

public section

open scoped CStarAlgebra ComplexOrder
open CStarMatrix (ofMatrix matrixUnit)
open TauCeti (cfcₙ_mul_id_mul)

namespace CompletelyPositiveMap

section Lift

variable {n B C F : Type*} [Fintype n] [NonUnitalCStarAlgebra B]

/-- The cut-off `t ↦ 1 - 1 / √(max 1 t)`, which vanishes on `(-∞, 1]`. -/
private noncomputable def cutoff (t : ℝ) : ℝ := 1 - (√(max 1 t))⁻¹

private theorem continuous_cutoff : Continuous cutoff := by
  refine continuous_const.sub (Continuous.inv₀ (by fun_prop) fun t => ?_)
  positivity

private theorem cutoff_of_le_one {t : ℝ} (ht : t ≤ 1) : cutoff t = 0 := by
  simp [cutoff, max_eq_left ht]

private theorem abs_one_sub_cutoff_mul_le {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 - cutoff t) * t * (1 - cutoff t)‖ ≤ 1 := by
  have h : (1 - cutoff t) * t * (1 - cutoff t) = t / max 1 t := by
    have := Real.mul_self_sqrt (zero_le_one.trans (le_max_left 1 t))
    rw [cutoff, sub_sub_cancel, div_eq_mul_inv, ← this, mul_inv, this]
    ring
  rw [h, Real.norm_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (le_max_right 1 t) (by positivity)

/-- The compression `(1 - u) s (1 - u)` of `s ≥ 0` by the cut-off `u` of `s` is a contraction. -/
private theorem norm_compress_cutoff_le {s : B} (hs : IsSelfAdjoint s)
    (hs0 : ∀ t ∈ quasispectrum ℝ s, 0 ≤ t) :
    ‖s - cfcₙ cutoff s * s - s * cfcₙ cutoff s + cfcₙ cutoff s * s * cfcₙ cutoff s‖ ≤ 1 := by
  have hc : ContinuousOn cutoff (quasispectrum ℝ s) := continuous_cutoff.continuousOn
  have h0 : cutoff 0 = 0 := cutoff_of_le_one zero_le_one
  have h : cfcₙ (fun t => t - cutoff t * t - t * cutoff t + cutoff t * t * cutoff t) s =
      s - cfcₙ cutoff s * s - s * cfcₙ cutoff s + cfcₙ cutoff s * s * cfcₙ cutoff s := by
    rw [cfcₙ_add _ _ s, cfcₙ_sub _ _ s, cfcₙ_sub _ _ s, cfcₙ_mul_id_mul cutoff s,
      cfcₙ_mul _ _ s, cfcₙ_mul _ _ s, cfcₙ_id' ℝ s]
  rw [← h]
  refine norm_cfcₙ_le fun t ht => ?_
  convert abs_one_sub_cutoff_mul_le (hs0 t ht) using 2
  ring

/-- A `⋆`-homomorphism `q` kills the cut-off of `s ≥ 0` if `‖q s‖ ≤ 1`. -/
private theorem map_cutoff_eq_zero [NonUnitalCStarAlgebra C] [FunLike F B C]
    [NonUnitalAlgHomClass F ℂ B C] [StarHomClass F B C] (q : F) {s : B} (hs : IsSelfAdjoint s)
    (h : ‖q s‖ ≤ 1) : q (cfcₙ cutoff s) = 0 := by
  rw [NonUnitalStarAlgHomClass.map_cfcₙ (S := ℂ) q cutoff s continuous_cutoff.continuousOn
    (cutoff_of_le_one zero_le_one) (map_continuous q) hs (hs.map q),
    cfcₙ_congr (g := 0) fun t ht => cutoff_of_le_one ?_, cfcₙ_zero]
  exact (Real.le_norm_self t).trans <| (quasispectrum.norm_le_norm_of_mem ht).trans h

variable [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [FunLike F B C] [NonUnitalAlgHomClass F ℂ B C] [StarHomClass F B C]

/-- A positive matrix `x` over `C` with `‖∑ xᵢᵢ‖ ≤ 1` lifts through a surjective `⋆`-homomorphism
`q : B → C` to a positive matrix `y` over `B` with `‖∑ yᵢᵢ‖ ≤ 1`. -/
private theorem exists_nonneg_map_eq_norm_sum_diag_le_one (q : F) (hq : Function.Surjective q)
    {x : CStarMatrix n n C} (hx : 0 ≤ x) (hx1 : ‖∑ i, x i i‖ ≤ 1) :
    ∃ y : CStarMatrix n n B, 0 ≤ y ∧ (∀ i j, q (y i j) = x i j) ∧ ‖∑ i, y i i‖ ≤ 1 := by
  classical
  obtain ⟨w, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  choose l hl using hq
  -- Lift the factor `w` of `x = w⋆w` entrywise to `z`, and let `s` be the trace of `z⋆z`.
  let z : CStarMatrix n n B := ofMatrix (Matrix.of fun i j => l (w i j))
  have hz (i j : n) : q ((star z * z) i j) = (star w * w) i j := by
    simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum, StarHomClass.map_star, z, hl]
  set s : B := ∑ i, (star z * z) i i with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ =>
    CStarMatrix.diag_nonneg_of_nonneg (star_mul_self_nonneg z) i
  have hqs : q s = ∑ i, (star w * w) i i := by simp only [hs, map_sum, hz]
  -- Multiply `z` on the right by `1 - u`, where `u` is a function of `s` with `q u = 0`.
  set u : B := cfcₙ cutoff s with hu
  have hu_sa : star u = u := (cfcₙ_predicate cutoff s : IsSelfAdjoint _).star_eq
  have hqu : q u = 0 := map_cutoff_eq_zero q hs0.isSelfAdjoint (hqs ▸ hx1)
  let z' : CStarMatrix n n B := ofMatrix (Matrix.of fun i j => z i j - z i j * u)
  have hz' (i j : n) : (star z' * z') i j =
      (star z * z) i j - u * (star z * z) i j - (star z * z) i j * u +
        u * (star z * z) i j * u := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [z', CStarMatrix.ofMatrix_apply, Matrix.of_apply, star_sub, star_mul, hu_sa]
    noncomm_ring
  refine ⟨star z' * z', star_mul_self_nonneg z', fun i j => by simp [hz', hqu, hz], ?_⟩
  simpa only [hz', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← hs, ← hu] using
    norm_compress_cutoff_le hs0.isSelfAdjoint fun t ht => quasispectrum_nonneg_of_nonneg s hs0 t ht

/-- **Matrix-domain lifting.** Let `q : B → C` be a surjective `⋆`-homomorphism of C⋆-algebras.
Every completely positive contraction `φ : M_n(ℂ) → C` lifts to a completely positive contraction
`ψ : M_n(ℂ) → B` with `q ∘ ψ = φ`. -/
theorem exists_lift_of_cstarMatrix (φ : CStarMatrix n n ℂ →CP C)
    (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (q : F) (hq : Function.Surjective q) :
    ∃ ψ : CStarMatrix n n ℂ →CP B, (∀ x, ‖ψ x‖ ≤ ‖x‖) ∧ ∀ x, q (ψ x) = φ x := by
  classical
  have h1 : ∑ i, φ (matrixUnit i i) = φ 1 := by
    simp [φ.apply_eq_sum_smul_matrixUnit 1, CStarMatrix.one_apply, ite_smul]
  obtain ⟨y, hy, hqy, hy1⟩ := exists_nonneg_map_eq_norm_sum_diag_le_one q hq (choiEquiv φ).property
    (by simpa [h1] using (CompletelyPositiveMapClass.norm_map_one_le_one_iff φ).2 hφ)
  refine ⟨ofChoiMatrix y hy, (CompletelyPositiveMapClass.norm_map_one_le_one_iff _).1 ?_,
    fun x => ?_⟩
  · rwa [ofChoiMatrix_one]
  · simp [ofChoiMatrix_apply, map_sum, map_smul, hqy, φ.apply_eq_sum_smul_matrixUnit x]

end Lift

section FiniteDimensional

variable {A B C F : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [PartialOrder A]
  [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [FunLike F B C] [NonUnitalAlgHomClass F ℂ B C] [StarHomClass F B C]

/-- **Lifting from finite-dimensional C⋆-algebras.** Completely positive contractions out of a
finite-dimensional unital C⋆-algebra, such as a finite direct sum of matrix algebras, lift through
surjective `⋆`-homomorphisms to completely positive contractions. -/
theorem exists_lift_of_finiteDimensional (φ : A →CP C) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (q : F) (hq : Function.Surjective q) :
    ∃ ψ : A →CP B, (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧ ∀ a, q (ψ a) = φ a := by
  -- `A` is a retract of a matrix algebra through a conditional expectation `E`.
  obtain ⟨d, π, hπ⟩ := TauCeti.CStarAlgebra.exists_injective_starAlgHom_cstarMatrix (A := A)
  let E := π.cstarMatrixConditionalExpectation hπ
  obtain ⟨ψ, hψ, hqψ⟩ := (φ.comp (CompletelyPositiveMap.ofClass E)).exists_lift_of_cstarMatrix
    (fun x => by simpa using (hφ _).trans (E.norm_map_le x)) q hq
  refine ⟨ψ.comp (CompletelyPositiveMap.ofClass π), fun a => ?_, fun a => ?_⟩
  · simpa using (hψ _).trans (NonUnitalStarAlgHom.norm_apply_le π a)
  · simpa [E.map_inclusion a] using hqψ (π a)

end FiniteDimensional

section Unital

variable {A B C F : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [CStarAlgebra C]
  [FunLike F B C] [NonUnitalAlgHomClass F ℂ B C] [StarHomClass F B C]

/-- **Unital liftings.** Let `q : B → C` be a `⋆`-homomorphism of unital C⋆-algebras and `ψ` a
completely positive map from a nonzero unital C⋆-algebra into `B` with `q (ψ 1) = 1`. Then `q ∘ ψ`
also lifts to a unital completely positive map. After compressing `ψ` to a contraction, add to it
the map `a ↦ ω(a) (1 - ψ 1)` for a state `ω`.

The domain must be nonzero: no map from the zero algebra to a nonzero `B` is unital, even
when `C = 0`. -/
theorem exists_unital_lift [Nontrivial A] (ψ : A →CP B) (q : F) (hq : q (ψ 1) = 1) :
    ∃ ψ' : A →CP B, ψ' 1 = 1 ∧ ∀ a, q (ψ' a) = q (ψ a) := by
  have hψ1 : 0 ≤ ψ 1 := map_nonneg ψ zero_le_one
  have hq1 : q 1 = 1 := by simpa [hq] using (map_mul q 1 (ψ 1)).symm
  -- Compress `ψ` by `1 - u`, for the cut-off `u` of `ψ 1`, to get a contraction `ψ₁`.
  set u : B := cfcₙ cutoff (ψ 1)
  have hu : star u = u := (cfcₙ_predicate cutoff (ψ 1) : IsSelfAdjoint _).star_eq
  have hqu : q u = 0 := map_cutoff_eq_zero q hψ1.isSelfAdjoint (hq ▸ CStarRing.norm_one_le)
  let ψ₁ : A →CP B := (conj (1 - u)).comp ψ
  have hψ₁ (a : A) : ψ₁ a = (1 - u) * ψ a * (1 - u) := by simp [ψ₁, hu]
  have hqψ₁ (a : A) : q (ψ₁ a) = q (ψ a) := by simp [hψ₁, hq1, hqu]
  have h1 : 0 ≤ 1 - ψ₁ 1 := by
    refine sub_nonneg.2 <| (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (map_nonneg ψ₁ zero_le_one)).1 ?_
    convert norm_compress_cutoff_le hψ1.isSelfAdjoint
      fun t ht => quasispectrum_nonneg_of_nonneg _ hψ1 t ht using 2
    rw [hψ₁]
    noncomm_ring
  -- Add `θ a = ω(a) (1 - ψ₁ 1)` for a state `ω` of `A`.
  obtain ⟨f, hf⟩ := TauCeti.stateSpace_nonempty (A := A)
  obtain ⟨ω, -, hω⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hf
  have hω1 : ω 1 = 1 := by
    rw [← (TauCeti.mem_stateSpace_iff_map_one.mp hf).2, ← hω]
    simp
  let θ : A →CP B := (conj (CFC.sqrt (1 - ψ₁ 1))).comp (ω.toCompletelyPositiveMapOfId B)
  have hθ (a : A) : θ a = ω a • (1 - ψ₁ 1) := by
    simp [θ, (CFC.sqrt_nonneg (1 - ψ₁ 1)).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ h1]
  refine ⟨ψ₁ + θ, by simp [hθ, hω1], fun a => ?_⟩
  rw [_root_.add_apply, hθ, map_add, map_smul, map_sub, hqψ₁, hqψ₁, hq, hq1, sub_self, smul_zero,
    add_zero]

end Unital

end CompletelyPositiveMap
