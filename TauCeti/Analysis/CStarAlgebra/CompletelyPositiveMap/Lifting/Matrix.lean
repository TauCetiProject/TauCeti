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
import TauCeti.Analysis.CStarAlgebra.GNS.FiniteDimensional
import TauCeti.Analysis.CStarAlgebra.Lift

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

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*,
  Encyclopaedia of Mathematical Sciences 122, Springer (2006), IV.3.2.16–IV.3.2.17.
-/

public section

open scoped CStarAlgebra ComplexOrder
open CStarMatrix (ofMatrix matrixUnit)

namespace CompletelyPositiveMap

section Lift

variable {n B C F : Type*} [Fintype n]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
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
  -- Multiply `z` on the right by `1 - u`, where `q u = 0` and `(1 - u) s (1 - u)` is a contraction.
  obtain ⟨u, hu, hqu, hu1⟩ :=
    NonUnitalStarAlgHom.exists_apply_eq_zero_norm_compress_le q hs0 one_pos (hqs ▸ hx1)
  let z' : CStarMatrix n n B := ofMatrix (Matrix.of fun i j => z i j - z i j * u)
  have hz' (i j : n) : (star z' * z') i j =
      (star z * z) i j - u * (star z * z) i j - (star z * z) i j * u +
        u * (star z * z) i j * u := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [z', CStarMatrix.ofMatrix_apply, Matrix.of_apply, star_sub, star_mul, hu.star_eq]
    noncomm_ring
  refine ⟨star z' * z', star_mul_self_nonneg z', fun i j => by simp [hz', hqu, hz], ?_⟩
  simpa only [hz', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← hs] using hu1

/-- **Matrix-domain lifting.** Let `q : B → C` be a surjective `⋆`-homomorphism of C⋆-algebras.
Every completely positive contraction `φ : M_n(ℂ) → C` lifts to a completely positive contraction
`ψ : M_n(ℂ) → B` with `q ∘ ψ = φ`. -/
theorem exists_lift_of_cstarMatrix (φ : CStarMatrix n n ℂ →CP C)
    (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (q : F) (hq : Function.Surjective q) :
    ∃ ψ : CStarMatrix n n ℂ →CP B, (∀ x, ‖ψ x‖ ≤ ‖x‖) ∧ ∀ x, q (ψ x) = φ x := by
  classical
  have h1 : ∑ i, φ (matrixUnit i i) = φ 1 := by
    simp [CStarMatrix.map_eq_sum_smul_matrixUnit φ 1, CStarMatrix.one_apply, ite_smul]
  obtain ⟨y, hy, hqy, hy1⟩ := exists_nonneg_map_eq_norm_sum_diag_le_one q hq (choiEquiv φ).property
    (by simpa [h1] using (CompletelyPositiveMapClass.norm_map_one_le_one_iff φ).2 hφ)
  refine ⟨ofChoiMatrix y hy, (CompletelyPositiveMapClass.norm_map_one_le_one_iff _).1 ?_,
    fun x => ?_⟩
  · rwa [ofChoiMatrix_one]
  · simp [ofChoiMatrix_apply, map_sum, map_smul, hqy, CStarMatrix.map_eq_sum_smul_matrixUnit φ x]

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

end CompletelyPositiveMap
