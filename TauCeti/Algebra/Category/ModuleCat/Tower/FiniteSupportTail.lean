/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.Finsupp.Pi
import TauCeti.LinearAlgebra.TensorProduct.Separation
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The first derived limit of finite-support tails

For a ring `R`, consider the inclusion tower of the direct sums of copies of `R`
indexed by `j ≥ n`. The cokernel of the product difference is the product modulo the
direct sum. At coordinate `j` the comparison adds the entries of the first `j + 1`
tails. For rational coefficients the constant sequence of ones gives a nonzero class
with nonzero tensor square.
-/

public section

namespace TauCeti.ModuleTower

open CategoryTheory Opposite TensorProduct

variable (R : Type*) [Ring R]

/-- The inclusion tower of finite-support tails. -/
@[expose] noncomputable def finiteSupportTailTower : ModuleTower R :=
  Functor.ofOpSequence (X := fun n ↦ ModuleCat.of R (Finsupp.supported R R (Set.Ici n))) fun n ↦
    ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono (Set.Ici_subset_Ici.2 n.le_succ)))

/-- The sum of the entries in column `j` of a family of tails. -/
noncomputable def tailDiagonal : (finiteSupportTailTower R).Product →ₗ[R] (ℕ → R) :=
  LinearMap.pi fun j ↦ ∑ i ∈ Finset.range (j + 1),
    FunLike.evalLinearMap R (ℕ →₀ R) j ∘ₗ
      (Finsupp.supported R R (Set.Ici i)).subtype ∘ₗ LinearMap.proj i

/-- At coordinate `j`, the diagonal sums the entries from tails indexed by `i ≤ j`. -/
theorem tailDiagonal_apply (x : (finiteSupportTailTower R).Product) (j : ℕ) :
    tailDiagonal R x j = ∑ i ∈ Finset.range (j + 1), (x i).val j := by
  rw [tailDiagonal, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- The diagonal of a product difference is the zeroth tail. -/
private lemma tailDiagonal_shift (x : (finiteSupportTailTower R).Product) :
    tailDiagonal R ((finiteSupportTailTower R).shift x) = (x 0).val := by
  funext j
  rw [tailDiagonal_apply]
  have hzero := (Finsupp.mem_supported' R _).mp (x (j + 1)).property j
    (not_le.mpr (Nat.lt_succ_self j))
  calc
    _ = ∑ i ∈ Finset.range (j + 1), ((x i).val j - (x (i + 1)).val j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [shift_apply]
      simp only [finiteSupportTailTower, transition_def, Functor.ofOpSequence_map_homOfLE_succ]
      -- The transition is an inclusion, so the underlying sequence is unchanged.
      change ((x i).val - (x (i + 1)).val) j = _
      exact sub_apply _ _ _
    _ = (x 0).val j - (x (j + 1)).val j :=
      Finset.sum_range_sub' (fun i ↦ (x i).val j) (j + 1)
    _ = (x 0).val j := sub_eq_self.mpr hzero

/-- Placing each entry in its own tail gives a preimage under the diagonal. -/
private lemma tailDiagonal_surjective : Function.Surjective (tailDiagonal R) := by
  intro f
  let u : (finiteSupportTailTower R).Product := fun i ↦
    ⟨Finsupp.single i (f i), Finsupp.single_mem_supported R _ (Set.mem_Ici.mpr (Nat.le_refl i))⟩
  refine ⟨u, ?_⟩
  funext j
  refine (tailDiagonal_apply R u j).trans ?_
  exact (Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_self j))
    (fun i _ hi ↦ Finsupp.single_eq_of_ne hi.symm)).trans Finsupp.single_eq_same

/-- The diagonal has finite support exactly on the range of the product difference. -/
private lemma tailDiagonal_range (x : (finiteSupportTailTower R).Product) :
    tailDiagonal R x ∈ LinearMap.range (Finsupp.lcoeFun (R := R)) ↔
      x ∈ LinearMap.range (finiteSupportTailTower R).shift := by
  constructor
  · rintro ⟨z, hz⟩
    let y (n : ℕ) := z - ∑ i ∈ Finset.range n, (x i).val
    have hy (n : ℕ) : y n ∈ Finsupp.supported R R (Set.Ici n) := by
      apply (Finsupp.mem_supported' R _).mpr
      intro j hj
      dsimp only [y]
      rw [sub_apply, sub_eq_zero, _root_.sum_apply]
      refine (congrFun hz j).trans ((tailDiagonal_apply R x j).trans ?_)
      apply Finset.sum_subset (Finset.range_mono (Nat.lt_of_not_ge hj))
      intro i _ hi
      exact (Finsupp.mem_supported' R _).mp (x i).property j
        (fun hle ↦ hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
    let u : (finiteSupportTailTower R).Product := fun n ↦
      (⟨y n, hy n⟩ : Finsupp.supported R R (Set.Ici n))
    refine ⟨u, ?_⟩
    funext n
    rw [shift_apply]
    apply Subtype.ext
    simp only [finiteSupportTailTower, transition_def, Functor.ofOpSequence_map_homOfLE_succ]
    -- The transition does not change the underlying finitely supported sequence.
    change y n - y (n + 1) = (x n).val
    rw [show y (n + 1) = y n - (x n).val by simp [y, Finset.sum_range_succ, sub_add_eq_sub_sub],
      sub_sub_cancel]
  · rintro ⟨y, rfl⟩
    exact ⟨(y 0).val, (tailDiagonal_shift R y).symm⟩

/-- The cokernel of the product difference is the product of copies of `R` modulo
the direct sum, embedded by `Finsupp.lcoeFun`. -/
noncomputable def finiteSupportTailLimOneEquiv :
    (finiteSupportTailTower R).limOne ≃ₗ[R]
      ((ℕ → R) ⧸ LinearMap.range (Finsupp.lcoeFun (R := R) (α := ℕ) (M := R))) := by
  let P := LinearMap.range (Finsupp.lcoeFun (R := R) (α := ℕ) (M := R))
  let f := P.mkQ.comp (tailDiagonal R)
  have hk : LinearMap.range (finiteSupportTailTower R).shift = LinearMap.ker f := by
    ext x
    -- The quotient map and the composite are local definitions, so use their defining equality.
    change x ∈ LinearMap.range (finiteSupportTailTower R).shift ↔
      Submodule.Quotient.mk (tailDiagonal R x) = (0 : (ℕ → R) ⧸ P)
    rw [Submodule.Quotient.mk_eq_zero]
    exact (tailDiagonal_range R x).symm
  exact (Submodule.quotEquivOfEq _ _ hk).trans
    (f.quotKerEquivOfSurjective (P.mkQ_surjective.comp (tailDiagonal_surjective R)))

/-- The comparison sends a family of tails to the class of its diagonal sum. -/
theorem finiteSupportTailLimOneEquiv_apply_mk (x : (finiteSupportTailTower R).Product) :
    finiteSupportTailLimOneEquiv R (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (tailDiagonal R x) := by
  rfl

/-- The class of the constant sequence of ones transported to the tower cokernel. -/
noncomputable def finiteSupportTailLimOneOnes : (finiteSupportTailTower ℚ).limOne :=
  (finiteSupportTailLimOneEquiv ℚ).symm (Submodule.Quotient.mk fun _ ↦ 1)

/-- The transported class maps to the class of the constant sequence of ones. -/
theorem finiteSupportTailLimOneEquiv_ones :
    finiteSupportTailLimOneEquiv ℚ finiteSupportTailLimOneOnes =
      Submodule.Quotient.mk (fun _ ↦ 1) :=
  (finiteSupportTailLimOneEquiv ℚ).apply_symm_apply _

/-- The class of the constant sequence of ones is nonzero and has nonzero tensor square. -/
theorem finiteSupportTailLimOne_tensorSquare :
    finiteSupportTailLimOneOnes ≠ 0 ∧
      finiteSupportTailLimOneOnes ⊗ₜ[ℚ] finiteSupportTailLimOneOnes ≠ 0 := by
  have hv : finiteSupportTailLimOneOnes ≠ 0 := by
    intro h
    have he := congrArg (finiteSupportTailLimOneEquiv ℚ) h
    rw [map_zero, finiteSupportTailLimOneEquiv_ones, Submodule.Quotient.mk_eq_zero,
      Finsupp.mem_range_lcoeFun_iff] at he
    exact Set.infinite_univ (by simpa [Function.support] using he)
  exact ⟨hv, TauCeti.tmul_ne_zero hv hv⟩

end TauCeti.ModuleTower
