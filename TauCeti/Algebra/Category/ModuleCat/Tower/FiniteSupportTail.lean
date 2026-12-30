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
import Mathlib.Algebra.Exact.Basic

/-!
# The first derived limit of finite-support tails

For an `R`-module `M`, consider the inclusion tower of the direct sums of copies of `M`
indexed by `j ≥ n`. The cokernel of the product difference is the product modulo the
direct sum. At coordinate `j` the comparison adds the entries of the first `j + 1`
tails. For nonzero coefficients the transitions are injective but not surjective.
The constant sequence of ones over a field gives a nonzero class with nonzero tensor
square. Over the rationals this supplies the module calculation for the tail tower
counterexample to compatibility with tensor products.
-/

public section

namespace TauCeti.ModuleTower

open CategoryTheory Opposite TensorProduct

universe u v

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- The inclusion tower of finite-support tails. -/
@[expose] noncomputable def finiteSupportTailTower : ModuleTower.{v} R :=
  Functor.ofOpSequence (X := fun n ↦ ModuleCat.of R (Finsupp.supported M R (Set.Ici n))) fun n ↦
    ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono (Set.Ici_subset_Ici.2 n.le_succ)))

/-- A transition preserves the underlying finitely supported sequence. -/
@[simp] theorem finiteSupportTailTower_transition (n : ℕ)
    (x : Finsupp.supported M R (Set.Ici (n + 1))) :
    ((finiteSupportTailTower R M).transition n x).val = x.val := by
  simp only [finiteSupportTailTower, transition_def, Functor.ofOpSequence_map_homOfLE_succ]; rfl

private lemma finiteSupportTailTower_shift_val
    (x : (finiteSupportTailTower R M).Product) (n : ℕ) :
    ((finiteSupportTailTower R M).shift x n).val = (x n).val - (x (n + 1)).val := by
  rw [shift_apply]
  exact congrArg ((x n).val - ·) (finiteSupportTailTower_transition R M n (x (n + 1)))

/-- The sum of the entries in column `j` of a family of tails. -/
noncomputable def tailDiagonal : (finiteSupportTailTower R M).Product →ₗ[R] (ℕ → M) :=
  LinearMap.pi fun j ↦ ∑ i ∈ Finset.range (j + 1),
    FunLike.evalLinearMap R (ℕ →₀ M) j ∘ₗ
      (Finsupp.supported M R (Set.Ici i)).subtype ∘ₗ LinearMap.proj i

/-- At coordinate `j`, the diagonal sums the entries from tails indexed by `i ≤ j`. -/
@[simp] theorem tailDiagonal_apply (x : (finiteSupportTailTower R M).Product) (j : ℕ) :
    tailDiagonal R M x j = ∑ i ∈ Finset.range (j + 1), (x i).val j := by
  rw [tailDiagonal, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- The diagonal of a product difference is the zeroth tail. -/
private lemma tailDiagonal_shift (x : (finiteSupportTailTower R M).Product) :
    tailDiagonal R M ((finiteSupportTailTower R M).shift x) = (x 0).val := by
  funext j
  rw [tailDiagonal_apply]
  have hzero := (Finsupp.mem_supported' R _).mp (x (j + 1)).property j
    (not_le.mpr (Nat.lt_succ_self j))
  calc
    _ = ∑ i ∈ Finset.range (j + 1), ((x i).val j - (x (i + 1)).val j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun z : ℕ →₀ M ↦ z j) (finiteSupportTailTower_shift_val R M x i)
    _ = (x 0).val j - (x (j + 1)).val j :=
      Finset.sum_range_sub' (fun i ↦ (x i).val j) (j + 1)
    _ = (x 0).val j := sub_eq_self.mpr hzero

/-- The diagonal of the family with a single entry in each tail recovers the sequence. -/
private lemma tailDiagonal_single (f : ℕ → M) :
    tailDiagonal R M (fun i ↦
      ⟨Finsupp.single i (f i), Finsupp.single_mem_supported R _ (Set.mem_Ici.mpr le_rfl)⟩) =
      f := by
  let u : (finiteSupportTailTower R M).Product := fun i ↦
    ⟨Finsupp.single i (f i), Finsupp.single_mem_supported R _ (Set.mem_Ici.mpr le_rfl)⟩
  funext j
  refine (tailDiagonal_apply R M u j).trans ?_
  exact (Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_self j))
    (fun i _ hi ↦ Finsupp.single_eq_of_ne hi.symm)).trans Finsupp.single_eq_same

/-- Every sequence is the diagonal sum of some family of tails. -/
private lemma tailDiagonal_surjective : Function.Surjective (tailDiagonal R M) := by
  intro f
  -- Place each entry in its own tail.
  exact ⟨_, tailDiagonal_single R M f⟩

/-- The diagonal has finite support exactly on the range of the product difference. -/
private lemma tailDiagonal_mem_range_lcoeFun_iff (x : (finiteSupportTailTower R M).Product) :
    tailDiagonal R M x ∈ LinearMap.range (Finsupp.lcoeFun (R := R)) ↔
      x ∈ LinearMap.range (finiteSupportTailTower R M).shift := by
  constructor
  · rintro ⟨z, hz⟩
    let y (n : ℕ) := z - ∑ i ∈ Finset.range n, (x i).val
    have hy (n : ℕ) : y n ∈ Finsupp.supported M R (Set.Ici n) := by
      apply (Finsupp.mem_supported' R _).mpr
      intro j hj
      dsimp only [y]
      rw [sub_apply, sub_eq_zero, _root_.sum_apply]
      refine (congrFun hz j).trans ((tailDiagonal_apply R M x j).trans ?_)
      apply Finset.sum_subset (Finset.range_mono (Nat.lt_of_not_ge hj))
      intro i _ hi
      exact (Finsupp.mem_supported' R _).mp (x i).property j
        (fun hle ↦ hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
    let u : (finiteSupportTailTower R M).Product := fun n ↦
      (⟨y n, hy n⟩ : Finsupp.supported M R (Set.Ici n))
    refine ⟨u, ?_⟩
    funext n
    apply Subtype.ext
    refine (finiteSupportTailTower_shift_val R M u n).trans ?_
    dsimp only [u]
    have hy_succ : y (n + 1) = y n - (x n).val := by
      simp [y, Finset.sum_range_succ, sub_add_eq_sub_sub]
    rw [hy_succ, sub_sub_cancel]
  · rintro ⟨y, rfl⟩
    exact ⟨(y 0).val, (tailDiagonal_shift R M y).symm⟩

/-- The cokernel of the product difference is the product of copies of `M` modulo
the direct sum, embedded by `Finsupp.lcoeFun`. -/
noncomputable def limOneFiniteSupportTailTowerEquiv :
    (finiteSupportTailTower R M).limOne ≃ₗ[R]
      ((ℕ → M) ⧸ LinearMap.range (Finsupp.lcoeFun (R := R) (α := ℕ) (M := M))) := by
  let P := LinearMap.range (Finsupp.lcoeFun (R := R) (α := ℕ) (M := M))
  have hex : Function.Exact (finiteSupportTailTower R M).shift (P.mkQ ∘ₗ tailDiagonal R M) :=
    fun x ↦ (Submodule.Quotient.mk_eq_zero (p := P)).trans
      (tailDiagonal_mem_range_lcoeFun_iff R M x)
  exact hex.linearEquivOfSurjective (P.mkQ_surjective.comp (tailDiagonal_surjective R M))

/-- The comparison sends a family of tails to the class of its diagonal sum. -/
@[simp] theorem limOneFiniteSupportTailTowerEquiv_mk
    (x : (finiteSupportTailTower R M).Product) :
    limOneFiniteSupportTailTowerEquiv R M (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (tailDiagonal R M x) := by
  rfl

/-- The inverse places each entry in its own tail. -/
@[simp] theorem limOneFiniteSupportTailTowerEquiv_symm_mk (f : ℕ → M) :
    (limOneFiniteSupportTailTowerEquiv R M).symm (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (fun i ↦
        ⟨Finsupp.single i (f i), Finsupp.single_mem_supported R _ (Set.mem_Ici.mpr le_rfl)⟩) := by
  rw [LinearEquiv.symm_apply_eq]
  let P := LinearMap.range (Finsupp.lcoeFun (R := R) (α := ℕ) (M := M))
  exact congrArg P.mkQ (tailDiagonal_single R M f).symm

/-- The class of the constant sequence of ones transported to the tower cokernel. -/
noncomputable def limOneFiniteSupportTailTowerOnes : (finiteSupportTailTower R R).limOne :=
  (limOneFiniteSupportTailTowerEquiv R R).symm (Submodule.Quotient.mk fun _ ↦ 1)

/-- The transported class maps to the class of the constant sequence of ones. -/
@[simp] theorem limOneFiniteSupportTailTowerEquiv_limOneFiniteSupportTailTowerOnes :
    limOneFiniteSupportTailTowerEquiv R R (limOneFiniteSupportTailTowerOnes R) =
      Submodule.Quotient.mk (fun _ ↦ 1) :=
  (limOneFiniteSupportTailTowerEquiv R R).apply_symm_apply _

/-- The constant sequence of ones has nonzero class over a nontrivial ring. -/
theorem limOneFiniteSupportTailTowerOnes_ne_zero [Nontrivial R] :
    limOneFiniteSupportTailTowerOnes R ≠ 0 := by
  intro h
  have he := congrArg (limOneFiniteSupportTailTowerEquiv R R) h
  rw [map_zero, limOneFiniteSupportTailTowerEquiv_limOneFiniteSupportTailTowerOnes,
    Submodule.Quotient.mk_eq_zero, Finsupp.mem_range_lcoeFun_iff] at he
  exact Set.infinite_univ (by simpa [Function.support] using he)

/-- Over a field the class of ones has nonzero tensor square. -/
theorem limOneFiniteSupportTailTowerOnes_tmul_self_ne_zero (K : Type*) [Field K] :
    limOneFiniteSupportTailTowerOnes K ⊗ₜ[K] limOneFiniteSupportTailTowerOnes K ≠ 0 :=
  TauCeti.tmul_ne_zero (limOneFiniteSupportTailTowerOnes_ne_zero K)
    (limOneFiniteSupportTailTowerOnes_ne_zero K)

end TauCeti.ModuleTower
