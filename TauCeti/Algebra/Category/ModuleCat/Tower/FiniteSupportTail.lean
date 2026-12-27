/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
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
with nonzero tensor square. This is the ordinary module calculation in the tail tower
check of the Tau Ceti roadmap, EnhancedDerivedSheaves, E2:towers.1.
-/

public section

namespace TauCeti.ModuleTower

open CategoryTheory Opposite TensorProduct

variable (R : Type*) [Ring R]

/-- The finitely supported sequences vanishing below `n`. -/
@[expose] def finiteSupportTail (n : ℕ) : Submodule R (ℕ →₀ R) where
  carrier := {x | ∀ j < n, x j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j hj
    simp [hx j hj, hy j hj]
  smul_mem' := by
    intro r x hx j hj
    simp [hx j hj]

/-- The inclusion tower of finite-support tails. -/
@[expose] noncomputable def finiteSupportTailTower : ModuleTower R :=
  Functor.ofOpSequence (X := fun n ↦ ModuleCat.of R (finiteSupportTail R n)) fun _ ↦
    ModuleCat.ofHom (Submodule.inclusion (fun _ hx j hj ↦ hx j (Nat.lt_succ_of_lt hj)))

/-- The sum of the entries in column `j` of a family of tails. -/
noncomputable def tailDiagonal : (finiteSupportTailTower R).Product →ₗ[R] (ℕ → R) where
  toFun x j := ∑ i ∈ Finset.range (j + 1), (x i).val j
  map_add' x y := by
    funext j
    exact Finset.sum_add_distrib (f := fun i ↦ (x i).val j) (g := fun i ↦ (y i).val j)
  map_smul' r x := by
    funext j
    exact (Finset.smul_sum (r := r) (s := Finset.range (j + 1)) (f := fun i ↦ (x i).val j)).symm

private lemma tailDiagonal_shift (x : (finiteSupportTailTower R).Product) :
    tailDiagonal R ((finiteSupportTailTower R).shift x) = (x 0).val := by
  funext j
  have ht (n : ℕ) : ∑ i ∈ Finset.range n, ((finiteSupportTailTower R).shift x i).val j =
      (x 0).val j - (x n).val j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, shift_apply]
      simp only [finiteSupportTailTower, transition_def, Functor.ofOpSequence_map_homOfLE_succ]
      -- The transition is the inclusion of the next tail.
      change _ + ((x n).val j - (x (n + 1)).val j) = _
      abel
  exact (ht (j + 1)).trans (sub_eq_self.mpr ((x (j + 1)).property j (Nat.lt_succ_self j)))

private lemma tailDiagonal_surjective : Function.Surjective (tailDiagonal R) := by
  intro f
  refine ⟨fun i ↦ ⟨Finsupp.single i (f i), fun j hj ↦
    Finsupp.single_eq_of_ne (Nat.ne_of_lt hj)⟩, ?_⟩
  funext j
  exact (Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_self j))
    (fun i _ hi ↦ Finsupp.single_eq_of_ne hi.symm)).trans Finsupp.single_eq_same

private lemma tailDiagonal_range (x : (finiteSupportTailTower R).Product) :
    tailDiagonal R x ∈ LinearMap.range (Finsupp.lcoeFun (R := R)) ↔
      x ∈ LinearMap.range (finiteSupportTailTower R).shift := by
  constructor
  · rintro ⟨z, hz⟩
    let y (n : ℕ) := z - ∑ i ∈ Finset.range n, (x i).val
    have hy (n : ℕ) : y n ∈ finiteSupportTail R n := by
      intro j hj
      dsimp only [y]
      rw [sub_apply, sub_eq_zero]
      let eval : (ℕ →₀ R) →+ R := FunLike.evalAddMonoidHom (ℕ →₀ R) j
      have hs := map_sum eval (fun i ↦ (x i).val) (Finset.range n)
      refine (congrFun hz j).trans (Eq.trans ?_ hs.symm)
      apply Finset.sum_subset (Finset.range_mono hj)
      intro i _ hi
      exact (x i).property j (Nat.lt_of_not_ge (fun hle ↦ hi (Finset.mem_range.mpr
        (Nat.lt_succ_of_le hle))))
    let u : (finiteSupportTailTower R).Product := fun n ↦
      (⟨y n, hy n⟩ : finiteSupportTail R n)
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
    -- Membership in the kernel means the diagonal is zero modulo the direct sum.
    change x ∈ LinearMap.range (finiteSupportTailTower R).shift ↔
      Submodule.Quotient.mk (tailDiagonal R x) = (0 : (ℕ → R) ⧸ P)
    rw [Submodule.Quotient.mk_eq_zero]
    exact (tailDiagonal_range R x).symm
  exact (Submodule.quotEquivOfEq _ _ hk).trans
    (f.quotKerEquivOfSurjective (P.mkQ_surjective.comp (tailDiagonal_surjective R)))

/-- The class of the constant sequence of ones is nonzero and has nonzero tensor square. -/
theorem finiteSupportTailLimOne_tensorSquare :
    ∃ v : (finiteSupportTailTower ℚ).limOne, v ≠ 0 ∧ v ⊗ₜ[ℚ] v ≠ 0 := by
  let e := finiteSupportTailLimOneEquiv ℚ
  let v := e.symm (Submodule.Quotient.mk (fun _ ↦ (1 : ℚ)))
  have hv : v ≠ 0 := by
    intro h
    have he := congrArg e h
    rw [map_zero, show e v = _ from e.apply_symm_apply _, Submodule.Quotient.mk_eq_zero,
      Finsupp.mem_range_lcoeFun_iff] at he
    exact Set.infinite_univ (by simpa [Function.support] using he)
  exact ⟨v, hv, TauCeti.tmul_ne_zero hv hv⟩

end TauCeti.ModuleTower

