/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Dominance
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Shrunken
public import TauCeti.NumberTheory.HeckeStacks.ADLV.DoubleFlat.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.WeylGroup

/-!
# The double-flat vector for `GL_n`

Let `w = x t_λ y` be an element of the Iwahori–Weyl group `ℤ ^ (n + 1) ⋊ S_(n+1)` of `GL_(n+1)` in
dominant normal form, that is, `λ` is nonincreasing and not constant on the inversions of `y⁻¹`. Let
`r` be the descent vector of `y⁻¹` (`Equiv.Perm.descentVector`). He's double-flat coweight
`λ_w^♭♭` is for `GL_(n+1)` the least nonincreasing integer vector, for the dominance order, which
dominates the vector `i ↦ λ i - r i + r (n - i)`. It depends on `λ` and `y` only.

If `w` is shrunken, the affine Deligne–Lusztig loci of `w` are compared with those of an element
`c t_γ`, where `γ` is nonincreasing (`TauCeti.GeneralLinear.shrunkenComparisonCocharacter`). This
file proves that `γ` dominates `λ_w^♭♭`, so there is a lower bound for `γ` which does not depend on
the factorization that defines it.

For semisimple root data the double-flat coweight is `RootPairing.Base.doubleFlatOfWeyl`. It is
defined with the sum `ρ_J^∨` of the fundamental coweights of the left descents of `y`. The root
datum of `GL_(n+1)` is not semisimple, so here `RootPairing.Base.doubleFlat` is applied to `r`, on
which the simple roots take the same values as on `ρ_J^∨`.

## Main definitions

* `TauCeti.GeneralLinear.doubleFlatVector`: the vector `λ_w^♭♭`.

## Main results

* `TauCeti.GeneralLinear.dominates_doubleFlatVector_left_iff`: the universal property.
* `TauCeti.GeneralLinear.dominates_doubleFlatVector_self`: `λ` dominates `λ_w^♭♭`, if `λ` is
  nonincreasing.
* `TauCeti.GeneralLinear.dominates_doubleFlatVector_shrunkenComparisonCocharacter`: **`γ` dominates
  `λ_w^♭♭`**.
* `TauCeti.GeneralLinear.prefixSum_neg_rev_le_prefixSum_neg_doubleFlatVector_rev_add`: the bound
  `λ - 2ρ ≤ λ_w^♭♭` for the partial sums.
* `TauCeti.GeneralLinear.prefixSum_lt_prefixSum_neg_doubleFlatVector_rev`: if the sum of the first
  `m` entries of `ν + 2ρ` is less than the sum of the last `m` entries of `-λ`, then the sum of the
  first `m` entries of `ν` is less than the sum of the last `m` entries of `-λ_w^♭♭`.

`TauCeti.Dominates a g` says that `g` dominates `a`, and the names of the lemmas list the vectors in
this order.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §5.2, Theorem 5.5 and Corollary 6.4.
-/

public section

open Equiv RootPairing

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ}

private theorem coweightEquiv_one_apply (r : ULift.{u} (Fin (n + 1)) → ℤ) :
    (1 : (diagonalRootDatum.{u} (n + 1)).Aut).coweightEquiv r = r := by
  simp

/-- **The twisted dual of a nonincreasing cocharacter** `r` of `GL_(n+1)`, for the trivial
automorphism, is `i ↦ -r (n - i)`. -/
theorem twistedDual_one_diagonalRootBase {r : Fin (n + 1) → ℤ} (hr : Antitone r) :
    (diagonalRootBase.{u} n).twistedDual 1 (fun i ↦ r i.down) = fun i ↦ -r i.down.rev := by
  rw [Base.twistedDual_def, coweightEquiv_one_apply, eq_comm, eq_dominantRepresentative_iff,
    mem_dominantChamber_flip_diagonalRootBase_iff]
  refine ⟨?_, fun i j hij ↦ neg_le_neg (hr (Fin.rev_le_rev.2 hij))⟩
  convert comp_perm_mem_orbit (-fun i : ULift.{u} (Fin (n + 1)) ↦ r i.down)
    (Equiv.ulift.symm.permCongr Fin.revPerm) using 1
  ext i
  simp [Equiv.permCongr_apply]

variable (x y : Perm (Fin (n + 1))) (lam : Fin (n + 1) → ℤ)

/-- **The double-flat vector** `λ_w^♭♭` of `w = x t_λ y`: the least nonincreasing integer vector,
for the dominance order, which dominates `i ↦ λ i - r i + r (n - i)`, where `r` is the descent
vector of `y⁻¹`. -/
noncomputable def doubleFlatVector (i : Fin (n + 1)) : ℤ :=
  (diagonalRootBase.{0} n).doubleFlat 1 (fun i ↦ lam i.down)
    (fun i ↦ y⁻¹.descentVector i.down) (.up i)

/-- The double-flat vector consists of the coordinates of the double-flat coweight for the descent
vector of `y⁻¹`, by definition. -/
theorem doubleFlatVector_def (i : Fin (n + 1)) :
    doubleFlatVector y lam i = (diagonalRootBase.{0} n).doubleFlat 1 (fun i ↦ lam i.down)
      (fun i ↦ y⁻¹.descentVector i.down) (.up i) :=
  (rfl)

/-- The double-flat vector is nonincreasing. -/
theorem antitone_doubleFlatVector : Antitone (doubleFlatVector y lam) := by
  rw [funext (doubleFlatVector_def y lam)]
  exact mem_dominantChamber_flip_diagonalRootBase_iff.1
    ((diagonalRootBase.{0} n).doubleFlat_mem_dominantChamber 1 _ _)

/-- The double-flat vector dominates `i ↦ λ i - r i + r (n - i)`, for the descent vector `r` of
`y⁻¹`. -/
theorem dominates_doubleFlatVector :
    Dominates (fun i ↦ lam i - y⁻¹.descentVector i + y⁻¹.descentVector i.rev)
      (doubleFlatVector y lam) := by
  have h := (diagonalRootBase.{0} n).sub_sub_twistedDual_rootLE_doubleFlat 1
    (fun i ↦ lam i.down) fun i ↦ y⁻¹.descentVector i.down
  rw [twistedDual_one_diagonalRootBase y⁻¹.antitone_descentVector,
    ← dominates_iff_rootLE_flip] at h
  simpa [← doubleFlatVector_def] using h

/-- The sums of `λ_w^♭♭` and `λ` agree. -/
@[simp]
theorem sum_doubleFlatVector : ∑ i, doubleFlatVector y lam i = ∑ i, lam i := by
  have h : ∑ i, y⁻¹.descentVector (Fin.rev i) = ∑ i, y⁻¹.descentVector i :=
    Equiv.sum_comp Fin.revPerm y⁻¹.descentVector
  rw [(dominates_iff_forall_prefixSum_le.1 (dominates_doubleFlatVector y lam)).1,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, h, sub_add_cancel]

/-- **The vector `γ` dominates `λ_w^♭♭`**, where `c t_γ` is the element that is compared with the
shrunken element `w = x t_λ y`. This holds for all `x`, `y` and `λ`. -/
theorem dominates_doubleFlatVector_shrunkenComparisonCocharacter :
    Dominates (doubleFlatVector y lam) (shrunkenComparisonCocharacter x y lam) := by
  rw [funext (doubleFlatVector_def y lam), funext (shrunkenComparisonCocharacter_def x y lam),
    dominates_iff_rootLE_flip,
    Base.StabilizerFactorization.dominantWeight_eq_dominantRepresentative,
    Base.StabilizerFactorization.weight_def]
  have h := (diagonalRootBase.{0} n).doubleFlat_rootLE_dominantRepresentative 1
    (lam := fun i ↦ lam i.down) (r := fun i ↦ y⁻¹.descentVector i.down) (by simp) (by simp)
    (shrunkenFactorization x y lam).left⁻¹
  rwa [coweightEquiv_one_apply] at h

variable {x y lam}

/-- **The universal property of the double-flat vector**: a nonincreasing vector `z` dominates
`λ_w^♭♭` if and only if it dominates `i ↦ λ i - r i + r (n - i)`, for the descent vector `r` of
`y⁻¹`. -/
theorem dominates_doubleFlatVector_left_iff {z : Fin (n + 1) → ℤ} (hz : Antitone z) :
    Dominates (doubleFlatVector y lam) z ↔
      Dominates (fun i ↦ lam i - y⁻¹.descentVector i + y⁻¹.descentVector i.rev) z := by
  have h := (diagonalRootDatum.{0} (n + 1)).flip.leastDominant_rootLE_iff
    (b := (diagonalRootBase n).flip)
    (x := (fun i ↦ lam i.down) - (fun i ↦ y⁻¹.descentVector i.down) -
      (diagonalRootBase.{0} n).twistedDual 1 fun i ↦ y⁻¹.descentVector i.down)
    (mem_dominantChamber_flip_diagonalRootBase_iff.2 hz : (fun i ↦ z i.down) ∈ _)
  rw [← Base.doubleFlat_def, twistedDual_one_diagonalRootBase y⁻¹.antitone_descentVector,
    ← dominates_iff_rootLE_flip, ← dominates_iff_rootLE_flip] at h
  simpa [← doubleFlatVector_def] using h

/-- If `λ` is nonincreasing, then it dominates `λ_w^♭♭`. -/
theorem dominates_doubleFlatVector_self (hlam : Antitone lam) :
    Dominates (doubleFlatVector y lam) lam := by
  rw [funext (doubleFlatVector_def y lam)]
  exact dominates_iff_rootLE_flip.2 <| (diagonalRootBase.{0} n).doubleFlat_one_rootLE_self
    (lam := fun i ↦ lam i.down) (mem_dominantChamber_flip_diagonalRootBase_iff.2 hlam) (by simp)

/-- For `y = 1` there is no correction: if `λ` is nonincreasing, then `λ_w^♭♭` is `λ`. -/
@[simp]
theorem doubleFlatVector_one (hlam : Antitone lam) : doubleFlatVector 1 lam = lam := by
  refine (dominates_doubleFlatVector_self hlam).antisymm ?_
  simpa using dominates_doubleFlatVector 1 lam

/-- **The bound `λ - 2ρ ≤ λ_w^♭♭`** for the partial sums, where `2ρ = (n, n - 2, …, -n)`: the sum of
the last `m` entries of `-λ` is at most the sum of the last `m` entries of `-λ_w^♭♭` plus
`m (n + 1 - m)`, the sum of the first `m` entries of `2ρ`. Here `λ` need not be nonincreasing. -/
theorem prefixSum_neg_rev_le_prefixSum_neg_doubleFlatVector_rev_add {m : ℕ} (hm : m ≤ n + 1) :
    prefixSum m (fun i ↦ -lam i.rev) ≤
      prefixSum m (fun i ↦ -doubleFlatVector y lam i.rev) + m * (n + 1 - m) := by
  have h := (dominates_iff_forall_prefixSum_le.1
    (dominates_doubleFlatVector y lam).neg_comp_rev).2 m
  refine le_trans (Eq.le ?_) (add_le_add h (y⁻¹.prefixSum_descentVector_sub_rev_le hm))
  rw [← prefixSum_add]
  congr 1
  ext i
  simp only [Pi.add_apply, Fin.rev_rev]
  ring

/-- **Large translations.** If the sum of the first `m` entries of `ν + 2ρ`, for the vector
`2ρ = (n, n - 2, …, -n)`, is less than the sum of the last `m` entries of `-λ`, then the sum of the
first `m` entries of `ν` is less than the sum of the last `m` entries of `-λ_w^♭♭`. -/
theorem prefixSum_lt_prefixSum_neg_doubleFlatVector_rev {ν : Fin (n + 1) → ℚ} {m : ℕ}
    (hm : m ≤ n + 1)
    (h : prefixSum m ν + m * (n + 1 - m) < prefixSum m fun i ↦ (-lam i.rev : ℚ)) :
    prefixSum m ν < prefixSum m fun i ↦ (-doubleFlatVector y lam i.rev : ℚ) := by
  have h' := (Int.cast_le (R := ℚ)).2
    (prefixSum_neg_rev_le_prefixSum_neg_doubleFlatVector_rev_add (y := y) (lam := lam) hm)
  push_cast at h'
  linarith

end TauCeti.GeneralLinear
