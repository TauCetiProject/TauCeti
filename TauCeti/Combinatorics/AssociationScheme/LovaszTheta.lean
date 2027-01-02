/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.ClassGraph
public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.AssociationScheme.InnerDistribution
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
import TauCeti.Combinatorics.AssociationScheme.Inequalities
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL
import Mathlib.Algebra.Order.Star.Real

/-!
# Lovász theta and Schrijver's `ϑ′` on unions of classes

For a symmetric association scheme, the class sums of a positive semidefinite matrix
are nonnegative combinations of the rows of the first eigenmatrix. Conversely each row
is realized by a primitive idempotent divided by its trace. This describes the exact
image of the semidefinite cone, even with prescribed zero classes, in
`TauCeti.exists_posSemidef_classGraph_iff`. The realizing matrix can be taken in the
Bose–Mesner algebra, whose entry at `(x, y)` is the class sum of the class of `(x, y)` divided
by the number of pairs in that class; so it is entrywise nonnegative exactly when the class sums
are, which is `TauCeti.exists_posSemidef_nonneg_classGraph_iff`.

Consequently `TauCeti.isGreatest_lovaszTheta_classGraph` identifies the Lovász theta
function with the maximum of Delsarte's program with the sign restrictions on the
class sums removed. The transformed coordinates must still be nonnegative.
With the sign restrictions, `TauCeti.isGreatest_thetaPrime_classGraph` identifies Schrijver's
variant `ϑ′` with the maximum of Delsarte's linear program itself, whose feasible points are
described by `TauCeti.IsDelsarteFeasible`. Independent sets of the class graph are the codes
avoiding the chosen classes, so this is Delsarte's linear-programming bound on their size.

## Main definitions

* `TauCeti.IsDelsarteFeasible rel E R a`: `a` is feasible for Delsarte's linear program.

## Main results

* `TauCeti.isDelsarteFeasible_innerDistribution`: the inner distribution of a nonempty code
  avoiding the classes of `R` is feasible.

* `TauCeti.exists_posSemidef_classGraph_iff`, `TauCeti.exists_posSemidef_nonneg_classGraph_iff`:
  the class sums of positive semidefinite (and entrywise nonnegative) matrices vanishing on the
  edges of the class graph.
* `TauCeti.isGreatest_lovaszTheta_classGraph`: `ϑ` of a class graph is the maximum of the
  sign-free Delsarte program.
* `TauCeti.isGreatest_thetaPrime_classGraph`: **Schrijver's theorem**, `ϑ′` of a class graph is
  the maximum of Delsarte's linear program.

## References

* W. J. Martin and H. Tanaka, *Commutative association schemes*, §7, Theorem 7.1,
  for Delsarte's program and its relation to the Lovász bound.
* C. Godsil, *Association Schemes*, Theorem 3.2.1, for projection onto the Bose–Mesner
  algebra.
* A. Schrijver, *A comparison of the Delsarte and Lovász bounds*, IEEE Trans. Inform. Theory 25
  (1979), 425–429, and R. J. McEliece, E. R. Rodemich and H. C. Rumsey, *The Lovász bound and
  some generalizations*, J. Combin. Inform. System Sci. 3 (1978), 134–152, for the identification
  of `ϑ′` with Delsarte's bound.
* C. Bachoc, D. C. Gijswijt, A. Schrijver and F. Vallentin, *Invariant semidefinite programs*,
  arXiv:1007.2905, §4.1, for the symmetry reduction of `ϑ′` to Delsarte's linear program
  for binary codes; the Bose–Mesner construction here does this for every symmetric scheme.
-/

public section

open Finset Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace TauCeti

variable {X : Type*} [Fintype X] {d : ℕ} {rel : X → X → Fin (d + 1)}
  {E : Fin (d + 1) → Matrix X X ℝ}

/-- **Delsarte's linear program.** The vector `a` of class coordinates is feasible for Delsarte's
linear program on the classes `R` when `a 0 = 1`, every `a i` is nonnegative, `a i = 0` for the
nonzero classes `i ∈ R`, and its transform `aQ` by the second eigenmatrix is nonnegative. The
objective is `∑ i, a i`. The inner distribution of a nonempty code avoiding the classes of `R` is
feasible, and its objective value is the size of the code. -/
structure IsDelsarteFeasible [DecidableEq X] (rel : X → X → Fin (d + 1))
    (E : Fin (d + 1) → Matrix X X ℝ) (R : Set (Fin (d + 1))) (a : Fin (d + 1) → ℝ) : Prop where
  /-- The coordinate of the diagonal class is `1`. -/
  apply_zero : a 0 = 1
  /-- Every coordinate is nonnegative. -/
  nonneg (i : Fin (d + 1)) : 0 ≤ a i
  /-- The coordinates of the nonzero classes of `R` vanish. -/
  eq_zero_of_mem (i : Fin (d + 1)) : i ∈ R → i ≠ 0 → a i = 0
  /-- The transform `aQ` by the second eigenmatrix is nonnegative. -/
  sum_mul_dualEigenmatrix_nonneg (j : Fin (d + 1)) : 0 ≤ ∑ i, a i * dualEigenmatrix rel E i j

variable [DecidableEq X]

/-- The inner distribution of a nonempty code `Y` avoiding the classes of `R`, that is, an
independent set of the class graph `G_R`, is feasible for Delsarte's linear program. -/
theorem isDelsarteFeasible_innerDistribution (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) {R : Set (Fin (d + 1))} {Y : Finset X} (hY : Y.Nonempty)
    (hind : (classGraph rel R).IsIndepSet (Y : Set X)) :
    IsDelsarteFeasible rel E R (innerDistribution rel Y) where
  apply_zero := h.innerDistribution_zero hY
  nonneg := innerDistribution_nonneg rel Y
  eq_zero_of_mem i hi hi0 := by
    rw [classGraph_isIndepSet_iff] at hind
    rw [innerDistribution_def, Finset.card_eq_zero.2, Nat.cast_zero, zero_div]
    refine filter_eq_empty_iff.2 fun p hp hpi ↦ ?_
    rw [mem_product] at hp
    obtain hxy | hxy := eq_or_ne p.1 p.2
    · exact hi0 (hpi ▸ hxy ▸ h.rel_self p.1)
    · exact hind hp.1 hp.2 hxy (hpi ▸ hi)
  sum_mul_dualEigenmatrix_nonneg j := (sum_innerDistribution_mul_dualEigenmatrix_nonneg h hE Y j).1

/-- Every vector whose transform by the second eigenmatrix is nonnegative is the class sums of a
positive semidefinite matrix in the Bose–Mesner algebra, whose entry at `(x, y)` is the class sum
of the class of `(x, y)` divided by the number `|X| v` of pairs in that class. -/
private theorem exists_posSemidef_apply_eq_div (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) {a : Fin (d + 1) → ℝ}
    (hQ : ∀ j, 0 ≤ ∑ i, a i * dualEigenmatrix rel E i j) :
    ∃ B : Matrix X X ℝ, B.PosSemidef ∧
      (∀ x y, B x y = a (rel x y) / ((Fintype.card X : ℝ) * valency rel (rel x y))) ∧
      (fun i ↦ ⟪adjMat rel i, B⟫) = a := by
  let b := a ᵥ* ((Fintype.card X : ℝ)⁻¹ • dualEigenmatrix rel E)
  have hb (j) : 0 ≤ b j := by
    simp only [b, vecMul_smul, Pi.smul_apply, smul_eq_mul, vecMul_apply_eq_sum]
    exact mul_nonneg (by positivity) (hQ j)
  obtain ⟨B, hm, hB, ha⟩ := exists_posSemidef_inner_adjMat_eq_vecMul h hE hb
  rw [vecMul_vecMul, inv_card_smul_dualEigenmatrix_mul_eigenmatrix h hE, vecMul_one] at ha
  refine ⟨B, hB, fun x y ↦ ?_, ha⟩
  -- In the Bose–Mesner algebra every entry is the average over its class.
  have hproj := Submodule.starProjection_eq_self_iff.2 hm
  rw [starProjection_bmAlgebra_eq_sum, sum_smul_adjMat] at hproj
  rw [← hproj, Matrix.of_apply, congrFun ha (rel x y)]

/-- A vector is realized as the class sums of a positive semidefinite matrix vanishing
on the edges of the class graph exactly when it vanishes on the selected nonzero
classes and its transform by the second eigenmatrix is nonnegative. No trace
normalization is required. -/
theorem exists_posSemidef_classGraph_iff (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (R : Set (Fin (d + 1))) (a : Fin (d + 1) → ℝ) :
    (∃ B : Matrix X X ℝ, B.PosSemidef ∧ (∀ x y, (classGraph rel R).Adj x y → B x y = 0) ∧
      (fun i ↦ ⟪adjMat rel i, B⟫) = a) ↔
    (∀ i ∈ R, i ≠ 0 → a i = 0) ∧ (∀ j, 0 ≤ ∑ i, a i * dualEigenmatrix rel E i j) := by
  constructor
  · rintro ⟨B, hB, hR, rfl⟩
    constructor
    · intro i hi hi0
      refine inner_adjMat_eq_zero_of_forall rel B i fun x y hxy ↦ hR x y ?_
      exact (h.classGraph_adj R x y).2
        ⟨fun he ↦ hi0 (hxy.symm.trans ((h.rel_eq_zero_iff x y).2 he)), hxy.symm ▸ hi⟩
    · intro j
      rw [← vecMul_apply_eq_sum, inner_adjMat_eq_vecMul_eigenmatrix h hE,
        vecMul_vecMul, eigenmatrix_mul_dualEigenmatrix_eq_card_smul_one h hE]
      simp only [vecMul_smul, vecMul_one, Pi.smul_apply, smul_eq_mul]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      simpa using (hE.posSemidef h j).trace_conjTranspose_mul_mul_mul_nonneg hB 1
  · rintro ⟨hR, hQ⟩
    obtain ⟨B, hB, hBxy, ha⟩ := exists_posSemidef_apply_eq_div h hE hQ
    refine ⟨B, hB, fun x y hxy ↦ ?_, ha⟩
    obtain ⟨hne, hi⟩ := (h.classGraph_adj R x y).1 hxy
    rw [hBxy, hR _ hi (mt (h.rel_eq_zero_iff x y).1 hne), zero_div]

/-- A vector is realized as the class sums of a positive semidefinite, entrywise nonnegative
matrix vanishing on the edges of the class graph exactly when it is nonnegative, vanishes on the
selected nonzero classes and its transform by the second eigenmatrix is nonnegative. No trace
normalization is required. -/
theorem exists_posSemidef_nonneg_classGraph_iff (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (R : Set (Fin (d + 1))) (a : Fin (d + 1) → ℝ) :
    (∃ B : Matrix X X ℝ, B.PosSemidef ∧ (∀ x y, 0 ≤ B x y) ∧
      (∀ x y, (classGraph rel R).Adj x y → B x y = 0) ∧ (fun i ↦ ⟪adjMat rel i, B⟫) = a) ↔
    (∀ i, 0 ≤ a i) ∧ (∀ i ∈ R, i ≠ 0 → a i = 0) ∧
      (∀ j, 0 ≤ ∑ i, a i * dualEigenmatrix rel E i j) := by
  constructor
  · rintro ⟨B, hB, hnn, hR, rfl⟩
    refine ⟨fun i ↦ ?_, (exists_posSemidef_classGraph_iff h hE R _).1 ⟨B, hB, hR, rfl⟩⟩
    dsimp only
    rw [frobenius_real_inner_eq_sum_mul]
    refine sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ mul_nonneg ?_ (hnn x y)
    rw [adjMat_apply]
    split_ifs <;> norm_num
  · rintro ⟨hnn, hR, hQ⟩
    obtain ⟨B, hB, hBxy, ha⟩ := exists_posSemidef_apply_eq_div h hE hQ
    refine ⟨B, hB, fun x y ↦ ?_, fun x y hxy ↦ ?_, ha⟩
    · rw [hBxy, valency_def]
      exact div_nonneg (hnn _) (by positivity)
    · obtain ⟨hne, hi⟩ := (h.classGraph_adj R x y).1 hxy
      rw [hBxy, hR _ hi (mt (h.rel_eq_zero_iff x y).1 hne), zero_div]

/-- Schrijver's identification for ordinary Lovász theta. The sign-free Delsarte
program attains its maximum for every selection of classes, including selections
containing the diagonal class. -/
theorem isGreatest_lovaszTheta_classGraph (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (R : Set (Fin (d + 1))) :
    IsGreatest {s : ℝ | ∃ a : Fin (d + 1) → ℝ, a 0 = 1 ∧ (∀ i ∈ R, i ≠ 0 → a i = 0) ∧
      (∀ j, 0 ≤ ∑ i, a i * dualEigenmatrix rel E i j) ∧ ∑ i, a i = s}
      (classGraph rel R).lovaszTheta := by
  have := h.nonempty
  constructor
  · obtain ⟨B, hB, htr, hedges, hsum⟩ := (classGraph rel R).isGreatest_lovaszTheta.1
    obtain ⟨hR, hQ⟩ := (exists_posSemidef_classGraph_iff h hE R _).1 ⟨B, hB, hedges, rfl⟩
    exact ⟨_, (h.inner_adjMat_zero B).trans htr, hR, hQ, (sum_inner_adjMat rel B).trans hsum⟩
  · rintro _ ⟨a, ha, hR, hQ, rfl⟩
    obtain ⟨B, hB, hedges, rfl⟩ := (exists_posSemidef_classGraph_iff h hE R a).2 ⟨hR, hQ⟩
    rw [sum_inner_adjMat]
    exact SimpleGraph.sum_le_lovaszTheta hB ((h.inner_adjMat_zero B).symm.trans ha) hedges

/-- **Schrijver's theorem.** For a symmetric association scheme and any set `R` of classes,
Schrijver's theta function `ϑ′` of the class graph `G_R` is the greatest value of
`∑ i, a i` over the feasible points `a` of Delsarte's linear program
(`TauCeti.IsDelsarteFeasible`), and this value is attained. The semidefinite program defining
`ϑ′(G_R)` is attained as well, by `SimpleGraph.isGreatest_thetaPrime`. -/
theorem isGreatest_thetaPrime_classGraph (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (R : Set (Fin (d + 1))) :
    IsGreatest {s : ℝ | ∃ a, IsDelsarteFeasible rel E R a ∧ ∑ i, a i = s}
      (classGraph rel R).thetaPrime := by
  have := h.nonempty
  constructor
  · obtain ⟨B, hB, hnn, htr, hedges, hsum⟩ := (classGraph rel R).isGreatest_thetaPrime.1
    obtain ⟨ha, hR, hQ⟩ :=
      (exists_posSemidef_nonneg_classGraph_iff h hE R _).1 ⟨B, hB, hnn, hedges, rfl⟩
    exact ⟨_, ⟨(h.inner_adjMat_zero B).trans htr, ha, hR, hQ⟩,
      (sum_inner_adjMat rel B).trans hsum⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨B, hB, hnn, hedges, rfl⟩ := (exists_posSemidef_nonneg_classGraph_iff h hE R a).2
      ⟨ha.nonneg, ha.eq_zero_of_mem, ha.sum_mul_dualEigenmatrix_nonneg⟩
    rw [sum_inner_adjMat]
    exact SimpleGraph.sum_le_thetaPrime hB hnn ((h.inner_adjMat_zero B).symm.trans ha.apply_zero)
      hedges

end TauCeti
