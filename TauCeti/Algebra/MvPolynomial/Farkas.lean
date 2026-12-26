/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.AffineMap
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Geometry.Convex.Cone.Farkas

/-!
# Affine Farkas certificates for polynomials

An affine polynomial nonnegative on a nonempty polyhedron, the set where finitely many affine
polynomials are nonnegative, is a nonnegative linear combination of the constant `1` and the
defining affine polynomials. This holds over any linearly ordered field and for any type of
variables.

The proof reduces to the finitely many variables that occur and applies
`Matrix.forall_dotProduct_le_iff_exists_vecMul_add_vecMul_eq`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Lemma 12.43, p. 307.
-/

public section

open MvPolynomial
open scoped Matrix

namespace TauCeti

variable {ι : Type*}

/-- The case of finitely many variables of
`TauCeti.exists_eq_C_add_sum_smul_of_forall_eval_nonneg`, obtained from Farkas' lemma. -/
private theorem exists_eq_C_add_sum_smul_of_forall_eval_nonneg_of_finite [Finite ι]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {J : Type*} [Fintype J] {g : J → MvPolynomial ι K}
    (hg : ∀ j, (g j).totalDegree ≤ 1) (hne : ∃ x, ∀ j, 0 ≤ eval x (g j))
    {p : MvPolynomial ι K} (hdeg : p.totalDegree ≤ 1)
    (hp : ∀ x, (∀ j, 0 ≤ eval x (g j)) → 0 ≤ eval x p) :
    ∃ c : K, 0 ≤ c ∧ ∃ w : J → K, (∀ j, 0 ≤ w j) ∧
      p = C c + ∑ j, w j • g j := by
  classical
  let := Fintype.ofFinite ι
  choose a ha using fun j ↦ AffineMap.exists_toMvPolynomial_eq_of_totalDegree_le_one (hg j)
  obtain ⟨b, rfl⟩ := AffineMap.exists_toMvPolynomial_eq_of_totalDegree_le_one hdeg
  -- Write the defining inequalities as `A x ≤ r`, with the constant terms on the right.
  let A : Matrix J ι K := fun j i ↦ -((a j).linear (Pi.single i 1))
  let r : J → K := fun j ↦ a j 0
  let c : ι → K := fun i ↦ -(b.linear (Pi.single i 1))
  have heval (f : (ι → K) →ᵃ[K] K) (x : ι → K) :
      eval x f.toMvPolynomial = (fun i ↦ f.linear (Pi.single i 1)) ⬝ᵥ x + f 0 := by
    simp [AffineMap.toMvPolynomial_eq_sum, dotProduct]
  have hK (x : ι → K) : A *ᵥ x ≤ r ↔ ∀ j, 0 ≤ eval x (g j) := by
    simp only [Pi.le_def, Matrix.mulVec, A, r,
      ← ha, heval, dotProduct, neg_mul, Finset.sum_neg_distrib]
    exact forall_congr' fun j ↦ by constructor <;> intro h <;> linarith
  have hvalid : ∀ x, A *ᵥ x ≤ r → (0 : Matrix (Fin 0) ι K) *ᵥ x = 0 →
      c ⬝ᵥ x ≤ b 0 := by
    intro x hx _
    have := hp x ((hK x).1 hx)
    rw [heval] at this
    simp only [c, dotProduct, neg_mul, Finset.sum_neg_distrib] at this ⊢
    linarith
  obtain ⟨w, hw, z, hwA, hwr⟩ :=
    (Matrix.forall_dotProduct_le_iff_exists_vecMul_add_vecMul_eq A r
      (0 : Matrix (Fin 0) ι K) 0 c (b 0)
      (by obtain ⟨x, hx⟩ := hne; exact ⟨x, (hK x).2 hx, by simp⟩)).1 hvalid
  simp only [Matrix.vecMul_zero, add_zero, dotProduct, Finset.univ_eq_empty,
    Finset.sum_empty] at hwA hwr
  refine ⟨b 0 - ∑ j, w j * a j 0, sub_nonneg.2 hwr, w, hw, ?_⟩
  apply MvPolynomial.funext
  intro x
  have hlinear := congrArg (fun v : ι → K ↦ v ⬝ᵥ x) hwA
  rw [← Matrix.dotProduct_mulVec] at hlinear
  simp only [Matrix.mulVec, A, c, dotProduct, neg_mul,
    Finset.sum_neg_distrib, mul_neg] at hlinear
  simp only [map_add, eval_C, map_sum, smul_eval, ← ha, heval, dotProduct, mul_add,
    Finset.sum_add_distrib]
  linarith

/-- An affine polynomial nonnegative on a nonempty polyhedron is a nonnegative linear
combination of `1` and its defining affine polynomials over any linearly ordered field
(Schmüdgen, Lemma 12.43). The variable type may be infinite. -/
theorem exists_eq_C_add_sum_smul_of_forall_eval_nonneg
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {J : Type*} [Fintype J] {g : J → MvPolynomial ι K}
    (hg : ∀ j, (g j).totalDegree ≤ 1) (hne : ∃ x, ∀ j, 0 ≤ eval x (g j))
    {p : MvPolynomial ι K} (hdeg : p.totalDegree ≤ 1)
    (hp : ∀ x, (∀ j, 0 ≤ eval x (g j)) → 0 ≤ eval x p) :
    ∃ c : K, 0 ≤ c ∧ ∃ w : J → K, (∀ j, 0 ≤ w j) ∧
      p = C c + ∑ j, w j • g j := by
  classical
  -- Restrict to the finitely many variables occurring in `p` and the `g j`.
  obtain ⟨s, hps, hgs⟩ : ∃ s : Finset ι, p.vars ⊆ s ∧ ∀ j, (g j).vars ⊆ s :=
    ⟨_, Finset.subset_union_left, fun j ↦
      (Finset.subset_biUnion_of_mem (fun j ↦ (g j).vars) (Finset.mem_univ j)).trans
        Finset.subset_union_right⟩
  have hrange {q : MvPolynomial ι K} (hq : q.vars ⊆ s) :
      ∃ q' : MvPolynomial s K, rename Subtype.val q' = q :=
    exists_rename_eq_of_vars_subset_range q _ Subtype.val_injective (by simpa using hq)
  choose g' hg' using fun j ↦ hrange (hgs j)
  obtain ⟨g, rfl⟩ : ∃ g'' : J → MvPolynomial s K, (rename Subtype.val ∘ g'') = g :=
    ⟨g', funext hg'⟩
  obtain ⟨p, rfl⟩ := hrange hps
  simp only [Function.comp_apply, eval_rename,
    totalDegree_rename_of_injective Subtype.val_injective] at hg hne hp hdeg
  obtain ⟨c, hc, w, hw, rfl⟩ := exists_eq_C_add_sum_smul_of_forall_eval_nonneg_of_finite hg
    (by obtain ⟨x, hx⟩ := hne; exact ⟨_, hx⟩) hdeg fun y ↦ by
      obtain ⟨x, rfl⟩ := Subtype.val_injective.surjective_comp_right y
      exact hp x
  exact ⟨c, hc, w, hw, by simp [map_sum]⟩

end TauCeti
