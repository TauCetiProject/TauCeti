/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.QuadraticModule.Positivstellensatz
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Order.Compact
import TauCeti.Algebra.MvPolynomial.AffineMap
import TauCeti.Geometry.Convex.Cone.Farkas

/-!
# Handelman's Positivstellensatz on compact polyhedra

An affine polynomial nonnegative on a nonempty polyhedron is a nonnegative combination of
the constant `1` and the defining affine inequalities. Consequently, a preprime containing
affine inequalities that define a nonempty compact polyhedron is Archimedean: the coordinate
bounds on the polyhedron give bounds in the preprime, and the bounded elements form a
subalgebra containing every variable.

Handelman's theorem follows: every polynomial strictly positive on the basic closed set of
such generators belongs to their generated preprime. Additional generators may have arbitrary
degree, and the polyhedron need not have nonempty interior. Membership in `preprimeOf` gives
the certificate as a finite nonnegative combination of products of powers of the generators.

The affine certificate uses `Matrix.forall_dotProduct_le_iff_exists_vecMul_add_vecMul_eq`;
the passage from the Archimedean property to positivity uses
`TauCeti.mem_preprimeOf_of_forall_eval_pos`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Lemma 12.43 and Theorem 12.44, pp. 307–308.
* D. Handelman, *Representing polynomials by positive linear functions on compact convex
  polyhedra*, Pacific J. Math. **132** (1988), 35–62.
-/

public section

open MvPolynomial
open scoped Matrix

namespace TauCeti

variable {ι : Type*} [Finite ι]

/-- An affine polynomial nonnegative on a nonempty polyhedron is a nonnegative linear
combination of `1` and its defining affine polynomials over any linearly ordered field
(Schmüdgen, Lemma 12.43). -/
theorem exists_eq_C_add_sum_smul_of_nonneg_on_polyhedron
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

variable {k : ℕ} {g : Fin k → MvPolynomial ι ℝ}

/-- A preprime containing affine inequalities that cut out a nonempty compact polyhedron
is Archimedean. No interior assumption on the polyhedron is needed. -/
theorem IsPreprime.isArchimedeanCone_of_isCompact_basicClosedSet
    {Q : Set (MvPolynomial ι ℝ)} (hQ : IsPreprime Q)
    (hg : ∀ j, (g j).totalDegree ≤ 1) (hgQ : ∀ j, g j ∈ Q)
    (hne : (basicClosedSet g).Nonempty) (hK : IsCompact (basicClosedSet g)) :
    IsArchimedeanCone Q := by
  classical
  have hmem {p : MvPolynomial ι ℝ} (hd : p.totalDegree ≤ 1)
      (hp : ∀ x ∈ basicClosedSet g, 0 ≤ eval x p) : p ∈ Q := by
    obtain ⟨c, hc, w, hw, rfl⟩ :=
      exists_eq_C_add_sum_smul_of_nonneg_on_polyhedron hg
        (by obtain ⟨x, hx⟩ := hne; exact ⟨x, mem_basicClosedSet.1 hx⟩) hd
        (by simpa only [mem_basicClosedSet] using hp)
    exact hQ.add_mem (hQ.algebraMap_mem hc)
      (hQ.mem_toSubalgebra.1 (hQ.toSubalgebra.sum_mem fun j _ ↦
        hQ.mem_toSubalgebra.2 (hQ.smul_mem (hw j) (hgQ j))))
  refine isArchimedeanCone_of_adjoin_eq_top (.inr hQ) (adjoin_range_X (σ := ι) (R := ℝ)) ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨N, hN⟩ := hK.bddAbove_image (continuous_abs.comp (continuous_apply i)).continuousOn
  refine mem_boundedElements.2 ⟨N, ?_, ?_⟩
  · refine hmem ((totalDegree_sub _ _).trans (max_le (by simp) (by simp))) fun x hx ↦ ?_
    have := hN (Set.mem_image_of_mem (fun x : ι → ℝ ↦ |x i|) hx)
    simp only [map_sub, MvPolynomial.algebraMap_eq, eval_C, eval_X]
    linarith [le_abs_self (x i)]
  · refine hmem ((totalDegree_add _ _).trans (max_le (by simp) (by simp))) fun x hx ↦ ?_
    have := hN (Set.mem_image_of_mem (fun x : ι → ℝ ↦ |x i|) hx)
    simp only [map_add, MvPolynomial.algebraMap_eq, eval_C, eval_X]
    linarith [neg_abs_le (x i)]

/-- **Handelman's Positivstellensatz** (Schmüdgen, Theorem 12.44): if a subfamily of the
generators is affine and defines a nonempty compact polyhedron, every polynomial strictly
positive on `K(g)` is a finite nonnegative combination of products of powers of the generators.
The remaining generators are arbitrary polynomials. -/
theorem mem_preprimeOf_of_isCompact_of_forall_eval_pos {m : ℕ} (f : Fin m → Fin k)
    (hg : ∀ j, (g (f j)).totalDegree ≤ 1)
    (hne : (basicClosedSet (g ∘ f)).Nonempty) (hK : IsCompact (basicClosedSet (g ∘ f)))
    {p : MvPolynomial ι ℝ} (hp : ∀ x ∈ basicClosedSet g, 0 < eval x p) :
    p ∈ preprimeOf g :=
  mem_preprimeOf_of_forall_eval_pos
    ((isPreprime_preprimeOf g).isArchimedeanCone_of_isCompact_basicClosedSet hg
      (fun j ↦ apply_mem_preprimeOf (f j)) hne hK) hp

end TauCeti
