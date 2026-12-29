/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.QuadraticModule.Positivstellensatz
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Order.Compact
import TauCeti.Algebra.MvPolynomial.Farkas

/-!
# Handelman's Positivstellensatz on compact polyhedra

By Farkas' lemma, an affine polynomial nonnegative on a nonempty polyhedron is a nonnegative
combination of the constant `1` and the defining affine inequalities. Consequently, a
quadratic module or a preprime containing affine inequalities that define a nonempty compact
polyhedron is Archimedean: the coordinate bounds on the polyhedron give bounds in it, and the
bounded elements form a subalgebra containing every variable.

Handelman's theorem follows: every polynomial strictly positive on the basic closed set of
such generators belongs to their generated preprime. Additional generators may have arbitrary
degree, and the polyhedron need not have nonempty interior. Membership in `preprimeOf` gives
the certificate as a finite nonnegative combination of products of powers of the generators.

The affine certificate is `TauCeti.exists_eq_C_add_sum_smul_of_forall_eval_nonneg`;
the passage from the Archimedean property to positivity uses
`TauCeti.mem_preprimeOf_of_forall_eval_pos`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorem 12.44, p. 308.
* D. Handelman, *Representing polynomials by positive linear functions on compact convex
  polyhedra*, Pacific J. Math. **132** (1988), 35–62.
-/

public section

open MvPolynomial

namespace TauCeti

variable {ι : Type*} {k : ℕ} {g : Fin k → MvPolynomial ι ℝ}

/-- A quadratic module or a preprime containing affine inequalities that cut out a nonempty
compact polyhedron is Archimedean. No interior assumption on the polyhedron is needed. -/
theorem isArchimedeanCone_of_isCompact_basicClosedSet
    {Q : Set (MvPolynomial ι ℝ)} (hQ : IsQuadraticModule Q ∨ IsPreprime Q)
    (hg : ∀ j, (g j).totalDegree ≤ 1) (hgQ : ∀ j, g j ∈ Q)
    (hne : (basicClosedSet g).Nonempty) (hK : IsCompact (basicClosedSet g)) :
    IsArchimedeanCone Q := by
  classical
  -- Only the cone structure of `Q` and its nonnegative constants are used.
  obtain ⟨P, hP⟩ : ∃ P : PointedCone ℝ (MvPolynomial ι ℝ), (P : Set _) = Q :=
    hQ.elim (fun h ↦ ⟨h.toPointedCone, h.coe_toPointedCone⟩)
      fun h ↦ ⟨h.toPointedCone, h.coe_toPointedCone⟩
  have hmem {p : MvPolynomial ι ℝ} (hd : p.totalDegree ≤ 1)
      (hp : ∀ x ∈ basicClosedSet g, 0 ≤ eval x p) : p ∈ Q := by
    obtain ⟨c, hc, w, hw, rfl⟩ :=
      exists_eq_C_add_sum_smul_of_forall_eval_nonneg hg
        (by obtain ⟨x, hx⟩ := hne; exact ⟨x, mem_basicClosedSet.1 hx⟩) hd
        (by simpa only [mem_basicClosedSet] using hp)
    have hcQ : C c ∈ Q := hQ.elim (·.algebraMap_mem hc) (·.algebraMap_mem hc)
    rw [← hP] at hgQ hcQ ⊢
    exact P.add_mem hcQ (P.sum_mem fun j _ ↦ P.smul_mem (hw j) (hgQ j))
  refine isArchimedeanCone_of_adjoin_eq_top hQ (adjoin_range_X (σ := ι) (R := ℝ)) ?_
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
    (isArchimedeanCone_of_isCompact_basicClosedSet (.inr (isPreprime_preprimeOf g)) hg
      (fun j ↦ apply_mem_preprimeOf (f j)) hne hK) hp

end TauCeti
