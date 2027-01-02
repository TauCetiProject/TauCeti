/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.Algebra.Order.Ring.Ordering.QuadraticModule.Generated
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.Ring.Semireal

/-!
# The Archimedean criterion and compactness in polynomial rings

For generators `g : κ → MvPolynomial ι ℝ`, `K(g)` (`TauCeti.basicClosedSet g`) is the set
`{x | ∀ j, 0 ≤ g j (x)}` of points where every member of the family `g` is nonnegative; for a
finite family this is the basic closed semi-algebraic set of Schmüdgen, (12.3). For a finite
family `g : Fin k → MvPolynomial ι ℝ`, every element of the generated
quadratic module `Q(g)` (`TauCeti.quadraticModuleOf g`) or of the generated preprime `P(g)`
(`TauCeti.preprimeOf g`) is nonnegative on `K(g)` (`TauCeti.eval_nonneg_of_mem_quadraticModuleOf`
and `TauCeti.eval_nonneg_of_mem_preprimeOf`), and `K(g)` is exactly the set of points where
every element of `Q(g)`, or of `P(g)`, is nonnegative
(`TauCeti.forall_mem_quadraticModuleOf_eval_nonneg_iff`,
`TauCeti.forall_mem_preprimeOf_eval_nonneg_iff`).

A quadratic module `Q` of `ℝ[x₁, …, x_d]` is Archimedean exactly when it contains `N - ∑ xᵢ²` for
some `N`, and exactly when it contains some `Nᵢ - xᵢ²` for each `i`
(`TauCeti.IsQuadraticModule.isArchimedeanCone_iff`), because the variables generate the polynomial
ring. If `Q(g)` is Archimedean, `K(g)` is compact (`TauCeti.isCompact_basicClosedSet`), which
follows from `TauCeti.isCompact_of_isArchimedeanCone`; this holds for any set of variables.

## Main definitions

* `TauCeti.basicClosedSet g`: `K(g)`.

## Main statements

* `TauCeti.IsQuadraticModule.isArchimedeanCone_iff`: the Archimedean criterion.
* `TauCeti.isCompact_of_isArchimedeanCone`: a closed set on which every element of an
  Archimedean set is nonnegative is compact.
* `TauCeti.isCompact_basicClosedSet`: `K(g)` is compact when `Q(g)` is Archimedean.
* `TauCeti.IsArchimedeanCone.finite_of_nonempty_basicClosedSet`: if moreover `K(g)` is nonempty,
  there are only finitely many variables.

The compactness argument is adapted from B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>, file `POLY/Positivity/Archimedean.lean`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017, (12.3),
  p. 284, Corollaries 12.8 and 12.9, pp. 287-288.
-/

public section

open MvPolynomial

namespace TauCeti

variable {ι : Type*}

/-- The set `K(g) = {x | ∀ j, 0 ≤ g j (x)}` of points where every member of the family `g` is
nonnegative; for a finite family this is the basic closed semi-algebraic set of Schmüdgen,
(12.3). -/
def basicClosedSet {κ : Type*} (g : κ → MvPolynomial ι ℝ) : Set (ι → ℝ) :=
  {x | ∀ j, 0 ≤ eval x (g j)}

variable {k : ℕ} {g : Fin k → MvPolynomial ι ℝ}

/-- Membership in `K(g)`. -/
@[simp]
theorem mem_basicClosedSet {κ : Type*} {g : κ → MvPolynomial ι ℝ} {x : ι → ℝ} :
    x ∈ basicClosedSet g ↔ ∀ j, 0 ≤ eval x (g j) :=
  Iff.rfl

/-- With no generators, `K` is the whole space. -/
@[simp]
theorem basicClosedSet_of_isEmpty {κ : Type*} [IsEmpty κ] (g : κ → MvPolynomial ι ℝ) :
    basicClosedSet g = Set.univ :=
  Set.eq_univ_of_forall fun _ j => isEmptyElim j

/-- Every element of `Q(g)` is nonnegative on `K(g)`. -/
theorem eval_nonneg_of_mem_quadraticModuleOf {x : ι → ℝ} (hx : x ∈ basicClosedSet g)
    {p : MvPolynomial ι ℝ} (hp : p ∈ quadraticModuleOf g) : 0 ≤ eval x p := by
  obtain ⟨s, hs, rfl⟩ := mem_quadraticModuleOf.1 hp
  have h (j) : 0 ≤ eval x (s j) := ((hs j).map (eval x)).nonneg
  simp only [map_add, map_sum, map_mul]
  exact add_nonneg (h 0) (Finset.sum_nonneg fun j _ => mul_nonneg (h _) (hx j))

/-- Every element of `P(g)` is nonnegative on `K(g)`. -/
theorem eval_nonneg_of_mem_preprimeOf {x : ι → ℝ} (hx : x ∈ basicClosedSet g)
    {p : MvPolynomial ι ℝ} (hp : p ∈ preprimeOf g) : 0 ≤ eval x p := by
  obtain ⟨c, hc, rfl⟩ := mem_preprimeOf.1 hp
  simp only [Finsupp.sum, map_sum, map_mul, MvPolynomial.algebraMap_eq, eval_C, map_prod, map_pow]
  exact Finset.sum_nonneg fun n _ =>
    mul_nonneg (hc n) (Finset.prod_nonneg fun j _ => pow_nonneg (hx j) _)

/-- A point lies in `K(g)` exactly when every element of `Q(g)` is nonnegative there. -/
theorem forall_mem_quadraticModuleOf_eval_nonneg_iff {x : ι → ℝ} :
    (∀ p ∈ quadraticModuleOf g, 0 ≤ eval x p) ↔ x ∈ basicClosedSet g :=
  ⟨fun h j ↦ h _ (apply_mem_quadraticModuleOf j),
    fun hx _ hp ↦ eval_nonneg_of_mem_quadraticModuleOf hx hp⟩

/-- A point lies in `K(g)` exactly when every element of `P(g)` is nonnegative there. -/
theorem forall_mem_preprimeOf_eval_nonneg_iff {x : ι → ℝ} :
    (∀ p ∈ preprimeOf g, 0 ≤ eval x p) ↔ x ∈ basicClosedSet g :=
  ⟨fun h j ↦ h _ (apply_mem_preprimeOf j), fun hx _ hp ↦ eval_nonneg_of_mem_preprimeOf hx hp⟩

/-- `K(g)` is closed. -/
theorem isClosed_basicClosedSet {κ : Type*} (g : κ → MvPolynomial ι ℝ) :
    IsClosed (basicClosedSet g) := by
  have : basicClosedSet g = ⋂ j, {x | 0 ≤ eval x (g j)} := by ext; simp
  rw [this]
  exact isClosed_iInter fun j => isClosed_le continuous_const (MvPolynomial.continuous_eval _)

/-- If `Q` is Archimedean, a closed set `S` on which every element of `Q` is nonnegative is
compact. The set of variables may be infinite (product topology). -/
theorem isCompact_of_isArchimedeanCone {Q : Set (MvPolynomial ι ℝ)}
    (h : IsArchimedeanCone Q) {S : Set (ι → ℝ)} (hS : IsClosed S)
    (hpos : ∀ x ∈ S, ∀ p ∈ Q, 0 ≤ eval x p) : IsCompact S := by
  have h' := isArchimedeanCone_def.1 h
  choose c hc using fun i : ι => h' (X i)
  choose c' hc' using fun i : ι => h' (-X i)
  refine (isCompact_univ_pi fun i => isCompact_Icc (a := -c' i) (b := c i)).of_isClosed_subset
    hS fun x hx i _ => ?_
  have hu : x i ≤ c i := by simpa [sub_nonneg] using hpos x hx _ (hc i)
  have hl : -c' i ≤ x i := by
    have hi : 0 ≤ c' i + x i := by simpa using hpos x hx _ (hc' i)
    exact sub_nonneg.1 (by rw [sub_neg_eq_add, add_comm]; exact hi)
  exact ⟨hl, hu⟩

/-- **Compactness** (Schmüdgen, Corollary 12.9): if `Q(g)` is Archimedean, then `K(g)` is
compact, for any set of variables (product topology). -/
theorem isCompact_basicClosedSet (h : IsArchimedeanCone (quadraticModuleOf g)) :
    IsCompact (basicClosedSet g) :=
  isCompact_of_isArchimedeanCone h
    (isClosed_basicClosedSet g) fun _ hx _ hp => eval_nonneg_of_mem_quadraticModuleOf hx hp

/-- If `Q(g)` is Archimedean and `K(g)` is nonempty, there are only finitely many variables. -/
theorem IsArchimedeanCone.finite_of_nonempty_basicClosedSet
    (h : IsArchimedeanCone (quadraticModuleOf g)) (hne : (basicClosedSet g).Nonempty) :
    Finite ι := by
  classical
  by_contra hι
  rw [not_finite_iff_infinite] at hι
  obtain ⟨x, hx⟩ := hne
  -- a variable that occurs in none of the generators is bounded on `K(g)`, but also arbitrary
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (Finset.univ.biUnion fun j ↦ (g j).vars)
  obtain ⟨N, hN⟩ := isArchimedeanCone_def.1 h (X i ^ 2)
  have hy : Function.update x i (|N| + 1) ∈ basicClosedSet g := fun j ↦ by
    have hij : i ∉ (g j).vars := fun hj ↦ hi (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hj⟩)
    have : eval (Function.update x i (|N| + 1)) (g j) = eval x (g j) :=
      eval₂Hom_congr' rfl (fun l hl _ ↦ Function.update_of_ne (ne_of_mem_of_not_mem hl hij) _ _) rfl
    exact this ▸ hx j
  have hle : (|N| + 1) ^ 2 ≤ N := by
    simpa [sub_nonneg] using eval_nonneg_of_mem_quadraticModuleOf hy hN
  nlinarith [abs_nonneg N, le_abs_self N]

variable [Fintype ι]

/-- **The Archimedean criterion** (Schmüdgen, Corollary 12.8): a quadratic module `Q` of
`ℝ[x₁, …, x_d]` is Archimedean exactly when `N - ∑ xᵢ² ∈ Q` for some `N`, and exactly when for each
`i` some `Nᵢ - xᵢ² ∈ Q`. -/
theorem IsQuadraticModule.isArchimedeanCone_iff {Q : Set (MvPolynomial ι ℝ)}
    (hQ : IsQuadraticModule Q) :
    (IsArchimedeanCone Q ↔ ∃ N : ℝ, C N - ∑ i, X i ^ 2 ∈ Q) ∧
      (IsArchimedeanCone Q ↔ ∀ i, ∃ N : ℝ, C N - X i ^ 2 ∈ Q) := by
  have hX := MvPolynomial.adjoin_range_X (σ := ι) (R := ℝ)
  simpa only [MvPolynomial.algebraMap_eq] using
    ⟨hQ.isArchimedeanCone_iff_exists_sub_sum_sq_mem hX,
      hQ.isArchimedeanCone_iff_forall_sub_sq_mem hX⟩

end TauCeti
