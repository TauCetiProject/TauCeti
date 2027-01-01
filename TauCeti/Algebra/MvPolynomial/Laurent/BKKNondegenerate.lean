/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.LowerFace

/-!
# Bernstein's non-degeneracy conditions for systems of Laurent polynomials

Let `f = (f_j)_{j ∈ ι}` be a system of Laurent polynomials in the variables `K` with coefficients
in `R`, points of the torus being families `x : K → Rˣ`. For an integer weight vector `ν`, the
**initial system** of `f` is the family of initial forms `initialForm ν (f j)`, the terms of least
`ν`-weight of each equation.

* `f` is **non-degenerate** (`TauCeti.LaurentRing.IsBKKNondegenerate f`) if for no nonzero weight
  `ν` the initial system has a common zero on the torus. Over an algebraically closed field, a
  non-degenerate system has only finitely many common zeros on the torus. For as many nonzero
  equations as variables, Bernstein's theorem bounds the number of isolated common zeros on the
  torus, counted with multiplicity, by the mixed volume of the Newton polytopes; when that mixed
  volume is nonzero, equality holds if and only if the system is non-degenerate.
* `f` is **properly non-degenerate** (`TauCeti.LaurentRing.IsProperlyNondegenerate f`) if for
  every finite set `J` of indices and every nonzero weight `ν` for which the lower face for `ν` of
  the Minkowski sum `∑_{j ∈ J} NP(f j)` of the Newton polytopes has dimension less than `#J`, the
  initial forms `initialForm ν (f j)`, `j ∈ J`, have no common zero on the torus. Those lower faces
  are the Minkowski sums of the Newton polytopes of the initial forms
  (`TauCeti.LaurentRing.isProperlyNondegenerate_iff`). This is the condition that the faces of
  every subsystem of `f` behave as for generic coefficients; it is the hypothesis of the facet
  formula for root counts, through which Bernstein's theorem is proved by induction on the number
  of variables.

The two conditions are related by `TauCeti.LaurentRing.IsProperlyNondegenerate.isBKKNondegenerate`:
when there are at least as many equations as variables, or when the Minkowski sum of all the Newton
polytopes has dimension less than the number of equations, every lower face of that sum for a
nonzero weight is small enough to be tested by proper non-degeneracy, which therefore implies
non-degeneracy. Without such a hypothesis this fails: in two variables the single equation `1 + x`
is degenerate, its initial form for the weight `(0, 1)` being `1 + x` itself, while the lower faces
of its Newton polytope `[0, e₁]` of dimension `0` are its two vertices, with monomial initial forms,
so that it is properly non-degenerate.

Non-degeneracy of a system of finitely many equations, and proper non-degeneracy of any system,
pass to its initial systems (`TauCeti.LaurentRing.IsBKKNondegenerate.initialForm`,
`TauCeti.LaurentRing.IsProperlyNondegenerate.initialForm`), because an initial system of an initial
system of finitely many equations is an initial system for a nonzero weight. Proper
non-degeneracy of the face systems is what the induction on the number of variables in the proof
of Bernstein's theorem needs.

Adding equations to a non-degenerate system keeps it non-degenerate
(`TauCeti.LaurentRing.IsBKKNondegenerate.of_comp`). Over a semiring without zero divisors, a system
with a product `g * g'` as one of its equations is non-degenerate exactly when the two systems with
`g` and with `g'` in its place are (`TauCeti.LaurentRing.isBKKNondegenerate_update_mul`). This is
meant for systems of as many equations as variables over an algebraically closed field: their zeros
on the torus, counted with multiplicity, add along such a product, and the Newton polytope of
`g * g'` is the Minkowski sum of those of `g` and `g'`. So once the count of a non-degenerate system
of this kind is known to depend only on the Newton polytopes, it is additive in each of them. The
empty system is non-degenerate exactly when there are no variables
(`TauCeti.LaurentRing.isBKKNondegenerate_of_isEmpty`,
`TauCeti.LaurentRing.not_isBKKNondegenerate_of_isEmpty`), in agreement with its zero set, the whole
torus. Over a nontrivial commutative ring, the system `x_i - c_i`, `i ∈ K`, whose only common zero
is `c`, is non-degenerate and properly non-degenerate
(`TauCeti.LaurentRing.isBKKNondegenerate_X_sub_single`,
`TauCeti.LaurentRing.isProperlyNondegenerate_X_sub_single`): for a weight `ν` with `ν_i ≠ 0` the
initial form of `x_i - c_i` is a monomial, and the lower face of `∑_{j ∈ J} [0, e_j]` for a weight
vanishing on `J` is the whole cube, of dimension `#J`.

## Main definitions

* `TauCeti.LaurentRing.IsBKKNondegenerate f`: no initial system for a nonzero weight has a common
  zero on the torus.
* `TauCeti.LaurentRing.IsProperlyNondegenerate f`: no initial subsystem whose lower face is too
  small has a common zero on the torus.

## Main results

* `TauCeti.LaurentRing.isProperlyNondegenerate_iff`: proper non-degeneracy in terms of the Newton
  polytopes of the initial forms.
* `TauCeti.LaurentRing.IsProperlyNondegenerate.isBKKNondegenerate`: with at least as many
  equations as variables, or a Minkowski sum of Newton polytopes of dimension less than the number
  of equations, proper non-degeneracy implies non-degeneracy.
* `TauCeti.LaurentRing.isBKKNondegenerate_update_mul`: non-degeneracy of a system with a product as
  one of its equations.
* `TauCeti.LaurentRing.IsBKKNondegenerate.initialForm`,
  `TauCeti.LaurentRing.IsProperlyNondegenerate.initialForm`: the initial systems of a
  non-degenerate system of finitely many equations are non-degenerate; those of a properly
  non-degenerate system are properly non-degenerate.
* `TauCeti.LaurentRing.isBKKNondegenerate_X_sub_single`,
  `TauCeti.LaurentRing.isProperlyNondegenerate_X_sub_single`: the system `x_i - c_i` is
  non-degenerate and properly non-degenerate.

## References

* D. N. Bernstein, *The number of roots of a system of equations*, Funct. Anal. Appl. 9 (1975),
  §3, for the non-degeneracy condition on the initial systems.
* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  Definition 3.6 (non-degeneracy), Claim 3.22 (products), §3.4.3 (proper non-degeneracy) and
  Claim 3.21.1 (arXiv version 5, Claim VII.27.1), for the face systems of a properly non-degenerate
  system.
-/

public section

open AddMonoidAlgebra Module
open scoped Pointwise

namespace TauCeti.LaurentRing

variable {R K ι ι' : Type*}

section CommSemiring

variable [CommSemiring R]

/-- **Bernstein's non-degeneracy condition.** A system `f` of Laurent polynomials is
non-degenerate if for no nonzero integer weight `ν` do the initial forms `initialForm ν (f j)` have
a common zero on the torus. -/
def IsBKKNondegenerate (f : ι → LaurentRing R K) : Prop :=
  ∀ ν : K → ℤ, ν ≠ 0 → ¬∃ x : K → Rˣ, ∀ j, aeval x (initialForm ν (f j)) = 0

variable {f : ι → LaurentRing R K}

/-- A system is non-degenerate when, for every nonzero weight and every point of the torus, some
initial form does not vanish at the point. -/
theorem isBKKNondegenerate_iff :
    IsBKKNondegenerate f ↔
      ∀ ν : K → ℤ, ν ≠ 0 → ∀ x : K → Rˣ, ∃ j, aeval x (initialForm ν (f j)) ≠ 0 := by
  simp [IsBKKNondegenerate]

/-- Adding equations to a non-degenerate system keeps it non-degenerate: if the subsystem `f ∘ e`
is non-degenerate, so is `f`. -/
theorem IsBKKNondegenerate.of_comp (e : ι' → ι) (h : IsBKKNondegenerate (f ∘ e)) :
    IsBKKNondegenerate f :=
  fun ν hν ⟨x, hx⟩ ↦ h ν hν ⟨x, fun j ↦ hx (e j)⟩

/-- Non-degeneracy does not depend on the order of the equations. -/
theorem isBKKNondegenerate_comp_equiv (e : ι' ≃ ι) :
    IsBKKNondegenerate (f ∘ e) ↔ IsBKKNondegenerate f :=
  ⟨IsBKKNondegenerate.of_comp e, fun h ↦ IsBKKNondegenerate.of_comp e.symm (by
    simpa [Function.comp_def] using h)⟩

/-- **Non-degeneracy of products.** Over a semiring without zero divisors, a system with the product
`g * g'` as one of its members is non-degenerate exactly when the two systems with `g` and with `g'`
in its place are: the initial form of `g * g'` is the product of those of `g` and `g'`, so it
vanishes at a point of the torus exactly when one of them does. -/
theorem isBKKNondegenerate_update_mul [NoZeroDivisors R] [DecidableEq ι] {j : ι}
    {g g' : LaurentRing R K} :
    IsBKKNondegenerate (Function.update f j (g * g')) ↔
      IsBKKNondegenerate (Function.update f j g) ∧ IsBKKNondegenerate (Function.update f j g') := by
  have key (ν : K → ℤ) (x : K → Rˣ) (h : LaurentRing R K) :
      (∀ i, aeval x (initialForm ν (Function.update f j h i)) = 0) ↔
        aeval x (initialForm ν h) = 0 ∧ ∀ i ≠ j, aeval x (initialForm ν (f i)) = 0 :=
    Function.forall_update_iff f fun _ p ↦ aeval x (initialForm ν p) = 0
  simp only [IsBKKNondegenerate, key, initialForm_mul, map_mul, mul_eq_zero, or_and_right,
    exists_or, not_or, imp_and, forall_and]

/-- **The initial systems of a non-degenerate system are non-degenerate.** For finitely many
equations and any weight `ν`, an initial system of the initial system `initialForm ν (f j)` is an
initial system of `f` for a nonzero weight. -/
theorem IsBKKNondegenerate.initialForm [Finite ι] (hf : IsBKKNondegenerate f) (ν : K → ℤ) :
    IsBKKNondegenerate fun j ↦ initialForm ν (f j) := by
  have := Fintype.ofFinite ι
  rintro μ hμ ⟨x, hx⟩
  obtain ⟨ω, hω, h⟩ := exists_ne_zero_forall_initialForm_eq Finset.univ f ν hμ
  exact hf ω hω ⟨x, fun j ↦ h j (Finset.mem_univ j) ▸ hx j⟩

/-- In no variables there is no nonzero weight, so every system is non-degenerate. -/
theorem isBKKNondegenerate_of_isEmpty [IsEmpty K] (f : ι → LaurentRing R K) :
    IsBKKNondegenerate f :=
  fun ν hν ↦ (hν (Subsingleton.elim ν 0)).elim

/-- In at least one variable the empty system is degenerate: every point of the torus is a common
zero of the empty initial system. -/
theorem not_isBKKNondegenerate_of_isEmpty [IsEmpty ι] [Nonempty K] (f : ι → LaurentRing R K) :
    ¬IsBKKNondegenerate f := fun h ↦
  h (fun _ ↦ 1) (Function.ne_iff.2 ⟨Classical.arbitrary K, one_ne_zero⟩)
    ⟨fun _ ↦ 1, isEmptyElim⟩

variable [Fintype K]

/-- **Proper non-degeneracy.** A system `f` is properly non-degenerate if for every finite set `J`
of indices and every nonzero weight `ν` such that the lower face for `ν` of the Minkowski sum
`∑_{j ∈ J} NP(f j)` of the Newton polytopes has dimension less than `#J`, the initial forms
`initialForm ν (f j)`, `j ∈ J`, have no common zero on the torus. The dimension of a set is the
dimension of its `vectorSpan`. -/
def IsProperlyNondegenerate (f : ι → LaurentRing R K) : Prop :=
  ∀ (J : Finset ι) (ν : K → ℤ), ν ≠ 0 →
    finrank ℝ (vectorSpan ℝ (lowerFace ν (∑ j ∈ J, AddMonoidAlgebra.newtonPolytope (f j)))) <
      J.card →
    ¬∃ x : K → Rˣ, ∀ j ∈ J, aeval x (initialForm ν (f j)) = 0

/-- Unfolds `IsProperlyNondegenerate` to its defining condition on the lower faces of the
Minkowski sums of the Newton polytopes. -/
theorem isProperlyNondegenerate_def :
    IsProperlyNondegenerate f ↔
      ∀ (J : Finset ι) (ν : K → ℤ), ν ≠ 0 →
        finrank ℝ (vectorSpan ℝ (lowerFace ν (∑ j ∈ J, AddMonoidAlgebra.newtonPolytope (f j)))) <
          J.card →
        ¬∃ x : K → Rˣ, ∀ j ∈ J, aeval x (initialForm ν (f j)) = 0 :=
  Iff.rfl

/-- Proper non-degeneracy in terms of the initial forms alone: the lower face of the Minkowski sum
of the Newton polytopes is the Minkowski sum of the Newton polytopes of the initial forms. -/
theorem isProperlyNondegenerate_iff :
    IsProperlyNondegenerate f ↔
      ∀ (J : Finset ι) (ν : K → ℤ), ν ≠ 0 →
        finrank ℝ (vectorSpan ℝ
          (∑ j ∈ J, AddMonoidAlgebra.newtonPolytope (initialForm ν (f j)))) < J.card →
        ¬∃ x : K → Rˣ, ∀ j ∈ J, aeval x (initialForm ν (f j)) = 0 := by
  refine forall_congr' fun J ↦ forall_congr' fun ν ↦ ?_
  rw [lowerFace_finsetSum_newtonPolytope]

/-- **The initial systems of a properly non-degenerate system are properly non-degenerate**: an
initial system of a finite subsystem of the initial system `initialForm ν (f j)` is an initial
system of the same subsystem of `f` for a nonzero weight. -/
theorem IsProperlyNondegenerate.initialForm (hf : IsProperlyNondegenerate f) (ν : K → ℤ) :
    IsProperlyNondegenerate fun j ↦ initialForm ν (f j) := by
  rw [isProperlyNondegenerate_iff] at hf ⊢
  rintro J μ hμ hdim ⟨x, hx⟩
  obtain ⟨ω, hω, h⟩ := exists_ne_zero_forall_initialForm_eq J f ν hμ
  refine hf J ω hω ?_ ⟨x, fun j hj ↦ h j hj ▸ hx j hj⟩
  rwa [Finset.sum_congr rfl fun j hj ↦ by rw [h j hj]]

/-- Proper non-degeneracy passes to subsystems: if `f` is properly non-degenerate, so is `f ∘ e` for
an injective reindexing `e`. -/
theorem IsProperlyNondegenerate.comp (hf : IsProperlyNondegenerate f) {e : ι' → ι}
    (he : Function.Injective e) : IsProperlyNondegenerate (f ∘ e) := by
  intro J ν hν hdim ⟨x, hx⟩
  refine hf (J.map ⟨e, he⟩) ν hν ?_ ⟨x, ?_⟩
  · rwa [Finset.sum_map, Finset.card_map]
  · simpa using hx

/-- Proper non-degeneracy does not depend on the order of the equations. -/
theorem isProperlyNondegenerate_comp_equiv (e : ι' ≃ ι) :
    IsProperlyNondegenerate (f ∘ e) ↔ IsProperlyNondegenerate f :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp e.symm.injective,
    fun h ↦ h.comp e.injective⟩

/-- **Proper non-degeneracy implies non-degeneracy** when there are at least as many equations as
variables, or when the Minkowski sum of the Newton polytopes of all the equations has dimension
less than the number of equations: then every lower face of that sum for a nonzero weight has
dimension less than the number of equations. -/
theorem IsProperlyNondegenerate.isBKKNondegenerate [Fintype ι] (hf : IsProperlyNondegenerate f)
    (h : Fintype.card K ≤ Fintype.card ι ∨
      finrank ℝ (vectorSpan ℝ (∑ j, AddMonoidAlgebra.newtonPolytope (f j))) <
        Fintype.card ι) :
    IsBKKNondegenerate f := by
  refine fun ν hν ⟨x, hx⟩ ↦ hf Finset.univ ν hν ?_ ⟨x, fun j _ ↦ hx j⟩
  rw [Finset.card_univ]
  rcases h with h | h
  · exact (finrank_vectorSpan_lowerFace_lt hν _).trans_le h
  · exact (Submodule.finrank_mono (vectorSpan_mono ℝ lowerFace_subset)).trans_lt h

end CommSemiring

section CommRing

variable [CommRing R] [Nontrivial R]

/-- The exponents of `x_i - c` are `e_i` and `0`. -/
private theorem mem_support_X_sub_single_iff {i : K} {c : Rˣ} {β : K →₀ ℤ} :
    β ∈ (X i - single 0 (c : R) : LaurentRing R K).coeff.support ↔
      β = Finsupp.single i 1 ∨ β = 0 := by
  classical
  have hcoeff : (X i - single 0 (c : R) : LaurentRing R K).coeff =
      Finsupp.single (Finsupp.single i 1) 1 + Finsupp.single 0 (-(c : R)) := by
    rw [X_def, coeff_sub, coeff_single, coeff_single, sub_eq_add_neg, ← Finsupp.single_neg]
  rw [hcoeff, Finsupp.support_single_add_single (Finsupp.single_ne_zero.2 one_ne_zero) one_ne_zero
    (neg_ne_zero.2 c.ne_zero)]
  simp

/-- For a weight `ν` with `ν_i ≠ 0`, the initial form of `x_i - c` is a monomial, so it vanishes
at no point of the torus. -/
private theorem aeval_initialForm_X_sub_single_ne_zero {ν : K → ℤ} {i : K} (hi : ν i ≠ 0)
    (c : Rˣ) (x : K → Rˣ) :
    aeval x (initialForm ν (X i - single 0 (c : R) : LaurentRing R K)) ≠ 0 := by
  have hw : Finsupp.weight ν (Finsupp.single i (1 : ℤ)) = ν i := by
    rw [Finsupp.weight_single, one_smul]
  rcases hi.lt_or_gt with hneg | hpos
  · refine aeval_initialForm_ne_zero_of_forall_lt (mem_support_X_sub_single_iff.2 (Or.inl rfl))
      (fun β hβ hβα ↦ ?_) x
    rcases mem_support_X_sub_single_iff.1 hβ with rfl | rfl
    · exact absurd rfl hβα
    · rwa [hw, map_zero]
  · refine aeval_initialForm_ne_zero_of_forall_lt (mem_support_X_sub_single_iff.2 (Or.inr rfl))
      (fun β hβ hβα ↦ ?_) x
    rcases mem_support_X_sub_single_iff.1 hβ with rfl | rfl
    · rwa [hw, map_zero]
    · exact absurd rfl hβα

/-- The system `x_i - c_i`, `i ∈ K`, whose only common zero on the torus is `c`, is
non-degenerate. -/
theorem isBKKNondegenerate_X_sub_single (c : K → Rˣ) :
    IsBKKNondegenerate fun i ↦ (X i - single 0 (c i : R) : LaurentRing R K) := by
  intro ν hν ⟨x, hx⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hν
  exact aeval_initialForm_X_sub_single_ne_zero hi (c i) x (hx i)

/-- The Minkowski sum `∑_{j ∈ J} [0, e_j]` of the Newton polytopes of the `x_j - c_j`, `j ∈ J`, lies
in the span of the `e_j`, `j ∈ J`. -/
private theorem sum_newtonPolytope_X_sub_single_subset_span [DecidableEq K] (J : Finset K)
    (c : K → Rˣ) :
    ∑ j ∈ J, AddMonoidAlgebra.newtonPolytope (X j - single 0 (c j : R) : LaurentRing R K) ⊆
      Submodule.span ℝ (Set.range fun j : J ↦ (Pi.single (j : K) 1 : K → ℝ)) := by
  intro y hy
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum _ _ _).1 hy
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  have hgj := hg hj
  rw [AddMonoidAlgebra.newtonPolytope_def] at hgj
  refine convexHull_min ?_ (Submodule.convex _) hgj
  rintro _ ⟨β, hβ, rfl⟩
  rcases mem_support_X_sub_single_iff.1 hβ with rfl | rfl
  · simpa using Submodule.subset_span (s := Set.range fun j : J ↦ (Pi.single (j : K) 1 : K → ℝ))
      ⟨⟨j, hj⟩, rfl⟩
  · simp

/-- The Minkowski sum `∑_{j ∈ J} [0, e_j]` of the Newton polytopes of the `x_j - c_j`, `j ∈ J`,
contains `0` and every `e_j` and lies in their span, so its dimension is `#J`. -/
private theorem card_le_finrank_vectorSpan_sum_newtonPolytope_X_sub_single (J : Finset K)
    (c : K → Rˣ) :
    J.card ≤ finrank ℝ (vectorSpan ℝ
      (∑ j ∈ J, AddMonoidAlgebra.newtonPolytope (X j - single 0 (c j : R) : LaurentRing R K))) := by
  classical
  have h0 (j : K) : (0 : K → ℝ) ∈
      AddMonoidAlgebra.newtonPolytope (X j - single 0 (c j : R) : LaurentRing R K) := by
    simpa using AddMonoidAlgebra.latticePoint_mem_newtonPolytope
      (mem_support_X_sub_single_iff (i := j) (c := c j) |>.2 (Or.inr rfl))
  have he (j : K) : (Pi.single j 1 : K → ℝ) ∈
      AddMonoidAlgebra.newtonPolytope (X j - single 0 (c j : R) : LaurentRing R K) := by
    simpa using AddMonoidAlgebra.latticePoint_mem_newtonPolytope
      (mem_support_X_sub_single_iff (i := j) (c := c j) |>.2 (Or.inl rfl))
  have hzero : (0 : K → ℝ) ∈
      ∑ j ∈ J, AddMonoidAlgebra.newtonPolytope (X j - single 0 (c j : R) : LaurentRing R K) := by
    simpa using Set.finsetSum_mem_finsetSum J _ (fun _ ↦ 0) fun j _ ↦ h0 j
  have hspan : Submodule.span ℝ (Set.range fun j : J ↦ (Pi.single (j : K) 1 : K → ℝ)) ≤
      vectorSpan ℝ (∑ j ∈ J,
        AddMonoidAlgebra.newtonPolytope (X j - single 0 (c j : R) : LaurentRing R K)) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    have hmem : (Pi.single j 1 : K → ℝ) ∈
        ∑ l ∈ J, AddMonoidAlgebra.newtonPolytope (X l - single 0 (c l : R) : LaurentRing R K) := by
      simpa [hj] using Set.finsetSum_mem_finsetSum J _
        (fun l ↦ if l = j then (Pi.single j 1 : K → ℝ) else 0)
        fun l _ ↦ by split_ifs with hl <;> [exact hl ▸ he j; exact h0 l]
    simpa using vsub_mem_vectorSpan ℝ hmem hzero
  have hli : LinearIndependent ℝ fun j : J ↦ (Pi.single (j : K) 1 : K → ℝ) :=
    (Pi.linearIndependent_single_one K ℝ).comp _ Subtype.val_injective
  -- Conversely the sum lies in the span of the `e_j`, `j ∈ J`.
  have hle : vectorSpan ℝ (∑ j ∈ J,
      AddMonoidAlgebra.newtonPolytope (X j - single 0 (c j : R) : LaurentRing R K)) ≤
        Submodule.span ℝ (Set.range fun j : J ↦ (Pi.single (j : K) 1 : K → ℝ)) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (sum_newtonPolytope_X_sub_single_subset_span J c ha)
      (sum_newtonPolytope_X_sub_single_subset_span J c hb)
  rw [le_antisymm hle hspan, finrank_span_eq_card hli, Fintype.card_coe]

/-- The system `x_i - c_i`, `i ∈ K`, is properly non-degenerate: for a weight vanishing on a set
`J` of variables, the lower face of `∑_{j ∈ J} [0, e_j]` is that whole cube, of dimension `#J`, and
for any other weight some initial form is a monomial. -/
theorem isProperlyNondegenerate_X_sub_single [Fintype K] (c : K → Rˣ) :
    IsProperlyNondegenerate fun i ↦ (X i - single 0 (c i : R) : LaurentRing R K) := by
  rw [isProperlyNondegenerate_iff]
  intro J ν _ hdim ⟨x, hx⟩
  by_cases h : ∃ j ∈ J, ν j ≠ 0
  · obtain ⟨j, hj, hνj⟩ := h
    exact aeval_initialForm_X_sub_single_ne_zero hνj (c j) x (hx j hj)
  push Not at h
  -- For a weight vanishing on `J`, the initial forms of the `x_j - c_j`, `j ∈ J`, are themselves.
  have hinit : ∀ j ∈ J, AddMonoidAlgebra.newtonPolytope
      (initialForm ν (X j - single 0 (c j : R) : LaurentRing R K)) =
        AddMonoidAlgebra.newtonPolytope (X j - single 0 (c j : R) : LaurentRing R K) :=
    fun j hj ↦ congrArg _ <| initialForm_eq_self_of_forall_weight_eq (d := 0) fun β hβ ↦ by
      rcases mem_support_X_sub_single_iff.1 hβ with rfl | rfl
      · rw [Finsupp.weight_single, one_smul, h j hj]
      · exact map_zero _
  rw [Finset.sum_congr rfl hinit] at hdim
  exact hdim.not_ge (card_le_finrank_vectorSpan_sum_newtonPolytope_X_sub_single J c)

end CommRing

end TauCeti.LaurentRing
