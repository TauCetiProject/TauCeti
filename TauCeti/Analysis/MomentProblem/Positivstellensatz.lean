/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Pi.Interval
public import TauCeti.Algebra.Order.Ring.Ordering.QuadraticModule.Handelman
public import TauCeti.Analysis.MomentProblem.Haviland
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.Algebra.BigOperators.MultiIndexChoose

/-!
# Moment forms of the Archimedean Positivstellensätze

Let `Q` be an Archimedean quadratic module or preprime of `ℝ[x₁, …, x_d]`, and let
`K = {x | q(x) ≥ 0 for all q ∈ Q}`. A linear functional `L` on polynomials is a `K`-moment
functional exactly when `L ≥ 0` on `Q`
(`TauCeti.isMomentFunctional_iff_of_isArchimedeanCone`). Indeed, if `p ≥ 0` on `K`, then
`p + ε` is positive on `K` for every `ε > 0` and so lies in `Q` by the representation theorem
(`TauCeti.mem_of_forall_eval_pos`); hence `L p ≥ -ε L 1`, and Haviland's theorem applies to the
closed set `K`. This limiting step is `IsClosed.haviland_of_forall_eval_pos`.

For `Q = Q(g)` this is the moment form of **Putinar's Positivstellensatz** (`TauCeti.putinar`),
and for `Q = P(g)` it says that `L` is a `K(g)`-moment functional exactly when
`L(g₁^{n₁} ⋯ g_k^{n_k}) ≥ 0` for all exponents (`TauCeti.nonneg_prod_pow_iff_isMomentFunctional`).
When a subfamily of affine generators cuts out a nonempty compact polyhedron, `P(g)` is
Archimedean and this is the moment form of **Handelman's theorem** (`TauCeti.handelman`).

The generators `x₁, 1 - x₁, …, x_d, 1 - x_d` of the unit cube give the solution of the
**multidimensional Hausdorff moment problem**: a functional is a `[0, 1]^d`-moment functional
exactly when it is nonnegative on every `x^m (1 - x)^n = ∏ xᵢ^{mᵢ} (1 - xᵢ)^{nᵢ}`
(`TauCeti.isMomentFunctional_Icc_iff`); expanding `(1 - x)^n` turns this into the classical
condition on a multisequence `s`, that the iterated differences
`∑_{j ≤ n} (-1)^{|j|} C(n, j) s(m + j)` are nonnegative
(`TauCeti.exists_measure_Icc_integral_prod_pow_eq_iff`).

## Main statements

* `TauCeti.isMomentFunctional_iff_of_isArchimedeanCone`: moment functionals on the
  nonnegativity set of an Archimedean quadratic module or preprime.
* `TauCeti.putinar`: Putinar's Positivstellensatz with its moment form.
* `TauCeti.nonneg_prod_pow_iff_isMomentFunctional`: the test on products of powers of the
  generators of an Archimedean preprime.
* `TauCeti.handelman`: Handelman's theorem with its moment form.
* `TauCeti.isMomentFunctional_Icc_iff`,
  `TauCeti.exists_measure_Icc_integral_prod_pow_eq_iff`: the Hausdorff moment problem on
  `[0, 1]^d`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorem 12.36, p. 302, Theorems 12.44 and 12.45, p. 308, and Proposition 12.54, p. 311.
* J. B. Lasserre, *Moments, Positive Polynomials and Their Applications*, Imperial College
  Press, 2010, Theorems 3.8(b) and 3.10.
* M. Putinar, *Positive polynomials on compact semi-algebraic sets*, Indiana Univ. Math. J. 42
  (1993), 969–984.
* D. Handelman, *Representing polynomials by positive linear functions on compact convex
  polyhedra*, Pacific J. Math. 132 (1988), 35–62.
* F. Hausdorff, *Momentprobleme für ein endliches Intervall*, Math. Z. 16 (1923), 220–248.
-/

public section

open MeasureTheory MvPolynomial

namespace TauCeti

variable {ι : Type*}

/-- **Moment functionals of an Archimedean cone.** For an Archimedean quadratic module or preprime
`Q` of `ℝ[x₁, …, x_d]`, a linear functional is integration against a measure carried by the set
where all elements of `Q` are nonnegative exactly when it is nonnegative on `Q`. -/
theorem isMomentFunctional_iff_of_isArchimedeanCone [Finite ι] {Q : Set (MvPolynomial ι ℝ)}
    (hQ : IsQuadraticModule Q ∨ IsPreprime Q) (hA : IsArchimedeanCone Q)
    (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) :
    IsMomentFunctional {x | ∀ q ∈ Q, 0 ≤ eval x q} L ↔ ∀ q ∈ Q, 0 ≤ L q := by
  refine ⟨fun h q hq ↦ h.nonneg fun x hx ↦ hx q hq, fun hL ↦
    IsClosed.haviland_of_forall_eval_pos ?_ fun p hp ↦ hL p (mem_of_forall_eval_pos hQ hA hp)⟩
  simp only [Set.ofPred_forall]
  exact isClosed_biInter fun q _ ↦ isClosed_le continuous_const (continuous_eval q)

variable {k : ℕ} {g : Fin k → MvPolynomial ι ℝ}

/-- **Putinar's Positivstellensatz** with its moment form (Schmüdgen, Theorem 12.36; Putinar
1993). If the quadratic module `Q(g)` is Archimedean, every polynomial positive on `K(g)` lies in
`Q(g)`, and a linear functional is a `K(g)`-moment functional exactly when it is nonnegative on
`Q(g)`. -/
theorem putinar [Finite ι] (hA : IsArchimedeanCone (quadraticModuleOf g)) :
    (∀ p : MvPolynomial ι ℝ, (∀ x ∈ basicClosedSet g, 0 < eval x p) →
        p ∈ quadraticModuleOf g) ∧
      ∀ L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ,
        (∀ q ∈ quadraticModuleOf g, 0 ≤ L q) ↔ IsMomentFunctional (basicClosedSet g) L := by
  refine ⟨fun p ↦ mem_quadraticModuleOf_of_forall_eval_pos hA, fun L ↦ ?_⟩
  rw [← isMomentFunctional_iff_of_isArchimedeanCone
    (.inl (isQuadraticModule_quadraticModuleOf g)) hA]
  simp only [forall_mem_quadraticModuleOf_eval_nonneg_iff, Set.ofPred_mem_eq]

/-- For an Archimedean preprime generated by `g`, testing all products of powers of the
generators suffices to characterize the moment functionals on `K(g)`. -/
theorem nonneg_prod_pow_iff_isMomentFunctional [Finite ι] {L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ}
    (hA : IsArchimedeanCone (preprimeOf g)) :
    (∀ n : Fin k → ℕ, 0 ≤ L (∏ j, g j ^ n j)) ↔ IsMomentFunctional (basicClosedSet g) L := by
  rw [← forall_mem_preprimeOf_nonneg_iff, ← isMomentFunctional_iff_of_isArchimedeanCone
    (.inr (isPreprime_preprimeOf g)) hA]
  simp only [forall_mem_preprimeOf_eval_nonneg_iff, Set.ofPred_mem_eq]

/-- **Handelman's theorem** with its moment form (Schmüdgen, Theorems 12.44 and 12.45; Handelman
1988). Suppose a subfamily `g ∘ f` of the generators consists of polynomials of degree at most one
that cut out a nonempty compact polyhedron; the other generators are arbitrary. Then every
polynomial positive on `K(g)` lies in the preprime `P(g)`, and a linear functional is a
`K(g)`-moment functional exactly when `L(g₁^{n₁} ⋯ g_k^{n_k}) ≥ 0` for all exponents `n`. -/
theorem handelman [Finite ι] {m : ℕ} (f : Fin m → Fin k)
    (hg : ∀ j, (g (f j)).totalDegree ≤ 1)
    (hne : (basicClosedSet (g ∘ f)).Nonempty) (hK : IsCompact (basicClosedSet (g ∘ f))) :
    (∀ p : MvPolynomial ι ℝ, (∀ x ∈ basicClosedSet g, 0 < eval x p) → p ∈ preprimeOf g) ∧
      ∀ L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ,
        (∀ n : Fin k → ℕ, 0 ≤ L (∏ j, g j ^ n j)) ↔ IsMomentFunctional (basicClosedSet g) L :=
  ⟨fun _ ↦ mem_preprimeOf_of_isCompact_of_forall_eval_pos f hg hne hK, fun _ ↦
    nonneg_prod_pow_iff_isMomentFunctional (isArchimedeanCone_of_isCompact_basicClosedSet
      (.inr (isPreprime_preprimeOf g)) hg (fun j ↦ apply_mem_preprimeOf (f j)) hne hK)⟩

section Hausdorff

variable [Fintype ι]

/-- **The Hausdorff moment problem on `[0, 1]^d`** in functional form (Schmüdgen, Proposition
12.54, the case `x₁, 1 - x₁, …, x_d, 1 - x_d` of Theorem 12.45). A linear functional on
`ℝ[x₁, …, x_d]` is a `[0, 1]^d`-moment functional exactly when it is nonnegative on every
`∏ xᵢ^{mᵢ} (1 - xᵢ)^{nᵢ}`. -/
theorem isMomentFunctional_Icc_iff (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) :
    IsMomentFunctional (Set.Icc 0 1) L ↔
      ∀ m n : ι → ℕ, 0 ≤ L (∏ i, X i ^ m i * (1 - X i) ^ n i) := by
  -- the generators `xᵢ` and `1 - xᵢ`, indexed by `Fin k` through `e`
  set e := Fintype.equivFin (ι ⊕ ι)
  set G : ι ⊕ ι → MvPolynomial ι ℝ := Sum.elim X fun i ↦ 1 - X i
  set g : Fin (Fintype.card (ι ⊕ ι)) → MvPolynomial ι ℝ := G ∘ e.symm
  have hK : basicClosedSet g = Set.Icc 0 1 := by
    ext x
    simp only [mem_basicClosedSet, g, Function.comp_apply, e.symm.forall_congr_left,
      Equiv.symm_symm, Equiv.symm_apply_apply, Sum.forall, G, Sum.elim_inl, Sum.elim_inr,
      eval_X, map_sub, map_one, sub_nonneg, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  have hprod (n : Fin (Fintype.card (ι ⊕ ι)) → ℕ) : ∏ j, g j ^ n j =
      ∏ i, X i ^ n (e (.inl i)) * (1 - X i) ^ n (e (.inr i)) := by
    rw [← e.prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    simp [g, G]
  have hdeg (j) : (g (id j)).totalDegree ≤ 1 := by
    obtain ⟨i | i, rfl⟩ := e.surjective j <;> simp only [id, g, Function.comp_apply,
      Equiv.symm_apply_apply, G, Sum.elim_inl, Sum.elim_inr, totalDegree_X, le_refl]
    exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  have hne : (basicClosedSet (g ∘ id)).Nonempty := ⟨0, by simp [hK]⟩
  have hcpt : IsCompact (basicClosedSet (g ∘ id)) := by
    simpa only [Function.comp_id, hK] using isCompact_Icc
  rw [← hK, ← (handelman id hdeg hne hcpt).2 L]
  simp only [hprod]
  refine ⟨fun h m n ↦ ?_, fun h n ↦ h _ _⟩
  simpa using h (Sum.elim m n ∘ e.symm)

/-- **The Hausdorff moment problem on `[0, 1]^d`** (Hausdorff 1923; Schmüdgen, Proposition
12.54). A multisequence `s` on `ℕ^d` is the moment sequence of a measure on the unit cube
`[0, 1]^d` exactly when every iterated difference
`∑_{j ≤ n} (-1)^{|j|} C(n, j) s(m + j)` is nonnegative, where `C(n, j) = ∏ C(nᵢ, jᵢ)`. -/
theorem exists_measure_Icc_integral_prod_pow_eq_iff [DecidableEq ι] (s : (ι → ℕ) → ℝ) :
    (∃ μ : Measure (ι → ℝ), μ (Set.Icc 0 1)ᶜ = 0 ∧ ∀ m : ι → ℕ,
        Integrable (fun x ↦ ∏ i, x i ^ m i) μ ∧ ∫ x, ∏ i, x i ^ m i ∂μ = s m) ↔
      ∀ m n : ι → ℕ, 0 ≤ ∑ j ∈ Finset.Iic n,
        (-1) ^ (∑ i, j i) * (∏ i, ((n i).choose (j i) : ℝ)) * s (m + j) := by
  -- the functional `L` with `L (∏ xᵢ^{aᵢ}) = s a`, defined on the basis of monomials
  let L := (basisMonomials ι ℝ).constr ℝ fun a : ι →₀ ℕ ↦ s a
  have hLmon (a : ι →₀ ℕ) : L (monomial a 1) = s a := by
    simpa only [coe_basisMonomials] using
      (basisMonomials ι ℝ).constr_basis ℝ (fun a : ι →₀ ℕ ↦ s a) a
  have hLprod (a : ι → ℕ) : L (∏ i, X i ^ a i) = s a := by
    simpa [monomial_eq, Finsupp.prod_fintype] using hLmon (Finsupp.equivFunOnFinite.symm a)
  -- the moment sequence condition says that `L` is a `[0, 1]^d`-moment functional
  trans IsMomentFunctional (Set.Icc 0 1) L
  · simp [isMomentFunctional_iff_forall_monomial, hLmon, Finsupp.prod_fintype,
      Finsupp.equivFunOnFinite.forall_congr_left]
  · rw [isMomentFunctional_Icc_iff]
    simp_rw [prod_pow_mul_one_sub_pow, map_sum, map_zsmul, hLprod]
    simp [multiIndexChoose_def]

end Hausdorff

end TauCeti
