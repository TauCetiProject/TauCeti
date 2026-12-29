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

/-!
# Moment forms of the Archimedean Positivstellensätze

Let `Q` be an Archimedean quadratic module or preprime of `ℝ[x₁, …, x_d]`, and let
`K = {x | q(x) ≥ 0 for all q ∈ Q}`. A linear functional `L` on polynomials is a `K`-moment
functional exactly when `L ≥ 0` on `Q`
(`TauCeti.isMomentFunctional_iff_of_isArchimedeanCone`). Indeed, if `p ≥ 0` on `K`, then
`p + ε` is positive on `K` for every `ε > 0` and so lies in `Q` by the representation theorem
(`TauCeti.mem_of_forall_eval_pos`); hence `L p ≥ -ε L 1`, and Haviland's theorem
(`TauCeti.haviland`) applies to the closed set `K`.

For `Q = Q(g)` this is the moment form of **Putinar's Positivstellensatz** (`TauCeti.putinar`),
and for `Q = P(g)` with a subfamily of affine generators cutting out a nonempty compact
polyhedron it is the moment form of **Handelman's theorem** (`TauCeti.handelman`): `L` is a
`K(g)`-moment functional exactly when `L(g₁^{n₁} ⋯ g_k^{n_k}) ≥ 0` for all exponents.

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
* `TauCeti.handelman`: Handelman's theorem with its moment form.
* `TauCeti.isMomentFunctional_Icc_iff`,
  `TauCeti.exists_measure_Icc_integral_prod_pow_eq_iff`: the Hausdorff moment problem on
  `[0, 1]^d`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorem 12.36, p. 302, Theorems 12.44 and 12.45, p. 308, and Proposition 12.54, p. 311.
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
  refine ⟨fun h q hq ↦ h.nonneg fun x hx ↦ hx q hq, fun hL ↦ (haviland ?_ L).1 fun p hp ↦ ?_⟩
  · simp only [Set.ofPred_forall]
    exact isClosed_biInter fun q _ ↦ isClosed_le continuous_const (continuous_eval q)
  have hC {c : ℝ} (hc : 0 ≤ c) : C c ∈ Q := hQ.elim (·.algebraMap_mem hc) (·.algebraMap_mem hc)
  have h1 : 0 ≤ L 1 := by simpa using hL _ (hC zero_le_one)
  -- `p + ε` is positive on the nonnegativity set of `Q`, hence lies in `Q`
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε' : 0 < ε / (L 1 + 1) := div_pos hε (by linarith)
  have hmem : p + C (ε / (L 1 + 1)) ∈ Q :=
    mem_of_forall_eval_pos hQ hA fun x hx ↦ by
      simpa using add_pos_of_nonneg_of_pos (hp x hx) hε'
  have hle : ε / (L 1 + 1) * L 1 ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have := hL _ hmem
  rw [map_add, C_eq_smul_one, map_smul, smul_eq_mul] at this
  linarith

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
        (∀ n : Fin k → ℕ, 0 ≤ L (∏ j, g j ^ n j)) ↔ IsMomentFunctional (basicClosedSet g) L := by
  refine ⟨fun p ↦ mem_preprimeOf_of_isCompact_of_forall_eval_pos f hg hne hK, fun L ↦ ?_⟩
  rw [← forall_mem_preprimeOf_nonneg_iff, ← isMomentFunctional_iff_of_isArchimedeanCone
    (.inr (isPreprime_preprimeOf g)) (isArchimedeanCone_of_isCompact_basicClosedSet
      (.inr (isPreprime_preprimeOf g)) hg (fun j ↦ apply_mem_preprimeOf (f j)) hne hK)]
  simp only [forall_mem_preprimeOf_eval_nonneg_iff, Set.ofPred_mem_eq]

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
  have hmon (a : ι →₀ ℕ) (c : ℝ) : monomial a c = C c * ∏ i, (X i : MvPolynomial ι ℝ) ^ a i := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  have hLmon (a : ι →₀ ℕ) (c : ℝ) : L (monomial a c) = c * s a := by
    have h := (basisMonomials ι ℝ).constr_basis ℝ (fun a : ι →₀ ℕ ↦ s a) a
    rw [coe_basisMonomials] at h
    rw [show monomial a c = c • monomial a (1 : ℝ) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul, smul_eq_mul]
    exact congrArg (c * ·) h
  have hLprod (a : ι → ℕ) : L (∏ i, X i ^ a i) = s a := by
    simpa [hmon] using hLmon (Finsupp.equivFunOnFinite.symm a) 1
  -- the moment sequence condition says that `L` is a `[0, 1]^d`-moment functional
  have hmom : (∃ μ : Measure (ι → ℝ), μ (Set.Icc 0 1)ᶜ = 0 ∧ ∀ m : ι → ℕ,
      Integrable (fun x ↦ ∏ i, x i ^ m i) μ ∧ ∫ x, ∏ i, x i ^ m i ∂μ = s m) ↔
      IsMomentFunctional (Set.Icc 0 1) L := by
    rw [isMomentFunctional_iff]
    refine exists_congr fun μ ↦ and_congr_right fun _ ↦ ⟨fun h p ↦ ?_, fun h m ↦ ?_⟩
    · induction p using MvPolynomial.induction_on' with
      | monomial a c =>
        have hm := h a
        rw [hLmon]
        simp only [hmon, map_mul, eval_C, map_prod, map_pow, eval_X]
        exact ⟨hm.1.const_mul c, by rw [integral_const_mul, hm.2]⟩
      | add p q hp hq =>
        simp only [map_add]
        exact ⟨hp.1.add hq.1, by rw [integral_add hp.1 hq.1, hp.2, hq.2]⟩
    · simpa [hLprod] using h (∏ i, X i ^ m i)
  -- the binomial expansion of `∏ xᵢ^{mᵢ} (1 - xᵢ)^{nᵢ}`
  have hexp (m n : ι → ℕ) : ∏ i, (X i : MvPolynomial ι ℝ) ^ m i * (1 - X i) ^ n i =
      ∑ j ∈ Finset.Iic n, ((-1) ^ (∑ i, j i) * ∏ i, ((n i).choose (j i) : ℝ)) •
        ∏ i, (X i : MvPolynomial ι ℝ) ^ (m + j) i := by
    have h1 (i : ι) : (1 - X i : MvPolynomial ι ℝ) ^ n i =
        ∑ j ∈ Finset.Iic (n i), (-1) ^ j * X i ^ j * ((n i).choose j : MvPolynomial ι ℝ) := by
      rw [sub_eq_neg_add, add_pow, ← Nat.range_succ_eq_Iic]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_pow, one_pow, mul_one]
    have hIic : Finset.Iic n = Fintype.piFinset fun i ↦ Finset.Iic (n i) := by
      ext j
      simp [Pi.le_def]
    simp_rw [h1, Finset.mul_sum, Finset.prod_univ_sum, hIic]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_pow_eq_pow_sum, smul_eq_C_mul, C_mul, map_prod, map_prod]
    simp only [Pi.add_apply, pow_add, map_pow, map_neg, map_one, map_natCast,
      Finset.prod_mul_distrib]
    ring
  rw [hmom, isMomentFunctional_Icc_iff]
  simp_rw [hexp, map_sum, map_smul, hLprod, smul_eq_mul]

end Hausdorff

end TauCeti
