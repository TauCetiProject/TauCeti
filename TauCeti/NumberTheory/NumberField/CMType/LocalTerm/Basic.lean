/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.Data.Multiset.Filter
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Lagrange.EqualNorm
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Lie roots and local terms

Let `E` be a number field, `Φ` a CM type of `E` and `φ₀ ∈ Φ` a base embedding. For `μ ∈ ℂ`
and an embedding `σ : E → ℂ`, a root `r` of `σ(P)` is a **Lie root** (`TauCeti.IsLieRoot`) if
`r = μ` for `σ = φ₀`, `r ≠ star μ` for `σ = star φ₀`, always for `σ ∈ Φ ∖ {φ₀}`, and never for
the other embeddings `σ ∉ Φ`. The multiset `R_σ` (`TauCeti.localTermRootPolynomials`) lists the
roots of `σ(P)` as the polynomials `r X` for the Lie roots and the constants `r` for the others.

The roots of `φ₀(P)` are numbered by a finite index set `n` (`Polynomial.rootEnumeration`), as
`r_1, …, r_n`. This lists every root, with multiplicity, exactly when
`P.natDegree = Fintype.card n`; for an index set of another size the `r_j` are unspecified
values that need not be roots. When `P` is the characteristic polynomial of `y ∈ GL_n(E)` and
the same index set `n` is used, this is the numbering of
`Matrix.GeneralLinearGroup.markedReflection y φ₀`, so the mark `j` of a local term and of a marked
reflection names the same root. For `α ∈ 𝓞_Eᶥ` and `j ∈ n` the **local term**
(`TauCeti.localTerm`) is `p_{α,P,j}(X) = L_j(r_j X) · ∏_{i ∈ ι} ∏_σ ∏_{η ∈ R_σ} (1 − σ(α_i) η)`,
for `L_j` the Lagrange basis polynomial `Lagrange.basis univ r j`. When the numbered roots are
distinct, `L_j` is `1` at `r_j` and `0` at the other `r_i`, so the value of the local term at `1`
is the product of `1 − σ(α_i) r` over `i ∈ ι`, the embeddings `σ` and the roots `r` of `σ(P)`
with multiplicity; when `r_j` is repeated, `L_j` is `0`.

## Main definitions

* `TauCeti.IsLieRoot Φ φ₀ σ μ r`: `r` is a Lie root at `σ` for the mark `μ`.
* `TauCeti.localTermRootPolynomials Φ φ₀ P μ σ`: the roots of `σ(P)`, multiplied by `X` when they
  are Lie roots.
* `TauCeti.localTerm Φ φ₀ α P j`: the local term `p_{α,P,j}`.

## Main results

* `TauCeti.isLieRoot_self_iff`, `TauCeti.isLieRoot_star_iff`, `TauCeti.isLieRoot_of_mem`,
  `TauCeti.not_isLieRoot_of_notMem`: the four cases of a Lie root.
* `TauCeti.localTermRootPolynomials_def`, `TauCeti.card_localTermRootPolynomials`,
  `TauCeti.map_eval_zero_localTermRootPolynomials`: `R_σ` has
  one entry for each root of `σ(P)`, and its constant terms are those roots or `0`.
* `TauCeti.sum_card_filter_isLieRoot`: for every mark there are `deg P · |Φ|` Lie roots over all
  embeddings.
* `TauCeti.localTerm_def`: the local term written out with the numbered roots.
* `TauCeti.eval_localTerm`: the value of the local term at any point.
* `TauCeti.eval_one_localTerm`: for distinct numbered roots, the value of the local term at `1`.
* `TauCeti.eval_one_localTerm_charpoly`: for a matrix `z` with separable characteristic polynomial,
  the value at `1` of its local term is a product of the `σ(det (1 - α_i z))`.
* `TauCeti.eval_zero_localTerm`: the constant term of the local term, a product over the roots
  that are not Lie roots.
* `TauCeti.eval_localTerm_eq_eval_zero_mul`: when the numbered roots of `φ₀(P)` list its roots
  and all have the norm of the mark `μ`, the local term is its constant term times `∏ (1 - t λ)`
  over an explicit multiset of `λ`. This is a polynomial identity; the `λ` are the candidates for
  the eigenvalues of `K` in a determinant formula `p(t) = p(0) det(1 - t K)`.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (`New.Variety.numberedRoots`,
  `New.Variety.IsLieRoot`, `New.Variety.lieRoots`, `New.Variety.localTerm`); Apache 2.0,
  descended from https://github.com/lsernau/grh-lean. The numbering of roots is Tau Ceti's
  `Polynomial.rootEnumeration`, and the infinite places are replaced by the embeddings of a CM
  type. `TauCeti.eval_one_localTerm_charpoly` is adapted from `New.Variety.eval_one_localTerm` in
  `src/Lib/Shimura/Transfer/Lefschetz.lean` of the same repository and commit.
  `TauCeti.eval_localTerm_eq_eval_zero_mul` is adapted from
  `New.Variety.eval_localTerm_eq_mul_det` and `New.Variety.det_one_sub_smul_ballEnd` in
  `src/Lib/Shimura/Uniformisation/BallModel.lean`, with the eigenvalues listed instead of the
  determinant of a fixed linear map.
-/

public section

open Polynomial Finset NumberField

namespace TauCeti

section LieRoot

variable {E : Type*} [CommRing E] (Φ : CMType E) (φ₀ : Φ)

open scoped Classical in
/-- A complex number `r` is a **Lie root** at the embedding `σ : E → ℂ` for the mark `μ ∈ ℂ` if
`r = μ` when `σ = φ₀`, `r ≠ star μ` when `σ = star φ₀`, and otherwise exactly when `σ ∈ Φ`. -/
def IsLieRoot (σ : E →+* ℂ) (μ r : ℂ) : Prop :=
  if σ = φ₀ then r = μ else if σ = star (φ₀ : E →+* ℂ) then r ≠ star μ else σ ∈ Φ

open scoped Classical in
/-- The roots `r` of `σ(P)`, with multiplicity, as the polynomials `r X` for the Lie roots for the
mark `μ` (`TauCeti.IsLieRoot`) and the constants `r` for the others. -/
noncomputable def localTermRootPolynomials (P : E[X]) (μ : ℂ) (σ : E →+* ℂ) : Multiset ℂ[X] :=
  (P.map σ).roots.map fun r ↦ if IsLieRoot Φ φ₀ σ μ r then C r * X else C r

open scoped Classical in
/-- Unfolding `TauCeti.localTermRootPolynomials`. -/
theorem localTermRootPolynomials_def (P : E[X]) (μ : ℂ) (σ : E →+* ℂ) :
    localTermRootPolynomials Φ φ₀ P μ σ =
      (P.map σ).roots.map fun r ↦ if IsLieRoot Φ φ₀ σ μ r then C r * X else C r := by
  -- the definition is not exposed, so it unfolds only inside a proof
  rfl

variable {Φ φ₀}

/-- At the base embedding `φ₀` the only Lie root is the mark. -/
@[simp]
theorem isLieRoot_self_iff {μ r : ℂ} : IsLieRoot Φ φ₀ φ₀ μ r ↔ r = μ := by
  simp [IsLieRoot]

/-- At the conjugate `star φ₀` of the base embedding the Lie roots are all `r ≠ star μ`. -/
@[simp]
theorem isLieRoot_star_iff {μ r : ℂ} :
    IsLieRoot Φ φ₀ (star (φ₀ : E →+* ℂ)) μ r ↔ r ≠ star μ := by
  simp [IsLieRoot, Φ.ringHom_star_ne_self]

/-- At an embedding of `Φ` other than `φ₀` every complex number is a Lie root. -/
theorem isLieRoot_of_mem {σ : E →+* ℂ} (hσ : σ ∈ Φ) (hne : σ ≠ φ₀) (μ r : ℂ) :
    IsLieRoot Φ φ₀ σ μ r := by
  have hstar : σ ≠ star (φ₀ : E →+* ℂ) := by
    rintro rfl
    exact (Φ.star_mem_iff _).1 hσ φ₀.property
  simp [IsLieRoot, hne, hstar, hσ]

/-- At an embedding outside `Φ` other than `star φ₀` there are no Lie roots. -/
theorem not_isLieRoot_of_notMem {σ : E →+* ℂ} (hσ : σ ∉ Φ) (hne : σ ≠ star (φ₀ : E →+* ℂ))
    (μ r : ℂ) : ¬ IsLieRoot Φ φ₀ σ μ r := by
  have hne₀ : σ ≠ φ₀ := by
    rintro rfl
    exact hσ φ₀.property
  simp [IsLieRoot, hne₀, hne, hσ]

/-- `TauCeti.localTermRootPolynomials` has one entry for each root of `σ(P)`, counted with
multiplicity. -/
@[simp]
theorem card_localTermRootPolynomials (P : E[X]) (μ : ℂ) (σ : E →+* ℂ) :
    Multiset.card (localTermRootPolynomials Φ φ₀ P μ σ) = Multiset.card (P.map σ).roots :=
  Multiset.card_map _ _

/-- The constant terms of the entries of `TauCeti.localTermRootPolynomials` are `0` at the Lie roots
and the root itself at the others. -/
theorem map_eval_zero_localTermRootPolynomials (P : E[X]) (μ : ℂ) (σ : E →+* ℂ)
    [DecidablePred (IsLieRoot Φ φ₀ σ μ)] :
    (localTermRootPolynomials Φ φ₀ P μ σ).map (eval 0) =
      (P.map σ).roots.map fun r ↦ if IsLieRoot Φ φ₀ σ μ r then 0 else r := by
  classical
  rw [localTermRootPolynomials, Multiset.map_map]
  refine Multiset.map_congr rfl fun r _ ↦ ?_
  by_cases h : IsLieRoot Φ φ₀ σ μ r <;> simp [h]

end LieRoot

section LocalTerm

variable {E : Type*} [Field E] (Φ : CMType E) (φ₀ : Φ)

/-- The **local term** `p_{α,P,j}` of `α ∈ 𝓞_Eᶥ`, `P ∈ E[X]` and `j ∈ n`: with `r` the numbered
roots of `φ₀(P)` and `L_j = Lagrange.basis univ r j` (when the `r_i` are distinct, the Lagrange
basis polynomial that is `1` at `r_j` and `0` at the other `r_i`), it is `L_j(r_j X)` times the
product of `1 - σ(α_i) η` over `i ∈ ι`, the embeddings `σ : E → ℂ` and the entries `η` of
`TauCeti.localTermRootPolynomials` at `σ` for the mark `r_j`.

The `r_i` list the roots of `φ₀(P)` with multiplicity only when `P.natDegree = Fintype.card n`;
for other index sets they are unspecified values. When `P` is the characteristic polynomial of
`y ∈ GL_n(E)`, the mark `j` names the same root as
`Matrix.GeneralLinearGroup.markedReflection y φ₀ j`. -/
noncomputable def localTerm [NumberField E] {ι : Type*} [Fintype ι] (α : ι → 𝓞 E) (P : E[X])
    {n : Type*} [Fintype n] [DecidableEq n] (j : n) : ℂ[X] :=
  let r := (P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n
  (Lagrange.basis univ r j).comp (C (r j) * X) *
    ∏ i, ∏ σ : E →+* ℂ,
      ((localTermRootPolynomials Φ φ₀ P (r j) σ).map fun η ↦ 1 - C (σ (α i)) * η).prod

/-- The local term written out with the numbered roots `r` of `φ₀(P)` (`Polynomial.rootEnumeration`,
which lists the roots with multiplicity when `P.natDegree = Fintype.card n`). -/
theorem localTerm_def [NumberField E] {ι : Type*} [Fintype ι] (α : ι → 𝓞 E) (P : E[X])
    {n : Type*} [Fintype n] [DecidableEq n] (j : n) :
    localTerm Φ φ₀ α P j =
      (Lagrange.basis univ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n) j).comp
          (C ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j) * X) *
        ∏ i, ∏ σ : E →+* ℂ, ((localTermRootPolynomials Φ φ₀ P
          ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j) σ).map
            fun η ↦ 1 - C (σ (α i)) * η).prod := by
  -- the definition is not exposed, so it unfolds only inside a proof
  rfl

variable {Φ φ₀}

open scoped Classical in
/-- **The value of the local term**: with `r` the numbered roots of `φ₀(P)` and
`L_j = Lagrange.basis univ r j`, the value of the local term at `x` is `L_j(r_j x)` times the
product of `1 - σ(α_i) η` over `i ∈ ι`, the embeddings `σ : E → ℂ` and the roots `r` of `σ(P)`,
with multiplicity, where `η = r x` for the Lie roots for the mark `r_j` and `η = r` otherwise. -/
theorem eval_localTerm [NumberField E] {ι : Type*} [Fintype ι] (α : ι → 𝓞 E) (P : E[X])
    {n : Type*} [Fintype n] [DecidableEq n] (j : n) (x : ℂ) :
    (localTerm Φ φ₀ α P j).eval x =
      (Lagrange.basis univ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n) j).eval
          ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j * x) *
        ∏ i, ∏ σ : E →+* ℂ, ((P.map σ).roots.map fun r ↦ 1 - σ (α i) *
          if IsLieRoot Φ φ₀ σ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j) r then r * x
          else r).prod := by
  rw [localTerm_def, eval_mul, eval_comp, eval_mul, eval_C, eval_X, eval_prod]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  rw [eval_prod]
  refine prod_congr rfl fun σ _ ↦ ?_
  rw [eval_multiset_prod, localTermRootPolynomials_def, Multiset.map_map, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun r _ ↦ ?_)
  split_ifs with h <;> simp [h]

/-- **The local term at `1`**: when the numbered roots `r` of `φ₀(P)` are distinct, the value of
the local term at `1` is the product of `1 - σ(α_i) r` over `i ∈ ι`, the embeddings `σ : E → ℂ`
and the roots `r` of `σ(P)` with multiplicity; the mark `j` no longer appears. -/
theorem eval_one_localTerm [NumberField E] {ι : Type*} [Fintype ι] (α : ι → 𝓞 E) (P : E[X])
    {n : Type*} [Fintype n] [DecidableEq n]
    (hr : Function.Injective ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n)) (j : n) :
    (localTerm Φ φ₀ α P j).eval 1 =
      ∏ i, ∏ σ : E →+* ℂ, ((P.map σ).roots.map fun r ↦ 1 - σ (α i) * r).prod := by
  rw [eval_localTerm, mul_one, Lagrange.eval_basis_self hr.injOn (mem_univ j), one_mul]
  simp only [mul_one, ite_self]

/-- **The local term of a matrix at `1`**: for `z` with separable characteristic polynomial, the
value at `1` of the local term is `∏ i, ∏ σ, σ (det (1 - α_i z))`. -/
theorem eval_one_localTerm_charpoly [NumberField E] {ι : Type*} [Fintype ι] (α : ι → 𝓞 E)
    {n : Type*} [Fintype n] [DecidableEq n] {z : Matrix n n E} (hz : z.charpoly.Separable)
    (j : n) :
    (localTerm Φ φ₀ α z.charpoly j).eval 1 = ∏ i, ∏ σ : E →+* ℂ, σ (1 - (α i : E) • z).det := by
  rw [eval_one_localTerm α _ (Matrix.injective_rootEnumeration_charpoly_map
    (IsAlgClosed.splits _) (hz.map (f := (φ₀ : E →+* ℂ)))) j]
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun σ _ ↦ ?_
  have h : σ.mapMatrix (1 - (α i : E) • z) = 1 - σ (α i) • z.map σ := by
    rw [map_sub, map_one]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  -- `det (1 - c M)` is the product of `1 - c r` over the characteristic roots `r` of `M`
  have h_det (M : Matrix n n ℂ) (c : ℂ) :
      (M.charpoly.roots.map fun r ↦ 1 - c * r).prod = (1 - c • M).det := by
    have h_aeval : aeval M (1 - C c * X) = 1 - c • M := by
      simp [Algebra.smul_def]
    rw [← h_aeval, Matrix.det_aeval_eq_prod_roots_charpoly]
    simp
  rw [← Matrix.charpoly_map, h_det, RingHom.map_det, h]

open scoped Classical in
/-- **The local term at `0`**: with `r` the numbered roots of `φ₀(P)` and
`L_j = Lagrange.basis univ r j`, the constant term of the local term is `L_j(0)` times the product
of `1 - σ(α_i) r` over `i ∈ ι`, the embeddings `σ : E → ℂ` and the roots `r` of `σ(P)`, with
multiplicity, that are not Lie roots for the mark `r_j`; the factors at Lie roots are `1` at `0`.
-/
theorem eval_zero_localTerm [NumberField E] {ι : Type*} [Fintype ι] (α : ι → 𝓞 E) (P : E[X])
    {n : Type*} [Fintype n] [DecidableEq n] (j : n) :
    (localTerm Φ φ₀ α P j).eval 0 =
      (Lagrange.basis univ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n) j).eval 0 *
        ∏ i, ∏ σ : E →+* ℂ, (((P.map σ).roots.filter fun r ↦
          ¬ IsLieRoot Φ φ₀ σ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j) r).map
            fun r ↦ 1 - σ (α i) * r).prod := by
  rw [eval_localTerm, mul_zero]
  congr 1
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun σ _ ↦ ?_
  set μ := (P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j
  -- split the roots of `σ(P)` into the Lie roots, whose factors are `1` at `0`, and the others
  conv_lhs => rw [← Multiset.filter_add_not (IsLieRoot Φ φ₀ σ μ) (P.map σ).roots]
  rw [Multiset.map_add, Multiset.prod_add, Multiset.prod_eq_one, one_mul]
  · refine congrArg _ (Multiset.map_congr rfl fun r hr ↦ ?_)
    simp [(Multiset.mem_filter.1 hr).2]
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    simp [(Multiset.mem_filter.1 hr).2]

open scoped Classical in
/-- **The number of Lie roots**: for every mark `μ`, the roots of `σ(P)` that are Lie roots, over
all embeddings `σ : E → ℂ` and counted with multiplicity, number `deg P · |Φ|`. The embeddings
`φ₀` and `star φ₀` together contribute `deg P`, as the roots of `(star φ₀)(P)` are the conjugates
of those of `φ₀(P)`, each other embedding of `Φ` contributes `deg P` and the remaining ones none. -/
theorem sum_card_filter_isLieRoot [NumberField E] (P : E[X]) (μ : ℂ) :
    ∑ σ : E →+* ℂ, Multiset.card ((P.map σ).roots.filter (IsLieRoot Φ φ₀ σ μ)) =
      P.natDegree * Nat.card Φ := by
  set d := P.natDegree
  set c := (P.map (φ₀ : E →+* ℂ)).roots.count μ
  have hcard (σ : E →+* ℂ) : Multiset.card (P.map σ).roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  have hval (σ : E →+* ℂ) :
      (Multiset.card ((P.map σ).roots.filter (IsLieRoot Φ φ₀ σ μ)) : ℤ) =
        (if σ ∈ Φ then (d : ℤ) else 0) + (if σ = φ₀ then (c : ℤ) - d else 0) +
          (if σ = star (φ₀ : E →+* ℂ) then (d : ℤ) - c else 0) := by
    by_cases h₀ : σ = φ₀
    · subst h₀
      have hfilter : (P.map (φ₀ : E →+* ℂ)).roots.filter (IsLieRoot Φ φ₀ φ₀ μ) =
          (P.map (φ₀ : E →+* ℂ)).roots.filter (· = μ) :=
        Multiset.filter_congr fun r _ ↦ isLieRoot_self_iff
      rw [hfilter, Multiset.filter_eq', Multiset.card_replicate]
      simp [c, -count_roots, φ₀.property, (Φ.ringHom_star_ne_self (φ₀ : E →+* ℂ)).symm]
    by_cases h₁ : σ = star (φ₀ : E →+* ℂ)
    · subst h₁
      have hfilter : (P.map (star (φ₀ : E →+* ℂ))).roots.filter
            (IsLieRoot Φ φ₀ (star (φ₀ : E →+* ℂ)) μ) =
          (P.map (star (φ₀ : E →+* ℂ))).roots.filter (· ≠ star μ) :=
        Multiset.filter_congr fun r _ ↦ isLieRoot_star_iff
      have hsum := congrArg Multiset.card
        (Multiset.filter_add_not (· ≠ star μ) (P.map (star (φ₀ : E →+* ℂ))).roots)
      have hcount : Multiset.card ((P.map (star (φ₀ : E →+* ℂ))).roots.filter
          fun r ↦ ¬ r ≠ star μ) = c := by
        simp only [ne_eq, not_not]
        rw [Multiset.filter_eq', Multiset.card_replicate, roots_map_star, ← starRingEnd_apply,
          Multiset.count_map_eq_count' _ _ (starRingEnd ℂ).injective]
      rw [Multiset.card_add, hcount, hcard] at hsum
      have hd : c ≤ d := by omega
      -- the roots of `(star φ₀)(P)` other than `star μ` are the `d` roots minus the `c` copies
      have hne : Multiset.card ((P.map (star (φ₀ : E →+* ℂ))).roots.filter (· ≠ star μ)) =
          d - c := by omega
      rw [hfilter, hne, Nat.cast_sub hd]
      simp [(Φ.star_mem_iff _).not.2 (not_not.2 φ₀.property), h₀]
    by_cases hΦ : σ ∈ Φ
    · rw [Multiset.filter_eq_self.2 fun r _ ↦ isLieRoot_of_mem hΦ h₀ μ r, hcard]
      simp [hΦ, h₀, h₁]
    · rw [Multiset.filter_eq_nil.2 fun r _ ↦ not_isLieRoot_of_notMem hΦ h₁ μ r]
      simp [hΦ, h₀, h₁]
  have hΦcard : Nat.card Φ = (univ.filter (· ∈ Φ) : Finset (E →+* ℂ)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  zify
  simp only [hval, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_filter, sum_const,
    nsmul_eq_mul, hΦcard]
  ring

end LocalTerm

section Determinant

variable {E : Type*} [Field E] [NumberField E] {Φ : CMType E} {φ₀ : Φ}

omit [NumberField E] in
open scoped Classical in
/-- The factors of the local term at one embedding: the product over the roots `r` of `σ(P)` of
`1 - c * (r x)` at the Lie roots and `1 - c * r` at the others is its value at `x = 0` times the
product of `1 - x * c * r` over the Lie roots. -/
private theorem prod_map_isLieRoot_eq_mul (P : E[X]) (σ : E →+* ℂ) (μ c x : ℂ) :
    ((P.map σ).roots.map fun r ↦ 1 - c * if IsLieRoot Φ φ₀ σ μ r then r * x else r).prod =
      ((P.map σ).roots.map fun r ↦ 1 - c * if IsLieRoot Φ φ₀ σ μ r then r * 0 else r).prod *
        (((P.map σ).roots.filter (IsLieRoot Φ φ₀ σ μ)).map fun r ↦ 1 - x * c * r).prod := by
  rw [Multiset.prod_map_filter, ← Multiset.prod_map_mul]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ ?_)
  split_ifs <;> ring

open scoped Classical in
/-- **The Lie roots over all embeddings.** For a simple root `μ` of `φ₀(P)`, the product of
`1 - t σ(a) r` over the embeddings `σ` and the Lie roots `r` of `σ(P)` for the mark `μ` is
`1 - t φ₀(a) μ`, times the product over the roots of `(star φ₀)(P)` other than `star μ` and over
all roots of `σ(P)`, `σ ∈ Φ ∖ {φ₀}`. -/
private theorem prod_filter_isLieRoot (P : E[X]) {μ : ℂ}
    (hμ : (P.map (φ₀ : E →+* ℂ)).roots.count μ = 1) (a : E) (t : ℂ) :
    ∏ σ : E →+* ℂ, (((P.map σ).roots.filter (IsLieRoot Φ φ₀ σ μ)).map
        fun r ↦ 1 - t * σ a * r).prod =
      (1 - t * ((φ₀ : E →+* ℂ) a * μ)) *
        (((P.map (star (φ₀ : E →+* ℂ))).roots.erase (star μ)).map
          fun r ↦ 1 - t * star ((φ₀ : E →+* ℂ) a) * r).prod *
        ∏ σ ∈ (univ : Finset Φ).erase φ₀,
          ((P.map (σ : E →+* ℂ)).roots.map fun r ↦ 1 - t * (σ : E →+* ℂ) a * r).prod := by
  set g : (E →+* ℂ) → ℂ := fun σ ↦ (((P.map σ).roots.filter (IsLieRoot Φ φ₀ σ μ)).map
    fun r ↦ 1 - t * σ a * r).prod with hg
  rw [← Finset.prod_filter_mul_prod_filter_not univ (· ∈ Φ)]
  have hΦ : ∏ σ ∈ univ.filter (· ∈ Φ), g σ = ∏ σ : Φ, g σ :=
    Finset.prod_subtype _ (fun σ ↦ by simp) g
  have hstar : star (φ₀ : E →+* ℂ) ∉ Φ := by
    rw [Φ.star_mem_iff, not_not]
    exact φ₀.property
  have hnotΦ : ∏ σ ∈ univ.filter (· ∉ Φ), g σ = g (star (φ₀ : E →+* ℂ)) := by
    refine Finset.prod_eq_single_of_mem _ (by simp [hstar]) fun σ hσ hne ↦ ?_
    rw [hg]
    dsimp only
    rw [Multiset.filter_eq_nil.2 fun r _ ↦
      not_isLieRoot_of_notMem (Finset.mem_filter.1 hσ).2 hne μ r]
    simp
  rw [hΦ, hnotΦ, ← Finset.mul_prod_erase univ _ (mem_univ φ₀)]
  have h₀ : g φ₀ = 1 - t * ((φ₀ : E →+* ℂ) a * μ) := by
    rw [hg]
    dsimp only
    rw [Multiset.filter_congr fun r _ ↦ isLieRoot_self_iff, Multiset.filter_eq',
      hμ]
    simp [mul_assoc]
  have h₁ (σ : Φ) (hσ : σ ∈ (univ : Finset Φ).erase φ₀) : g σ =
      ((P.map (σ : E →+* ℂ)).roots.map fun r ↦ 1 - t * (σ : E →+* ℂ) a * r).prod := by
    rw [hg]
    dsimp only
    rw [Multiset.filter_eq_self.2 fun r _ ↦ isLieRoot_of_mem σ.property
      (Subtype.coe_injective.ne (Finset.mem_erase.1 hσ).1) μ r]
  have h₂ : g (star (φ₀ : E →+* ℂ)) =
      (((P.map (star (φ₀ : E →+* ℂ))).roots.erase (star μ)).map
        fun r ↦ 1 - t * star ((φ₀ : E →+* ℂ) a) * r).prod := by
    rw [hg]
    dsimp only
    have hcount : (P.map (star (φ₀ : E →+* ℂ))).roots.count (star μ) = 1 := by
      rw [roots_map_star, ← starRingEnd_apply,
        Multiset.count_map_eq_count' _ _ (starRingEnd ℂ).injective, hμ]
    have herase : (P.map (star (φ₀ : E →+* ℂ))).roots.filter (· ≠ star μ) =
        (P.map (star (φ₀ : E →+* ℂ))).roots.erase (star μ) := by
      conv_rhs => rw [← Multiset.filter_ne_add_replicate_count (P.map _).roots (star μ), hcount]
      simp [Multiset.erase_add_right_pos]
    rw [Multiset.filter_congr fun r _ ↦ isLieRoot_star_iff, herase]
    simp only [RingHom.star_apply]
  rw [h₀, h₂, Finset.prod_congr rfl h₁]
  ring

open scoped Classical in
/-- **Factorisation of the local term**, the polynomial identity behind a determinant formula
`p(t) = p(0) det(1 - t K)`. Let the numbered roots of `φ₀(P)` list its roots, let `μ` be the `j`-th
one, and let every root of `φ₀(P)` have the norm of `μ`. Then the local term `p` satisfies
`p(t) = p(0) ∏ (1 - t λ)`, where `λ` runs over `(star μ)⁻¹ r` for the roots `r` of `(star φ₀)(P)`
with one copy of `star μ` removed, and for each `i` over `φ₀(α_i) μ`, the `star φ₀(α_i) r` for the
same `r`, and the `σ(α_i) r` for the roots `r` of `σ(P)`, `σ ∈ Φ ∖ {φ₀}`. If `μ` is a repeated
root, both sides are `0`. -/
theorem eval_localTerm_eq_eval_zero_mul {ι : Type*} [Fintype ι] (α : ι → 𝓞 E) (P : E[X])
    {n : Type*} [Fintype n] [DecidableEq n] (j : n) {μ : ℂ}
    (hμj : (P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j = μ)
    (hr : (P.map (φ₀ : E →+* ℂ)).IsRootEnumeration
      ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n))
    (hnorm : ∀ r ∈ (P.map (φ₀ : E →+* ℂ)).roots, r * star r = μ * star μ) (t : ℂ) :
    (localTerm Φ φ₀ α P j).eval t = (localTerm Φ φ₀ α P j).eval 0 *
      ((((P.map (star (φ₀ : E →+* ℂ))).roots.erase (star μ)).map
          fun r ↦ 1 - t * (star μ)⁻¹ * r).prod *
        ∏ i, ((1 - t * ((φ₀ : E →+* ℂ) (α i) * μ)) *
          (((P.map (star (φ₀ : E →+* ℂ))).roots.erase (star μ)).map
            fun r ↦ 1 - t * star ((φ₀ : E →+* ℂ) (α i)) * r).prod *
          ∏ σ ∈ (univ : Finset Φ).erase φ₀,
            ((P.map (σ : E →+* ℂ)).roots.map
              fun r ↦ 1 - t * (σ : E →+* ℂ) (α i) * r).prod)) := by
  set r := (P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n with hrdef
  rw [eval_localTerm, eval_localTerm, ← hrdef, hμj, mul_zero]
  -- if `μ` is a repeated root, the Lagrange basis polynomial is `0`
  by_cases hb : Lagrange.basis univ r j = 0
  · simp [hb]
  have hroots : (P.map (φ₀ : E →+* ℂ)).roots = univ.val.map r := by
    simpa [Polynomial.isRootEnumeration_iff] using hr
  have hcount : (P.map (φ₀ : E →+* ℂ)).roots.count μ = 1 := by
    have hne (k : n) : μ = r k ↔ k = j := by
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hμj]⟩
      by_contra hk
      exact hb (Lagrange.basis_eq_zero_iff.2 ⟨k, mem_univ k, hk, by rw [← h, hμj]⟩)
    rw [hroots, Multiset.count_map]
    simp only [hne]
    rw [Multiset.filter_eq', Multiset.card_replicate, Multiset.count_univ]
  have hL := Lagrange.eval_basis_mul_of_mul_star_eq (s := univ) (v := r) (i := j)
    (fun k _ ↦ by rw [hμj]; exact hnorm _ (hroots ▸ Multiset.mem_map_of_mem r (mem_univ_val k))) t
  have herase : ∏ k ∈ univ.erase j, (1 - t * (star μ)⁻¹ * star (r k)) =
      (((P.map (star (φ₀ : E →+* ℂ))).roots.erase (star μ)).map
        fun r ↦ 1 - t * (star μ)⁻¹ * r).prod := by
    have key : (univ.val.map (starRingEnd ℂ ∘ r)).erase (star μ) =
        (univ.erase j).val.map (starRingEnd ℂ ∘ r) := by
      rw [Finset.erase_val, Multiset.map_erase_of_mem _ _ (mem_univ_val j), Function.comp_apply,
        starRingEnd_apply, hμj]
    rw [roots_map_star, hroots, Multiset.map_map, key, Finset.prod_eq_multiset_prod,
      Multiset.map_map]
    simp only [Function.comp_def, starRingEnd_apply]
  rw [hμj, herase] at hL
  rw [hL]
  simp only [prod_map_isLieRoot_eq_mul P _ μ _ t, prod_mul_distrib, prod_filter_isLieRoot P hcount]
  ring

end Determinant

end TauCeti
