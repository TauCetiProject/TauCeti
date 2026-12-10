/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import TauCeti.LinearAlgebra.Matrix.Charpoly.EigenlineReflection
public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Marked reflections, Lie roots and local terms

Let `E` be a field, `φ : E → ℂ` an embedding and `n` a finite index set. The roots of the image
under `φ` of a polynomial `P ∈ E[X]` are numbered once and for all by `n`
(`Polynomial.rootEnumeration`); when `φ(P)` has `|n|` distinct roots `r_1, …, r_n` this lists
each of them once.

* The **marked reflection** of `y ∈ GL_n(E)` at `j ∈ n` (`TauCeti.markedReflection`) is `Q(φ(y))`
  for the Lagrange polynomial `Q` with value `1` at `r_j` and `-1` at the other roots of the
  characteristic polynomial of `y`. When that polynomial is separable it is a negative reflection
  commuting with `φ(y)`, `1` on the `r_j`-eigenline and `-1` on the others, and every negative
  reflection commuting with `φ(y)` is the marked reflection at exactly one `j`.

Now let `E` be a number field, `Φ` a CM type of `E` and `φ₀ ∈ Φ` a base embedding. For `μ ∈ ℂ`
and an embedding `σ : E → ℂ`, a root `r` of `σ(P)` is a **Lie root** (`TauCeti.IsLieRoot`) if
`r = μ` for `σ = φ₀`, `r ≠ star μ` for `σ = star φ₀`, always for `σ ∈ Φ ∖ {φ₀}`, and never for
the other embeddings `σ ∉ Φ`. The multiset `R_σ` (`TauCeti.lieRoots`) lists the roots of `σ(P)`
as the polynomials `r X` for the Lie roots and the constants `r` for the others. For
`α ∈ 𝓞_Eᶥ` and `j ∈ n`, with `r` the numbered roots of `φ₀(P)`, the **local term**
(`TauCeti.localTerm`) is
`p_{α,P,j}(X) = L_j(r_j X) · ∏_{i ∈ ι} ∏_σ ∏_{η ∈ R_σ} (1 − σ(α_i) η)`, for `L_j` the Lagrange
basis polynomial that is `1` at `r_j` and `0` at the other roots.

## Main definitions

* `TauCeti.markedReflection φ y j`: the marked reflection of `y` at `j`.
* `TauCeti.IsLieRoot Φ φ₀ σ μ r`: `r` is a Lie root at `σ` for the mark `μ`.
* `TauCeti.lieRoots Φ φ₀ P μ σ`: the roots of `σ(P)`, multiplied by `X` when they are Lie roots.
* `TauCeti.localTerm Φ φ₀ α P j`: the local term `p_{α,P,j}`.

## Main results

* `TauCeti.isNegReflection_markedReflection`: for separable characteristic polynomial, a marked
  reflection is a negative reflection.
* `TauCeti.commute_markedReflection`, `TauCeti.markedReflection_conj`: it commutes with `φ(y)`
  and is equivariant under conjugation of `y`.
* `TauCeti.exists_eq_markedReflection_of_commute`: every negative reflection commuting with
  `φ(y)` is the marked reflection at a unique index.
* `TauCeti.isLieRoot_self_iff`, `TauCeti.isLieRoot_star_iff`, `TauCeti.isLieRoot_of_mem`,
  `TauCeti.not_isLieRoot_of_not_mem`: the four cases of a Lie root.
* `TauCeti.card_lieRoots`, `TauCeti.map_eval_zero_lieRoots`: `R_σ` has one entry for each root of
  `σ(P)`, and its constant terms are those roots or `0`.
* `TauCeti.roots_map_star`: the roots of `(star φ)(P)` are the conjugates of those of `φ(P)`.
* `TauCeti.sum_card_filter_isLieRoot`: for every mark there are `deg P · |Φ|` Lie roots over all
  embeddings.
* `TauCeti.localTerm_eq`: the local term written out with the numbered roots.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (`New.Variety.numberedRoots`,
  `New.Variety.markedReflection`, `New.Variety.IsLieRoot`, `New.Variety.lieRoots`,
  `New.Variety.localTerm`); Apache 2.0, descended from https://github.com/lsernau/grh-lean. The
  numbering of roots is Tau Ceti's `Polynomial.rootEnumeration`, the marked reflection is
  `Matrix.eigenlineReflection` at that numbering, and the infinite places are replaced by the
  embeddings of a CM type.
-/

public section

open Polynomial Finset Matrix NumberField

namespace TauCeti

section MarkedReflection

variable {E : Type*} [Field E] {n : Type*} [Fintype n] [DecidableEq n]

/-- The **marked reflection** of `y ∈ GL_n(E)` at `j ∈ n` for an embedding `φ : E → ℂ`: the
Lagrange interpolation polynomial with value `1` at the `j`-th numbered root of the image under
`φ` of the characteristic polynomial of `y` and `-1` at the others, evaluated at `φ(y)`. -/
noncomputable def markedReflection (φ : E →+* ℂ) (y : GL n E) (j : n) : Matrix n n ℂ :=
  (y : Matrix n n E).map φ |>.eigenlineReflection
    (((y : Matrix n n E).charpoly.map φ).rootEnumeration ℂ n) j

/-- Unfolding `TauCeti.markedReflection`. -/
theorem markedReflection_def (φ : E →+* ℂ) (y : GL n E) (j : n) :
    markedReflection φ y j = ((y : Matrix n n E).map φ).eigenlineReflection
      (((y : Matrix n n E).charpoly.map φ).rootEnumeration ℂ n) j := by
  -- the definition is not exposed, so it unfolds only inside a proof
  rfl

/-- A marked reflection of `y` commutes with `φ(y)`. -/
theorem commute_markedReflection (φ : E →+* ℂ) (y : GL n E) (j : n) :
    Commute ((y : Matrix n n E).map φ) (markedReflection φ y j) :=
  commute_eigenlineReflection _ _ _

/-- **Marked reflections under conjugation**: the marked reflection of `g y g⁻¹` is that of `y`
conjugated by `φ(g)`, as `y` and `g y g⁻¹` have the same characteristic polynomial. -/
theorem markedReflection_conj (φ : E →+* ℂ) (g y : GL n E) (j : n) :
    markedReflection φ (g * y * g⁻¹) j =
      ConjAct.toConjAct (GeneralLinearGroup.map φ g) • markedReflection φ y j := by
  have hchar : ((g * y * g⁻¹ : GL n E) : Matrix n n E).charpoly = (y : Matrix n n E).charpoly := by
    simp
  have hmap : ((g * y * g⁻¹ : GL n E) : Matrix n n E).map φ =
      (GeneralLinearGroup.map φ g).val * (y : Matrix n n E).map φ *
        (GeneralLinearGroup.map φ g)⁻¹.val := by
    simp [← map_inv, Matrix.map_mul]
  rw [markedReflection_def, markedReflection_def, hchar, hmap, eigenlineReflection_conj,
    ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]

variable {φ : E →+* ℂ} {y : GL n E}

/-- The numbered roots of the image under `φ` of the characteristic polynomial of `y` are roots of
the characteristic polynomial of `φ(y)`. -/
theorem isRoot_charpoly_map_rootEnumeration (φ : E →+* ℂ) (y : GL n E) (i : n) :
    ((y : Matrix n n E).map φ).charpoly.IsRoot
      ((((y : Matrix n n E).charpoly.map φ).rootEnumeration ℂ n) i) := by
  have h := (isRootEnumeration_rootEnumeration_charpoly_map
    (IsAlgClosed.splits ((y : Matrix n n E).charpoly.map φ))).aeval_eq_zero i
  rw [charpoly_map]
  simpa [Polynomial.aeval_def] using h

/-- **Marked reflections are reflections**: for `y` with separable characteristic polynomial,
every marked reflection of `y` is a negative reflection. -/
theorem isNegReflection_markedReflection (hy : (y : Matrix n n E).charpoly.Separable) (j : n) :
    IsNegReflection (markedReflection φ y j) :=
  isNegReflection_eigenlineReflection
    (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy.map)
    (isRoot_charpoly_map_rootEnumeration φ y) j

/-- **Reflections commuting with `φ(y)` are marked reflections**: for `y` with separable
characteristic polynomial, a negative reflection `J` commuting with `φ(y)` is the marked
reflection of `y` at exactly one `j`, the index of the eigenvalue of `φ(y)` on the line where `J`
is `1`. -/
theorem exists_eq_markedReflection_of_commute (hy : (y : Matrix n n E).charpoly.Separable)
    {J : Matrix n n ℂ} (hJ : IsNegReflection J) (hcomm : Commute ((y : Matrix n n E).map φ) J) :
    ∃ i : n, (y : Matrix n n E).map φ * (J + 1) =
        (((y : Matrix n n E).charpoly.map φ).rootEnumeration ℂ n) i • (J + 1) ∧
      ∀ j : n, J = markedReflection φ y j ↔ i = j :=
  exists_eq_eigenlineReflection_of_commute two_ne_zero
    (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy.map)
    (isRoot_charpoly_map_rootEnumeration φ y) hJ hcomm

end MarkedReflection

/-- The roots of the image of `P` under the conjugate `star φ` of an embedding `φ : E → ℂ` are
the complex conjugates of those of `φ(P)`, with multiplicity. -/
theorem roots_map_star {E : Type*} [Field E] (P : E[X]) (φ : E →+* ℂ) :
    (P.map (star φ)).roots = (P.map φ).roots.map (starRingEnd ℂ) := by
  rw [RingHom.star_def, ← Polynomial.map_map]
  exact (roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
    IsAlgClosed.card_roots_eq_natDegree).symm

section LocalTerm

variable {E : Type*} [Field E] (Φ : CMType E) (φ₀ : Φ)

open scoped Classical in
/-- A complex number `r` is a **Lie root** at the embedding `σ : E → ℂ` for the mark `μ ∈ ℂ` if
`r = μ` when `σ = φ₀`, `r ≠ star μ` when `σ = star φ₀`, and otherwise exactly when `σ ∈ Φ`. -/
def IsLieRoot (σ : E →+* ℂ) (μ r : ℂ) : Prop :=
  if σ = φ₀ then r = μ else if σ = star (φ₀ : E →+* ℂ) then r ≠ star μ else σ ∈ Φ

open scoped Classical in
/-- The roots `r` of `σ(P)`, with multiplicity, as the polynomials `r X` for the Lie roots for the
mark `μ` (`TauCeti.IsLieRoot`) and the constants `r` for the others. -/
noncomputable def lieRoots (P : E[X]) (μ : ℂ) (σ : E →+* ℂ) : Multiset ℂ[X] :=
  (P.map σ).roots.map fun r ↦ if IsLieRoot Φ φ₀ σ μ r then C r * X else C r

/-- The **local term** `p_{α,P,j}` of `α ∈ 𝓞_Eᶥ`, `P ∈ E[X]` and `j ∈ n`: with `r` the numbered
roots of `φ₀(P)` and `L_j` the Lagrange basis polynomial that is `1` at `r_j` and `0` at the
other `r_i`, it is `L_j(r_j X)` times the product of `1 - σ(α_i) η` over `i ∈ ι`, the embeddings
`σ : E → ℂ` and the entries `η` of `TauCeti.lieRoots` at `σ` for the mark `r_j`. -/
noncomputable def localTerm [NumberField E] {ι : Type*} [Fintype ι] (α : ι → 𝓞 E) (P : E[X])
    {n : Type*} [Fintype n] [DecidableEq n] (j : n) : ℂ[X] :=
  let r := (P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n
  (Lagrange.basis univ r j).comp (C (r j) * X) *
    ∏ i, ∏ σ : E →+* ℂ, ((lieRoots Φ φ₀ P (r j) σ).map fun η ↦ 1 - C (σ (α i)) * η).prod

/-- The local term written out with the numbered roots `r` of `φ₀(P)`. -/
theorem localTerm_eq [NumberField E] {ι : Type*} [Fintype ι] (α : ι → 𝓞 E) (P : E[X])
    {n : Type*} [Fintype n] [DecidableEq n] (j : n) :
    localTerm Φ φ₀ α P j =
      (Lagrange.basis univ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n) j).comp
          (C ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j) * X) *
        ∏ i, ∏ σ : E →+* ℂ, ((lieRoots Φ φ₀ P
          ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j) σ).map
            fun η ↦ 1 - C (σ (α i)) * η).prod := by
  -- the definition is not exposed, so it unfolds only inside a proof
  rfl

variable {Φ φ₀}

/-- At the base embedding `φ₀` the only Lie root is the mark. -/
theorem isLieRoot_self_iff {μ r : ℂ} : IsLieRoot Φ φ₀ φ₀ μ r ↔ r = μ := by
  simp [IsLieRoot]

/-- At the conjugate `star φ₀` of the base embedding the Lie roots are all `r ≠ star μ`. -/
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
theorem not_isLieRoot_of_not_mem {σ : E →+* ℂ} (hσ : σ ∉ Φ) (hne : σ ≠ star (φ₀ : E →+* ℂ))
    (μ r : ℂ) : ¬ IsLieRoot Φ φ₀ σ μ r := by
  have hne₀ : σ ≠ φ₀ := by
    rintro rfl
    exact hσ φ₀.property
  simp [IsLieRoot, hne₀, hne, hσ]

/-- `TauCeti.lieRoots` has one entry for each root of `σ(P)`, counted with multiplicity. -/
@[simp]
theorem card_lieRoots (P : E[X]) (μ : ℂ) (σ : E →+* ℂ) :
    Multiset.card (lieRoots Φ φ₀ P μ σ) = Multiset.card (P.map σ).roots :=
  Multiset.card_map _ _

/-- The constant terms of the entries of `TauCeti.lieRoots` are `0` at the Lie roots and the root
itself at the others. -/
theorem map_eval_zero_lieRoots (P : E[X]) (μ : ℂ) (σ : E →+* ℂ)
    [DecidablePred (IsLieRoot Φ φ₀ σ μ)] :
    (lieRoots Φ φ₀ P μ σ).map (eval 0) =
      (P.map σ).roots.map fun r ↦ if IsLieRoot Φ φ₀ σ μ r then 0 else r := by
  classical
  rw [lieRoots, Multiset.map_map]
  refine Multiset.map_congr rfl fun r _ ↦ ?_
  by_cases h : IsLieRoot Φ φ₀ σ μ r <;> simp [h]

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
      rw [hfilter, show Multiset.card ((P.map (star (φ₀ : E →+* ℂ))).roots.filter
          (· ≠ star μ)) = d - c by omega, Nat.cast_sub hd]
      simp [(Φ.star_mem_iff _).not.2 (not_not.2 φ₀.property), h₀]
    by_cases hΦ : σ ∈ Φ
    · rw [Multiset.filter_eq_self.2 fun r _ ↦ isLieRoot_of_mem hΦ h₀ μ r, hcard]
      simp [hΦ, h₀, h₁]
    · rw [Multiset.filter_eq_nil.2 fun r _ ↦ not_isLieRoot_of_not_mem hΦ h₁ μ r]
      simp [hΦ, h₀, h₁]
  have hΦcard : Nat.card Φ = (univ.filter (· ∈ Φ) : Finset (E →+* ℂ)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  zify
  simp only [hval, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_filter, sum_const,
    nsmul_eq_mul, hΦcard]
  ring

end LocalTerm

end TauCeti
