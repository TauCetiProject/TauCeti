/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Bialgebra
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Structure
public import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.Data.Finsupp.Multiset
import TauCeti.LinearAlgebra.TensorProduct.Submodule

/-!
# Homogeneous matrix-coordinate coalgebras

Matrix multiplication is linear in each of its two factors. Consequently comultiplication
carries a homogeneous polynomial of degree `d` to the tensor square of the degree-`d`
polynomials. These finite free coalgebras are the coefficient coalgebras for homogeneous
polynomial representations of the matrix monoid and the general linear group.

The ambient bialgebra is `MatrixMonoid.coordinateBialgebra`, with matrix-multiplication
comultiplication, rather than the group-like bialgebra on the underlying monoid algebra.
The underlying modules and their monomial bases come from `homogeneousSubmodule` and
`TauCeti.homogeneousMonomialBasis`. The construction works over arbitrary commutative rings,
including an empty index type and degree zero.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §1, the coalgebras `A(n, d)`.
-/

public section

open scoped TensorProduct
open MvPolynomial

namespace TauCeti.MatrixMonoid

section Semiring

variable (R : Type*) [CommSemiring R] (ι : Type*) [Fintype ι]

private theorem comul_homogeneous_one :
    (homogeneousSubmodule (ι × ι) R 1).map (comul R ι).toLinearMap ≤
      Submodule.map₂ (TensorProduct.mk R (CoordinateRing R ι) (CoordinateRing R ι))
        (homogeneousSubmodule (ι × ι) R 1)
        (homogeneousSubmodule (ι × ι) R 1) := by
  nth_rw 1 [homogeneousSubmodule_one_eq_span_X]
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
  rw [AlgHom.toLinearMap_apply, comul_X]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.apply_mem_map₂ _ (isHomogeneous_X R (i, k)) (isHomogeneous_X R (k, j))

/-- Matrix comultiplication preserves homogeneous degree separately in both tensor factors. -/
theorem comul_mem_homogeneous_tensorSquare {d : ℕ} {p : CoordinateRing R ι}
    (hp : p.IsHomogeneous d) :
    comul R ι p ∈
      Submodule.map₂ (TensorProduct.mk R (CoordinateRing R ι) (CoordinateRing R ι))
        (homogeneousSubmodule (ι × ι) R d)
        (homogeneousSubmodule (ι × ι) R d) := by
  suffices h : ∀ d, (homogeneousSubmodule (ι × ι) R d).map
      (comul R ι).toLinearMap ≤
        Submodule.map₂ (TensorProduct.mk R (CoordinateRing R ι) (CoordinateRing R ι))
          (homogeneousSubmodule (ι × ι) R d)
          (homogeneousSubmodule (ι × ι) R d) from h d ⟨p, hp, rfl⟩
  intro d
  induction d with
  | zero =>
    rw [homogeneousSubmodule_zero, Submodule.one_eq_span, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, rfl, rfl⟩
    rw [AlgHom.toLinearMap_apply, map_one, Algebra.TensorProduct.one_def]
    exact Submodule.apply_mem_map₂ _
      (Submodule.mem_span_singleton_self (1 : CoordinateRing R ι))
      (Submodule.mem_span_singleton_self (1 : CoordinateRing R ι))
  | succ d ih =>
    nth_rw 1 [← homogeneousSubmodule_one_pow (σ := ι × ι) (R := R) (d + 1)]
    rw [pow_succ, Submodule.map_mul, homogeneousSubmodule_one_pow]
    exact (mul_le_mul' ih (comul_homogeneous_one R ι)).trans
      ((Submodule.map₂_mk_mul_map₂_mk _ _ _ _).le.trans
        (Submodule.map₂_le_map₂ (homogeneousSubmodule_mul d 1)
          (homogeneousSubmodule_mul d 1)))

end Semiring

section Ring

variable (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The subcoalgebra of homogeneous degree-`d` matrix coordinates. -/
noncomputable def homogeneousSubcoalgebra (d : ℕ) :
    Subcoalgebra R (coordinateBialgebra R ι) :=
  Subcoalgebra.ofSubmodule
    ((homogeneousSubmodule (ι × ι) R d).map
      (coordinateBialgebraAlgEquiv R ι).toLinearMap) (by
    rintro _ ⟨p, hp, rfl⟩
    rw [TensorProduct.range_mapIncl, AlgEquiv.toLinearMap_apply, coordinateBialgebra_comul_apply]
    have h : Submodule.map₂
        (TensorProduct.mk R (CoordinateRing R ι) (CoordinateRing R ι))
        (homogeneousSubmodule (ι × ι) R d)
        (homogeneousSubmodule (ι × ι) R d) ≤
        (Submodule.map₂ (TensorProduct.mk R (coordinateBialgebra R ι)
          (coordinateBialgebra R ι))
          ((homogeneousSubmodule (ι × ι) R d).map
            (coordinateBialgebraAlgEquiv R ι).toLinearMap)
          ((homogeneousSubmodule (ι × ι) R d).map
            (coordinateBialgebraAlgEquiv R ι).toLinearMap)).comap
          (Algebra.TensorProduct.map (coordinateBialgebraAlgEquiv R ι).toAlgHom
            (coordinateBialgebraAlgEquiv R ι).toAlgHom).toLinearMap := by
      apply Submodule.map₂_le.mpr
      intro x hx y hy
      exact Submodule.apply_mem_map₂ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact h (comul_mem_homogeneous_tensorSquare R ι hp))

/-- The underlying module consists exactly of the homogeneous matrix coordinates. -/
@[simp]
theorem homogeneousSubcoalgebra_toSubmodule (d : ℕ) :
    (homogeneousSubcoalgebra R ι d).toSubmodule =
      (homogeneousSubmodule (ι × ι) R d).map
        (coordinateBialgebraAlgEquiv R ι).toLinearMap := (rfl)

/-- Membership in the homogeneous coordinate coalgebra is ordinary polynomial homogeneity. -/
@[simp]
theorem mem_homogeneousSubcoalgebra (d : ℕ) (p : CoordinateRing R ι) :
    coordinateBialgebraAlgEquiv R ι p ∈ homogeneousSubcoalgebra R ι d ↔
      p.IsHomogeneous d := by
  rw [← Subcoalgebra.mem_toSubmodule, homogeneousSubcoalgebra_toSubmodule,
    Submodule.mem_map]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ (coordinateBialgebraAlgEquiv R ι).injective hqp ▸ hq,
    fun hp ↦ ⟨p, hp, rfl⟩⟩

/-- Homogeneous polynomials identify linearly with the homogeneous coordinate coalgebra. -/
noncomputable def homogeneousSubcoalgebraEquiv (d : ℕ) :
    homogeneousSubmodule (ι × ι) R d ≃ₗ[R]
      (homogeneousSubcoalgebra R ι d).toSubmodule :=
  ((coordinateBialgebraAlgEquiv R ι).toLinearEquiv.submoduleMap
    (homogeneousSubmodule (ι × ι) R d)).trans
      (LinearEquiv.ofEq _ _ (homogeneousSubcoalgebra_toSubmodule R ι d).symm)

/-- The homogeneous-coordinate equivalence includes a polynomial by the ambient coordinate map. -/
@[simp]
theorem coe_homogeneousSubcoalgebraEquiv (d : ℕ)
    (p : homogeneousSubmodule (ι × ι) R d) :
    (homogeneousSubcoalgebraEquiv R ι d p : coordinateBialgebra R ι) =
      coordinateBialgebraAlgEquiv R ι p := (rfl)

/-- The inverse homogeneous-coordinate equivalence recovers the underlying polynomial. -/
@[simp]
theorem coe_homogeneousSubcoalgebraEquiv_symm (d : ℕ)
    (p : (homogeneousSubcoalgebra R ι d).toSubmodule) :
    ((homogeneousSubcoalgebraEquiv R ι d).symm p : CoordinateRing R ι) =
      (coordinateBialgebraAlgEquiv R ι).symm (p : coordinateBialgebra R ι) := (rfl)

instance (d : ℕ) : Module.Finite R (homogeneousSubcoalgebra R ι d).toSubmodule :=
  Module.Finite.equiv (homogeneousSubcoalgebraEquiv R ι d)

instance (d : ℕ) : Module.Free R (homogeneousSubcoalgebra R ι d).toSubmodule :=
  Module.Free.of_equiv (homogeneousSubcoalgebraEquiv R ι d)

/-- The homogeneous matrix-coordinate coalgebra, with its inherited comultiplication and counit. -/
noncomputable instance homogeneousSubcoalgebraCoalgebra (d : ℕ) :
    Coalgebra R (homogeneousSubcoalgebra R ι d).toSubmodule := by
  letI : Module.Free R (coordinateBialgebra R ι) :=
    Module.Free.of_equiv (coordinateBialgebraAlgEquiv R ι).toLinearEquiv
  exact (homogeneousSubcoalgebra R ι d).coalgebra

/-- The monomial basis of the homogeneous matrix-coordinate coalgebra. -/
noncomputable def homogeneousSubcoalgebraBasis (d : ℕ) :
    Module.Basis {s : (ι × ι) →₀ ℕ // s.degree = d} R
      (homogeneousSubcoalgebra R ι d).toSubmodule :=
  (homogeneousMonomialBasis d).map (homogeneousSubcoalgebraEquiv R ι d)

/-- A homogeneous coordinate basis vector is its named matrix monomial. -/
@[simp]
theorem coe_homogeneousSubcoalgebraBasis (d : ℕ)
    (s : {s : (ι × ι) →₀ ℕ // s.degree = d}) :
    (homogeneousSubcoalgebraBasis R ι d s : coordinateBialgebra R ι) =
      coordinateBialgebraAlgEquiv R ι (monomial s.val 1) := by
  simp [homogeneousSubcoalgebraBasis]

/-- A matrix-entry coordinate, as an element of the degree-one coalgebra. -/
noncomputable def homogeneousEntry (i j : ι) :
    (homogeneousSubcoalgebra R ι 1).toSubmodule :=
  homogeneousSubcoalgebraEquiv R ι 1 ⟨X (i, j), isHomogeneous_X R (i, j)⟩

/-- The inclusion of a degree-one entry is the corresponding polynomial variable. -/
@[simp]
theorem coe_homogeneousEntry (i j : ι) :
    (homogeneousEntry R ι i j : coordinateBialgebra R ι) =
      coordinateBialgebraAlgEquiv R ι (X (i, j)) := by
  simp [homogeneousEntry]

/-- Degree-one matrix coordinates have the usual matrix-coalgebra comultiplication.

Use this as an explicit rewrite: the generic subcoalgebra simp rule first expresses
comultiplication as `Subcoalgebra.comulLinearMap`. -/
theorem comul_homogeneousEntry (i j : ι) :
    Coalgebra.comul (R := R) (homogeneousEntry R ι i j) =
      ∑ k, homogeneousEntry R ι i k ⊗ₜ[R] homogeneousEntry R ι k j := by
  let : Module.Free R (coordinateBialgebra R ι) :=
    Module.Free.of_equiv (coordinateBialgebraAlgEquiv R ι).toLinearEquiv
  apply TensorProduct.map_injective_of_flat_flat
    (homogeneousSubcoalgebra R ι 1).toSubmodule.subtype
    (homogeneousSubcoalgebra R ι 1).toSubmodule.subtype
    Subtype.val_injective Subtype.val_injective
  simp

/-- The rank of the degree-`d` matrix-coordinate coalgebra. -/
@[simp]
theorem finrank_homogeneousSubcoalgebra [StrongRankCondition R] (d : ℕ) :
    Module.finrank R (homogeneousSubcoalgebra R ι d).toSubmodule =
      (Fintype.card ι * Fintype.card ι).multichoose d := by
  rw [← (homogeneousSubcoalgebraEquiv R ι d).finrank_eq,
    finrank_homogeneousSubmodule_eq_multichoose]
  simp

end Ring

section WordMonomials

variable (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The matrix coefficient `∏ t, x_(I t, J t)` of tensor space, in its homogeneous coalgebra. -/
noncomputable def wordMonomial (I J : Fin n → ι) :
    (homogeneousSubcoalgebra R ι n).toSubmodule :=
  homogeneousSubcoalgebraBasis R ι n
    ⟨∑ t, Finsupp.single (I t, J t) 1, by simp⟩

/-- A word coefficient is the homogeneous basis vector indexed by its letter-pair counts. -/
theorem wordMonomial_def (I J : Fin n → ι) :
    wordMonomial R I J = homogeneousSubcoalgebraBasis R ι n
      ⟨∑ t, Finsupp.single (I t, J t) 1, by simp⟩ := (rfl)

omit [Fintype ι] [DecidableEq ι] in
/-- Every degree-`n` matrix exponent vector is the letter-pair count of two words. -/
theorem exists_word_pair (n : ℕ)
    (m : {s : (ι × ι) →₀ ℕ // s.degree = n}) :
    ∃ I J : Fin n → ι, ∑ t, Finsupp.single (I t, J t) 1 = m.val := by
  obtain ⟨f, hf⟩ := (Finsupp.exists_sum_single_eq_iff (ι := Fin n) m.val).2
    (by simpa using m.property)
  exact ⟨fun t => (f t).1, fun t => (f t).2, hf⟩

/-- The word coefficient is the product of the indicated generic matrix entries. -/
@[simp]
theorem coe_wordMonomial (I J : Fin n → ι) :
    (wordMonomial R I J : coordinateBialgebra R ι) =
      ∏ t, coordinateBialgebraAlgEquiv R ι (X (I t, J t)) := by
  simp [wordMonomial, monomial_sum_one, ← X_pow_eq_monomial]

/-- Simultaneously permuting both words leaves their matrix coefficient unchanged. -/
@[simp]
theorem wordMonomial_comp_perm (I J : Fin n → ι) (σ : Equiv.Perm (Fin n)) :
    wordMonomial R (I ∘ σ) (J ∘ σ) = wordMonomial R I J := by
  apply Subtype.ext
  simp only [coe_wordMonomial, Function.comp_apply]
  exact Equiv.prod_comp σ (fun t => coordinateBialgebraAlgEquiv R ι (X (I t, J t)))

/-- Word coefficients have matrix-coalgebra comultiplication, with intermediate words summed. -/
theorem comul_wordMonomial (I J : Fin n → ι) :
    Coalgebra.comul (R := R) (wordMonomial R I J) =
      ∑ K : Fin n → ι, wordMonomial R I K ⊗ₜ[R] wordMonomial R K J := by
  let : Module.Free R (coordinateBialgebra R ι) :=
    Module.Free.of_equiv (coordinateBialgebraAlgEquiv R ι).toLinearEquiv
  apply TensorProduct.map_injective_of_flat_flat
    (homogeneousSubcoalgebra R ι n).toSubmodule.subtype
    (homogeneousSubcoalgebra R ι n).toSubmodule.subtype
    Subtype.val_injective Subtype.val_injective
  simp only [Subcoalgebra.comul_apply, Subcoalgebra.map_subtype_comulLinearMap,
    map_sum, TensorProduct.map_tmul, Submodule.subtype_apply, coe_wordMonomial]
  rw [← Bialgebra.comulAlgHom_apply, map_prod]
  simp only [Bialgebra.comulAlgHom_apply, coordinateBialgebra_comul_X]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro K _
  calc
    _ = ∏ t, Algebra.TensorProduct.includeLeft
          (R := R) (S := R) (B := coordinateBialgebra R ι)
          (coordinateBialgebraAlgEquiv R ι (X (I t, K t))) *
        Algebra.TensorProduct.includeRight (R := R) (A := coordinateBialgebra R ι)
          (coordinateBialgebraAlgEquiv R ι (X (K t, J t))) := by simp
    _ = _ := by
      rw [Finset.prod_mul_distrib,
        ← map_prod (Algebra.TensorProduct.includeLeft (R := R) (S := R)),
        ← map_prod (Algebra.TensorProduct.includeRight (R := R))]
      simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

-- Use this as an explicit rewrite: simp first applies the generic subcoalgebra counit rule.
/-- The counit of a word coefficient is the Kronecker delta of the two words. -/
theorem counit_wordMonomial (I J : Fin n → ι) :
    Coalgebra.counit (R := R) (wordMonomial R I J) = if I = J then 1 else 0 := by
  let : Module.Free R (coordinateBialgebra R ι) :=
    Module.Free.of_equiv (coordinateBialgebraAlgEquiv R ι).toLinearEquiv
  simp only [Subcoalgebra.counit_apply, coe_wordMonomial]
  rw [← Bialgebra.counitAlgHom_apply, map_prod]
  simp only [Bialgebra.counitAlgHom_apply, coordinateBialgebra_counit_X,
    Fintype.prod_boole, ← funext_iff]

end WordMonomials

end TauCeti.MatrixMonoid
