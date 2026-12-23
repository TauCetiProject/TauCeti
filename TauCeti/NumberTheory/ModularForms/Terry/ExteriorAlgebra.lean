/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.Analysis.ODE.Complex.LinearSystem

/-!
# Exterior algebra in canonical subset coordinates

This file gives the finite-dimensional algebra underlying exterior powers of a monic covariant
jet equation.  Coordinates are indexed by `r`-subsets, not by an arbitrarily chosen enumeration.
Consequently the coordinate weight, alternating replacement signs, minors, and repeated-index
zero terms are visible in the statements.

The induced systems, actual Serre jets, and analytic adapters are built in the companion modules.
-/

public noncomputable section

open Finset Matrix
open scoped BigOperators

/-- Leibniz's rule for a finite product, with each differentiated factor displayed separately. -/
public theorem Derivation.leibniz_finset_prod [CommRing R] [DecidableEq ι]
    (D : Derivation ℤ R R)
    (f : ι → R) (S : Finset ι) :
    D (∏ i ∈ S, f i) = ∑ j ∈ S, D (f j) * ∏ i ∈ S.erase j, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [prod_insert ha, D.leibniz, ih, sum_insert ha, erase_insert ha]
      simp only [smul_eq_mul]
      rw [mul_sum]
      conv_lhs => rw [add_comm]
      apply congrArg₂ (fun x y : R ↦ x + y)
      · exact mul_comm _ _
      · apply sum_congr rfl
        intro j hj
        have haj : a ≠ j := fun h ↦ ha (h ▸ hj)
        rw [erase_insert_of_ne haj, prod_insert]
        · ring
        · exact fun h ↦ ha (erase_subset _ _ h)

/-- A derivation of a determinant is the sum of determinants obtained by differentiating one
column.  This is the algebraic step used for minors of actual solution matrices. -/
public theorem Derivation.det [CommRing R] [Fintype ι] [DecidableEq ι]
    (D : Derivation ℤ R R) (M : Matrix ι ι R) :
    D M.det = ∑ j, (M.updateCol j fun i ↦ D (M i j)).det := by
  rw [Matrix.det_apply', map_sum]
  simp_rw [D.leibniz, Derivation.leibniz_finset_prod D]
  simp only [Derivation.map_intCast, smul_eq_mul, mul_zero, add_zero, mul_sum]
  simp_rw [Matrix.det_apply']
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro σ _
  congr 1
  let f : ι → R := fun i ↦ M (σ i) i
  have hfun :
      (fun i ↦ (M.updateCol j fun k ↦ D (M k j)) (σ i) i) =
        Function.update f j (D (M (σ j) j)) := by
    funext i
    by_cases h : i = j
    · subst i
      simp [f]
    · simp [h, f]
  rw [hfun, Finset.prod_update_of_mem (mem_univ j)]
  simp [f, Finset.sdiff_singleton_eq_erase]

/-- Row form of the determinant Leibniz rule.  It is the convenient orientation for a
first-order system acting on the row coordinates of a solution matrix. -/
public theorem Derivation.det_updateRow [CommRing R] [Fintype ι] [DecidableEq ι]
    (D : Derivation ℤ R R) (M : Matrix ι ι R) :
    D M.det = ∑ i, (M.updateRow i fun j ↦ D (M i j)).det := by
  rw [← Matrix.det_transpose M, Derivation.det]
  apply sum_congr rfl
  intro i _
  rw [Matrix.updateCol_transpose, Matrix.det_transpose]
  simp only [Matrix.transpose_apply]

namespace TauCeti

/-- The first variation of a determinant can equivalently be expanded by replacing every row or
every column. -/
public theorem sum_det_updateRow_eq_sum_det_updateCol [CommRing R]
    [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι R) :
    (∑ i, (P.updateRow i (Q i)).det) =
      ∑ j, (P.updateCol j (fun i => Q i j)).det := by
  let V : Matrix ι ι (Polynomial R) := fun i j => Polynomial.C (P i j) +
    Polynomial.X * Polynomial.C (Q i j)
  have hrow := Derivation.det_updateRow (Polynomial.derivative'.restrictScalars ℤ) V
  have hcol := Derivation.det (Polynomial.derivative'.restrictScalars ℤ) V
  have h := hrow.symm.trans hcol
  apply_fun Polynomial.evalRingHom (0 : R) at h
  calc
    _ = ∑ i, Polynomial.eval 0
        ((V.updateRow i fun j => Polynomial.C (Q i j)).det) := by
      apply sum_congr rfl
      intro i _
      have heval : Polynomial.eval 0
          ((V.updateRow i fun j => Polynomial.C (Q i j)).det) =
          (P.updateRow i (Q i)).det := by
        change (Polynomial.evalRingHom (0 : R))
            ((V.updateRow i fun j => Polynomial.C (Q i j)).det) = _
        rw [RingHom.map_det]
        congr 1
        ext a b
        rw [RingHom.mapMatrix_apply, Matrix.map_apply]
        by_cases hai : a = i
        · subst a
          rw [Matrix.updateRow_self, Matrix.updateRow_self]
          simp
        · rw [Matrix.updateRow_ne hai, Matrix.updateRow_ne hai]
          simp [V]
      exact heval.symm
    _ = ∑ j, Polynomial.eval 0
        ((V.updateCol j fun i => Polynomial.C (Q i j)).det) := by simpa [V] using h
    _ = _ := by
      apply sum_congr rfl
      intro j _
      have heval : Polynomial.eval 0
          ((V.updateCol j fun i => Polynomial.C (Q i j)).det) =
          (P.updateCol j fun i => Q i j).det := by
        change (Polynomial.evalRingHom (0 : R))
            ((V.updateCol j fun i => Polynomial.C (Q i j)).det) = _
        rw [RingHom.map_det]
        congr 1
        ext a b
        by_cases hbj : b = j <;> simp [V, Matrix.updateCol, hbj]
      exact heval

/-- Expanding a finite sum in one determinant row. -/
public theorem det_updateRow_finset_sum [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (i : ι) (S : Finset α) (u : α → ι → R) :
    (M.updateRow i fun j ↦ ∑ a ∈ S, u a j).det =
      ∑ a ∈ S, (M.updateRow i (u a)).det := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have hzero : (fun j : ι ↦ ∑ a ∈ (∅ : Finset α), u a j) = 0 := by
        funext _j
        simp
      rw [hzero, sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero i (by simp)
  | @insert a S ha ih =>
      have hrow : (fun j ↦ ∑ b ∈ insert a S, u b j) =
          u a + fun j ↦ ∑ b ∈ S, u b j := by
        funext j
        simp [ha]
      rw [hrow, Matrix.det_updateRow_add, sum_insert ha, ih]

/-- Multilinearity in one row, with scalar coefficients pulled outside each determinant. -/
public theorem det_updateRow_fintype_sum_smul [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype α] (M : Matrix ι ι R) (i : ι)
    (c : α → R) (u : α → ι → R) :
    (M.updateRow i fun j ↦ ∑ a, c a * u a j).det =
      ∑ a, c a * (M.updateRow i (u a)).det := by
  classical
  have hrow : (fun j ↦ ∑ a, c a * u a j) =
      fun j ↦ ∑ a ∈ univ, (c a • u a) j := by
    funext j
    simp [smul_eq_mul]
  rw [hrow, det_updateRow_finset_sum]
  apply sum_congr rfl
  intro a _
  rw [Matrix.det_updateRow_smul]

/-- In the determinant expansion of a rectangular product, a noninjective choice of intermediate
indices cancels by the transposition exchanging two equal fibers. -/
theorem det_mul_rectangular_aux [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ R) (B : Matrix κ ι R)
    {p : ι → κ} (hp : ¬Function.Injective p) :
    (∑ σ : Equiv.Perm ι,
      Equiv.Perm.sign σ * ∏ i, A (σ i) (p i) * B (p i) i) = 0 := by
  obtain ⟨i, j, hpij, hij⟩ : ∃ i j, p i = p j ∧ i ≠ j := by
    rw [Function.Injective] at hp
    push Not at hp
    exact hp
  exact
    Finset.sum_involution (fun σ _ ↦ σ * Equiv.swap i j)
      (fun σ _ ↦ by
        have hprod : (∏ x, A (σ x) (p x)) =
            ∏ x, A ((σ * Equiv.swap i j) x) (p x) :=
          Fintype.prod_equiv (Equiv.swap i j) _ _ (by simp [Equiv.apply_swap_eq_self hpij])
        simp [hprod, Equiv.Perm.sign_swap hij, -Equiv.Perm.sign_swap', prod_mul_distrib])
      (fun σ _ _ ↦ by
        intro hfixed
        have hi := congrArg (fun τ : Equiv.Perm ι ↦ τ i) hfixed
        have hji : j = i := by simpa [Equiv.Perm.mul_apply, hij] using hi
        exact hij hji.symm)
      (fun _ _ ↦ mem_univ _) (fun σ _ ↦ by simp [mul_assoc])

/-- Determinant of a rectangular product, expanded only over injective intermediate-index maps. -/
public theorem det_mul_rectangular_injective [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).det = ∑ p : ι → κ with Function.Injective p,
      ∑ σ : Equiv.Perm ι,
        Equiv.Perm.sign σ * ∏ i, A (σ i) (p i) * B (p i) i := by
  calc
    (A * B).det = ∑ p : ι → κ, ∑ σ : Equiv.Perm ι,
        Equiv.Perm.sign σ * ∏ i, A (σ i) (p i) * B (p i) i := by
      simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, mul_sum,
        Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = _ := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_).symm
      apply det_mul_rectangular_aux A B
      simpa only [mem_filter, mem_univ, true_and] using hp

/-- Replace a filtered sum over injective functions by a sum over bundled embeddings. -/
public theorem sum_injective_eq_sum_embedding [AddCommMonoid R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : (ι → κ) → R) :
    (∑ p : ι → κ with Function.Injective p, f p) =
      ∑ p : ι ↪ κ, f p := by
  refine Finset.sum_bij (fun p hp ↦ ⟨p, (mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
  · simp
  · intro p hp q hq hpq
    exact congrArg Function.Embedding.toFun hpq
  · intro p _
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, p.injective⟩, rfl⟩
  · simp

/-- The alternating inner sum belonging to one injective intermediate map is a minor times the
remaining row product. -/
public theorem rectangular_injective_summand [CommRing R]
    (A : Matrix (Fin r) (Fin s) R) (B : Matrix (Fin s) (Fin r) R)
    (p : Fin r ↪ Fin s) :
    (∑ σ : Equiv.Perm (Fin r),
      (Equiv.Perm.sign σ : R) * ∏ i, A (σ i) (p i) * B (p i) i) =
      (A.submatrix id p).det * ∏ i, B (p i) i := by
  rw [Matrix.det_apply', Finset.sum_mul]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.submatrix_apply, id_eq, prod_mul_distrib]
  ring

/-- The native coordinate type for the `r`th exterior power of an `s`-dimensional system. -/
abbrev ExteriorIndex (s r : ℕ) := {I : Finset (Fin s) // I.card = r}

/-- The unique coordinate of the zeroth exterior power. -/
@[expose] public def ExteriorIndex.empty (s : ℕ) : ExteriorIndex s 0 := ⟨∅, card_empty⟩

/-- The unique coordinate of the top exterior power. -/
@[expose] public def ExteriorIndex.full (s : ℕ) : ExteriorIndex s s := ⟨univ, card_fin s⟩

theorem ExteriorIndex.eq_empty (I : ExteriorIndex s 0) : I = ExteriorIndex.empty s := by
  apply Subtype.ext
  exact card_eq_zero.mp I.property

theorem ExteriorIndex.eq_full (I : ExteriorIndex s s) : I = ExteriorIndex.full s := by
  apply Subtype.ext
  exact eq_univ_of_card I.val (by simpa using I.property)

/-- In ambient rank zero, the only possible exterior rank is zero. -/
public theorem exteriorRank_eq_zero_of_ambient_zero (I : ExteriorIndex 0 r) : r = 0 := by
  rw [← I.property]
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun i _ ↦ Fin.elim0 i)

/-- Sum of the jet indices in an exterior coordinate, coerced to an integer. -/
@[expose] public def exteriorIndexSum (I : ExteriorIndex s r) : ℤ :=
  ∑ i ∈ I.val, (i.val : ℤ)

/-- The weight `r k + 2 ∑ i∈I, i` of the covariant-jet exterior coordinate `I`. -/
@[expose] public def exteriorCoordinateWeight (k : ℤ) (I : ExteriorIndex s r) : ℤ :=
  (r : ℤ) * k + 2 * exteriorIndexSum I

@[simp]
theorem exteriorCoordinateWeight_empty (k : ℤ) :
    exteriorCoordinateWeight k (ExteriorIndex.empty s) = 0 := by
  simp [exteriorCoordinateWeight, exteriorIndexSum, ExteriorIndex.empty]

/-- Increasing enumeration of an exterior coordinate. -/
@[expose] public def ExteriorIndex.orderEmb (I : ExteriorIndex s r) : Fin r ↪o Fin s :=
  I.val.orderEmbOfFin I.property

@[simp]
theorem ExteriorIndex.orderEmb_full :
    (ExteriorIndex.full s).orderEmb = OrderEmbedding.id (Fin s) := by
  unfold ExteriorIndex.orderEmb ExteriorIndex.full
  exact (Finset.orderEmbOfFin_unique' (card_fin s) (fun _ ↦ mem_univ _)).symm

/-- Every value of the increasing enumeration belongs to its exterior index. -/
@[simp]
public theorem ExteriorIndex.orderEmb_mem (I : ExteriorIndex s r) (p : Fin r) :
    I.orderEmb p ∈ I.val := by
  unfold ExteriorIndex.orderEmb
  exact Finset.orderEmbOfFin_mem I.val I.property p

private theorem ExteriorIndex.exists_orderEmb_eq (I : ExteriorIndex s r)
    (j : Fin s) (hj : j ∈ I.val) : ∃ p, I.orderEmb p = j := by
  have hjrange : j ∈ Set.range I.orderEmb := by
    rw [ExteriorIndex.orderEmb, Finset.range_orderEmbOfFin]
    exact hj
  exact hjrange

private noncomputable def exteriorIncidenceEquiv (s r : ℕ) :
    (Σ _I : ExteriorIndex s r, Fin r) ≃
      (Σ j : Fin s, {I : ExteriorIndex s r // j ∈ I.val}) :=
  Equiv.ofBijective
    (fun x ↦ ⟨x.1.orderEmb x.2, ⟨x.1, x.1.orderEmb_mem x.2⟩⟩)
    ⟨by
      rintro ⟨I, p⟩ ⟨J, q⟩ h
      have _hIJ : I = J := congrArg (fun z ↦ z.2.val) h
      subst J
      have hpq : I.orderEmb p = I.orderEmb q := congrArg Sigma.fst h
      have : p = q := I.orderEmb.injective hpq
      subst q
      rfl,
    by
      rintro ⟨j, ⟨I, hj⟩⟩
      obtain ⟨p, rfl⟩ := I.exists_orderEmb_eq j hj
      exact ⟨⟨I, p⟩, rfl⟩⟩

private def exteriorContainingEquiv (j : Fin s) :
    {I : ExteriorIndex s r // j ∈ I.val} ≃
      ↥((Finset.univ.powersetCard r).filter ({j} ⊆ ·)) where
  toFun I := ⟨I.val.val, by simp [I.val.property, I.property]⟩
  invFun I :=
    ⟨⟨I.val, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp I.property).1).2⟩,
      by simpa using (Finset.mem_filter.mp I.property).2⟩
  left_inv _ := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv _ := by apply Subtype.ext; rfl

private theorem card_exteriorContaining (j : Fin s) (hr : 0 < r) :
    Fintype.card {I : ExteriorIndex s r // j ∈ I.val} =
      Nat.choose (s - 1) (r - 1) := by
  rw [Fintype.card_congr (exteriorContainingEquiv j), Fintype.card_coe]
  simpa using Finset.card_filter_powersetCard_subset ({j} : Finset (Fin s))
    Finset.univ r (by simp)
      (by simpa only [Finset.card_singleton] using (show 1 ≤ r by omega))

/-- The exterior coordinate given by the range of an arbitrary embedding. -/
@[expose] public def exteriorIndexOfEmbedding (p : Fin r ↪ Fin s) : ExteriorIndex s r :=
  ⟨univ.map p, by simp⟩

@[simp]
theorem exteriorIndexOfEmbedding_val (p : Fin r ↪ Fin s) :
    (exteriorIndexOfEmbedding p).val = univ.map p := by
  simp [exteriorIndexOfEmbedding]

/-- Every ordered embedding is the canonical increasing enumeration of its range followed by a
unique permutation.  This is the normalization needed to group determinant expansions by
exterior coordinates. -/
public theorem existsUnique_exteriorEmbeddingPerm (p : Fin r ↪ Fin s) :
    ∃! σ : Equiv.Perm (Fin r),
      p = (exteriorIndexOfEmbedding p).orderEmb ∘ σ := by
  let I := exteriorIndexOfEmbedding p
  let σfun : Fin r → Fin r := fun i ↦
    (I.val.orderIsoOfFin I.property).symm ⟨p i, by
      simp [I, exteriorIndexOfEmbedding]⟩
  have hσfun (i : Fin r) : I.orderEmb (σfun i) = p i := by
    change ↑(I.val.orderIsoOfFin I.property ((I.val.orderIsoOfFin I.property).symm ⟨p i, _⟩)) = p i
    rw [OrderIso.apply_symm_apply]
  have hσinj : Function.Injective σfun := by
    intro i j hij
    apply p.injective
    rw [← hσfun i, ← hσfun j, hij]
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective σfun
    ⟨hσinj, Finite.injective_iff_surjective.mp hσinj⟩
  refine ⟨σ, ?_, ?_⟩
  · funext i
    exact (hσfun i).symm
  · intro τ hτ
    apply Equiv.ext
    intro i
    apply I.orderEmb.injective
    exact (congrFun hτ i).symm.trans (hσfun i).symm

/-- The unique permutation normalizing an embedding to the increasing enumeration of its range. -/
@[expose] public noncomputable def exteriorEmbeddingPerm (p : Fin r ↪ Fin s) :
    Equiv.Perm (Fin r) :=
  (existsUnique_exteriorEmbeddingPerm p).exists.choose

/-- Every embedding is its sorted exterior-index embedding followed by its normalizing
permutation. -/
public theorem exteriorEmbedding_eq_orderEmb_comp_perm (p : Fin r ↪ Fin s) :
    p = (exteriorIndexOfEmbedding p).orderEmb ∘ exteriorEmbeddingPerm p :=
  (existsUnique_exteriorEmbeddingPerm p).exists.choose_spec

/-- The normalizing permutation is unique. -/
public theorem exteriorEmbeddingPerm_eq_of_normalizes (p : Fin r ↪ Fin s)
    (σ : Equiv.Perm (Fin r))
    (hσ : p = (exteriorIndexOfEmbedding p).orderEmb ∘ σ) :
    exteriorEmbeddingPerm p = σ :=
  (existsUnique_exteriorEmbeddingPerm p).unique
    (exteriorEmbedding_eq_orderEmb_comp_perm p) hσ

/-- Reorder the canonical enumeration of an exterior coordinate by a permutation. -/
@[expose] public def exteriorEmbeddingOfIndexPerm (I : ExteriorIndex s r)
    (σ : Equiv.Perm (Fin r)) : Fin r ↪ Fin s where
  toFun := I.orderEmb ∘ σ
  inj' := I.orderEmb.injective.comp σ.injective

@[simp]
theorem exteriorEmbeddingOfIndexPerm_apply (I : ExteriorIndex s r)
    (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    exteriorEmbeddingOfIndexPerm I σ i = I.orderEmb (σ i) := by
  simp [exteriorEmbeddingOfIndexPerm]

/-- Recovering an exterior index from an index followed by a permutation returns that index. -/
@[simp]
public theorem exteriorIndexOfEmbedding_ofIndexPerm (I : ExteriorIndex s r)
    (σ : Equiv.Perm (Fin r)) :
    exteriorIndexOfEmbedding (exteriorEmbeddingOfIndexPerm I σ) = I := by
  apply Subtype.ext
  ext x
  simp only [exteriorIndexOfEmbedding, exteriorEmbeddingOfIndexPerm, Function.comp_def,
    mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact I.orderEmb_mem (σ a)
  · intro hx
    have hxrange : x ∈ Set.range I.orderEmb := by
      rw [ExteriorIndex.orderEmb, Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨b, rfl⟩ := hxrange
    obtain ⟨a, rfl⟩ := σ.surjective b
    exact ⟨a, rfl⟩

/-- The normalizing permutation of an index followed by a permutation is that permutation. -/
@[simp]
public theorem exteriorEmbeddingPerm_ofIndexPerm (I : ExteriorIndex s r)
    (σ : Equiv.Perm (Fin r)) :
    exteriorEmbeddingPerm (exteriorEmbeddingOfIndexPerm I σ) = σ := by
  apply exteriorEmbeddingPerm_eq_of_normalizes
  rw [exteriorIndexOfEmbedding_ofIndexPerm]
  rfl

/-- Embeddings `Fin r ↪ Fin s` are exactly canonical `r`-subsets together with a permutation
of their increasing enumeration. -/
@[expose] public noncomputable def exteriorEmbeddingEquiv :
    (Fin r ↪ Fin s) ≃ ExteriorIndex s r × Equiv.Perm (Fin r) where
  toFun p := (exteriorIndexOfEmbedding p, exteriorEmbeddingPerm p)
  invFun q := exteriorEmbeddingOfIndexPerm q.1 q.2
  left_inv p := by
    apply Function.Embedding.ext
    intro i
    exact congrFun (exteriorEmbedding_eq_orderEmb_comp_perm p).symm i
  right_inv q := by
    apply Prod.ext
    · exact exteriorIndexOfEmbedding_ofIndexPerm q.1 q.2
    · exact exteriorEmbeddingPerm_ofIndexPerm q.1 q.2

/-- Cauchy--Binet for a product with `r` rows and columns, indexed by canonical `r`-subsets of
the intermediate `s` coordinates. -/
public theorem det_mul_rectangular_exterior [CommRing R]
    (A : Matrix (Fin r) (Fin s) R) (B : Matrix (Fin s) (Fin r) R) :
    (A * B).det = ∑ I : ExteriorIndex s r,
      (A.submatrix id I.orderEmb).det * (B.submatrix I.orderEmb id).det := by
  rw [det_mul_rectangular_injective]
  rw [sum_injective_eq_sum_embedding]
  simp_rw [rectangular_injective_summand]
  let f : (Fin r ↪ Fin s) → R := fun p ↦
    (A.submatrix id p).det * ∏ i, B (p i) i
  change (∑ p, f p) = _
  calc
    (∑ p, f p) = ∑ q : ExteriorIndex s r × Equiv.Perm (Fin r),
        f (exteriorEmbeddingOfIndexPerm q.1 q.2) := by
      apply Fintype.sum_equiv exteriorEmbeddingEquiv
      intro p
      change f p = f ((exteriorEmbeddingEquiv (s := s) (r := r)).symm
        (exteriorEmbeddingEquiv p))
      exact congrArg f ((exteriorEmbeddingEquiv (s := s) (r := r)).symm_apply_apply p).symm
    _ = ∑ I : ExteriorIndex s r, ∑ τ : Equiv.Perm (Fin r),
        f (exteriorEmbeddingOfIndexPerm I τ) := by
      rw [Fintype.sum_prod_type]
    _ = _ := by
      apply sum_congr rfl
      intro I _
      calc
        (∑ τ, f (exteriorEmbeddingOfIndexPerm I τ)) =
            ∑ τ, (A.submatrix id I.orderEmb).det *
              (Equiv.Perm.sign τ : R) * ∏ i, B (I.orderEmb (τ i)) i := by
          apply sum_congr rfl
          intro τ _
          have hmatrix :
              A.submatrix id (exteriorEmbeddingOfIndexPerm I τ) =
                (A.submatrix id I.orderEmb).submatrix id τ := by
            ext i j
            rfl
          rw [show f (exteriorEmbeddingOfIndexPerm I τ) =
              (A.submatrix id (exteriorEmbeddingOfIndexPerm I τ)).det *
                ∏ i, B (I.orderEmb (τ i)) i by rfl]
          rw [hmatrix, Matrix.det_permute']
          ring
        _ = (A.submatrix id I.orderEmb).det *
            ∑ τ, (Equiv.Perm.sign τ : R) * ∏ i, B (I.orderEmb (τ i)) i := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro τ _
          ring
        _ = _ := by
          have hB : (B.submatrix I.orderEmb id).det =
              ∑ τ, (Equiv.Perm.sign τ : R) * ∏ i, B (I.orderEmb (τ i)) i := by
            rw [Matrix.det_apply']
            simp only [Matrix.submatrix_apply, id_eq]
          rw [hB]

/-- The minor with row coordinate `I` and column coordinate `J`. -/
@[expose] public def exteriorMinor [CommRing R] (M : Matrix (Fin s) (Fin t) R)
    (I : ExteriorIndex s r) (J : ExteriorIndex t r) : R :=
  (M.submatrix I.orderEmb J.orderEmb).det

/-- The matrix of all `r`-minors, in the canonical increasing subset coordinates. -/
@[expose] public def exteriorMatrix [CommRing R] (r : ℕ) (M : Matrix (Fin s) (Fin t) R) :
    Matrix (ExteriorIndex s r) (ExteriorIndex t r) R :=
  fun I J ↦ exteriorMinor M I J

private theorem exteriorMinor_transvection_of_not_mem [CommRing R]
    (i j : Fin s) (c : R) (I J : ExteriorIndex s r) (hi : i ∉ I.val) :
    exteriorMinor (Matrix.transvection i j c) I J = exteriorMinor 1 I J := by
  unfold exteriorMinor
  congr 1
  ext a b
  have hai : I.orderEmb a ≠ i := by
    intro h
    exact hi (h ▸ I.orderEmb_mem a)
  change (1 + Matrix.single i j c) (I.orderEmb a) (J.orderEmb b) =
    (1 : Matrix (Fin s) (Fin s) R) (I.orderEmb a) (J.orderEmb b)
  simp [Ne.symm hai]

private theorem exteriorMinor_transvection_of_mem_mem [CommRing R]
    (i j : Fin s) (hij : i ≠ j) (c : R) (I J : ExteriorIndex s r)
    (hiI : i ∈ I.val) (hiJ : i ∈ J.val) :
    exteriorMinor (Matrix.transvection i j c) I J = exteriorMinor 1 I J := by
  obtain ⟨p, hp⟩ := I.exists_orderEmb_eq i hiI
  obtain ⟨q, hq⟩ := J.exists_orderEmb_eq i hiJ
  let B : Matrix (Fin r) (Fin r) R := (1 : Matrix (Fin s) (Fin s) R).submatrix
    I.orderEmb J.orderEmb
  let u : Fin r → R := fun b ↦ (1 : Matrix (Fin s) (Fin s) R) j (J.orderEmb b)
  have hmatrix :
      (Matrix.transvection i j c).submatrix I.orderEmb J.orderEmb =
        B.updateRow p (B p + c • u) := by
    ext a b
    by_cases hap : a = p
    · subst a
      simp [B, u, Matrix.transvection, Matrix.single_apply, hp, Matrix.one_apply]
    · have hai : I.orderEmb a ≠ i := by
        intro h
        apply hap
        apply I.orderEmb.injective
        exact h.trans hp.symm
      rw [Matrix.updateRow_ne hap]
      change (1 + Matrix.single i j c) (I.orderEmb a) (J.orderEmb b) =
        (1 : Matrix (Fin s) (Fin s) R) (I.orderEmb a) (J.orderEmb b)
      simp [Ne.symm hai]
  unfold exteriorMinor
  rw [hmatrix, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
    Matrix.det_updateRow_smul]
  have hzero : (B.updateRow p u).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero q
    intro a
    by_cases hap : a = p
    · subst a
      rw [Matrix.updateRow_self]
      change (1 : Matrix (Fin s) (Fin s) R) j (J.orderEmb q) = 0
      rw [hq]
      simp [Ne.symm hij]
    · have hai : I.orderEmb a ≠ i := by
        intro h
        apply hap
        apply I.orderEmb.injective
        exact h.trans hp.symm
      simp [B, Matrix.updateRow_ne hap, hq, hai]
  rw [hzero, mul_zero, add_zero]

/-- Exterior minors send the identity matrix to the identity matrix. -/
@[simp]
public theorem exteriorMatrix_one [CommRing R] :
    exteriorMatrix r (1 : Matrix (Fin s) (Fin s) R) = 1 := by
  ext I J
  by_cases hIJ : I = J
  · subst J
    unfold exteriorMatrix exteriorMinor
    rw [Matrix.submatrix_one I.orderEmb I.orderEmb.injective, Matrix.det_one]
    exact (Matrix.one_apply_eq I).symm
  · have hnsub : ¬I.val ⊆ J.val := by
      intro hsub
      apply hIJ
      apply Subtype.ext
      exact eq_of_subset_of_card_le hsub (by rw [I.property, J.property])
    obtain ⟨x, hxI, hxJ⟩ := not_subset.mp hnsub
    have hxrange : x ∈ Set.range I.orderEmb := by
      rw [ExteriorIndex.orderEmb, Finset.range_orderEmbOfFin]
      exact hxI
    obtain ⟨i, hi⟩ := hxrange
    rw [show exteriorMatrix r (1 : Matrix (Fin s) (Fin s) R) I J = 0 by
      unfold exteriorMatrix exteriorMinor
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      simp only [Matrix.submatrix_apply]
      rw [Matrix.one_apply_ne]
      intro hij
      apply hxJ
      rw [← hi, hij]
      exact J.orderEmb_mem j]
    exact (Matrix.one_apply_ne hIJ).symm

/-- A transvection acts with determinant one on every exterior power. -/
public theorem det_exteriorMatrix_transvection [CommRing R]
    (i j : Fin s) (hij : i ≠ j) (c : R) :
    (exteriorMatrix r (Matrix.transvection i j c)).det = 1 := by
  classical
  let p : ExteriorIndex s r → Prop := fun I ↦ i ∈ I.val
  have htri : ∀ I, ¬p I → ∀ J, p J →
      exteriorMatrix r (Matrix.transvection i j c) I J = 0 := by
    intro I hi J hj
    change exteriorMinor (Matrix.transvection i j c) I J = 0
    rw [exteriorMinor_transvection_of_not_mem i j c I J hi]
    change exteriorMatrix r (1 : Matrix (Fin s) (Fin s) R) I J = 0
    rw [exteriorMatrix_one, Matrix.one_apply_ne]
    intro hIJ
    apply hi
    exact hIJ ▸ hj
  rw [Matrix.twoBlockTriangular_det _ p htri]
  have hpos : Matrix.toBlock (exteriorMatrix r (Matrix.transvection i j c)) p p = 1 := by
    ext I J
    rw [Matrix.toBlock_apply]
    change exteriorMinor (Matrix.transvection i j c) I.val J.val = _
    rw [exteriorMinor_transvection_of_mem_mem i j hij c I.val J.val I.property J.property]
    change exteriorMatrix r (1 : Matrix (Fin s) (Fin s) R) I.val J.val = _
    rw [exteriorMatrix_one]
    simp only [Matrix.one_apply]
    exact if_congr (Subtype.ext_iff.symm) rfl rfl
  have hneg : Matrix.toBlock (exteriorMatrix r (Matrix.transvection i j c))
      (¬p ·) (¬p ·) = 1 := by
    ext I J
    rw [Matrix.toBlock_apply]
    change exteriorMinor (Matrix.transvection i j c) I.val J.val = _
    rw [exteriorMinor_transvection_of_not_mem i j c I.val J.val I.property]
    change exteriorMatrix r (1 : Matrix (Fin s) (Fin s) R) I.val J.val = _
    rw [exteriorMatrix_one]
    simp only [Matrix.one_apply]
    exact if_congr (Subtype.ext_iff.symm) rfl rfl
  rw [hpos, hneg, Matrix.det_one, Matrix.det_one, mul_one]

/-- Exterior minors of a diagonal matrix are diagonal, with one product for each subset. -/
public theorem exteriorMatrix_diagonal [CommRing R] (d : Fin s → R) :
    exteriorMatrix r (diagonal d) =
      diagonal (fun I : ExteriorIndex s r ↦ ∏ i, d (I.orderEmb i)) := by
  ext I J
  by_cases hIJ : I = J
  · subst J
    unfold exteriorMatrix exteriorMinor
    rw [Matrix.submatrix_diagonal d I.orderEmb I.orderEmb.injective, Matrix.det_diagonal]
    exact (Matrix.diagonal_apply_eq
      (fun K : ExteriorIndex s r ↦ ∏ i, d (K.orderEmb i)) I).symm
  · have hnsub : ¬I.val ⊆ J.val := by
      intro hsub
      apply hIJ
      apply Subtype.ext
      exact eq_of_subset_of_card_le hsub (by rw [I.property, J.property])
    obtain ⟨x, hxI, hxJ⟩ := not_subset.mp hnsub
    have hxrange : x ∈ Set.range I.orderEmb := by
      rw [ExteriorIndex.orderEmb, Finset.range_orderEmbOfFin]
      exact hxI
    obtain ⟨i, hi⟩ := hxrange
    rw [show exteriorMatrix r (diagonal d) I J = 0 by
      unfold exteriorMatrix exteriorMinor
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      simp only [Matrix.submatrix_apply]
      rw [Matrix.diagonal_apply_ne]
      intro hij
      apply hxJ
      rw [← hi, hij]
      exact J.orderEmb_mem j]
    exact (Matrix.diagonal_apply_ne _ hIJ).symm

private theorem prod_exteriorDiagonalEntries [CommMonoid R]
    (d : Fin s → R) (hr : 0 < r) :
    (∏ I : ExteriorIndex s r, ∏ p : Fin r, d (I.orderEmb p)) =
      (∏ j : Fin s, d j) ^ Nat.choose (s - 1) (r - 1) := by
  calc
    _ = ∏ x : Σ _I : ExteriorIndex s r, Fin r, d (x.1.orderEmb x.2) := by
      rw [Fintype.prod_sigma]
    _ = ∏ x : Σ j : Fin s, {I : ExteriorIndex s r // j ∈ I.val}, d x.1 := by
      apply Fintype.prod_equiv (exteriorIncidenceEquiv s r)
      intro x
      rfl
    _ = ∏ j : Fin s, ∏ _I : {I : ExteriorIndex s r // j ∈ I.val}, d j := by
      rw [Fintype.prod_sigma]
    _ = ∏ j : Fin s, d j ^ Nat.choose (s - 1) (r - 1) := by
      congr 1
      funext j
      rw [Finset.prod_const, Finset.card_univ, card_exteriorContaining j hr]
    _ = (∏ j : Fin s, d j) ^ Nat.choose (s - 1) (r - 1) := by
      rw [Finset.prod_pow]

/-- On a diagonal matrix, the determinant of the `r`th exterior matrix has the expected
binomial exponent. -/
public theorem det_exteriorMatrix_diagonal [CommRing R] (d : Fin s → R) (hr : 0 < r) :
    (exteriorMatrix r (diagonal d)).det =
      (diagonal d).det ^ Nat.choose (s - 1) (r - 1) := by
  rw [exteriorMatrix_diagonal, Matrix.det_diagonal, Matrix.det_diagonal,
    prod_exteriorDiagonalEntries d hr]

/-- Cauchy--Binet in exterior coordinates: each minor of a product is the contraction of the
corresponding row and column minors. -/
public theorem exteriorMatrix_mul_apply [CommRing R]
    (M : Matrix (Fin s) (Fin t) R) (N : Matrix (Fin t) (Fin u) R)
    (I : ExteriorIndex s r) (K : ExteriorIndex u r) :
    exteriorMatrix r (M * N) I K =
      ∑ J : ExteriorIndex t r, exteriorMatrix r M I J * exteriorMatrix r N J K := by
  unfold exteriorMatrix exteriorMinor
  rw [show (M * N).submatrix I.orderEmb K.orderEmb =
      (M.submatrix I.orderEmb id) * (N.submatrix id K.orderEmb) by
    ext i k
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq]]
  exact det_mul_rectangular_exterior _ _

/-- The matrix of exterior minors is multiplicative. -/
public theorem exteriorMatrix_mul [CommRing R]
    (M : Matrix (Fin s) (Fin t) R) (N : Matrix (Fin t) (Fin u) R) :
    exteriorMatrix r (M * N) = exteriorMatrix r M * exteriorMatrix r N := by
  ext I K
  rw [exteriorMatrix_mul_apply, Matrix.mul_apply]

/-- Taking exterior minors commutes with transposition. -/
public theorem exteriorMatrix_transpose [CommRing R]
    (M : Matrix (Fin s) (Fin s) R) :
    exteriorMatrix r M.transpose = (exteriorMatrix r M).transpose := by
  ext I J
  change (M.transpose.submatrix I.orderEmb J.orderEmb).det =
    (M.submatrix J.orderEmb I.orderEmb).det
  rw [show M.transpose.submatrix I.orderEmb J.orderEmb =
      (M.submatrix J.orderEmb I.orderEmb).transpose by rfl]
  rw [Matrix.det_transpose]

private theorem det_exteriorMatrix_of_field [Field R] (M : Matrix (Fin s) (Fin s) R)
    (hr : 0 < r) :
    (exteriorMatrix r M).det = M.det ^ Nat.choose (s - 1) (r - 1) := by
  apply Matrix.diagonal_transvection_induction
    (fun A ↦ (exteriorMatrix r A).det = A.det ^ Nat.choose (s - 1) (r - 1)) M
  · intro d _
    exact det_exteriorMatrix_diagonal d hr
  · intro T
    change (exteriorMatrix r (Matrix.transvection T.i T.j T.c)).det =
      (Matrix.transvection T.i T.j T.c).det ^ Nat.choose (s - 1) (r - 1)
    rw [det_exteriorMatrix_transvection T.i T.j T.hij T.c]
    change 1 = T.toMatrix.det ^ Nat.choose (s - 1) (r - 1)
    rw [T.det, one_pow]
  · intro A B hA hB
    rw [exteriorMatrix_mul, Matrix.det_mul, hA, hB, Matrix.det_mul, mul_pow]

private theorem exteriorMatrix_map [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin s) (Fin t) R) :
    exteriorMatrix r (M.map f) = (exteriorMatrix r M).map f := by
  ext I J
  change ((M.map f).submatrix I.orderEmb J.orderEmb).det =
    f (M.submatrix I.orderEmb J.orderEmb).det
  rw [RingHom.map_det]
  rfl

/-- The Sylvester–Franke identity: the determinant of the `r`th exterior matrix has the standard
binomial exponent, over every commutative ring.  The identity is proved for the generic integer
matrix inside its fraction field and then specialized along ring homomorphisms. -/
public theorem det_exteriorMatrix [CommRing R] (M : Matrix (Fin s) (Fin s) R) (hr : 0 < r) :
    (exteriorMatrix r M).det = M.det ^ Nat.choose (s - 1) (r - 1) := by
  let P := MvPolynomial (Fin s × Fin s) ℤ
  let K := FractionRing P
  let X : Matrix (Fin s) (Fin s) P := Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  have hX : (exteriorMatrix r X).det = X.det ^ Nat.choose (s - 1) (r - 1) := by
    apply IsFractionRing.injective P K
    rw [map_pow, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, ← exteriorMatrix_map]
    exact det_exteriorMatrix_of_field _ hr
  let φ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun p ↦ M p.1 p.2
  have hM : X.map φ = M := by
    ext i j
    exact MvPolynomial.eval₂_X (Int.castRingHom R) (fun p ↦ M p.1 p.2) (i, j)
  rw [← hM, exteriorMatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← RingHom.map_det, hX, map_pow]

/-- Taking exterior minors is a monoid homomorphism on square matrices. -/
@[expose] public def exteriorMatrixMonoidHom [CommRing R] (r s : ℕ) :
    Matrix (Fin s) (Fin s) R →* Matrix (ExteriorIndex s r) (ExteriorIndex s r) R where
  toFun := exteriorMatrix r
  map_one' := exteriorMatrix_one
  map_mul' := exteriorMatrix_mul

/-- An invertible change of basis induces an invertible change of basis on every exterior power. -/
public theorem isUnit_exteriorMatrix [CommRing R] {M : Matrix (Fin s) (Fin s) R}
    (hM : IsUnit M) : IsUnit (exteriorMatrix r M) :=
  hM.map (exteriorMatrixMonoidHom r s)

/-- An independently supplied invertible fundamental matrix remains invertible on exterior powers,
and its determinant has the expected exponent. -/
public theorem exteriorFundamentalMatrix [CommRing R] (M : Matrix (Fin s) (Fin s) R)
    (hM : IsUnit M) (hr : 0 < r) :
    IsUnit (exteriorMatrix r M) ∧
      (exteriorMatrix r M).det = M.det ^ Nat.choose (s - 1) (r - 1) :=
  ⟨isUnit_exteriorMatrix hM, det_exteriorMatrix M hr⟩

/-- Native first-order ODE uniqueness identifies every analytic exterior-system solution with a
unique constant linear combination of the columns of an invertible fundamental matrix. -/
public theorem existsUnique_exteriorSolution_eq_fundamental_mulVec
    (U : Set ℂ) (hU : IsOpen U) (hU_conn : IsPreconnected U) (z₀ : ℂ) (hz₀ : z₀ ∈ U)
    (A : ℂ → (ExteriorIndex s r → ℂ) →L[ℂ] (ExteriorIndex s r → ℂ))
    (hA : AnalyticAt ℂ A z₀)
    (Phi : ℂ → Matrix (ExteriorIndex s r) (ExteriorIndex s r) ℂ)
    (hPhi₀ : IsUnit (Phi z₀))
    (hPhi : ∀ c z, z ∈ U →
      HasDerivAt (fun w ↦ Phi w *ᵥ c) (A z (Phi z *ᵥ c)) z)
    (u : ℂ → ExteriorIndex s r → ℂ)
    (hu : ∀ z, z ∈ U → HasDerivAt u (A z (u z)) z) :
    ∃! c, Set.EqOn u (fun z ↦ Phi z *ᵥ c) U := by
  classical
  have hdet : IsUnit (Phi z₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hPhi₀
  let c := (Phi z₀)⁻¹ *ᵥ u z₀
  have hc₀ : Phi z₀ *ᵥ c = u z₀ := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨c, ?_, ?_⟩
  · apply eqOn_of_hasDerivAt_clm_apply_add (b := fun _ ↦ 0) hU hU_conn hz₀ hA
    · exact fun z hz ↦ (hu z hz).differentiableAt.differentiableWithinAt
    · exact fun z hz ↦ (hPhi c z hz).differentiableAt.differentiableWithinAt
    · filter_upwards [hU.mem_nhds hz₀] with z hz
      simpa using hu z hz
    · filter_upwards [hU.mem_nhds hz₀] with z hz
      simpa using hPhi c z hz
    · exact hc₀.symm
  · intro d hd
    have hmul : Phi z₀ *ᵥ c = Phi z₀ *ᵥ d := hc₀.trans (hd hz₀)
    have hinv := congrArg (fun v ↦ (Phi z₀)⁻¹ *ᵥ v) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinv
    exact hinv.symm

@[simp]
theorem exteriorMinor_zero [CommRing R] (M : Matrix (Fin s) (Fin t) R)
    (I : ExteriorIndex s 0) (J : ExteriorIndex t 0) : exteriorMinor M I J = 1 := by
  rw [I.eq_empty, J.eq_empty]
  simp [exteriorMinor, ExteriorIndex.orderEmb]

@[simp]
theorem exteriorMatrix_zero [CommRing R] (M : Matrix (Fin s) (Fin t) R) :
    ∀ I J, exteriorMatrix 0 M I J = 1 := by
  intro I J
  exact exteriorMinor_zero M I J

/-- A top exterior minor is the determinant of the original square matrix. -/
@[simp]
public theorem exteriorMinor_top [CommRing R] (M : Matrix (Fin s) (Fin s) R)
    (I J : ExteriorIndex s s) : exteriorMinor M I J = M.det := by
  rw [I.eq_full, J.eq_full]
  simp [exteriorMinor]

/-- Every entry of the top exterior matrix is the original determinant. -/
@[simp]
public theorem exteriorMatrix_top [CommRing R] (M : Matrix (Fin s) (Fin s) R)
    (I J : ExteriorIndex s s) : exteriorMatrix s M I J = M.det := by
  exact exteriorMinor_top M I J

/-- Delete `j` and insert `l`.  If `l` was already present away from `j`, this has cardinality
`r - 1`, and its exterior contribution is therefore zero. -/
@[expose] public def exteriorReplacement (I : Finset (Fin s)) (j l : Fin s) : Finset (Fin s) :=
  insert l (erase I j)

theorem card_exteriorReplacement (I : ExteriorIndex s r) (j l : Fin s)
    (hj : j ∈ I.val) (hl : l ∉ erase I.val j) :
    (exteriorReplacement I.val j l).card = r := by
  have _hr : 0 < r := by
    rw [← I.property]
    exact card_pos.mpr ⟨j, hj⟩
  rw [exteriorReplacement, card_insert_of_notMem hl, card_erase_of_mem hj, I.property]
  omega

/-- The canonical exterior coordinate obtained by a non-repeated replacement. -/
@[expose] public def exteriorReplacementIndex (I : ExteriorIndex s r) (j l : Fin s)
    (hj : j ∈ I.val) (hl : l ∉ erase I.val j) : ExteriorIndex s r :=
  ⟨exteriorReplacement I.val j l, card_exteriorReplacement I j l hj hl⟩

/-- Replacing a selected index changes its integer index sum by exactly `l - j`. -/
public theorem sum_exteriorReplacement (I : Finset (Fin s)) (j l : Fin s)
    (hj : j ∈ I) (hl : l ∉ erase I j) :
    (∑ i ∈ exteriorReplacement I j l, (i.val : ℤ)) =
      (∑ i ∈ I, (i.val : ℤ)) - j.val + l.val := by
  rw [exteriorReplacement, sum_insert hl,
    ← I.sum_erase_add (fun i : Fin s ↦ (i.val : ℤ)) hj]
  ring

/-- Position of `j` in the increasing enumeration of `I`. -/
@[expose] public def exteriorPosition (I : Finset (Fin s)) (j : Fin s) : ℕ :=
  (I.filter fun i ↦ i < j).card

/-- The position statistic recovers the index in the canonical increasing enumeration. -/
public theorem exteriorPosition_orderEmb (I : ExteriorIndex s r) (p : Fin r) :
    exteriorPosition I.val (I.orderEmb p) = p.val := by
  have hfilter : I.val.filter (fun i ↦ i < I.orderEmb p) =
      (Finset.Iio p).image I.orderEmb := by
    ext x
    simp only [mem_filter, mem_image, Finset.mem_Iio]
    constructor
    · intro hx
      have hxrange : x ∈ Set.range I.orderEmb := by
        rw [ExteriorIndex.orderEmb, Finset.range_orderEmbOfFin]
        exact hx.1
      obtain ⟨q, rfl⟩ := hxrange
      exact ⟨q, I.orderEmb.lt_iff_lt.mp hx.2, rfl⟩
    · rintro ⟨q, hqp, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem I.val I.property q, I.orderEmb.lt_iff_lt.mpr hqp⟩
  rw [exteriorPosition, hfilter, Finset.card_image_of_injective _ I.orderEmb.injective,
    Fin.card_Iio]

/-- Position at which a non-repeated index is inserted into the erased coordinate. -/
@[expose] public def exteriorInsertionPosition (I : ExteriorIndex s r) (j l : Fin s)
    (hj : j ∈ I.val) : Fin r := by
  refine ⟨exteriorPosition (erase I.val j) l, ?_⟩
  have hle : exteriorPosition (erase I.val j) l ≤ (erase I.val j).card :=
    card_filter_le _ _
  rw [card_erase_of_mem hj, I.property] at hle
  have _hr : 0 < r := by
    rw [← I.property]
    exact card_pos.mpr ⟨j, hj⟩
  omega

theorem exteriorPosition_replacement_inserted (I : ExteriorIndex s r) (j l : Fin s)
    (hj : j ∈ I.val) (hl : l ∉ erase I.val j) :
    exteriorPosition (exteriorReplacementIndex I j l hj hl).val l =
      exteriorPosition (erase I.val j) l := by
  unfold exteriorPosition exteriorReplacementIndex exteriorReplacement
  congr 1
  ext x
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact (lt_irrefl _ hlt).elim
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨Or.inr hx, hlt⟩

/-- The inserted index occurs at its position statistic in the sorted replacement coordinate. -/
public theorem exteriorReplacementIndex_orderEmb_insertionPosition
    (I : ExteriorIndex s r) (j l : Fin s) (hj : j ∈ I.val) (hl : l ∉ erase I.val j) :
    (exteriorReplacementIndex I j l hj hl).orderEmb
      (exteriorInsertionPosition I j l hj) = l := by
  let J := exteriorReplacementIndex I j l hj hl
  have hlJ : l ∈ J.val := by
    simp [J, exteriorReplacementIndex, exteriorReplacement]
  have hlrange : l ∈ Set.range J.orderEmb := by
    rw [ExteriorIndex.orderEmb, Finset.range_orderEmbOfFin]
    exact hlJ
  obtain ⟨q, hq⟩ := hlrange
  have hqpos := exteriorPosition_orderEmb J q
  rw [hq] at hqpos
  have hins := exteriorPosition_replacement_inserted I j l hj hl
  have hqq : q = exteriorInsertionPosition I j l hj := by
    apply Fin.ext
    exact hqpos.symm.trans hins
  rw [← hqq, hq]

/-- Deleting the old and new distinguished positions leaves the same increasing tuple. -/
public theorem exteriorReplacementIndex_removeNth_orderEmb
    (I : ExteriorIndex s (n + 1)) (p : Fin (n + 1)) (l : Fin s)
    (hl : l ∉ erase I.val (I.orderEmb p)) :
    Fin.removeNth (exteriorInsertionPosition I (I.orderEmb p) l
        (I.orderEmb_mem p))
        (exteriorReplacementIndex I (I.orderEmb p) l
          (I.orderEmb_mem p) hl).orderEmb =
      Fin.removeNth p I.orderEmb := by
  let j := I.orderEmb p
  have hj : j ∈ I.val := I.orderEmb_mem p
  let J := exteriorReplacementIndex I j l hj hl
  let q := exteriorInsertionPosition I j l hj
  have hcard : (erase I.val j).card = n := by
    rw [card_erase_of_mem hj, I.property]
    simp
  have hp : Fin.removeNth p I.orderEmb = (erase I.val j).orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique hcard
    · intro x
      simp only [Fin.removeNth_apply, mem_erase]
      exact ⟨fun h ↦ p.succAbove_ne x (I.orderEmb.injective h), I.orderEmb_mem _⟩
    · exact I.orderEmb.strictMono.comp (Fin.strictMono_succAbove p)
  have herase : erase J.val l = erase I.val j := by
    ext x
    simp only [mem_erase, J, exteriorReplacementIndex, exteriorReplacement, mem_insert]
    constructor
    · rintro ⟨hxl, rfl | hx⟩
      · exact (hxl rfl).elim
      · exact hx
    · intro hx
      refine ⟨?_, Or.inr hx⟩
      intro hxl
      subst x
      apply hl
      exact mem_erase.mpr ⟨by simpa [j] using hx.1, hx.2⟩
  have hql : J.orderEmb q = l :=
    exteriorReplacementIndex_orderEmb_insertionPosition I j l hj hl
  have hq : Fin.removeNth q J.orderEmb = (erase I.val j).orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique hcard
    · intro x
      rw [← herase]
      simp only [Fin.removeNth_apply, mem_erase]
      exact ⟨fun h ↦ q.succAbove_ne x (J.orderEmb.injective (h.trans hql.symm)),
        J.orderEmb_mem _⟩
    · exact J.orderEmb.strictMono.comp (Fin.strictMono_succAbove q)
  exact hq.trans hp.symm

/-- Sign incurred by deleting `j` and inserting `l`, expressed in increasing coordinates. -/
@[expose] public def exteriorReplacementSign (I : Finset (Fin s)) (j l : Fin s) : ℤ :=
  (-1) ^ (exteriorPosition I j + exteriorPosition (erase I j) l)

@[simp]
theorem exteriorReplacement_self (I : Finset (Fin s)) (j : Fin s) (hj : j ∈ I) :
    exteriorReplacement I j j = I := by
  simp [exteriorReplacement, hj]

@[simp]
theorem exteriorPosition_erase_self (I : Finset (Fin s)) (j : Fin s) :
    exteriorPosition (erase I j) j = exteriorPosition I j := by
  unfold exteriorPosition
  congr 1
  ext x
  simp only [mem_filter, mem_erase]
  constructor
  · exact fun hx ↦ ⟨hx.1.2, hx.2⟩
  · intro hx
    exact ⟨⟨ne_of_lt hx.2, hx.1⟩, hx.2⟩

@[simp]
theorem exteriorReplacementSign_self (I : Finset (Fin s)) (j : Fin s) :
    exteriorReplacementSign I j j = 1 := by
  unfold exteriorReplacementSign
  rw [exteriorPosition_erase_self, ← two_mul, pow_mul]
  norm_num

/-- Erasing the newly inserted index recovers the subset with the old index erased. -/
public theorem erase_exteriorReplacement_inserted (I : Finset (Fin s)) (j l : Fin s)
    (hl : l ∉ erase I j) :
    erase (exteriorReplacement I j l) l = erase I j := by
  ext x
  simp only [mem_erase, exteriorReplacement, mem_insert]
  constructor
  · rintro ⟨hxl, rfl | hx⟩
    · exact (hxl rfl).elim
    · exact hx
  · intro hx
    refine ⟨?_, Or.inr hx⟩
    intro hxl
    subst x
    exact hl (mem_erase.mpr hx)

/-- A non-repeated replacement is reversed by replacing the inserted index by the erased one. -/
public theorem exteriorReplacement_reverse (I : Finset (Fin s)) (j l : Fin s)
    (hj : j ∈ I) (hl : l ∉ erase I j) :
    exteriorReplacement (exteriorReplacement I j l) l j = I := by
  rw [exteriorReplacement, erase_exteriorReplacement_inserted I j l hl]
  exact insert_erase hj

/-- Forward and reverse non-repeated replacements carry the same alternating sign. -/
public theorem exteriorReplacementSign_reverse (I : ExteriorIndex s r) (j l : Fin s)
    (hj : j ∈ I.val) (hl : l ∉ erase I.val j) :
    exteriorReplacementSign
        (exteriorReplacementIndex I j l hj hl).val l j =
      exteriorReplacementSign I.val j l := by
  unfold exteriorReplacementSign
  rw [exteriorPosition_replacement_inserted I j l hj hl]
  rw [show erase (exteriorReplacementIndex I j l hj hl).val l = erase I.val j by
    exact erase_exteriorReplacement_inserted I.val j l hl]
  rw [exteriorPosition_erase_self]
  exact congrArg (fun n : ℕ => (-1 : ℤ) ^ n) (add_comm _ _)

/-- The row permutation taking the sorted replacement tuple to the tuple replaced at position
`p`.  It moves the inserted entry through the front in the two canonical enumerations. -/
@[expose] public def exteriorReplacementPerm (I : ExteriorIndex s (n + 1)) (p : Fin (n + 1))
    (l : Fin s) : Equiv.Perm (Fin (n + 1)) :=
  (exteriorInsertionPosition I (I.orderEmb p) l (I.orderEmb_mem p)).cycleRange.symm *
    p.cycleRange

/-- The sign of the row-replacement permutation is the explicit replacement sign. -/
public theorem exteriorReplacementPerm_sign (I : ExteriorIndex s (n + 1))
    (p : Fin (n + 1)) (l : Fin s) :
    ((Equiv.Perm.sign (exteriorReplacementPerm I p l) : ℤˣ) : ℤ) =
      exteriorReplacementSign I.val (I.orderEmb p) l := by
  simp [exteriorReplacementPerm, exteriorReplacementSign, Equiv.Perm.sign_mul,
    exteriorPosition_orderEmb, exteriorInsertionPosition, pow_add, mul_comm]

/-- The replacement-permutation sign agrees with the replacement sign in any commutative ring. -/
public theorem exteriorReplacementPerm_sign_cast [CommRing R]
    (I : ExteriorIndex s (n + 1)) (p : Fin (n + 1)) (l : Fin s) :
    (Equiv.Perm.sign (exteriorReplacementPerm I p l) : R) =
      (exteriorReplacementSign I.val (I.orderEmb p) l : R) := by
  simpa using congrArg (fun z : ℤ ↦ (z : R)) (exteriorReplacementPerm_sign I p l)

/-- The unsorted one-row replacement is the sorted replacement tuple composed with its canonical
permutation. -/
public theorem update_orderEmb_eq_replacement_comp_perm
    (I : ExteriorIndex s (n + 1)) (p : Fin (n + 1)) (l : Fin s)
    (hl : l ∉ erase I.val (I.orderEmb p)) :
    Function.update I.orderEmb p l =
      (exteriorReplacementIndex I (I.orderEmb p) l (I.orderEmb_mem p) hl).orderEmb ∘
        exteriorReplacementPerm I p l := by
  let J := exteriorReplacementIndex I (I.orderEmb p) l (I.orderEmb_mem p) hl
  let q := exteriorInsertionPosition I (I.orderEmb p) l (I.orderEmb_mem p)
  have hremove : Fin.removeNth q J.orderEmb = Fin.removeNth p I.orderEmb :=
    exteriorReplacementIndex_removeNth_orderEmb I p l hl
  have hql : J.orderEmb q = l :=
    exteriorReplacementIndex_orderEmb_insertionPosition I (I.orderEmb p) l
      (I.orderEmb_mem p) hl
  rw [← Fin.insertNth_removeNth p l I.orderEmb]
  rw [← Fin.cons_comp_cycleRange]
  rw [← hremove]
  conv_lhs => rw [← hql]
  rw [Fin.cons_removeNth_eq_comp_cycleRange_symm]
  change (J.orderEmb ∘ q.cycleRange.symm) ∘ p.cycleRange =
    J.orderEmb ∘ (q.cycleRange.symm * p.cycleRange)
  rfl

/-- A non-repeated row replacement is its sorted solution minor times the explicit replacement
sign. -/
public theorem solutionMinor_updateRow_eq_replacementSign [CommRing R]
    (v : Fin s → Fin (n + 1) → R) (I : ExteriorIndex s (n + 1))
    (p : Fin (n + 1)) (l : Fin s) (hl : l ∉ erase I.val (I.orderEmb p)) :
    ((of fun i q ↦ v (I.orderEmb i) q).updateRow p (fun q ↦ v l q)).det =
      (exteriorReplacementSign I.val (I.orderEmb p) l : R) *
        (of fun i q ↦ v
          ((exteriorReplacementIndex I (I.orderEmb p) l
            (I.orderEmb_mem p) hl).orderEmb i) q).det := by
  let J := exteriorReplacementIndex I (I.orderEmb p) l (I.orderEmb_mem p) hl
  let σ := exteriorReplacementPerm I p l
  have hbase : (of fun i q ↦ v (I.orderEmb i) q).updateRow p (fun q ↦ v l q) =
      of fun i q ↦ v (Function.update I.orderEmb p l i) q := by
    ext i q
    by_cases h : i = p
    · subst i
      simp
    · simp [h]
  have hseq : Function.update I.orderEmb p l = J.orderEmb ∘ σ :=
    update_orderEmb_eq_replacement_comp_perm I p l hl
  have hmatrix : (of fun i q ↦ v (I.orderEmb i) q).updateRow p (fun q ↦ v l q) =
      (of fun i q ↦ v (J.orderEmb i) q).submatrix σ id := by
    rw [hbase, hseq]
    rfl
  rw [hmatrix, Matrix.det_permute, exteriorReplacementPerm_sign_cast]

/-- One summand of the induced exterior-power coefficient matrix. -/
@[expose] public def exteriorReplacementTerm [CommRing R] (A : Matrix (Fin s) (Fin s) R)
    (I J : ExteriorIndex s r) (j l : Fin s) : R :=
  if j ∈ I.val ∧ l ∉ erase I.val j ∧ exteriorReplacement I.val j l = J.val then
    (exteriorReplacementSign I.val j l : R) * A j l
  else 0

theorem exteriorReplacement_relation_symm (I J : ExteriorIndex s r) (j l : Fin s) :
    (j ∈ I.val ∧ l ∉ erase I.val j ∧ exteriorReplacement I.val j l = J.val) ↔
      (l ∈ J.val ∧ j ∉ erase J.val l ∧ exteriorReplacement J.val l j = I.val) := by
  constructor
  · rintro ⟨hj, hl, hJ⟩
    have hlmem : l ∈ J.val := by
      rw [← hJ]
      simp [exteriorReplacement]
    have herase : erase J.val l = erase I.val j := by
      rw [← hJ]
      exact erase_exteriorReplacement_inserted I.val j l hl
    refine ⟨hlmem, ?_, ?_⟩
    · rw [herase]
      exact Finset.notMem_erase j I.val
    · rw [← hJ]
      exact exteriorReplacement_reverse I.val j l hj hl
  · rintro ⟨hl, hj, hI⟩
    have hlmem : j ∈ exteriorReplacement J.val l j := by
      simp [exteriorReplacement]
    have herase := erase_exteriorReplacement_inserted J.val l j hj
    refine ⟨hI ▸ hlmem, ?_, ?_⟩
    · rw [← hI, herase]
      exact Finset.notMem_erase l J.val
    · rw [← hI]
      exact exteriorReplacement_reverse J.val l j hl hj

/-- Transposition commutes with the infinitesimal exterior replacement coefficient. -/
theorem exteriorReplacementTerm_transpose [CommRing R]
    (A : Matrix (Fin s) (Fin s) R) (I J : ExteriorIndex s r) (j l : Fin s) :
    exteriorReplacementTerm A.transpose I J j l =
      exteriorReplacementTerm A J I l j := by
  unfold exteriorReplacementTerm
  by_cases h : j ∈ I.val ∧ l ∉ erase I.val j ∧ exteriorReplacement I.val j l = J.val
  · have h' := (exteriorReplacement_relation_symm I J j l).mp h
    rw [ite_eq_left h, ite_eq_left h']
    obtain ⟨hj, hl, hJ⟩ := h
    have hsign := exteriorReplacementSign_reverse I j l hj hl
    change exteriorReplacementSign (exteriorReplacement I.val j l) l j =
      exteriorReplacementSign I.val j l at hsign
    rw [hJ] at hsign
    simp only [Matrix.transpose_apply, hsign]
  · have h' : ¬(l ∈ J.val ∧ j ∉ erase J.val l ∧ exteriorReplacement J.val l j = I.val) :=
      fun h' => h ((exteriorReplacement_relation_symm I J j l).mpr h')
    rw [ite_eq_right h, ite_eq_right h']

/-- The infinitesimal matrix induced by `A` on canonical exterior coordinates. -/
@[expose] public def exteriorSystemMatrix [CommRing R] (A : Matrix (Fin s) (Fin s) R) :
    Matrix (ExteriorIndex s r) (ExteriorIndex s r) R :=
  fun I J ↦ ∑ j : Fin s, ∑ l : Fin s, exteriorReplacementTerm A I J j l

/-- The infinitesimal exterior-system construction commutes with transposition. -/
public theorem exteriorSystemMatrix_transpose [CommRing R]
    (A : Matrix (Fin s) (Fin s) R) :
    exteriorSystemMatrix (r := r) A.transpose =
      (exteriorSystemMatrix (r := r) A).transpose := by
  ext I J
  unfold exteriorSystemMatrix
  simp_rw [exteriorReplacementTerm_transpose]
  rw [sum_comm]
  rfl

end TauCeti

end

