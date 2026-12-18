/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Reduced bases of lattices over `k[x]` and `𝒪_∞`

Let `k` be a field, `𝒪_∞ ⊆ k(x)` the valuation ring of the place at infinity (the rational
functions of degree `≤ 0`), and `V` a `k(x)`-vector space. A `k[x]`-lattice `M` and an
`𝒪_∞`-lattice `N` in `V`, free of the same finite rank and spanning the same `k(x)`-subspace,
admit a common normal form: a basis `v₁, …, vₙ` of `M` and integers `d₁ ≥ ⋯ ≥ dₙ` such that
`x ^ d₁ • v₁, …, x ^ dₙ • vₙ` is a basis of `N`. The integers are uniquely determined by the pair
`(M, N)`. This is the lattice form of the Birkhoff–Grothendieck splitting over the projective
line. Applied to the inverse chart ideals of a divisor `D` of a function field over `k(x)`, the
exponents are the `k[x]`-invariants of `D`, which describe a `k`-basis of the Riemann–Roch
space `L(D)` (Hess, Theorem 7); the membership criterion
`TauCeti.ReducedBasis.X_zpow_smul_mem_iff` is the lattice-theoretic input to that description.

The proof is Hess's column reduction. Express a basis of `M` in a basis of `N` by a matrix
`T` over `k(x)` and scale its columns into `𝒪_∞`. As long as the determinant of the scaled
matrix is not a unit of `𝒪_∞`, its reduction at infinity has a kernel vector over the residue
field `k`, and a polynomial column operation of determinant `1` raises one exponent. The
quantity `-deg (det T) - ∑ d` is nonnegative and drops at each step, so the process stops.

## Main definitions and results

* `Matrix.exists_det_eq_one_mul_diagonal_mem_integers_infty`: every invertible matrix over
  `k(x)` lies in `GL_n(𝒪_∞) · diag(x ^ (-d)) · SL_n(k[x])`.
* `TauCeti.ReducedBasis`: a reduced basis of `M` relative to `N`, with its exponents.
* `TauCeti.exists_reducedBasis`: reduced bases exist, with exponents in decreasing order.
* `TauCeti.ReducedBasis.X_zpow_smul_mem_iff`: `x ^ t • ∑ a i • v i ∈ N` exactly when
  `deg (a i) + t ≤ d i` for all `i` with `a i ≠ 0`.
* `TauCeti.ReducedBasis.card_le_exponent`: the number of `d i ≥ t` is the `k(x)`-dimension of
  the span of the `u ∈ M` with `x ^ t • u ∈ N`.
* `TauCeti.ReducedBasis.exponent_eq_of_antitone`: decreasing exponents are unique.

## References

* F. Hess, *Computing Riemann–Roch spaces in algebraic function fields and related topics*,
  J. Symbolic Comput. 33 (2002), 425–445: Lemma 1, Corollaries 3 and 4, Theorem 7.
-/

public section

open Polynomial Matrix TauCeti.Place

namespace TauCeti

variable {k : Type*} [Field k]

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entries of `T * P * diag(x ^ d)`. -/
private lemma mul_map_mul_diagonal_apply (T : Matrix ι ι (RatFunc k)) (P : Matrix ι ι k[X])
    (d : ι → ℤ) (i j : ι) :
    (T * P.map (algebraMap k[X] (RatFunc k)) *
        diagonal fun j => (RatFunc.X : RatFunc k) ^ d j) i j =
      (∑ l, T i l * algebraMap k[X] (RatFunc k) (P l j)) * RatFunc.X ^ d j := by
  rw [mul_diagonal, Matrix.mul_apply]
  simp

/-- A matrix over `k(x)` with entries in `𝒪_∞`, viewed over `𝒪_∞`, has the same determinant. -/
private lemma coe_det_of_mem_integers (A : Matrix ι ι (RatFunc k))
    (hA : ∀ i j, A i j ∈ (infty k).integers) :
    (((Matrix.of fun i j => (⟨A i j, hA i j⟩ : (infty k).integers)).det :
      (infty k).integers) : RatFunc k) = A.det :=
  RingHom.map_det (infty k).integers.subtype _

omit [Fintype ι] [DecidableEq ι] in
private lemma prod_X_zpow (s : Finset ι) (d : ι → ℤ) :
    ∏ j ∈ s, (RatFunc.X : RatFunc k) ^ d j = RatFunc.X ^ ∑ j ∈ s, d j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ RatFunc.X_ne_zero]

/-- If every entry of `T * diag(x ^ d)` is regular at infinity, then `deg (det T) + ∑ d ≤ 0`. -/
private lemma intDegree_det_add_sum_le {T : Matrix ι ι (RatFunc k)} (hT : T.det ≠ 0) {d : ι → ℤ}
    (hS : ∀ i j, (T * diagonal fun j => (RatFunc.X : RatFunc k) ^ d j) i j ∈
      (infty k).integers) :
    T.det.intDegree + ∑ j, d j ≤ 0 := by
  have hmem := (Matrix.of fun i j => (⟨_, hS i j⟩ : (infty k).integers)).det.property
  rw [coe_det_of_mem_integers, mem_integers_iff, det_mul, det_diagonal, prod_X_zpow, map_mul,
    valuation_infty_X_zpow, valuation_infty_apply hT, ← WithZero.exp_add, ← WithZero.exp_zero,
    WithZero.exp_le_exp] at hmem
  exact hmem

/-- The determinant of the identity matrix with column `j` replaced by `p` is `p j`. -/
private lemma det_updateCol_one (j : ι) (p : ι → k[X]) : (updateCol 1 j p).det = p j := by
  have h : updateRow (1 : Matrix ι ι k[X]) j p =
      updateRow 1 j (∑ l, p l • (1 : Matrix ι ι k[X]) l) := by
    congr 1
    funext m
    simp [Finset.sum_apply, Matrix.one_apply]
  rw [← det_transpose, ← updateRow_transpose, transpose_one, h, det_updateRow_sum, det_one,
    smul_eq_mul, mul_one]

/-- If the entries of `S = T * diag(x ^ d)` are regular at infinity but `det S` is not a unit
there, then the reduction of `S` at infinity has a nonzero kernel vector `c` over `k`: every
row of `∑ l, c l • (column l of S)` vanishes at infinity, so stays regular after multiplying
by `x`. -/
private lemma exists_relation {T : Matrix ι ι (RatFunc k)} {d : ι → ℤ}
    (hS : ∀ i j, (T * diagonal fun j => (RatFunc.X : RatFunc k) ^ d j) i j ∈
      (infty k).integers)
    (hdet : (infty k).valuation
      (T * diagonal fun j => (RatFunc.X : RatFunc k) ^ d j).det ≠ 1) :
    ∃ c : ι → k, c ≠ 0 ∧ ∀ i, RatFunc.X * ∑ l, algebraMap k (RatFunc k) (c l) *
      (T * diagonal fun j => (RatFunc.X : RatFunc k) ^ d j) i l ∈ (infty k).integers := by
  let S : Matrix ι ι (infty k).integers := Matrix.of fun i j => ⟨_, hS i j⟩
  have hres : (S.map (IsLocalRing.residue (infty k).integers)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, residue_eq_zero_iff_valuation_lt_one,
      coe_det_of_mem_integers]
    exact lt_of_le_of_ne
      (coe_det_of_mem_integers _ hS ▸ (mem_integers_iff _).mp S.det.property) hdet
  obtain ⟨μ, hμ0, hμ⟩ := exists_mulVec_eq_zero_iff.mpr hres
  -- the residue field at infinity is `k`
  let c : ι → k := fun l => (inftyResidueFieldEquiv k).symm (μ l)
  have hc : ∀ l, algebraMap k (infty k).ResidueField (c l) = μ l := fun l => by
    rw [← inftyResidueFieldEquiv_apply, AlgEquiv.apply_symm_apply]
  refine ⟨c, fun h => hμ0 (funext fun l => by rw [← hc l, h, Pi.zero_apply, map_zero,
    Pi.zero_apply]), fun i => X_mul_mem_integers_infty_of_valuation_lt_one ?_⟩
  let r : (infty k).integers := ∑ l, algebraMap k (infty k).integers (c l) * S i l
  have hr : (r : RatFunc k) = ∑ l, algebraMap k (RatFunc k) (c l) *
      (T * diagonal fun j => (RatFunc.X : RatFunc k) ^ d j) i l := by
    simp [r, S]
  rw [← hr, ← residue_eq_zero_iff_valuation_lt_one]
  have := congrFun hμ i
  simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
  simp only [r, map_sum, map_mul, ← algebraMap_residueField, hc]
  rw [← this]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The new column of the reduction step: if `d j₀` is least among the `d l` with `c l ≠ 0`,
then the column `∑ l, (c l / c j₀) x ^ (d l - d j₀) T_l`, which is a polynomial
combination of the columns of `T`, scaled by `x ^ (d j₀ + 1)`, is regular at infinity. -/
private lemma column_mem_integers {T : Matrix ι ι (RatFunc k)} {d : ι → ℤ} {c : ι → k} {j₀ : ι}
    (hmin : ∀ l, c l ≠ 0 → d j₀ ≤ d l)
    (hrow : ∀ i, RatFunc.X * ∑ l, algebraMap k (RatFunc k) (c l) *
      (T * diagonal fun j => (RatFunc.X : RatFunc k) ^ d j) i l ∈ (infty k).integers) (i : ι) :
    (∑ l, T i l * algebraMap k[X] (RatFunc k) (C (c l / c j₀) * X ^ (d l - d j₀).toNat)) *
      RatFunc.X ^ (d j₀ + 1) ∈ (infty k).integers := by
  have hterm : ∀ l, T i l * algebraMap k[X] (RatFunc k)
      (C (c l / c j₀) * X ^ (d l - d j₀).toNat) * RatFunc.X ^ d j₀ =
        algebraMap k (RatFunc k) (c j₀)⁻¹ * (algebraMap k (RatFunc k) (c l) *
          (T * diagonal fun j => (RatFunc.X : RatFunc k) ^ d j) i l) := by
    intro l
    rcases eq_or_ne (c l) 0 with hl | hl
    · simp [hl]
    simp only [mul_diagonal, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      div_eq_mul_inv, ← RatFunc.algebraMap_eq_C]
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hmin l hl)),
      show (RatFunc.X : RatFunc k) ^ d l = RatFunc.X ^ (d l - d j₀) * RatFunc.X ^ d j₀ by
        rw [← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel]]
    ring
  have hsum : (∑ l, T i l * algebraMap k[X] (RatFunc k)
      (C (c l / c j₀) * X ^ (d l - d j₀).toNat)) * RatFunc.X ^ (d j₀ + 1) =
        algebraMap k (RatFunc k) (c j₀)⁻¹ * (RatFunc.X * ∑ l, algebraMap k (RatFunc k) (c l) *
          (T * diagonal fun j => (RatFunc.X : RatFunc k) ^ d j) i l) := by
    rw [zpow_add₀ RatFunc.X_ne_zero, zpow_one, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, hterm l]
    ring
  rw [hsum]
  exact mul_mem ((infty k).algebraMap_mem_integers _) (hrow i)

/-- One step of the column reduction. If the entries of `T * diag(x ^ d)` are regular at
infinity but its determinant is not a unit there, a column operation on `T` with polynomial
entries and determinant `1` lets one coordinate of `d` increase by one. -/
private lemma exists_step {T : Matrix ι ι (RatFunc k)} {d : ι → ℤ}
    (hS : ∀ i j, (T * diagonal fun j => (RatFunc.X : RatFunc k) ^ d j) i j ∈
      (infty k).integers)
    (hdet : (infty k).valuation
      (T * diagonal fun j => (RatFunc.X : RatFunc k) ^ d j).det ≠ 1) :
    ∃ (P : Matrix ι ι k[X]) (j₀ : ι), P.det = 1 ∧
      ∀ i j, (T * P.map (algebraMap k[X] (RatFunc k)) *
        diagonal fun j => (RatFunc.X : RatFunc k) ^ Function.update d j₀ (d j₀ + 1) j) i j ∈
          (infty k).integers := by
  obtain ⟨c, hc0, hrow⟩ := exists_relation hS hdet
  obtain ⟨l₀, hl₀⟩ : ∃ l, c l ≠ 0 := by
    by_contra! h
    exact hc0 (funext h)
  -- among the columns in the relation, `j₀` is one with the least exponent
  classical
  obtain ⟨j₀, hj₀, hmin⟩ := (Finset.univ.filter fun l => c l ≠ 0).exists_min_image d
    ⟨l₀, by simpa using hl₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀ hmin
  -- replace column `j₀` by `∑ l, (c l / c j₀) x ^ (d l - d j₀) T_l`
  let p : ι → k[X] := fun l => C (c l / c j₀) * X ^ (d l - d j₀).toNat
  refine ⟨updateCol 1 j₀ p, j₀, by simp [det_updateCol_one, p, div_self hj₀], fun i j => ?_⟩
  rw [mul_map_mul_diagonal_apply]
  rcases eq_or_ne j j₀ with rfl | hj
  · simpa [p] using column_mem_integers hmin hrow i
  · simpa [Function.update_of_ne hj, updateCol_ne hj, Matrix.one_apply, mul_diagonal] using
      hS i j

/-- The column reduction terminates: the quantity `-deg (det T) - ∑ d`, which is nonnegative by
`intDegree_det_add_sum_le`, drops by one at each step of `exists_step`. -/
private lemma exists_reduction_of_le {δ : RatFunc k} (hδ : δ ≠ 0) (n : ℕ) :
    ∀ (T : Matrix ι ι (RatFunc k)) (d : ι → ℤ), T.det = δ →
      (∀ i j, (T * diagonal fun j => (RatFunc.X : RatFunc k) ^ d j) i j ∈
        (infty k).integers) →
      -δ.intDegree - ∑ j, d j ≤ n →
      ∃ (P : Matrix ι ι k[X]) (d' : ι → ℤ), P.det = 1 ∧
        (∀ i j, (T * P.map (algebraMap k[X] (RatFunc k)) *
          diagonal fun j => (RatFunc.X : RatFunc k) ^ d' j) i j ∈ (infty k).integers) ∧
        (infty k).valuation (T * P.map (algebraMap k[X] (RatFunc k)) *
          diagonal fun j => (RatFunc.X : RatFunc k) ^ d' j).det = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T d hTδ hS hn
  by_cases hv : (infty k).valuation
      (T * diagonal fun j => (RatFunc.X : RatFunc k) ^ d j).det = 1
  · exact ⟨1, d, det_one, by simpa using hS, by simpa using hv⟩
  obtain ⟨P₁, j₀, hP₁, hS₁⟩ := exists_step hS hv
  have hdet₁ : (T * P₁.map (algebraMap k[X] (RatFunc k))).det = δ := by
    rw [det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hP₁, map_one, mul_one, hTδ]
  have hsum : ∑ j, Function.update d j₀ (d j₀ + 1) j = ∑ j, d j + 1 := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ j₀),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j₀) d]
    ring
  have hlow := intDegree_det_add_sum_le (hdet₁ ▸ hδ) hS₁
  rw [hdet₁, hsum] at hlow
  obtain ⟨P₂, d₂, hP₂, hS₂, hv₂⟩ := ih (n - 1) (by omega) _ _ hdet₁ hS₁ (by omega)
  refine ⟨P₁ * P₂, d₂, by rw [det_mul, hP₁, hP₂, one_mul], ?_, ?_⟩ <;>
    rwa [Matrix.map_mul, ← mul_assoc]

end Matrix

end TauCeti

namespace Matrix

open TauCeti

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Reduction of a matrix over `k(x)`** (Hess, Corollaries 3 and 4). Every invertible matrix
`T` over `k(x)` can be brought, by a column operation `P` with polynomial entries and
determinant `1` followed by scaling the columns by powers `x ^ d j`, to a matrix whose entries
are regular at the place at infinity and whose determinant is a unit there. In other words
`T ∈ GL_n(𝒪_∞) · diag(x ^ (-d)) · SL_n(k[x])`. -/
theorem exists_det_eq_one_mul_diagonal_mem_integers_infty (T : Matrix ι ι (RatFunc k))
    (hT : T.det ≠ 0) :
    ∃ (P : Matrix ι ι k[X]) (d : ι → ℤ), P.det = 1 ∧
      (∀ i j, (T * P.map (algebraMap k[X] (RatFunc k)) *
        diagonal fun j => (RatFunc.X : RatFunc k) ^ d j) i j ∈ (infty k).integers) ∧
      (infty k).valuation (T * P.map (algebraMap k[X] (RatFunc k)) *
        diagonal fun j => (RatFunc.X : RatFunc k) ^ d j).det = 1 := by
  -- start by scaling each column down so that all its entries are regular at infinity
  let d : ι → ℤ := fun j => -∑ i, |(T i j).intDegree|
  have hS : ∀ i j, (T * diagonal fun j => (RatFunc.X : RatFunc k) ^ d j) i j ∈
      (infty k).integers := by
    intro i j
    rw [mul_diagonal]
    rcases eq_or_ne (T i j) 0 with h | h
    · simp [h]
    rw [mem_integers_iff, map_mul, valuation_infty_X_zpow, valuation_infty_apply h,
      ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
    have := Finset.single_le_sum (f := fun i => |(T i j).intDegree|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have := le_abs_self (T i j).intDegree
    simp only [d]
    omega
  exact TauCeti.exists_reduction_of_le hT (-T.det.intDegree - ∑ j, d j).toNat T d rfl hS
    (Int.self_le_toNat _)

end Matrix

namespace TauCeti

variable {k : Type*} [Field k]

section Lattice

variable {V : Type*} [AddCommGroup V] [Module (RatFunc k) V]

/-- A basis of an `R`-lattice in a `k(x)`-vector space, with `k(x)` the fraction field of `R`,
is linearly independent over `k(x)`. -/
private lemma linearIndependent_coe_basis {ι R : Type*} [CommRing R] [Algebra R (RatFunc k)]
    [IsFractionRing R (RatFunc k)] [Module R V] [IsScalarTower R (RatFunc k) V]
    {L : Submodule R V} (b : Module.Basis ι R L) :
    LinearIndependent (RatFunc k) fun i => (b i : V) :=
  (LinearIndependent.iff_fractionRing R (RatFunc k)).mp
    (b.linearIndependent.map' L.subtype L.ker_subtype)

/-- A basis of an `R`-lattice spans the same `k(x)`-subspace as the lattice. -/
private lemma span_range_coe_basis {ι R : Type*} [CommRing R] [Algebra R (RatFunc k)]
    [Module R V] [IsScalarTower R (RatFunc k) V] {L : Submodule R V} (b : Module.Basis ι R L) :
    Submodule.span (RatFunc k) (Set.range fun i => (b i : V)) =
      Submodule.span (RatFunc k) (L : Set V) := by
  have hL : Submodule.span R (Set.range fun i => (b i : V)) = L := by
    rw [show (Set.range fun i => (b i : V)) = L.subtype '' Set.range b from
      Set.range_comp _ _, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  rw [← Submodule.span_span_of_tower R, hL]

end Lattice

section ReducedBasis

variable {V : Type*} [AddCommGroup V] [Module (RatFunc k) V] [Module k[X] V]
  [Module (infty k).integers V]

/-- A **reduced basis** of a `k[x]`-lattice `M` relative to a lattice `N` over the valuation ring
`𝒪_∞` of the place at infinity of `k(x)`: a basis `v` of `M` and integers `d` such that the
vectors `x ^ d i • v i` form a basis of `N` (Hess, Corollary 4). -/
structure ReducedBasis (ι : Type*) (M : Submodule k[X] V) (N : Submodule (infty k).integers V)
    where
  /-- The basis `v` of the `k[x]`-lattice `M`. -/
  finiteBasis : Module.Basis ι k[X] M
  /-- The basis `x ^ d i • v i` of the lattice `N` at infinity. -/
  inftyBasis : Module.Basis ι (infty k).integers N
  /-- The exponents `d`. -/
  exponent : ι → ℤ
  coe_inftyBasis (i : ι) :
    (inftyBasis i : V) = (RatFunc.X : RatFunc k) ^ exponent i • (finiteBasis i : V)

attribute [simp] ReducedBasis.coe_inftyBasis

namespace ReducedBasis

variable {ι : Type*} {M : Submodule k[X] V} {N : Submodule (infty k).integers V}

/-- A reduced basis is determined by its basis of `M` and its exponents. -/
@[ext]
theorem ext {r r' : ReducedBasis ι M N} (hb : r.finiteBasis = r'.finiteBasis)
    (hd : r.exponent = r'.exponent) : r = r' := by
  obtain ⟨b, c, d, h⟩ := r
  obtain ⟨b', c', d', h'⟩ := r'
  dsimp only at hb hd
  subst hb hd
  have : c = c' := Module.Basis.eq_of_apply_eq fun i => Subtype.ext ((h i).trans (h' i).symm)
  subst this
  rfl

variable (r : ReducedBasis ι M N)

/-- Transport a reduced basis along a bijection of the index types. -/
noncomputable def reindex {ι' : Type*} (e : ι ≃ ι') : ReducedBasis ι' M N where
  finiteBasis := r.finiteBasis.reindex e
  inftyBasis := r.inftyBasis.reindex e
  exponent := r.exponent ∘ e.symm
  coe_inftyBasis i := by simp

@[simp]
theorem reindex_finiteBasis {ι' : Type*} (e : ι ≃ ι') :
    (r.reindex e).finiteBasis = r.finiteBasis.reindex e := (rfl)

@[simp]
theorem reindex_inftyBasis {ι' : Type*} (e : ι ≃ ι') :
    (r.reindex e).inftyBasis = r.inftyBasis.reindex e := (rfl)

@[simp]
theorem reindex_exponent {ι' : Type*} (e : ι ≃ ι') :
    (r.reindex e).exponent = r.exponent ∘ e.symm := (rfl)

/-- The basis of `M` is linearly independent over `k(x)`. -/
theorem linearIndependent_finiteBasis [IsScalarTower k[X] (RatFunc k) V] :
    LinearIndependent (RatFunc k) fun i => (r.finiteBasis i : V) :=
  (LinearIndependent.iff_fractionRing k[X] (RatFunc k)).mp
    (r.finiteBasis.linearIndependent.map' M.subtype M.ker_subtype)

/-- The basis of `N` is linearly independent over `k(x)`. -/
theorem linearIndependent_inftyBasis [IsScalarTower (infty k).integers (RatFunc k) V] :
    LinearIndependent (RatFunc k) fun i => (r.inftyBasis i : V) :=
  (LinearIndependent.iff_fractionRing (infty k).integers (RatFunc k)).mp
    (r.inftyBasis.linearIndependent.map' N.subtype N.ker_subtype)

/-- A `k(x)`-linear combination of the basis of `N` lies in `N` exactly when all its
coefficients lie in `𝒪_∞`. -/
theorem sum_smul_inftyBasis_mem_iff [IsScalarTower (infty k).integers (RatFunc k) V]
    [Fintype ι] (γ : ι → RatFunc k) :
    ∑ i, γ i • (r.inftyBasis i : V) ∈ N ↔ ∀ i, γ i ∈ (infty k).integers := by
  have hsmul : ∀ (β : (infty k).integers) (v : V), (β : RatFunc k) • v = β • v :=
    fun β v => algebraMap_smul (RatFunc k) β v
  constructor
  · intro h i
    -- compare with the coordinates in the basis of `N`
    set β := r.inftyBasis.repr ⟨_, h⟩
    have hβ : ∑ i, γ i • (r.inftyBasis i : V) =
        ∑ i, ((β i : (infty k).integers) : RatFunc k) • (r.inftyBasis i : V) := by
      have := congrArg Subtype.val (r.inftyBasis.sum_repr ⟨_, h⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => (hsmul _ _).symm
    have := Fintype.linearIndependent_iff.mp r.linearIndependent_inftyBasis
      (fun i => γ i - β i) (by simp only [sub_smul, Finset.sum_sub_distrib, hβ, sub_self])
    rw [show γ i = β i from sub_eq_zero.mp (this i)]
    exact (β i).property
  · intro h
    refine N.sum_mem fun i _ => ?_
    rw [show γ i = ((⟨γ i, h i⟩ : (infty k).integers) : RatFunc k) from rfl, hsmul]
    exact N.smul_mem _ (r.inftyBasis i).property

variable [IsScalarTower k[X] (RatFunc k) V] [IsScalarTower (infty k).integers (RatFunc k) V]

/-- **Membership at infinity in a reduced basis.** An element `u = ∑ a i • v i` of `M`, with
polynomial coordinates `a i`, satisfies `x ^ t • u ∈ N` exactly when `deg (a i) + t ≤ d i` for
every `i` with `a i ≠ 0`: in a reduced basis the degree at infinity of a sum is the maximum
of the degrees of its terms (Hess, proof of Theorem 7). -/
theorem X_zpow_smul_mem_iff [Finite ι] (u : M) (t : ℤ) :
    (RatFunc.X : RatFunc k) ^ t • (u : V) ∈ N ↔
      ∀ i, r.finiteBasis.repr u i ≠ 0 →
        ((r.finiteBasis.repr u i).natDegree : ℤ) + t ≤ r.exponent i := by
  have := Fintype.ofFinite ι
  -- the coordinates of `x ^ t • u` in the basis of `N`
  have hu : (RatFunc.X : RatFunc k) ^ t • (u : V) = ∑ i, (algebraMap k[X] (RatFunc k)
      (r.finiteBasis.repr u i) * RatFunc.X ^ (t - r.exponent i)) • (r.inftyBasis i : V) := by
    conv_lhs => rw [← r.finiteBasis.sum_repr u]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.smul_sum, coe_inftyBasis]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← algebraMap_smul (RatFunc k) (r.finiteBasis.repr u i), smul_smul, smul_smul]
    congr 1
    rw [mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel, mul_comm]
  rw [hu, sum_smul_inftyBasis_mem_iff]
  refine forall_congr' fun i => ?_
  rw [algebraMap_mul_X_zpow_mem_integers_infty_iff]
  exact imp_congr_right fun _ => by omega

/-- **The exponents of a reduced basis are invariants.** The number of exponents `d i ≥ t` is
the dimension over `k(x)` of the span of the `u ∈ M` with `x ^ t • u ∈ N`; this depends only
on `M` and `N`. -/
theorem card_le_exponent [Fintype ι] (t : ℤ) :
    Fintype.card {i // t ≤ r.exponent i} =
      Module.finrank (RatFunc k) (Submodule.span (RatFunc k)
        {u : V | u ∈ M ∧ (RatFunc.X : RatFunc k) ^ t • u ∈ N}) := by
  have hspan : Submodule.span (RatFunc k) {u : V | u ∈ M ∧ (RatFunc.X : RatFunc k) ^ t • u ∈ N} =
      Submodule.span (RatFunc k)
        (Set.range fun i : {i // t ≤ r.exponent i} => (r.finiteBasis i : V)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro u ⟨hu, hut⟩
      have h := (r.X_zpow_smul_mem_iff ⟨u, hu⟩ t).mp hut
      rw [show u = ((⟨u, hu⟩ : M) : V) from rfl, ← r.finiteBasis.sum_repr ⟨u, hu⟩]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : r.finiteBasis.repr ⟨u, hu⟩ i = 0
      · simp [hi]
      rw [← algebraMap_smul (RatFunc k)]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
      have := h i hi
      omega
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨(r.finiteBasis i).property, ?_⟩
      refine (r.X_zpow_smul_mem_iff (r.finiteBasis i) t).mpr fun j hj => ?_
      classical
      rw [Module.Basis.repr_self, Finsupp.single_apply] at hj ⊢
      split_ifs at hj ⊢ with hij
      · subst hij
        simpa using i.property
      · exact absurd rfl hj
  rw [hspan]
  exact (finrank_span_eq_card (r.linearIndependent_finiteBasis.comp Subtype.val
    Subtype.val_injective)).symm

end ReducedBasis

/-- For an antitone `d : Fin n → ℤ`, the indices with `t ≤ d i` form an initial segment. -/
private lemma lt_card_le_iff {n : ℕ} {d : Fin n → ℤ} (hd : Antitone d) (t : ℤ) (i : Fin n) :
    (i : ℕ) < Fintype.card {j // t ≤ d j} ↔ t ≤ d i := by
  classical
  rw [Fintype.card_subtype]
  constructor
  · intro h
    by_contra hti
    have hsub : (Finset.univ.filter fun j => t ≤ d j) ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hj ⊢
      by_contra hij
      exact hti (hj.trans (hd (not_lt.mp hij)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro hti
    have hsub : Finset.Iic i ⊆ (Finset.univ.filter fun j => t ≤ d j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hj ⊢
      exact hti.trans (hd hj)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

/-- **Uniqueness of the invariants.** Two reduced bases of the same pair of lattices whose
exponents are sorted in decreasing order have the same exponents. -/
theorem ReducedBasis.exponent_eq_of_antitone [IsScalarTower k[X] (RatFunc k) V]
    [IsScalarTower (infty k).integers (RatFunc k) V] {n : ℕ} {M : Submodule k[X] V}
    {N : Submodule (infty k).integers V} (r r' : ReducedBasis (Fin n) M N)
    (hr : Antitone r.exponent) (hr' : Antitone r'.exponent) : r.exponent = r'.exponent := by
  have key : ∀ t i, t ≤ r.exponent i ↔ t ≤ r'.exponent i := fun t i => by
    rw [← lt_card_le_iff hr, ← lt_card_le_iff hr', r.card_le_exponent, r'.card_le_exponent]
  funext i
  exact le_antisymm ((key _ i).mp le_rfl) ((key _ i).mpr le_rfl)

variable [IsScalarTower k[X] (RatFunc k) V] [IsScalarTower (infty k).integers (RatFunc k) V]

/-- Two lattices over `k[x]` and `𝒪_∞` with bases, spanning the same `k(x)`-subspace, have
bases of the same cardinality. -/
private lemma card_eq_of_span_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Submodule k[X] V}
    {N : Submodule (infty k).integers V} (bM : Module.Basis ι k[X] M)
    (bN : Module.Basis κ (infty k).integers N)
    (h : Submodule.span (RatFunc k) (M : Set V) = Submodule.span (RatFunc k) (N : Set V)) :
    Fintype.card ι = Fintype.card κ := by
  rw [← finrank_span_eq_card (linearIndependent_coe_basis (k := k) bM),
    ← finrank_span_eq_card (linearIndependent_coe_basis (k := k) bN), span_range_coe_basis,
    span_range_coe_basis, h]

/-- The transition matrix from a basis of `N` to a basis of `M` is invertible over `k(x)`. -/
private lemma exists_transitionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Submodule k[X] V} {N : Submodule (infty k).integers V} (bM : Module.Basis ι k[X] M)
    (bN : Module.Basis ι (infty k).integers N)
    (h : Submodule.span (RatFunc k) (M : Set V) = Submodule.span (RatFunc k) (N : Set V)) :
    ∃ T : Matrix ι ι (RatFunc k), T.det ≠ 0 ∧ ∀ i, (bM i : V) = ∑ j, T j i • (bN j : V) := by
  -- `bN` is a basis of `W = span_{k(x)} N`, and `bM` is another one
  have hliN := linearIndependent_coe_basis (k := k) bN
  let W := Submodule.span (RatFunc k) (Set.range fun i => (bN i : V))
  let eN : Module.Basis ι (RatFunc k) W := .span hliN
  have hmem : ∀ i, (bM i : V) ∈ W := fun i => by
    rw [show W = Submodule.span (RatFunc k) (N : Set V) from span_range_coe_basis bN, ← h]
    exact Submodule.subset_span (bM i).property
  let vM : ι → W := fun i => ⟨bM i, hmem i⟩
  have hliM : LinearIndependent (RatFunc k) vM :=
    LinearIndependent.of_comp W.subtype (linearIndependent_coe_basis bM)
  have : FiniteDimensional (RatFunc k) W := Module.Finite.of_basis eN
  refine ⟨eN.toMatrix vM, ?_, fun i => ?_⟩
  · rw [← Module.Basis.det_apply]
    exact ((eN.is_basis_iff_det).mp ⟨hliM, hliM.span_eq_top_of_card_eq_finrank'
      (Module.finrank_eq_card_basis eN).symm⟩).ne_zero
  · have := congrArg Subtype.val (eN.sum_toMatrix_smul_self vM i)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    refine this.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Module.Basis.span_apply]

/-- Existence of a reduced basis, for lattices with bases indexed by the same type. -/
private lemma nonempty_reducedBasis_of_basis {ι : Type*} [Finite ι]
    {M : Submodule k[X] V} {N : Submodule (infty k).integers V} (bM : Module.Basis ι k[X] M)
    (bN : Module.Basis ι (infty k).integers N)
    (h : Submodule.span (RatFunc k) (M : Set V) = Submodule.span (RatFunc k) (N : Set V)) :
    Nonempty (ReducedBasis ι M N) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨T, hT, hrel⟩ := exists_transitionMatrix bM bN h
  obtain ⟨P, d, hP, hS, hv⟩ := T.exists_det_eq_one_mul_diagonal_mem_integers_infty hT
  set S := T * P.map (algebraMap k[X] (RatFunc k)) *
    diagonal fun j => (RatFunc.X : RatFunc k) ^ d j
  -- `S` is invertible over `𝒪_∞`
  let S' : Matrix ι ι (infty k).integers := Matrix.of fun j i => ⟨S j i, hS j i⟩
  have hunit : IsUnit S'.det := by
    have h0 : S.det ≠ 0 := fun h0 => by simp [h0] at hv
    have hinv : (S.det)⁻¹ ∈ (infty k).integers := by
      rw [mem_integers_iff, map_inv₀, hv, inv_one]
    refine IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext ?_)
    simp [S', coe_det_of_mem_integers, h0]
  -- the new bases `∑ l, P l i • bM l` of `M` and `∑ j, S j i • bN j` of `N`
  let fM : Module.Basis ι k[X] M := bM.map (LinearEquiv.ofIsUnitDet (f := Matrix.toLin bM bM P)
    (v := bM) (v' := bM) (by rw [LinearMap.toMatrix_toLin, hP]; exact isUnit_one))
  let fN : Module.Basis ι (infty k).integers N := bN.map (LinearEquiv.ofIsUnitDet
    (f := Matrix.toLin bN bN S') (v := bN) (v' := bN) (by rwa [LinearMap.toMatrix_toLin]))
  have hfM : ∀ i, (fM i : V) = ∑ l, algebraMap k[X] (RatFunc k) (P l i) • (bM l : V) :=
    fun i => by simp [fM, Matrix.toLin_self]
  have hfN : ∀ i, (fN i : V) = ∑ j, S j i • (bN j : V) := fun i => by
    simp only [fN, Module.Basis.map_apply, LinearEquiv.ofIsUnitDet_apply, Matrix.toLin_self,
      Submodule.coe_sum, Submodule.coe_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← algebraMap_smul (RatFunc k)]
    rfl
  refine ⟨⟨fM, fN, d, fun i => ?_⟩⟩
  rw [hfN, hfM]
  simp only [hrel, S, mul_map_mul_diagonal_apply, Finset.smul_sum, Finset.sum_mul,
    Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring


/-- **Existence of reduced bases** (Hess, Corollaries 3 and 4). Let `M` be a finitely generated
`k[x]`-module and `N` a finitely generated `𝒪_∞`-module, both inside a `k(x)`-vector space and
spanning the same `k(x)`-subspace. Then there are a basis `v₁, …, vₙ` of `M` and integers
`d₁ ≥ ⋯ ≥ dₙ` such that `x ^ d₁ • v₁, …, x ^ dₙ • vₙ` is a basis of `N`. The integers are unique
by `TauCeti.ReducedBasis.exponent_eq_of_antitone`. -/
theorem exists_reducedBasis {M : Submodule k[X] V} {N : Submodule (infty k).integers V}
    [Module.Finite k[X] M] [Module.Finite (infty k).integers N]
    (h : Submodule.span (RatFunc k) (M : Set V) = Submodule.span (RatFunc k) (N : Set V)) :
    ∃ r : ReducedBasis (Fin (Module.finrank k[X] M)) M N, Antitone r.exponent := by
  -- both lattices are torsion free over principal ideal domains, hence free
  have : Module.IsTorsionFree k[X] V := .trans_faithfulSMul k[X] (RatFunc k) V
  have : Module.IsTorsionFree (infty k).integers V := .trans_faithfulSMul _ (RatFunc k) V
  have hcard : Module.finrank (infty k).integers N = Module.finrank k[X] M := by
    simpa using (card_eq_of_span_eq (Module.finBasis k[X] M)
      (Module.finBasis (infty k).integers N) h).symm
  obtain ⟨r⟩ := nonempty_reducedBasis_of_basis (Module.finBasis k[X] M)
    (Module.finBasisOfFinrankEq (infty k).integers N hcard) h
  -- sort the exponents in decreasing order
  refine ⟨r.reindex (Tuple.sort (OrderDual.toDual ∘ r.exponent)).symm, ?_⟩
  rw [ReducedBasis.reindex_exponent, Equiv.symm_symm]
  exact monotone_toDual_comp_iff.mp (Tuple.monotone_sort _)

end ReducedBasis

end TauCeti
