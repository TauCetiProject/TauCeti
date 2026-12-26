/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Matrix modules

A family `y : n → P` in a module over a ring `A` satisfying `yᵢ = ∑ⱼ Bᵢⱼ • yⱼ` is exactly a
fixed point of Mathlib's `Matrix n n A`-action on `n → P` (`Matrix.Module.matrixModule`), so it
is killed by `1 - B`. If `1 - B` is a unit, `y` vanishes.

This is pure algebra: `P` carries no topology and `A` need not be commutative. Criteria producing
`IsUnit (1 - B)`, such as topological nilpotence of the entries of `B`, live elsewhere, so this
statement applies to abstract subquotients without importing them.

The scoped column action on `ι → R` agrees with the matrix-to-endomorphism algebra
equivalence; in particular its action map is bijective. This identifies the matrix module
used by matrix Morita equivalence with the usual full endomorphism representation. More generally,
a matrix over `R` acts on `Sⁿ`, for an `R`-algebra `S`, as its image over `S` acting through
`Matrix.toLin'`.

The `Mₙ(R)`-linear map `f.mapMatrixModule ι : Mⁿ → Nⁿ` induced by `f : M → N` is, as an
`R`-linear map, `f.compLeft ι`, so Mathlib's API for `LinearMap.compLeft` (for instance
`LinearMap.range_compLeft`) applies to it; and it is injective when `f` is.

The graph `Matrix.piGraph u P = {(x, u • x) : x ∈ P^ι}` of the action of a square matrix `u` on
`V^ι`, over the coordinatewise power of a submodule `P`, is isomorphic to `P^ι`. When `2` and `u`
are invertible, the graphs of `u` and `-u` meet only in zero: a vector `x` with `u • x = -u • x`
satisfies `2 • u • x = 0`.

A matrix whose entries are divisible by `b` acts by zero on `(R ⧸ (b))ⁿ`; so two matrices
congruent modulo `a` act alike on `(O' ⧸ (e a))ⁿ` after mapping their entries along `e : O → O'`.

Changing a family `v` by the rows of a matrix, `vⱼ ↦ ∑ i, A j i • vᵢ`, is compatible with matrix
multiplication: changing by `A` and then by `B` is changing by `B * A`. In an algebra, if the
products `x i * y j` expand in a family `z` through a matrix `C`, then so does the product of any
two combinations of the `x i` and the `y j`, with coefficients `(a ⊗ b) ᵥ* C`.

## Main results

* `TauCeti.eq_zero_of_isUnit_one_sub_of_forall_eq_sum_smul`: a family fixed by `B` vanishes as
  soon as `1 - B` is a unit.
* `Matrix.sum_mul_apply_smul`: two successive changes of a family by matrices `A` and then `B`
  are the change by `B * A`.
* `Matrix.sum_vecMul_smul_eq_sum_smul_mul_sum_smul`: products of combinations expand through the
  matrix that expands the products of the basic elements.
* `Matrix.Module.smul_eq_toLin'_map`: a matrix over `R` acts on `Sⁿ`, for an `R`-algebra `S`,
  as its image over `S`.
* `LinearMap.restrictScalars_mapMatrixModule`, `LinearMap.mapMatrixModule_injective`: the map
  `f.mapMatrixModule ι` is `f` applied in each coordinate, and is injective when `f` is.
* `Matrix.piGraph`, `Matrix.mem_piGraph_iff`: the graph of a matrix action over `P^ι`.
* `Matrix.disjoint_piGraph_neg`: the graphs of an invertible matrix and of its negative meet only
  in zero when `2` is invertible.
* `Matrix.finrank_piGraph`: the graph over `P^ι` has dimension `card ι * dim P`.
* `Matrix.smul_eq_zero_of_dvd`, `Matrix.map_smul_eq_of_dvd_sub`,
  `Matrix.map_smul_eq_self_of_dvd_sub_one`: matrices congruent modulo `a` act alike on
  `(O' ⧸ (e a))ⁿ`.

## References

* [S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert],
  §3.7.2/1, where this is the algebraic engine behind closedness of finitely generated
  submodules.
-/

public section

open scoped Matrix.Module

namespace TauCeti

/-- **A family fixed by a matrix vanishes when `1 - B` is a unit.** If `y : n → P` satisfies
`yᵢ = ∑ⱼ Bᵢⱼ • yⱼ` for every `i` and `1 - B` is invertible in `Matrix n n A`, then `y = 0`. The
ring `A` need not be commutative. -/
theorem eq_zero_of_isUnit_one_sub_of_forall_eq_sum_smul {A : Type*} [Ring A] {n : Type*}
    [Fintype n] [DecidableEq n] {P : Type*} [AddCommGroup P] [Module A P]
    {B : Matrix n n A} (hU : IsUnit (1 - B))
    {y : n → P} (hy : ∀ i, y i = ∑ j, B i j • y j) : y = 0 := by
  refine hU.smul_eq_zero.mp ?_
  rw [sub_smul, one_smul, sub_eq_zero]
  ext i
  rw [Matrix.Module.smul_apply, ← hy i]

end TauCeti

/-- Two successive changes of frame, by `A` and then by `B`, are the change of frame by `B * A`. -/
theorem Matrix.sum_mul_apply_smul {R M ι κ μ : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Fintype ι] [Fintype κ] (B : Matrix μ κ R) (A : Matrix κ ι R) (v : ι → M)
    (j : μ) : ∑ l, (B * A) j l • v l = ∑ i, B j i • ∑ l, A i l • v l := by
  simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

open Matrix in
/-- **Expanding a product of two combinations.** In an `R`-algebra `A`, if the products
`x i * y j` expand as `∑ k, C (i, j) k • z k`, then for all coefficients `a` and `b` the product
`(∑ i, a i • x i) * (∑ j, b j • y j)` is the combination of the `z k` with coefficients
`(a ⊗ b) ᵥ* C`. -/
theorem Matrix.sum_vecMul_smul_eq_sum_smul_mul_sum_smul {R A ι κ μ : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Fintype ι] [Fintype κ] [Fintype μ] {x : ι → A} {y : κ → A}
    {z : μ → A} {C : Matrix (ι × κ) μ R} (hC : ∀ p, x p.1 * y p.2 = ∑ k, C p k • z k)
    (a : ι → R) (b : κ → R) :
    ∑ k, ((fun p : ι × κ ↦ a p.1 * b p.2) ᵥ* C) k • z k = (∑ i, a i • x i) * ∑ j, b j • y j := by
  -- Expand through `C` as the change of frame by the single row `a ⊗ b`, then by `C`.
  have h := Matrix.sum_mul_apply_smul (replicateRow Unit fun p : ι × κ ↦ a p.1 * b p.2) C z ()
  rw [← replicateRow_vecMul] at h
  simp only [replicateRow_apply] at h
  rw [h, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_congr _ _ fun p ↦ by rw [smul_mul_smul_comm, hC]

namespace Matrix.Module

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The scoped column action agrees with the usual matrix-to-endomorphism equivalence. -/
theorem lsmul_eq_toLinAlgEquiv' :
    (Algebra.lsmul R R (ι → R) : Matrix ι ι R →ₐ[R] _) =
      Matrix.toLinAlgEquiv'.toAlgHom := by
  ext a v i
  simp [Matrix.Module.smul_apply, Matrix.mulVec, dotProduct]

/-- The native column action is the full endomorphism algebra of the column space. -/
theorem lsmul_bijective :
    Function.Bijective (Algebra.lsmul R R (ι → R) : Matrix ι ι R →ₐ[R] _) := by
  rw [lsmul_eq_toLinAlgEquiv']
  exact Matrix.toLinAlgEquiv'.bijective

/-- For an `R`-algebra `S`, the scoped column action of a matrix `A` over `R` on `Sⁿ` is the action
of its image over `S`. -/
theorem smul_eq_toLin'_map {S : Type*} [CommRing S] [Algebra R S] (A : Matrix ι ι R) (m : ι → S) :
    A • m = Matrix.toLin' (A.map (algebraMap R S)) m := by
  ext i
  simp [Matrix.mulVec_apply_eq_sum, Algebra.smul_def]

end Matrix.Module

namespace LinearMap

variable {R ι M N : Type*} [Ring R] [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- As an `R`-linear map, the `Mₙ(R)`-linear map `f.mapMatrixModule ι` is `f.compLeft ι`: `f`
applied in each coordinate. -/
@[simp]
theorem restrictScalars_mapMatrixModule (f : M →ₗ[R] N) :
    (f.mapMatrixModule ι).restrictScalars R = f.compLeft ι :=
  (rfl)

/-- Applying an injective map in each coordinate is injective. -/
theorem mapMatrixModule_injective {f : M →ₗ[R] N} (hf : Function.Injective f) :
    Function.Injective (f.mapMatrixModule ι) :=
  fun _ _ h ↦ funext fun i ↦ hf (by simpa using congr_fun h i)

end LinearMap

namespace Matrix

section CommRing

variable {ι k V : Type*} [Fintype ι] [DecidableEq ι] [CommRing k] [AddCommGroup V] [Module k V]

/-- The graph `{(x, u • x) : x ∈ P^ι}` of the action of a square matrix `u` on `V^ι`, restricted
to the coordinatewise power `P^ι` of a submodule `P`. -/
def piGraph (u : Matrix ι ι k) (P : Submodule k V) : Submodule k ((ι → V) × (ι → V)) :=
  (Submodule.pi Set.univ fun _ ↦ P).map (LinearMap.id.prod (Algebra.lsmul k k (ι → V) u))

/-- A pair lies in the graph of `u` over `P^ι` when its first component lies in `P^ι` and its
second is the image of the first under `u`. -/
@[simp]
theorem mem_piGraph_iff {u : Matrix ι ι k} {P : Submodule k V} {p : (ι → V) × (ι → V)} :
    p ∈ u.piGraph P ↔ (∀ i, p.1 i ∈ P) ∧ p.2 = u • p.1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i ↦ hx i trivial, rfl⟩
  · rintro ⟨hp, h⟩
    exact ⟨p.1, fun i _ ↦ hp i, Prod.ext rfl h.symm⟩

/-- When `2` is invertible, the graphs of an invertible matrix and of its negative meet only in
zero. -/
theorem disjoint_piGraph_neg [Invertible (2 : k)] {u : Matrix ι ι k} (hu : IsUnit u)
    (P Q : Submodule k V) : Disjoint (u.piGraph P) ((-u).piGraph Q) := by
  rw [Submodule.disjoint_def]
  rintro p hp hq
  rw [mem_piGraph_iff] at hp hq
  have h : u • p.1 = -(u • p.1) := hp.2.symm.trans (hq.2.trans (neg_smul u p.1))
  have h2 : (2 : k) • u • p.1 = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  have hu' : u • p.1 = 0 := by
    simpa using congr(⅟(2 : k) • $h2)
  have h1 : p.1 = 0 := (hu.smul_left_cancel).mp (hu'.trans (smul_zero u).symm)
  exact Prod.ext h1 (hp.2.trans hu')

end CommRing

section Field

variable {ι k V : Type*} [Fintype ι] [DecidableEq ι] [Field k] [AddCommGroup V] [Module k V]

/-- The graph of a matrix action over `P^ι` has dimension `card ι * dim P`. -/
theorem finrank_piGraph (u : Matrix ι ι k) (P : Submodule k V) :
    Module.finrank k (u.piGraph P) = Fintype.card ι * Module.finrank k P := by
  have hinj : Function.Injective (LinearMap.id.prod (Algebra.lsmul k k (ι → V) u)) :=
    fun x y h ↦ congr_arg Prod.fst h
  have hsub : Function.Injective (P.subtype.compLeft ι) :=
    fun x y h ↦ funext fun i ↦ P.subtype_injective (congr_fun h i)
  have hpi : Submodule.pi Set.univ (fun _ : ι ↦ P) = LinearMap.range (P.subtype.compLeft ι) := by
    rw [LinearMap.range_compLeft, P.range_subtype]
  rw [piGraph, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, hpi,
    LinearMap.finrank_range_of_inj hsub]
  by_cases hP : Module.Finite k P
  · rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · -- `P` is infinite-dimensional, and so is `P^ι` when `ι` is nonempty: both sides are `0`.
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [Module.finrank_zero_of_subsingleton]
    · obtain ⟨i⟩ := hι
      have hfin : ¬Module.Finite k (ι → P) := fun h ↦
        hP (.of_surjective _ (LinearMap.proj_surjective (R := k) (φ := fun _ ↦ P) i))
      rw [Module.finrank_of_not_finite hP, mul_zero, Module.finrank_of_not_finite hfin]

end Field

end Matrix

namespace Matrix

section Congruence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix whose entries are all divisible by `b` acts by zero on `(R ⧸ (b))ⁿ`. -/
theorem smul_eq_zero_of_dvd {R : Type*} [CommRing R] {b : R} {M : Matrix n n R}
    (hM : ∀ p s, b ∣ M p s) (v : n → R ⧸ Ideal.span {b}) : M • v = 0 := by
  ext p
  rw [Matrix.Module.smul_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  obtain ⟨c, hc⟩ := hM p s
  rw [hc, mul_comm, mul_smul, Module.isTorsionBy_quotient_span_singleton b (x := v s), smul_zero]

/-- Two matrices congruent modulo `a` entrywise act alike on `(O' ⧸ (e a))ⁿ` after mapping along
`e : O →+* O'`. -/
theorem map_smul_eq_of_dvd_sub {O O' : Type*} [CommRing O] [CommRing O'] {a : O}
    {M M' : Matrix n n O} (h : ∀ p s, a ∣ M p s - M' p s) (e : O →+* O')
    (v : n → O' ⧸ Ideal.span {e a}) : M.map e • v = M'.map e • v := by
  rw [← sub_eq_zero, ← sub_smul]
  refine smul_eq_zero_of_dvd (fun p s ↦ ?_) v
  rw [Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, ← map_sub]
  exact map_dvd e (h p s)

/-- A matrix congruent to the identity modulo `a` acts trivially on `(O' ⧸ (e a))ⁿ`. -/
theorem map_smul_eq_self_of_dvd_sub_one {O O' : Type*} [CommRing O] [CommRing O']
    {a : O} {M : Matrix n n O} (hM : ∀ p s, a ∣ M p s - (1 : Matrix n n O) p s) (e : O →+* O')
    (v : n → O' ⧸ Ideal.span {e a}) : M.map e • v = v := by
  rw [map_smul_eq_of_dvd_sub hM e v, Matrix.map_one e (map_zero e) (map_one e), one_smul]

end Congruence

end Matrix
