/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Evaluation determinants and linear independence of functions

A finite family of functions from an arbitrary set to a domain is linearly independent exactly when
some square evaluation matrix has a nonzero determinant. The set need not be finite.

Linear independence of functions passes between rings through a common ring of values: if
`v i : X → R` and `f : R →+* k`, `f' : R →+* L` are homomorphisms to a nontrivial commutative ring
and to a domain with `ker f' ≤ ker f`, then independence of the `f ∘ v i` over `k` gives
independence of the `f' ∘ v i` over `L` (`LinearIndependent.map_of_ker_le`). This is how linear
independence of characters in positive characteristic lifts to linear independence of Brauer
characters in characteristic zero.

In particular, let `L` be a bilinear pairing of modules over a ring `R` with values in `R`, which is
injective in the first variable, and embed `R` in a domain `K`. Then linearly independent elements
`v i` of the first module give functions `w ↦ L (v i) w` which are linearly independent over `K`
(`LinearIndependent.algebraMap_pairing`). The modules need not be finitely generated.

For a finite family of functions `v i : X → R` to a domain, only finitely many determinants over `R`
matter. So there is a single nonzero `D : R` such that every homomorphism `f` from `R` to a domain
with `f D ≠ 0` preserves and reflects the linear independence of every subfamily
(`TauCeti.exists_ne_zero_forall_linearIndepOn_comp_iff`). For `R = ℤ` this says that reduction
modulo all but finitely many primes does not change which subfamilies are independent.

## Provenance

`TauCeti.det_eval_eq_zero_iff_not_linearIndependent` adapts
`New.det_eval_eq_zero_iff_not_linearIndependent` in
`src/Lib/General/LinearAlgebra/MatrixPolynomials.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC).

`TauCeti.exists_ne_zero_forall_linearIndepOn_comp_iff` follows the plan of
`goodReduction_exists_minor_bound` and `goodReduction_rank_map_eq` in
`EnumerativeCombinatorics/HyperplaneArrangement/FiniteField.lean` in Colin Defant and AxiomProver's
*Enumerative Combinatorics* (https://github.com/AxiomMath/EnumerativeCombinatorics, commit
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache 2.0), which bounds the minors of an integer
matrix.

## References

This is the usual criterion for the linear independence of the rows of a matrix by its maximal
minors, applied to the matrix of values of the functions. The reduction of integer matrices modulo
large primes is used in this way in R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second
edition, Cambridge University Press, 2012, proof of Proposition 3.11.9.
-/

public section

open Matrix Function

/-- Functions `v j : X → k` to a domain, indexed by the finite type `n`, are linearly dependent if
and only if, for every family of points `x : n → X`, the determinant of the square evaluation
matrix `of (flip v ∘ x)`, with entries `v j (x i)`, is zero. -/
theorem TauCeti.det_eval_eq_zero_iff_not_linearIndependent {k n : Type*} [CommRing k]
    [IsDomain k] [Fintype n] [DecidableEq n] {X : Type*} {v : n → X → k} :
    (∀ x : n → X, det (of (flip v ∘ x)) = 0) ↔ ¬LinearIndependent k v := by
  refine ⟨fun h_det h_indep ↦ ?_, fun h_dep x ↦ ?_⟩
  · -- If `v` is independent, the matrix with columns `v j` has a nonzero maximal minor, and this
    -- minor is the determinant of an evaluation matrix.
    obtain ⟨e, he⟩ := h_indep.exists_det_submatrix_ne_zero_of_col (A := of (flip v))
    exact he (h_det e)
  · -- A relation among the `v i` is a relation among the columns.
    exact det_eq_zero_of_not_linearIndependent_cols fun h_cols ↦
      h_dep (.of_comp (LinearMap.funLeft k k x) h_cols)

/-- **Linear independence descends along ring homomorphisms with nested kernels.** Let
`v i : X → R` be functions to a commutative ring, `f : R →+* k` a homomorphism to a nontrivial
commutative ring and `f' : R →+* L` one to a domain, with every element killed by `f'` also killed
by `f`. If the reductions `f ∘ v i` are linearly independent over `k`, then the images `f' ∘ v i`
are linearly independent over `L`. -/
theorem LinearIndependent.map_of_ker_le {R k L ι X : Type*} [CommRing R] [CommRing k] [Nontrivial k]
    [CommRing L] [IsDomain L] {f : R →+* k} {f' : R →+* L} (hker : RingHom.ker f' ≤ RingHom.ker f)
    {v : ι → X → R} (hv : LinearIndependent k fun i x ↦ f (v i x)) :
    LinearIndependent L fun i x ↦ f' (v i x) := by
  classical
  rw [linearIndependent_iff_linearIndepOn_finset] at hv ⊢
  intro s
  -- Finitely many independent reductions have a nonzero maximal minor, the image under `f` of a
  -- determinant over `R`; that one is then not killed by `f'` either.
  obtain ⟨e, he⟩ := (hv s).linearIndependent.exists_det_submatrix_ne_zero
    (A := (of fun (i : s) x ↦ v i x).map f)
  rw [← f.map_det_submatrix] at he
  have he' : f' ((of fun (i : s) x ↦ v i x).submatrix id e).det ≠ 0 := fun h ↦ he (hker h)
  rw [f'.map_det_submatrix] at he'
  exact .of_comp (LinearMap.funLeft L L e) (linearIndependent_rows_of_det_ne_zero he')

/-- **Linear independence under reduction.** For a finite family of functions `v i : X → R` to a
domain `R` there is a nonzero `D : R` such that, for every ring homomorphism `f` from `R` to a
domain with `f D ≠ 0` and every set `s` of indices, the functions `f ∘ v i`, `i ∈ s`, are linearly
independent exactly when the functions `v i`, `i ∈ s`, are. -/
theorem TauCeti.exists_ne_zero_forall_linearIndepOn_comp_iff.{u} {R ι X : Type*} [CommRing R]
    [IsDomain R] [Finite ι] (v : ι → X → R) :
    ∃ D : R, D ≠ 0 ∧ ∀ (L : Type u) [CommRing L] [IsDomain L] (f : R →+* L), f D ≠ 0 →
      ∀ s : Set ι, LinearIndepOn L (fun i ↦ f ∘ v i) s ↔ LinearIndepOn R v s := by
  classical
  have := Fintype.ofFinite ι
  -- For one independent set `s`, take `D` to be a nonzero maximal minor.
  have key (s : Set ι) : ∃ D : R, D ≠ 0 ∧ ∀ (L : Type u) [CommRing L] [IsDomain L] (f : R →+* L),
      f D ≠ 0 → LinearIndepOn R v s → LinearIndepOn L (fun i ↦ f ∘ v i) s := by
    by_cases hs : LinearIndepOn R v s
    · obtain ⟨e, he⟩ := LinearIndependent.exists_det_submatrix_ne_zero
        (A := of fun (i : s) x ↦ v i x) hs
      refine ⟨_, he, fun L _ _ f hf _ ↦ ?_⟩
      rw [f.map_det_submatrix] at hf
      exact .of_comp (LinearMap.funLeft L L e) (linearIndependent_rows_of_det_ne_zero hf)
    · exact ⟨1, one_ne_zero, fun _ _ _ _ _ h ↦ absurd h hs⟩
  choose D hD hDf using key
  refine ⟨∏ s, D s, Finset.prod_ne_zero_iff.2 fun s _ ↦ hD s, fun L _ _ f hf s ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · -- Independence of the images always gives independence over the domain `R`.
    refine LinearIndependent.map_of_ker_le (f := f) (f' := .id R) ?_ h
    rw [(RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id]
    exact bot_le
  · rw [map_prod, Finset.prod_ne_zero_iff] at hf
    exact hDf s L f (hf s (Finset.mem_univ s))

/-- **Independent elements pair by independent functions, over a domain containing the ring.** Let
`L` be a bilinear pairing of modules over `R`, injective in the first variable, and let `K` be a
domain which is a faithful `R`-algebra. If the elements `v i` are linearly independent over `R`,
then the functions `w ↦ L (v i) w` with values in `K` are linearly independent over `K`. -/
theorem LinearIndependent.algebraMap_pairing {R K κ V W : Type*} [CommRing R] [CommRing K]
    [IsDomain K] [Algebra R K] [FaithfulSMul R K] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
    [Module R W] {L : V →ₗ[R] W →ₗ[R] R} (hL : Function.Injective L) {v : κ → V}
    (hv : LinearIndependent R v) : LinearIndependent K fun i w ↦ algebraMap R K (L (v i) w) := by
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  have h : LinearIndependent R fun i ↦ ⇑(L (v i)) :=
    hv.map_injOn (LinearMap.ltoFun R W R R ∘ₗ L) (DFunLike.coe_injective.comp hL).injOn
  refine h.map_of_ker_le (f := .id R) (f' := algebraMap R K) ?_
  rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R K)]
  exact bot_le
