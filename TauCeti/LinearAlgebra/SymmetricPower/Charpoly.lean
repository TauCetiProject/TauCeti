/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.Data.Fintype.Vector
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.LinearAlgebra.Basis.Triangular
import TauCeti.LinearAlgebra.Eigenspace.Triangularization
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.Order.Preorder.Finite
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.Algebra.Polynomial.Splits

/-!
# Characteristic polynomials on symmetric powers

Let `f` be an endomorphism of a finite free module `M` over a commutative ring `R`, and `K` a field
over `R` in which the characteristic polynomial of `f` becomes `∏ i, (X - α i)`. Then the
characteristic polynomial of the endomorphism `Sym^n f` induced on the `n`-th symmetric power
becomes `∏_s (X - ∏_{i ∈ s} α i)` over `K`, the product running over the unordered `n`-tuples `s`
of indices, with repetitions allowed (`LinearMap.map_charpoly_symmetricPower_map_of_eq_prod`). So
if `α₁, …, α_d` are the eigenvalues of `f`, listed with multiplicity, the eigenvalues of `Sym^n f`
are the products `α_{i₁} ⋯ α_{iₙ}` over `i₁ ≤ ⋯ ≤ iₙ`, each counted once. This holds whether or
not `f` is diagonalizable, so it applies to unipotent elements in characteristic `p`, where
`Sym^n f` is not semisimple. In rank two it reads `∏_{j=0}^{n} (X - α^{n-j} β^j)`
(`LinearMap.map_charpoly_symmetricPower_map`).

Over `K`, Schur triangularization (`LinearMap.exists_basis_apply_sub_smul_mem_flag`) gives a basis
`e₁, …, e_d` in which `f` is upper triangular with diagonal `α`. Then `Sym^n f` is triangular in
the induced basis of monomials `e_s = e_{i₁} ⋯ e_{iₙ}`: expanding `f(e_{i₁}) ⋯ f(e_{iₙ})` gives
`α_{i₁} ⋯ α_{iₙ} e_s` plus monomials in which some index has decreased, so whose index sum
`i₁ + ⋯ + iₙ` is smaller. The diagonal entries are the products `∏_{i ∈ s} α i`
(`Module.Basis.charpoly_symmetricPower_map_eq_prod_of_sub_smul_mem_flag`). The matrix of `Sym^n f`
is moved between `R` and `K`, and between bases, by
`RingHom.map_linearMap_toMatrix_symmetricPower_map`.

## Main results

* `Module.Basis.charpoly_symmetricPower_map_eq_prod_of_sub_smul_mem_flag`: if `f` is triangular
  with respect to the flag of a basis, with diagonal `c`, the characteristic polynomial of
  `Sym^n f` is `∏_s (X - ∏_{i ∈ s} c i)`.
* `LinearMap.map_charpoly_symmetricPower_map_of_eq_prod`: if the characteristic polynomial of `f`
  maps to `∏ i, (X - α i)` over a field `K`, that of `Sym^n f` maps to `∏_s (X - ∏_{i ∈ s} α i)`.
* `LinearMap.mem_aroots_charpoly_symmetricPower_map_iff`: over a field in which the
  characteristic polynomial of `f` splits, the eigenvalues of `Sym^n f` are the products of the
  unordered `n`-tuples of eigenvalues of `f`.
* `LinearMap.map_charpoly_symmetricPower_map`: if the characteristic polynomial of `f` maps to
  `(X - α) (X - β)` over a field `K`, that of `Sym^n f` maps to `∏_{j=0}^{n} (X - α^{n-j} β^j)`.

## References

* W. Fulton, J. Harris, *Representation Theory: A First Course*, Springer GTM 129 (1991),
  Exercise 6.12 and §11.1, for the eigenvalues of the symmetric powers of the standard
  representation of `GL₂`.
-/

public section

open Module Polynomial

/-! ### Symmetric powers of triangular endomorphisms -/

namespace Module.Basis

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {d n : ℕ}

/-- The sum of the members of an unordered tuple of indices `< d`, the potential along which a
symmetric power of a triangular endomorphism is triangular. -/
private def symIndexSum (s : Sym (Fin d) n) : ℕ :=
  ((s : Multiset (Fin d)).map Fin.val).sum

private theorem symIndexSum_ofFn (p : Fin n → Fin d) :
    symIndexSum (Sym.ofFn p) = ∑ i, (p i : ℕ) := by
  simp [symIndexSum, Sym.coe_ofFn, List.sum_ofFn]

/-- In a product `∏ i, A (p i) (q i)` of entries of an upper-triangular matrix that does not vanish,
every `p i` is at most `q i`. So the members of `p` sum to at most those of `q`, with equality only
if `p = q`. -/
private theorem symIndexSum_le_of_prod_ne_zero {A : Matrix (Fin d) (Fin d) R}
    (hA : A.IsUpperTriangular) {p q : Fin n → Fin d} (h : ∏ i, A (p i) (q i) ≠ 0) :
    symIndexSum (Sym.ofFn p) ≤ symIndexSum (Sym.ofFn q) ∧
      (symIndexSum (Sym.ofFn p) = symIndexSum (Sym.ofFn q) → p = q) := by
  have hle (i : Fin n) : (p i : ℕ) ≤ q i :=
    not_lt.1 fun hlt ↦ h (Finset.prod_eq_zero (Finset.mem_univ i) (hA hlt))
  rw [symIndexSum_ofFn, symIndexSum_ofFn]
  refine ⟨Finset.sum_le_sum fun i _ ↦ hle i, fun heq ↦ funext fun i ↦ Fin.ext ?_⟩
  exact (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).1 heq i (Finset.mem_univ i)

variable (b : Basis (Fin d) R M) {f : M →ₗ[R] M}

/-- If the matrix of `f` in `b` is upper triangular, a nonzero off-diagonal entry of the matrix
of `Sym^n f` in the induced basis increases the potential `symIndexSum`. -/
private theorem symIndexSum_lt_of_toMatrix_symmetricPower_map_ne_zero
    (hf : (LinearMap.toMatrix b b f).IsUpperTriangular) {s t : Sym (Fin d) n}
    (h : LinearMap.toMatrix (b.symmetricPower n) (b.symmetricPower n)
      (SymmetricPower.map (ι := Fin n) f) s t ≠ 0) (hst : s ≠ t) :
    symIndexSum s < symIndexSum t := by
  rw [b.linearMap_toMatrix_symmetricPower_map_apply] at h
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain rfl := (Finset.mem_filter.1 hp).2
  set q := Function.surjInv Sym.ofFn_surjective t
  have ht : Sym.ofFn q = t := Function.surjInv_eq Sym.ofFn_surjective t
  obtain ⟨hle, heq⟩ := symIndexSum_le_of_prod_ne_zero hf hne
  rw [ht] at hle heq
  exact hle.lt_of_ne fun h ↦ hst ((congrArg Sym.ofFn (heq h)).trans ht)

/-- If the matrix of `f` in `b` is upper triangular, the diagonal entry at `s` of the matrix of
`Sym^n f` in the induced basis is the product of the diagonal entries of `f` listed by `s`. -/
private theorem toMatrix_symmetricPower_map_apply_self
    (hf : (LinearMap.toMatrix b b f).IsUpperTriangular) (s : Sym (Fin d) n) :
    LinearMap.toMatrix (b.symmetricPower n) (b.symmetricPower n)
        (SymmetricPower.map (ι := Fin n) f) s s =
      ((s : Multiset (Fin d)).map fun i ↦ LinearMap.toMatrix b b f i i).prod := by
  set q := Function.surjInv Sym.ofFn_surjective s
  have hq : Sym.ofFn q = s := Function.surjInv_eq Sym.ofFn_surjective s
  rw [b.linearMap_toMatrix_symmetricPower_map_apply,
    Finset.sum_eq_single_of_mem q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩) ?_]
  · conv_rhs => rw [← hq]
    simp [q, Sym.coe_ofFn, List.prod_ofFn]
  · -- every other ordering `p` of `s` has the same potential, so some factor vanishes
    intro p hp hpq
    by_contra hne
    obtain ⟨-, heq⟩ := symIndexSum_le_of_prod_ne_zero hf hne
    exact hpq (heq (by rw [(Finset.mem_filter.1 hp).2, hq]))

/-- **The characteristic polynomial of a symmetric power of a triangular endomorphism.** If each
`f (b j) - c j • b j` lies in the span `b.flag j.castSucc` of the earlier basis vectors, then the
characteristic polynomial of `Sym^n f` is the product of the `X - C (∏_{i ∈ s} c i)` over the
unordered `n`-tuples `s` of basis indices, counted once each. -/
theorem charpoly_symmetricPower_map_eq_prod_of_sub_smul_mem_flag [Module.Free R M]
    [Module.Finite R M] {c : Fin d → R}
    (h : ∀ j, f (b j) - c j • b j ∈ b.flag j.castSucc) (n : ℕ) :
    (SymmetricPower.map (ι := Fin n) f).charpoly =
      ∏ s : Sym (Fin d) n, (X - C ((s : Multiset (Fin d)).map c).prod) := by
  have hf := b.linearMap_toMatrix_isUpperTriangular_of_sub_smul_mem_flag h
  -- the matrix of `Sym^n f` is block triangular for an injective ranking refining the potential
  obtain ⟨g, hg, hlt⟩ := TauCeti.exists_injective_nat_lt_of_apply_lt (symIndexSum (d := d) (n := n))
  have htri : (LinearMap.toMatrix (b.symmetricPower n) (b.symmetricPower n)
      (SymmetricPower.map (ι := Fin n) f)).BlockTriangular g := by
    intro s t (hts : g t < g s)
    by_contra hne
    obtain rfl | hst := eq_or_ne s t
    · exact hts.false
    · exact (hlt _ _ (b.symIndexSum_lt_of_toMatrix_symmetricPower_map_ne_zero hf hne hst)).asymm hts
  rw [← LinearMap.charpoly_toMatrix _ (b.symmetricPower n), htri.charpoly_eq_prod_diag hg]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [b.toMatrix_symmetricPower_map_apply_self hf]
  simp only [b.linearMap_toMatrix_apply_self_of_sub_smul_mem_flag h]

end Module.Basis

/-- **The characteristic polynomial of a symmetric power.** Let `f` be an endomorphism of a finite
free module over a commutative ring `R`, and `K` a field over `R` in which the characteristic
polynomial of `f` becomes `∏ i, (X - α i)`. Then the characteristic polynomial of `Sym^n f`
becomes `∏_s (X - ∏_{i ∈ s} α i)` in `K`, the product running over the unordered `n`-tuples `s`
of indices. No diagonalizability of `f` is assumed. -/
theorem LinearMap.map_charpoly_symmetricPower_map_of_eq_prod {R K M ι : Type*} [CommRing R]
    [Field K] [Algebra R K] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [Fintype ι] [DecidableEq ι] (f : M →ₗ[R] M) (α : ι → K)
    (h : f.charpoly.map (algebraMap R K) = ∏ i, (X - C (α i))) (n : ℕ) :
    (SymmetricPower.map (ι := Fin n) f).charpoly.map (algebraMap R K) =
      ∏ s : Sym ι n, (X - C ((s : Multiset ι).map α).prod) := by
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  let b := Module.finBasis R M
  let A := (LinearMap.toMatrix b b f).map (algebraMap R K)
  have hA : A.mulVecLin.charpoly = ∏ i, (X - C (α i)) := by
    rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_map, LinearMap.charpoly_toMatrix, h]
  -- extend the scalars to `K`, through the matrix `A` of `f` in the basis `b`
  have hbase : (SymmetricPower.map (ι := Fin n) f).charpoly.map (algebraMap R K) =
      (SymmetricPower.map (ι := Fin n) A.mulVecLin).charpoly := by
    rw [← LinearMap.charpoly_toMatrix _ (b.symmetricPower n), ← Matrix.charpoly_map,
      (algebraMap R K).map_linearMap_toMatrix_symmetricPower_map b
        (Pi.basisFun K (Fin (Module.finrank R M))) f A.mulVecLin
        (by simp [A, LinearMap.toMatrix_eq_toMatrix']),
      LinearMap.charpoly_toMatrix]
  -- index the roots `α` by the basis indices, then triangularize `A` with that diagonal
  have hcard : Fintype.card ι = Module.finrank R M := by
    have := congrArg natDegree hA
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun,
      natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)] at this
    simpa using this.symm
  let e := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨c, hc⟩ := A.mulVecLin.exists_basis_apply_sub_smul_mem_flag (Module.finrank_fin_fun K)
    (α := α ∘ e) (by
      rw [hA, Polynomial.roots_prod_X_sub_C_map, ← Multiset.map_map, Multiset.map_univ_val_equiv])
  rw [hbase, c.charpoly_symmetricPower_map_eq_prod_of_sub_smul_mem_flag hc n]
  refine Fintype.prod_equiv (Sym.equivCongr e) _ _ fun s ↦ ?_
  simp [Sym.equivCongr, Multiset.map_map]

/-- **The eigenvalues of a symmetric power.** Over a field `Ω` in which the characteristic
polynomial of `f` splits, the roots of the characteristic polynomial of `Sym^n f` are exactly the
products `∏_{α ∈ s} α` of the unordered `n`-tuples `s` of roots of that of `f`, with repetitions
allowed. -/
theorem LinearMap.mem_aroots_charpoly_symmetricPower_map_iff {R Ω M : Type*} [CommRing R]
    [Field Ω] [Algebra R Ω] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {f : M →ₗ[R] M} (hf : (f.charpoly.map (algebraMap R Ω)).Splits) (n : ℕ) {γ : Ω} :
    γ ∈ (SymmetricPower.map (ι := Fin n) f).charpoly.aroots Ω ↔
      ∃ s : Sym Ω n, (∀ α ∈ s, α ∈ f.charpoly.aroots Ω) ∧ (s : Multiset Ω).prod = γ := by
  have : Nontrivial R := (algebraMap R Ω).domain_nontrivial
  obtain ⟨k, α, hα⟩ : ∃ k, ∃ α : Fin k → Ω, f.charpoly.map (algebraMap R Ω) = ∏ i, (X - C (α i)) :=
    ⟨_, hf.exists_eq_prod_X_sub_C (f.charpoly_monic.map _)⟩
  have hroots : f.charpoly.aroots Ω = Finset.univ.val.map α := by
    rw [aroots_def, hα, Polynomial.roots_prod_X_sub_C_map]
  rw [aroots_def, f.map_charpoly_symmetricPower_map_of_eq_prod α hα n,
    Polynomial.roots_prod_X_sub_C_map, Multiset.mem_map, hroots]
  constructor
  · rintro ⟨s, -, rfl⟩
    refine ⟨s.map α, fun x hx ↦ ?_, by simp⟩
    obtain ⟨i, -, rfl⟩ := Sym.mem_map.1 hx
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨s, rfl⟩ := (Sym.mem_range_map α).2 fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (hs x hx)
      exact Set.mem_range_self i
    exact ⟨s, Finset.mem_univ _, by simp⟩

/-- **The characteristic polynomial on the symmetric powers of a rank-two module.** Let `f` be an
endomorphism of a finite free module over a commutative ring `R`, and `K` a field over `R` in which
the characteristic polynomial of `f` becomes `(X - α) (X - β)`, so that `M` has rank two. Then the
characteristic polynomial of `Sym^n f` becomes `∏_{j=0}^{n} (X - α^{n-j} β^j)` in `K`. No
diagonalizability of `f` is assumed. -/
theorem LinearMap.map_charpoly_symmetricPower_map {R K M : Type*} [CommRing R] [Field K]
    [Algebra R K] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (f : M →ₗ[R] M) {α β : K} (h : f.charpoly.map (algebraMap R K) = (X - C α) * (X - C β))
    (n : ℕ) :
    (SymmetricPower.map (ι := Fin n) f).charpoly.map (algebraMap R K) =
      ∏ j ∈ Finset.range (n + 1), (X - C (α ^ (n - j) * β ^ j)) := by
  rw [f.map_charpoly_symmetricPower_map_of_eq_prod ![α, β] (by simp [h, Fin.prod_univ_two]) n,
    ← Fin.prod_univ_eq_prod_range (fun j ↦ X - C (α ^ (n - j) * β ^ j)) (n + 1),
    ← Equiv.prod_comp Fin.revPerm]
  -- an unordered `n`-tuple of `Fin 2` is determined by its number `j` of zeros
  refine Fintype.prod_equiv (TauCeti.symFinTwoEquiv n) _ _ fun s ↦ ?_
  obtain ⟨j, rfl⟩ := (TauCeti.symFinTwoEquiv n).symm.surjective s
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  simp only [Equiv.apply_symm_apply, Fin.revPerm_apply, Fin.val_rev,
    TauCeti.coe_symFinTwoEquiv_symm_apply, Multiset.map_add, Multiset.map_replicate,
    Multiset.prod_add, Multiset.prod_replicate, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show n - (n + 1 - (j + 1)) = j by omega, show n + 1 - (j + 1) = n - j by omega]
