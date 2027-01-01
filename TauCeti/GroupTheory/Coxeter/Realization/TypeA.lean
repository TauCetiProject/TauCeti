/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.GroupTheory.Coxeter.Realization.Demazure
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.RingTheory.MvPolynomial.Demazure.Basic
import TauCeti.RepresentationTheory.PermutationModule

/-!
# The `gl_n` realization of the Coxeter matrix of type `A_{n-1}`

Over any commutative ring `k`, the free module `X = k^n` with basis `x_1, …, x_n` carries the
*`gl_n` realization* of the Coxeter matrix `A_{n-1}`: the root and the coroot of the `i`-th simple
reflection are `α_i = x_i - x_{i+1}` and `α_i^∨ = x_i^* - x_{i+1}^*`. Its reflection `s_i` swaps
`x_i` and `x_{i+1}`, so the representation of the symmetric group `S_n` (the Coxeter group of type
`A_{n-1}`, `TauCeti.permCoxeterSystem`) attached to it is the permutation representation
`σ x_a = x_{σ a}`. Its polynomial ring `Sym_k(X)` is the polynomial ring `k[x_1, …, x_n]`, with
`S_n` permuting the variables, and its Demazure operators are the divided differences
`f ↦ (f - s_i f) / (x_i - x_{i+1})` of `k[x_1, …, x_n]`, `TauCeti.adjDemazure`.

The `gl_n` realization is defined over every commutative ring, and it keeps its good properties
there: it is symmetric, with Cartan matrix the Cartan matrix of type `A_{n-1}`, it is faithful as
soon as `k` is nontrivial, and it is Demazure surjective, since the coordinate form `x_i^*` takes
the value `1` on `α_i` and `α_i^∨` takes the value `1` on `x_i`. So the Demazure operators of every
simple reflection are defined and `k[x_1, …, x_n]` is free of rank two over the invariants of each
simple reflection (`CoxeterMatrix.Realization.DemazureSurjective.free_invariants`, and
`CoxeterMatrix.Realization.DemazureSurjective.finrank_invariants` for the rank over nontrivial
`k`), over every `k`, including `ℤ` and fields of characteristic `2`. This is the realization from
which type `A` Soergel bimodules, Rouquier complexes and triply graded link homology are built. It
is faithful on `k^n`, but not on the span of the roots in general: for `n = 2` and `k = 𝔽₂` the
reflection fixes `α_1 = -α_1`.

The module `k^n` is `Fin n →₀ k`, the module from whose symmetric algebra the divided differences
`TauCeti.demazure` and `TauCeti.adjDemazure` on `k[x_1, …, x_n]` are built, by transport along
`SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne`, so the comparison theorems need no
change of carrier. The coordinates are numbered from `0`: the coordinates `i` and `i + 1` of the
`i`-th simple reflection are `TauCeti.BraidGroup.strand i` and `TauCeti.BraidGroup.strandSucc i`.

## Main definitions

* `TauCeti.glRealization k n`: the `gl_n` realization of `CoxeterMatrix.A (n - 1)` on
  `Fin n →₀ k`.

## Main results

* `TauCeti.reflection_glRealization`, `TauCeti.reflection_glRealization_single`: the reflection
  `s_i` permutes the coordinates by the transposition of `i` and `i + 1`.
* `TauCeti.representation_glRealization`: the representation of `S_n` is the permutation
  representation.
* `TauCeti.cartanMatrix_glRealization`, `TauCeti.isSymmetric_glRealization`: the Cartan matrix is
  `CartanMatrix.A (n - 1)`, so the realization is symmetric.
* `TauCeti.isFaithful_glRealization`: over a nontrivial ring the realization is faithful.
* `TauCeti.demazureSurjective_glRealization`: the realization is Demazure surjective over every
  commutative ring.
* `TauCeti.equivMvPolynomial_map_representation_glRealization`,
  `TauCeti.equivMvPolynomial_map_reflection_glRealization`,
  `TauCeti.equivMvPolynomial_demazureOperator_glRealization`: the identification
  `Sym_k(k^n) ≃ k[x_1, …, x_n]` carries the action of `S_n` to the permutation of variables and the
  Demazure operators to the divided differences `TauCeti.adjDemazure`.

## References

* B. Elias and G. Williamson, *Soergel calculus*, Represent. Theory 20 (2016),
  arXiv:1309.0865, cited in the numbering of arXiv v1, which the published version does not
  share: Example 3.2 and Assumption 3.7.
* M. Khovanov, *Triply-graded link homology and Hochschild homology of Soergel bimodules*,
  Int. J. Math. 18 (2007), §2, for the ring `k[x_1, …, x_n]` with its `S_n`-action.
-/

public section

noncomputable section

open Module TauCeti.BraidGroup

namespace TauCeti

variable (k : Type*) [CommRing k] (n : ℕ)

section PermutationRepresentation

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction
  comapSMulCommClass

/-- The pre-reflection in `x_i - x_{i+1}` is the action of the transposition of `i` and `i + 1`. -/
private theorem preReflection_eq_ofDistribMulAction (i : Fin (n - 1)) :
    preReflection (Finsupp.single (strand i) 1 - Finsupp.single (strandSucc i) 1 : Fin n →₀ k)
        (FunLike.evalLinearMap k (Fin n →₀ k) (strand i) -
        FunLike.evalLinearMap k (Fin n →₀ k) (strandSucc i)) =
      Representation.ofDistribMulAction k (Equiv.Perm (Fin n)) (Fin n →₀ k)
        ((permCoxeterSystem n).simple i) := by
  simp only [Module.preReflection_single_sub_single (strand i) (strandSucc i),
    permCoxeterSystem_simple, transposition_eq_swap, ofDistribMulAction_comap_apply,
    Equiv.Perm.smul_def]

/-- The **`gl_n` realization** of the Coxeter matrix `A_{n-1}` over `k`: on `X = k^n` with basis
`x_1, …, x_n`, the `i`-th simple reflection has root `α_i = x_i - x_{i+1}` and coroot
`α_i^∨ = x_i^* - x_{i+1}^*`. In Lean the coordinates are numbered from `0`, and the coordinates
`i` and `i + 1` are `TauCeti.BraidGroup.strand i` and `TauCeti.BraidGroup.strandSucc i`. -/
def glRealization : (CoxeterMatrix.A (n - 1)).Realization k (Fin n →₀ k) where
  root i := Finsupp.single (strand i) 1 - Finsupp.single (strandSucc i) 1
  coroot i := FunLike.evalLinearMap k (Fin n →₀ k) (strand i) -
        FunLike.evalLinearMap k (Fin n →₀ k) (strandSucc i)
  coroot_root i := by
    simp only [LinearMap.sub_apply, FunLike.evalLinearMap_apply, FunLike.coe_sub, Pi.sub_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (strand_ne_strandSucc i),
      Finsupp.single_eq_of_ne (strand_ne_strandSucc i).symm]
    norm_num
  isLiftable := (permCoxeterSystem n).isLiftable_of_monoidHom
    (Representation.ofDistribMulAction k (Equiv.Perm (Fin n)) (Fin n →₀ k))
    fun i ↦ (preReflection_eq_ofDistribMulAction k n i).symm

end PermutationRepresentation

variable {k n}

/-- The root `α_i = x_i - x_{i+1}` of the `gl_n` realization. -/
@[simp]
theorem root_glRealization (i : Fin (n - 1)) :
    (glRealization k n).root i = Finsupp.single (strand i) 1 - Finsupp.single (strandSucc i) 1 :=
  (rfl)

/-- The coroot `α_i^∨ = x_i^* - x_{i+1}^*` of the `gl_n` realization. -/
theorem coroot_glRealization (i : Fin (n - 1)) :
    (glRealization k n).coroot i = FunLike.evalLinearMap k (Fin n →₀ k) (strand i) -
        FunLike.evalLinearMap k (Fin n →₀ k) (strandSucc i) :=
  (rfl)

/-- The coroot `α_i^∨` of the `gl_n` realization takes `x` to `x_i - x_{i+1}`. -/
@[simp]
theorem coroot_glRealization_apply (i : Fin (n - 1)) (x : Fin n →₀ k) :
    (glRealization k n).coroot i x = x (strand i) - x (strandSucc i) := by
  rw [coroot_glRealization, LinearMap.sub_apply, FunLike.evalLinearMap_apply,
    FunLike.evalLinearMap_apply]

/-- The reflection `s_i` of the `gl_n` realization permutes the coordinates by the transposition
of `i` and `i + 1`. -/
theorem reflection_glRealization (i : Fin (n - 1)) :
    (glRealization k n).reflection i = Finsupp.lmapDomain k k (transposition i) := by
  rw [CoxeterMatrix.Realization.reflection_def, root_glRealization, coroot_glRealization,
    Module.preReflection_single_sub_single, transposition_eq_swap]

/-- The reflection `s_i` of the `gl_n` realization sends the basis vector `x_a` to `x_{s_i(a)}`;
for instance, it swaps `x_i` and `x_{i+1}`. -/
@[simp]
theorem reflection_glRealization_single (i : Fin (n - 1)) (a : Fin n) (r : k) :
    (glRealization k n).reflection i (Finsupp.single a r) =
      Finsupp.single (transposition i a) r := by
  rw [reflection_glRealization, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

section PermutationRepresentation

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction
  comapSMulCommClass

/-- The representation of the symmetric group attached to the `gl_n` realization is the
permutation representation: a permutation `σ` sends `x_a` to `x_{σ a}`. -/
theorem representation_glRealization (σ : Equiv.Perm (Fin n)) :
    (glRealization k n).representation (permCoxeterSystem n) σ = Finsupp.lmapDomain k k σ := by
  have h : Representation.ofDistribMulAction k (Equiv.Perm (Fin n)) (Fin n →₀ k) =
      (glRealization k n).representation (permCoxeterSystem n) :=
    ((glRealization k n).eq_representation_iff _).2 fun i ↦ by
      simp only [ofDistribMulAction_comap_apply, Equiv.Perm.smul_def, permCoxeterSystem_simple,
        reflection_glRealization]
  simp only [← h, ofDistribMulAction_comap_apply, Equiv.Perm.smul_def]

end PermutationRepresentation

/-- The representation of the symmetric group attached to the `gl_n` realization permutes the
basis: `σ x_a = x_{σ a}`. -/
@[simp]
theorem representation_glRealization_single (σ : Equiv.Perm (Fin n)) (a : Fin n) (r : k) :
    (glRealization k n).representation (permCoxeterSystem n) σ (Finsupp.single a r) =
      Finsupp.single (σ a) r := by
  rw [representation_glRealization, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The Cartan matrix of the `gl_n` realization is the Cartan matrix of type `A_{n-1}`:
`a_ij = 2` for `i = j`, `-1` for adjacent `i` and `j`, and `0` otherwise. -/
theorem cartanMatrix_glRealization :
    (glRealization k n).cartanMatrix = (CartanMatrix.A (n - 1)).map (Int.cast : ℤ → k) := by
  ext i j
  rw [CoxeterMatrix.Realization.cartanMatrix_apply, coroot_glRealization_apply,
    root_glRealization, Matrix.map_apply, CartanMatrix.A, Matrix.of_apply]
  simp only [FunLike.coe_sub, Pi.sub_apply, Finsupp.single_apply, Fin.ext_iff, val_strand,
    val_strandSucc]
  split_ifs <;> first | omega | norm_num

/-- The `gl_n` realization is symmetric. -/
theorem isSymmetric_glRealization : (glRealization k n).IsSymmetric := by
  rw [CoxeterMatrix.Realization.isSymmetric_def, cartanMatrix_glRealization]
  exact (CartanMatrix.A_isSymm _).map _

/-- Over a nontrivial ring the `gl_n` realization is faithful: the symmetric group acts faithfully
on `k^n` by permuting the basis. Over the zero ring no realization of `A_1` is faithful. -/
theorem isFaithful_glRealization [Nontrivial k] :
    (glRealization k n).IsFaithful (permCoxeterSystem n) := by
  refine (CoxeterMatrix.Realization.isFaithful_iff _ _).2 fun σ hσ ↦ Equiv.ext fun a ↦ ?_
  rw [Equiv.Perm.one_apply]
  exact (Finsupp.single_left_inj (one_ne_zero (α := k))).1 (by
    rw [← representation_glRealization_single, hσ, one_apply_eq_self])

/-- The `gl_n` realization is Demazure surjective over every commutative ring: the coordinate form
`x_i^*` takes the value `1` on `α_i`, and `α_i^∨` takes the value `1` on `x_i`. -/
theorem demazureSurjective_glRealization : (glRealization k n).DemazureSurjective :=
  (glRealization k n).demazureSurjective_def.2 fun i ↦
    ⟨⟨FunLike.evalLinearMap k (Fin n →₀ k) (strand i), by
        simp [Finsupp.single_eq_of_ne (strand_ne_strandSucc i)]⟩,
      ⟨Finsupp.single (strand i) 1, by
        simp [Finsupp.single_eq_of_ne (strand_ne_strandSucc i).symm]⟩⟩

/-! ### The polynomial ring `k[x_1, …, x_n]` -/

/-- The identification `Sym_k(k^n) ≃ k[x_1, …, x_n]` intertwines the action of a permutation `σ` in
the `gl_n` realization with the renaming of variables along `σ`. -/
theorem equivMvPolynomial_map_representation_glRealization (σ : Equiv.Perm (Fin n))
    (p : SymmetricAlgebra k (Fin n →₀ k)) :
    SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne
        (SymmetricAlgebra.map k ((glRealization k n).representation (permCoxeterSystem n) σ) p) =
      MvPolynomial.rename σ (SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne p) :=
  SymmetricAlgebra.equivMvPolynomial_map _ _ _ σ (fun a ↦ by simp) p

/-- The identification `Sym_k(k^n) ≃ k[x_1, …, x_n]` intertwines the reflection `s_i` of the
`gl_n` realization with the renaming of variables along the transposition of `i` and `i + 1`. -/
theorem equivMvPolynomial_map_reflection_glRealization (i : Fin (n - 1))
    (p : SymmetricAlgebra k (Fin n →₀ k)) :
    SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne
        (SymmetricAlgebra.map k ((glRealization k n).reflection i) p) =
      MvPolynomial.rename (transposition i)
        (SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne p) := by
  rw [reflection_glRealization, ← representation_glRealization,
    equivMvPolynomial_map_representation_glRealization]

/-- The Demazure operator `∂_i` of the `gl_n` realization is the divided difference
`f ↦ (f - s_i f) / (x_i - x_{i+1})` of `k[x_1, …, x_n]`, `TauCeti.adjDemazure`: the identification
`Sym_k(k^n) ≃ k[x_1, …, x_n]` carries one to the other. The operator `∂_i` is defined over every
`k`, since the roots are regular by Demazure surjectivity. -/
theorem equivMvPolynomial_demazureOperator_glRealization (i : Fin (n - 1))
    (p : SymmetricAlgebra k (Fin n →₀ k)) :
    SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne
        ((glRealization k n).demazureOperator i
          (demazureSurjective_glRealization.isRegular_ι_root i).left p) =
      adjDemazure k n i (SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne p) := by
  let e := SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne (R := k) (ι := Fin n))
  let q := (glRealization k n).demazureOperator i
    (demazureSurjective_glRealization.isRegular_ι_root i).left p
  rw [adjDemazure_def, eq_comm, demazure_eq_iff, mk_eq_strand, mk_eq_strandSucc]
  calc (MvPolynomial.X (strand i) - MvPolynomial.X (strandSucc i)) * e q
      = e (SymmetricAlgebra.ι k _ ((glRealization k n).root i) * q) := by simp [e]
    _ = e (p - SymmetricAlgebra.map k ((glRealization k n).reflection i) p) := by
        rw [CoxeterMatrix.Realization.ι_root_mul_demazureOperator]
    _ = e p - MvPolynomial.rename (Equiv.swap (strand i) (strandSucc i)) (e p) := by
        rw [map_sub, equivMvPolynomial_map_reflection_glRealization, transposition_eq_swap]

end TauCeti
