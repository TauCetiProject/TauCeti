/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.SymmetricPower.Basis

/-!
# The coordinates of a tensor in the symmetric power

`TauCeti/LinearAlgebra/SymmetricPower/Basis.lean` builds the basis `Module.Basis.symmetricPower`
of `Sym[R]^n M` induced by a basis `b : Basis κ R M`, and reads off the coordinates of a pure
symmetric tensor whose factors are *basis vectors*: it is a basis vector.  This file reads off the
coordinates of the class of any tensor in `⨂[R]^n M`, and in particular those of a pure symmetric
tensor `⨂ₛ v` whose factors are arbitrary.

Expanding each factor in the basis and using multilinearity writes `⨂ₛ v` as a sum, over the
ordered tuples `p : Fin n → κ`, of the pure tensors `⨂ₛ i, b (p i)`, each scaled by
`∏ i, b.repr (v i) (p i)`.  Collecting the terms by the unordered tuple `Sym.ofFn p`
underlying `p` gives the coordinate at `s` as a sum over the orderings of `s`.

Two consequences are what the file exists for.

* **At a constant index the sum has one term.**  Only the constant tuple orders the unordered
  tuple `(k, …, k)`, so the coordinate of `⨂ₛ v` there is the plain product `∏ i, b.repr (v i) k`
  of one coordinate of each factor.
* **A pure power has no vanishing coordinate.**  The product `∏ i, b.repr (v i) (p i)` depends
  only on `Sym.ofFn p` when all the factors `v i` are equal, so the sum over the orderings
  of `s` has all its terms equal and no cancellation is possible: over a characteristic-zero
  commutative semiring with no zero divisors, `⨂ₛ (u, …, u)` has a nonzero coordinate at `s`
  whenever the coordinates of `u` indexed by the members of `s` are nonzero. For a general pure
  tensor this fails, the terms attached to different orderings being unrelated.

The basis index type may be infinite, except for the matrix entries below. Applied to the pure
tensors of basis vectors, the coordinate formula gives every entry of the matrix of `Sym^n f` in
the induced bases as the same universal polynomial in the entries of the matrix of `f`, for finite
bases. So a ring homomorphism carrying the matrix of `f` to that of `f'` carries the matrix
of `Sym^n f` to that of `Sym^n f'`; this is how a characteristic polynomial or a trace on a
symmetric power is moved along an extension of scalars or a change of basis.

For a line `M` with a trivialisation `e : M ≃ₗ[R] R`, the induced basis of `Sym[R]^n M` has a
single vector, and the constant-index formula reads off its only coordinate: the pure tensor of
`x₁, …, xₙ` has coordinate `∏ i, e xᵢ`. This trivialises every symmetric power of a line, for
instance of a top exterior power.

## Main definitions

* `SymmetricPower.equivBaseRingOfEquiv`: a trivialisation `M ≃ₗ[R] R` of a line trivialises each
  of its symmetric powers, multiplying the values on the factors
  (`SymmetricPower.equivBaseRingOfEquiv_tprod`); an endomorphism acting by `c` acts on the `n`-th
  symmetric power by `c ^ n`
  (`SymmetricPower.equivBaseRingOfEquiv_map`).

## Main results

* `Module.Basis.symmetricPower_repr_mk`: the coordinate at `s` of the class of any tensor is the sum
  of its coordinates over the orderings of `s`.
* `Module.Basis.symmetricPower_repr_tprod_apply`: the coordinate of a pure symmetric tensor at
  `s` is the sum, over the orderings of `s`, of the products of the corresponding coordinates of
  the factors.
* `Module.Basis.symmetricPower_repr_tprod_apply_ofFn_const`: its value at a constant unordered
  tuple is a single product.
* `Module.Basis.symmetricPower_repr_tprod_const_apply_ne_zero`: a pure power has a nonzero
  coordinate at any unordered tuple of indices where the original vector has nonzero coordinates.
* `Module.Basis.linearMap_toMatrix_symmetricPower_map_apply_ofFn`: the entries of the matrix of
  `Sym^n f` in the induced bases, as sums over orderings of products of entries of the matrix of
  `f`.
* `RingHom.map_linearMap_toMatrix_symmetricPower_map`: a ring homomorphism carrying the matrix of
  `f` to the matrix of `f'` carries the matrix of `Sym^n f` to the matrix of `Sym^n f'`.

## References

* W. Fulton, J. Harris, *Representation Theory: A First Course*, Springer GTM 129 (1991),
  Appendix B, for the monomial basis of a symmetric power.
-/

public section

open Finset Module
open scoped TensorProduct

universe v w

variable {R : Type*} {M : Type v} {κ : Type w} {n : ℕ}

namespace SymmetricPower

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M]

variable (b : Basis κ R M)

/-- **The coordinates of the class of a tensor.** The coordinate at `s` of the class of a tensor in
the symmetric power is the sum of the coordinates of the tensor over the ordered tuples underlying
`s`. -/
theorem _root_.Module.Basis.symmetricPower_repr_mk (x : ⨂[R] (_ : Fin n), M) (s : Sym κ n) :
    (b.symmetricPower n).repr (mk R (Fin n) M x) s =
      ∑ᶠ p ∈ {p : Fin n → κ | Sym.ofFn p = s}, (Basis.piTensorProduct fun _ ↦ b).repr x p := by
  classical
  have hs := Sym.finite_setOf_ofFn_eq s
  have key : (b.symmetricPower n).coord s ∘ₗ mk R (Fin n) M =
      ∑ p ∈ hs.toFinset, (Basis.piTensorProduct fun _ ↦ b).coord p :=
    (Basis.piTensorProduct fun _ : Fin n ↦ b).ext fun v ↦ by
      have hv : mk R (Fin n) M (Basis.piTensorProduct (fun _ ↦ b) v) =
          b.symmetricPower n (Sym.ofFn v) := by
        rw [Basis.piTensorProduct_apply, mk_tprod, Basis.symmetricPower_apply, tprodOfSym_ofFn]
      rw [LinearMap.comp_apply, hv, LinearMap.sum_apply]
      simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
      simp [eq_comm]
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  simpa using LinearMap.congr_fun key x

/-- **The coordinates of a pure symmetric tensor.** The coordinate of `⨂ₛ v` at `s` is the sum, over
the ordered tuples `p` underlying `s`, of the products of the corresponding coordinates of the
factors.

For factors that are themselves basis vectors this recovers `Module.Basis.symmetricPower_apply`;
the content here is the general case. The basis index type may be infinite: the sum is finite
because an unordered tuple has finitely many orderings. -/
-- The constant-index formula below should simplify directly to a product.
@[simp low]
theorem _root_.Module.Basis.symmetricPower_repr_tprod_apply (v : Fin n → M) (s : Sym κ n) :
    (b.symmetricPower n).repr (⨂ₛ[R] i, v i) s =
      ∑ᶠ p ∈ {p : Fin n → κ | Sym.ofFn p = s}, ∏ i, b.repr (v i) (p i) := by
  rw [← mk_tprod, b.symmetricPower_repr_mk]
  simp only [Basis.piTensorProduct_repr_tprod_apply]

/-- **The coordinates of a pure symmetric tensor at a constant unordered tuple.**  The only
ordering of `(k, …, k)` is the constant tuple, so the sum of
`Module.Basis.symmetricPower_repr_tprod_apply` collapses to a single product: one coordinate of
each factor.

This holds for arbitrary basis index types. -/
@[simp]
theorem _root_.Module.Basis.symmetricPower_repr_tprod_apply_ofFn_const (v : Fin n → M) (k : κ) :
    (b.symmetricPower n).repr (⨂ₛ[R] i, v i) (Sym.ofFn fun _ => k) =
      ∏ i, b.repr (v i) k := by
  classical
  rw [Basis.symmetricPower_repr_tprod_apply]
  have hconst {p : Fin n → κ}
      (h : Sym.ofFn p = Sym.ofFn fun _ => k) : p = fun _ => k := by
    obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.1 h
    exact funext fun i => by simpa using congrFun hσ (σ.symm i)
  have hindex : {p : Fin n → κ | Sym.ofFn p = Sym.ofFn fun _ => k} =
      {fun _ => k} := by
    ext p
    exact ⟨hconst, fun h => by simp [Set.mem_singleton_iff.mp h]⟩
  rw [hindex, finsum_mem_singleton]

/-- A trivialisation `e` of a line `M` trivialises each of its symmetric powers: the pure tensor
of `x₁, …, xₙ` goes to the product of the values `e xᵢ`
(`SymmetricPower.equivBaseRingOfEquiv_tprod`). -/
noncomputable def equivBaseRingOfEquiv (e : M ≃ₗ[R] R) (n : ℕ) : Sym[R]^n M ≃ₗ[R] R :=
  (((Basis.singleton Unit R).map e.symm).symmetricPower n).equivFun ≪≫ₗ
    LinearEquiv.funUnique (Sym Unit n) R R

/-- The trivialisation of `Sym[R]^n M` induced by `e` multiplies the values of `e` on the
factors. -/
@[simp]
theorem equivBaseRingOfEquiv_tprod (e : M ≃ₗ[R] R) (x : Fin n → M) :
    equivBaseRingOfEquiv e n (⨂ₛ[R] i, x i) = ∏ i, e (x i) := by
  have h : (default : Sym Unit n) = Sym.ofFn fun _ ↦ () := Subsingleton.elim _ _
  simp only [equivBaseRingOfEquiv, LinearEquiv.trans_apply, LinearEquiv.funUnique_apply,
    Function.eval, Basis.equivFun_apply, h, Basis.symmetricPower_repr_tprod_apply_ofFn_const,
    Basis.map_repr, LinearEquiv.symm_symm, Basis.singleton_repr]

/-- If an endomorphism `f` of the line `M` acts through the trivialisation `e` by the scalar `c`,
then `Symⁿ f` acts through the induced trivialisation of `Sym[R]^n M` by `c ^ n`. -/
theorem equivBaseRingOfEquiv_map (e : M ≃ₗ[R] R) {f : M →ₗ[R] M} {c : R}
    (hf : ∀ x, e (f x) = c * e x) (x : Sym[R]^n M) :
    equivBaseRingOfEquiv e n (map f x) = c ^ n * equivBaseRingOfEquiv e n x := by
  have h : (equivBaseRingOfEquiv e n).toLinearMap ∘ₗ map f =
      c ^ n • (equivBaseRingOfEquiv e n).toLinearMap := by
    ext x
    simp [map_tprod, hf, Finset.prod_mul_distrib]
  simpa using LinearMap.congr_fun h x

end CommSemiring

section NoZeroDivisors

variable [CommSemiring R] [NoZeroDivisors R] [CharZero R] [AddCommMonoid M] [Module R M]
variable (b : Basis κ R M)

/-- **Nonvanishing coordinates of a pure power.** Over a characteristic-zero commutative semiring
with no zero divisors, the coordinate of the pure power of `u` at `s` is nonzero whenever every
coordinate of `u` indexed by a member of `s` is nonzero. No conditions are imposed on the other
coordinates of `u`, and the basis index type may be infinite.

Nothing like this holds for a general pure tensor: the terms attached to different orderings of
`s` can cancel. -/
theorem _root_.Module.Basis.symmetricPower_repr_tprod_const_apply_ne_zero {u : M}
    (s : Sym κ n) (hu : ∀ k ∈ s, b.repr u k ≠ 0) :
    (b.symmetricPower n).repr (⨂ₛ[R] (_ : Fin n), u) s ≠ 0 := by
  classical
  obtain ⟨p₀, rfl⟩ := Sym.ofFn_surjective s
  let orderings : Finset (Fin n → κ) := Finset.univ.image fun σ : Equiv.Perm (Fin n) => p₀ ∘ σ
  have horderings (p : Fin n → κ) : p ∈ orderings ↔ Sym.ofFn p = Sym.ofFn p₀ := by
    simp only [orderings, Finset.mem_image, Finset.mem_univ, true_and,
      ← Sym.ofFn_eq_ofFn_iff]
    exact eq_comm
  rw [Basis.symmetricPower_repr_tprod_apply]
  simp only [Set.mem_ofPred_eq]
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := orderings) (fun _ => (horderings _).symm),
    Finset.sum_congr rfl (g := fun _ => ∏ i, b.repr u (p₀ i)) fun p hp => ?_]
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨p₀, (horderings p₀).2 rfl⟩).ne')
      (Finset.prod_ne_zero_iff.2 fun i _ => hu _ (Sym.mem_ofFn.2 ⟨i, rfl⟩))
  · obtain ⟨σ, rfl⟩ := Sym.ofFn_eq_ofFn_iff.1 ((horderings p).1 hp).symm
    exact Equiv.prod_comp σ fun i => b.repr u (p₀ i)

end NoZeroDivisors

section Matrix

variable [CommSemiring R] [AddCommMonoid M] [Module R M] {N ι : Type*} [AddCommMonoid N]
  [Module R N] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The matrix of a symmetric power.** For any ordering `q` of an unordered tuple `t`, the entry
at `(s, t)` of the matrix of `Sym^n f` in the bases induced by `b` and `c` is the sum, over the
orderings `p` of `s`, of the products of the entries of the matrix of `f` at `(p i, q i)`. -/
theorem _root_.Module.Basis.linearMap_toMatrix_symmetricPower_map_apply_ofFn (b : Basis κ R M)
    (c : Basis ι R N) (f : M →ₗ[R] N) (s : Sym ι n) (q : Fin n → κ) :
    LinearMap.toMatrix (b.symmetricPower n) (c.symmetricPower n) (map (ι := Fin n) f) s
        (Sym.ofFn q) =
      ∑ p ∈ univ.filter (fun p : Fin n → ι ↦ Sym.ofFn p = s),
        ∏ i, LinearMap.toMatrix b c f (p i) (q i) := by
  rw [LinearMap.toMatrix_apply, Basis.symmetricPower_apply, tprodOfSym_ofFn, map_tprod,
    Basis.symmetricPower_repr_tprod_apply]
  simp only [LinearMap.toMatrix_apply]
  exact finsum_cond_eq_sum_of_cond_iff _ fun _ ↦ by simp

end Matrix

end SymmetricPower

/-- **The matrix of a symmetric power is compatible with ring homomorphisms.** Let `f` and `f'`
be linear maps between modules with finite bases, over commutative semirings `R` and `S`, where the
bases `b` and `b'` of the sources are indexed by the same type, and so are the bases `c` and `c'` of
the targets. If `g : R →+* S` carries the matrix of `f` to the matrix of `f'`, then it carries the
matrix of `Sym^n f` in the induced bases to the matrix of `Sym^n f'` in the induced bases. -/
theorem RingHom.map_linearMap_toMatrix_symmetricPower_map {R S M N M' N' ι κ : Type*}
    [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid M'] [Module S M'] [AddCommMonoid N'] [Module S N'] [_root_.Finite ι]
    [Fintype κ] [DecidableEq κ] (g : R →+* S) (b : Basis κ R M) (c : Basis ι R N)
    (b' : Basis κ S M') (c' : Basis ι S N') (f : M →ₗ[R] N) (f' : M' →ₗ[S] N')
    (h : (LinearMap.toMatrix b c f).map g = LinearMap.toMatrix b' c' f') (n : ℕ) :
    (LinearMap.toMatrix (b.symmetricPower n) (c.symmetricPower n)
        (SymmetricPower.map (ι := Fin n) f)).map g =
      LinearMap.toMatrix (b'.symmetricPower n) (c'.symmetricPower n)
        (SymmetricPower.map (ι := Fin n) f') := by
  classical
  have := Fintype.ofFinite ι
  ext s t
  obtain ⟨q, rfl⟩ := Sym.ofFn_surjective t
  simp only [Matrix.map_apply, b.linearMap_toMatrix_symmetricPower_map_apply_ofFn,
    b'.linearMap_toMatrix_symmetricPower_map_apply_ofFn, map_sum, map_prod, ← h]
