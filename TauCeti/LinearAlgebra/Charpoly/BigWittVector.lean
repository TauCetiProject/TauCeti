/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.RingTheory.WittVector.Big.CharacteristicSeries
public import TauCeti.RingTheory.WittVector.Big.Full
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
import TauCeti.LinearAlgebra.Matrix.Charpoly.Zeta
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# The big Witt vector of an endomorphism

Let `f` be an endomorphism of a finite projective module `M` over a commutative ring `R`. This file
defines its big Witt vector `LinearMap.charWittVector f ∈ W(R)`, the one whose characteristic series
is `det (1 - X f)`. Its ghost components are the traces of the powers of `f`.

The assignment `(M, f) ↦ charWittVector f` is additive in short exact sequences, sends tensor
products to products, sends `(R, 1)` to `1` and `(M, 0)` to `0`. These are the relations of the
Grothendieck ring of endomorphisms of finite projective modules, reduced by the zero endomorphisms,
so they describe a ring homomorphism from that ring to `W(R)`. Every element of a truncation
`W_{{1, …, N}}(R)` is the restriction of the big Witt vector of a matrix, so the image of this
homomorphism is dense. In Weibel's construction, this density is what extends the action of
endomorphisms on the `K`-theory of nilpotent endomorphisms, by tensor product, to an action of
`W(R)`.

The proof of multiplicativity is by reduction to a universal case. Over a ring in which the positive
integers are not zero divisors, it follows from `tr ((f ⊗ g) ^ n) = tr (f ^ n) * tr (g ^ n)` on
ghost components. Over a general ring, one splits `M` and `N` off free modules and lifts the
resulting matrices to an integral polynomial ring.

## Main definitions

* `LinearMap.charWittVector`: the big Witt vector of an endomorphism of a finite projective module.

## Main results

* `LinearMap.charSeries_charWittVector`: its characteristic series is `det (1 - X f)`.
* `LinearMap.ghostComponent_charWittVector`: its `n`-th ghost component is `tr (f ^ n)`.
* `LinearMap.charWittVector_eq_add_of_exact`: additivity in short exact sequences.
* `Matrix.charWittVector_mulVecLin_kronecker` and `LinearMap.charWittVector_tensorProductMap`:
  multiplicativity, `charWittVector (f ⊗ g) = charWittVector f * charWittVector g`.
* `LinearMap.charWittVector_baseChange`: compatibility with base change.
* `Matrix.exists_charWittVector_mulVecLin_eq_iff`: the big Witt vectors of matrices are those whose
  characteristic series is a polynomial.
* `Matrix.exists_restrict_charWittVector_mulVecLin_eq`: every element of `W_{{1, …, N}}(R)` is the
  restriction of the big Witt vector of a matrix.

## References

* G. Almkvist, *The Grothendieck ring of the category of endomorphisms*, J. Algebra **28** (1974),
  375–388.
* C. Weibel, *Mayer–Vietoris sequences and module structures on `NK_*`*, in: Algebraic `K`-theory,
  Evanston 1980, Lecture Notes in Mathematics **854**, Springer (1981), 466–493.
-/

public section

open Module TauCeti PowerSeries
open scoped PowerSeries TensorProduct Kronecker

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]

private theorem exists_charSeries_eq_projectiveCharpolyRev (f : Module.End R M) :
    ∃ x : BigWittVector ⊤ R, x.charSeries = (projectiveCharpolyRev f : R⟦X⟧) :=
  BigWittVector.exists_charSeries_eq_iff.2 <| by
    rw [Polynomial.constantCoeff_coe, coeff_projectiveCharpolyRev_zero]

/-- The **big Witt vector of an endomorphism** `f` of a finite projective module: the big Witt
vector with characteristic series `det (1 - X f)` (`LinearMap.charSeries_charWittVector`). -/
noncomputable def charWittVector (f : Module.End R M) : BigWittVector ⊤ R :=
  (exists_charSeries_eq_projectiveCharpolyRev f).choose

/-- The characteristic series of the big Witt vector of `f` is `det (1 - X f)`. -/
@[simp]
theorem charSeries_charWittVector (f : Module.End R M) :
    f.charWittVector.charSeries = (projectiveCharpolyRev f : R⟦X⟧) :=
  (exists_charSeries_eq_projectiveCharpolyRev f).choose_spec

/-- The big Witt vector of `f` is `x` exactly when `det (1 - X f)` is the characteristic series of
`x`. -/
theorem charWittVector_eq_iff {f : Module.End R M} {x : BigWittVector ⊤ R} :
    f.charWittVector = x ↔ (projectiveCharpolyRev f : R⟦X⟧) = x.charSeries := by
  rw [← BigWittVector.charSeries_inj, charSeries_charWittVector]

/-- Two endomorphisms have the same big Witt vector exactly when they have the same reversed
characteristic polynomial. -/
theorem charWittVector_eq_charWittVector_iff {f : Module.End R M} {g : Module.End R N} :
    f.charWittVector = g.charWittVector ↔ projectiveCharpolyRev f = projectiveCharpolyRev g := by
  rw [charWittVector_eq_iff, charSeries_charWittVector, Polynomial.coe_inj]

/-! ### Values and invariance -/

/-- The big Witt vector of the zero endomorphism is zero. -/
@[simp]
theorem charWittVector_zero : (0 : Module.End R M).charWittVector = 0 := by
  simp [charWittVector_eq_iff]

/-- The big Witt vector of multiplication by `r` on a free module is the rank times the Teichmüller
representative of `r`. -/
theorem charWittVector_smul_id [Module.Free R M] (r : R) :
    (r • id : Module.End R M).charWittVector = finrank R M • BigWittVector.teichmuller ⊤ r := by
  rw [charWittVector_eq_iff, projectiveCharpolyRev_smul_id, BigWittVector.charSeries_nsmul,
    BigWittVector.charSeries_teichmuller]
  simp

/-- The big Witt vector of the identity of a free module is the rank. -/
theorem charWittVector_id [Module.Free R M] :
    (id : Module.End R M).charWittVector = finrank R M := by
  simpa using charWittVector_smul_id (M := M) (1 : R)

/-- **Cyclicity**: `g ∘ f` and `f ∘ g` have the same big Witt vector, for linear maps `f : M → N`
and `g : N → M` between finite projective modules. -/
theorem charWittVector_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    (g ∘ₗ f).charWittVector = (f ∘ₗ g).charWittVector :=
  charWittVector_eq_charWittVector_iff.2 (projectiveCharpolyRev_comp_comm f g)

/-- The big Witt vector is invariant under conjugation by a linear equivalence. -/
@[simp]
theorem charWittVector_conj (f : Module.End R M) (e : M ≃ₗ[R] N) :
    (e.conj f).charWittVector = f.charWittVector := by
  rw [LinearEquiv.conj_apply, charWittVector_comp_comm, ← comp_assoc, LinearEquiv.symm_comp,
    id_comp]

/-- The big Witt vector commutes with base change. -/
@[simp]
theorem charWittVector_baseChange (A : Type*) [CommRing A] [Algebra R A] (f : Module.End R M) :
    (f.baseChange A).charWittVector = BigWittVector.map (algebraMap R A) f.charWittVector := by
  rw [charWittVector_eq_iff, ← BigWittVector.map_charSeries, charSeries_charWittVector,
    projectiveCharpolyRev_baseChange, Polynomial.polynomial_map_coe]

/-! ### Additivity -/

/-- **Additivity in short exact sequences.** Let `0 → M → N → P → 0` be a short exact sequence of
finite projective modules, given by an injective `i`, a surjective `p` and `Function.Exact i p`. If
the endomorphisms `f'`, `f` and `f''` of the three terms are intertwined by `i` and `p`, then the
big Witt vector of `f` is the sum of those of `f'` and `f''`. -/
theorem charWittVector_eq_add_of_exact {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] {i : M →ₗ[R] N} {p : N →ₗ[R] P}
    (hi : Function.Injective i) (hip : Function.Exact i p) (hp : Function.Surjective p)
    {f : Module.End R N} {f' : Module.End R M} {f'' : Module.End R P}
    (hf' : f ∘ₗ i = i ∘ₗ f') (hf'' : p ∘ₗ f = f'' ∘ₗ p) :
    f.charWittVector = f'.charWittVector + f''.charWittVector := by
  rw [charWittVector_eq_iff, BigWittVector.charSeries_add, charSeries_charWittVector,
    charSeries_charWittVector, projectiveCharpolyRev_eq_mul_of_exact hi hip hp hf' hf'',
    Polynomial.coe_mul]

/-- The big Witt vector of `f × g` is the sum of those of `f` and `g`. -/
@[simp]
theorem charWittVector_prodMap (f : Module.End R M) (g : Module.End R N) :
    (f.prodMap g).charWittVector = f.charWittVector + g.charWittVector :=
  charWittVector_eq_add_of_exact inl_injective .inl_snd snd_surjective
    (by ext <;> simp) (by ext <;> simp)

/-! ### Ghost components -/

/-- **The ghost components of an endomorphism are the traces of its powers**:
`w_n(charWittVector f) = tr (f ^ n)`. -/
@[simp]
theorem ghostComponent_charWittVector (n : ℕ+) (f : Module.End R M) :
    f.charWittVector.ghostComponent n = projectiveTrace R M (f ^ (n : ℕ)) := by
  have h := f.charWittVector.X_mul_derivative_charSeries
  rw [← neg_neg (d⁄dX _), charSeries_charWittVector,
    ← mk_projectiveTrace_pow_succ_mul_projectiveCharpolyRev, mul_neg, neg_inj, ← mul_assoc,
    mul_comm] at h
  have hu := charSeries_charWittVector f ▸ f.charWittVector.isUnit_charSeries
  replace h := congrArg (PowerSeries.coeff (n : ℕ)) (hu.mul_left_cancel h)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.2 n.pos
  rw [hk, coeff_succ_X_mul, coeff_mk, coeff_mk, ← hk] at h
  rw [BigWittVector.ghostComponent_apply, h]

end LinearMap

/-! ### Matrices -/

namespace Matrix

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n]

/-- The characteristic series of the big Witt vector of a matrix is `det (1 - X A)`. -/
theorem charSeries_charWittVector_mulVecLin [DecidableEq n] (A : Matrix n n R) :
    A.mulVecLin.charWittVector.charSeries = (A.charpolyRev : R⟦X⟧) := by
  rw [LinearMap.charSeries_charWittVector,
    LinearMap.projectiveCharpolyRev_eq_charpolyRev (Pi.basisFun R n),
    LinearMap.toMatrix_eq_toMatrix', toMatrix'_mulVecLin]

/-- The big Witt vector of a matrix is natural in the coefficient ring. -/
theorem charWittVector_mulVecLin_map {S : Type*} [CommRing S] (φ : R →+* S) (A : Matrix n n R) :
    (A.map φ).mulVecLin.charWittVector = BigWittVector.map φ A.mulVecLin.charWittVector := by
  classical
  rw [← BigWittVector.charSeries_inj, ← BigWittVector.map_charSeries,
    charSeries_charWittVector_mulVecLin, charSeries_charWittVector_mulVecLin, charpolyRev_map,
    Polynomial.polynomial_map_coe]

/-- **Multiplicativity in Kronecker products**: the big Witt vector of `A ⊗ₖ B` is the product of
those of `A` and `B`. -/
theorem charWittVector_mulVecLin_kronecker (A : Matrix m m R) (B : Matrix n n R) :
    (A ⊗ₖ B).mulVecLin.charWittVector =
      A.mulVecLin.charWittVector * B.mulVecLin.charWittVector := by
  classical
  -- lift the matrices to the integral polynomial ring, where ghost components are faithful
  obtain ⟨A, rfl⟩ := Matrix.map_surjective (MvPolynomial.counit_surjective R) A
  obtain ⟨B, rfl⟩ := Matrix.map_surjective (MvPolynomial.counit_surjective R) B
  dsimp only
  rw [← map_kronecker, charWittVector_mulVecLin_map, charWittVector_mulVecLin_map,
    charWittVector_mulVecLin_map, ← map_mul]
  refine congrArg _ (BigWittVector.eq_of_ghostComponent_eq fun k ↦ ?_)
  simp only [map_mul, LinearMap.ghostComponent_charWittVector, LinearMap.projectiveTrace_eq_trace,
    ← mulVecLin_pow, trace_mulVecLin_eq, kronecker_pow, trace_kronecker]

/-- **The image of matrices in the big Witt vectors.** A big Witt vector is that of a square matrix
exactly when its characteristic series is a polynomial. -/
theorem exists_charWittVector_mulVecLin_eq_iff {x : BigWittVector ⊤ R} :
    (∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), A.mulVecLin.charWittVector = x) ↔
      ∃ p : Polynomial R, x.charSeries = p := by
  refine ⟨?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · rintro ⟨n, A, rfl⟩
    exact ⟨_, charSeries_charWittVector_mulVecLin A⟩
  · have h0 : p.coeff 0 = 1 := by
      rw [← Polynomial.constantCoeff_coe, ← hp, BigWittVector.constantCoeff_charSeries]
    exact ⟨_, p.reverse.companion, BigWittVector.charSeries_injective <| by
      rw [charSeries_charWittVector_mulVecLin, Polynomial.charpolyRev_companion_reverse h0, hp]⟩

/-- **Density of matrices in the big Witt vectors.** Every big Witt vector indexed by `{1, …, N}` is
the restriction of the big Witt vector of a square matrix. -/
theorem exists_restrict_charWittVector_mulVecLin_eq {N : ℕ}
    (x : BigWittVector (BigWitt.TruncationSet.Ioc N) R) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) R),
      BigWittVector.restrict le_top A.mulVecLin.charWittVector = x := by
  obtain ⟨x, rfl⟩ := BigWittVector.restrict_surjective le_top x
  -- truncate the characteristic series modulo `X ^ (N + 1)`
  have h1 : constantCoeff (trunc (N + 1) x.charSeries : R⟦X⟧) = 1 := by
    simp [Polynomial.constantCoeff_coe, coeff_trunc]
  obtain ⟨y, hy⟩ := BigWittVector.exists_charSeries_eq_iff.2 h1
  obtain ⟨n, A, rfl⟩ := exists_charWittVector_mulVecLin_eq_iff.2 ⟨_, hy⟩
  refine ⟨n, A, BigWittVector.restrict_eq_restrict_iff_coeff_charSeries.2 fun k hk ↦ ?_⟩
  rw [hy, Polynomial.coeff_coe, coeff_trunc, ite_eq_left (Nat.lt_succ_of_le hk)]

end Matrix

/-! ### Multiplicativity -/

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]

/-- Let `π : F → M` be a split surjection from a module with basis `b`, with section `σ`. The big
Witt vector of an endomorphism `f` of `M` is that of the matrix of `σ ∘ f ∘ π`. -/
theorem charWittVector_eq_charWittVector_mulVecLin {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup F] [Module R F] (b : Basis ι R F) (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = id) (f : Module.End R M) :
    f.charWittVector = (toMatrix b b (σ ∘ₗ f ∘ₗ π)).mulVecLin.charWittVector := by
  rw [charWittVector_eq_iff, Matrix.charSeries_charWittVector_mulVecLin,
    projectiveCharpolyRev_eq_charpolyRev_toMatrix b π σ h]

/-- **Multiplicativity in tensor products.** The big Witt vector of `f ⊗ g` is the product of those
of `f` and `g`, over every commutative ring. -/
@[simp]
theorem charWittVector_tensorProductMap (f : Module.End R M) (g : Module.End R N) :
    (TensorProduct.map f g).charWittVector = f.charWittVector * g.charWittVector := by
  obtain ⟨m, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨n, π', σ', -, -, h'⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  have hmap : TensorProduct.map π π' ∘ₗ TensorProduct.map σ σ' = id := by
    rw [← TensorProduct.map_comp, h, h', TensorProduct.map_id]
  let b := Pi.basisFun R (Fin m)
  let b' := Pi.basisFun R (Fin n)
  rw [charWittVector_eq_charWittVector_mulVecLin b π σ h,
    charWittVector_eq_charWittVector_mulVecLin b' π' σ' h',
    charWittVector_eq_charWittVector_mulVecLin (b.tensorProduct b') _ _ hmap,
    ← TensorProduct.map_comp, ← TensorProduct.map_comp, TensorProduct.toMatrix_map,
    Matrix.charWittVector_mulVecLin_kronecker]

end LinearMap
