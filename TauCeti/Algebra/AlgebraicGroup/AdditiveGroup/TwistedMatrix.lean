/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Bialgebra.Convolution
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Basic
public import TauCeti.Algebra.SkewPolynomial.PPolynomial
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Primitive.Basis

/-!
# Homomorphisms of vector groups are matrices of twisted polynomials

Let `R` be a commutative ring in which a prime `p` vanishes, and let `R{F}` be the ring of twisted
polynomials, Mathlib's `SkewPolynomial R` for an action whose generator acts by `a ↦ a ^ p`, so
that `F * a = a ^ p * F`. Let `M` and `N` be free modules with finite bases `b : Basis κ R M` and
`c : Basis η R N`. The symmetric algebras `Sym(M) = R[x_j : j ∈ κ]` and `Sym(N) = R[y_i : i ∈ η]`
are the coordinate rings of the vector groups `𝔾ₐ^κ` and `𝔾ₐ^η`.

An `η × κ` matrix `A` over `R{F}` acts on points by `(A x)_i = ∑ⱼ A_ij(x_j)`, where `f(x)` is the
twisted evaluation `SkewPolynomial.twistedEval`. On coordinate rings this is the algebra map
`TauCeti.AdditiveGroup.vectorGroupHom p b c A : Sym(N) → Sym(M)` with `y_i ↦ ∑ⱼ A_ij(x_j)`. This
file proves that these are exactly the bialgebra maps, and hence that the homomorphisms
`𝔾ₐ^κ → 𝔾ₐ^η` form the additive group of `η × κ` matrices over `R{F}`, with composition the matrix
product.

Matrices act on column vectors and coordinate rings are contravariant, so the map of a product
`A * B` is the map of `A` followed by the map of `B`. In particular the endomorphism ring of
`𝔾ₐ^κ` is the ring of `κ × κ` matrices, but the bialgebra endomorphisms of `Sym(M)` multiply in
the opposite order.

## Main definitions

* `TauCeti.AdditiveGroup.vectorGroupHom`: the algebra map `Sym(N) → Sym(M)` of a matrix.
* `TauCeti.AdditiveGroup.vectorGroupHomEquiv`: the bijection between matrices over `R{F}` and
  bialgebra maps `Sym(N) → Sym(M)`.
* `TauCeti.AdditiveGroup.vectorGroupHomAddEquiv`: the same bijection, as an isomorphism from the
  additive group of matrices to the homomorphisms of vector groups under pointwise addition.
* `TauCeti.AdditiveGroup.vectorGroupEndMulEquiv`: square matrices over `R{F}`, as a monoid, are
  opposite to the bialgebra endomorphisms of `Sym(M)`.

## Main statements

* `TauCeti.AdditiveGroup.vectorGroupHom_mul`: the matrix product is composition.
* `TauCeti.AdditiveGroup.toConv_vectorGroupHom_add`: the sum of matrices is the convolution
  product, that is, the pointwise sum of homomorphisms.
* `TauCeti.AdditiveGroup.bijective_vectorGroupHom_iff`: a square matrix gives an automorphism of
  the vector group exactly when it is invertible over `R{F}`.

## References

* B. Conrad, *The structure of solvable groups over general fields*, Autour des schémas en
  groupes II, Panoramas et Synthèses 46, Soc. Math. France (2015), 159–192, Proposition 1.6.
* J. S. Milne, *Algebraic Groups*, course notes iAG, version 2.00 (2015), Example 15.40.
-/

public section

noncomputable section

open Module SkewPolynomial SymmetricAlgebra WithConv

namespace TauCeti

namespace AdditiveGroup

variable {η κ θ R M N P : Type*} [Fintype κ]

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] (p : ℕ)

/-- The algebra map `Sym(N) → Sym(M)` of an `η × κ` matrix `A` of twisted polynomials, for bases
`b : Basis κ R M` and `c : Basis η R N`. It sends the coordinate `y_i = ι (c i)` to
`∑ⱼ A_ij(x_j)`, where `x_j = ι (b j)`, so it is the comorphism of the map of vector groups
`𝔾ₐ^κ → 𝔾ₐ^η` that multiplies a column vector by `A`. -/
def vectorGroupHom (b : Basis κ R M) (c : Basis η R N) (A : Matrix η κ (SkewPolynomial R)) :
    SymmetricAlgebra R N →ₐ[R] SymmetricAlgebra R M :=
  SymmetricAlgebra.lift (c.constr R fun i ↦ ∑ j, twistedEval p (A i j) (ι R M (b j)))

@[simp]
theorem vectorGroupHom_ι (b : Basis κ R M) (c : Basis η R N)
    (A : Matrix η κ (SkewPolynomial R)) (i : η) :
    vectorGroupHom p b c A (ι R N (c i)) = ∑ j, twistedEval p (A i j) (ι R M (b j)) := by
  simp [vectorGroupHom]

/-- **The action of a matrix on points.** Let `x` be a point of the vector group of `M` with values
in a commutative `R`-algebra, with coordinates `x_j = x (ι (b j))`. Its image under the matrix `A`
has the coordinates `∑ⱼ A_ij(x_j)`. -/
theorem apply_vectorGroupHom_ι {S : Type*} [CommSemiring S] [Algebra R S] (b : Basis κ R M)
    (c : Basis η R N) (A : Matrix η κ (SkewPolynomial R)) (x : SymmetricAlgebra R M →ₐ[R] S)
    (i : η) :
    x (vectorGroupHom p b c A (ι R N (c i))) = ∑ j, twistedEval p (A i j) (x (ι R M (b j))) := by
  simp [twistedEval_algHom_apply]

/-- In the polynomial coordinates `x_j` of `Sym(M)`, the image of the coordinate `y_i` is the
p-polynomial `∑ⱼ A_ij(x_j)` of the `i`-th row of `A`. -/
theorem equivMvPolynomial_vectorGroupHom_ι (b : Basis κ R M) (c : Basis η R N)
    (A : Matrix η κ (SkewPolynomial R)) (i : η) :
    equivMvPolynomial b (vectorGroupHom p b c A (ι R N (c i))) =
      ∑ j, twistedEval p (A i j) (MvPolynomial.X j) := by
  simpa using apply_vectorGroupHom_ι p b c A (equivMvPolynomial b).toAlgHom i

/-- The identity matrix gives the identity. -/
@[simp]
theorem vectorGroupHom_one [DecidableEq κ] (b : Basis κ R M) :
    vectorGroupHom p b b (1 : Matrix κ κ (SkewPolynomial R)) = AlgHom.id R _ := by
  refine algHom_ext (b.ext fun i ↦ ?_)
  simp only [LinearMap.comp_apply, LinearMap.coe_ofClass, vectorGroupHom_ι, AlgHom.id_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by
    simp [Matrix.one_apply_ne' hj]]
  simp

/-- The zero matrix gives the trivial homomorphism, the unit for convolution. -/
@[simp]
theorem toConv_vectorGroupHom_zero (b : Basis κ R M) (c : Basis η R N) :
    toConv (vectorGroupHom p b c 0) = 1 := by
  refine WithConv.ext (algHom_ext (c.ext fun i ↦ ?_))
  simp [AlgHom.convOne_def, algebraMapInv_ι]

/-- **The sum of matrices is the sum of homomorphisms.** The group law of a vector group is
addition, so the pointwise sum of two homomorphisms is their convolution product. -/
theorem toConv_vectorGroupHom_add (b : Basis κ R M) (c : Basis η R N)
    (A B : Matrix η κ (SkewPolynomial R)) :
    toConv (vectorGroupHom p b c (A + B)) =
      toConv (vectorGroupHom p b c A) * toConv (vectorGroupHom p b c B) := by
  refine WithConv.ext (algHom_ext (c.ext fun i ↦ ?_))
  simp [Finset.sum_add_distrib]

/-- **Composition of homomorphisms is the matrix product.** If `F` acts on `R` by `a ↦ a ^ p` and
the prime `p` vanishes in `R`, the coordinate map of `A * B` is that of `A` followed by that of
`B`. -/
theorem vectorGroupHom_mul [Fact p.Prime] [MulSemiringAction (Multiplicative ℕ) R] [Fintype θ]
    (hF : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p) (hR : (p : R) = 0)
    (a : Basis θ R P) (b : Basis κ R M) (c : Basis η R N) (A : Matrix η κ (SkewPolynomial R))
    (B : Matrix κ θ (SkewPolynomial R)) :
    vectorGroupHom p a c (A * B) = (vectorGroupHom p a b B).comp (vectorGroupHom p b c A) := by
  have hS : (p : SymmetricAlgebra R P) = 0 := by
    rw [← map_natCast (algebraMap R (SymmetricAlgebra R P)), hR, map_zero]
  refine algHom_ext (c.ext fun i ↦ ?_)
  simp only [LinearMap.comp_apply, LinearMap.coe_ofClass, AlgHom.comp_apply]
  rw [apply_vectorGroupHom_ι]
  simp only [vectorGroupHom_ι, Matrix.mul_apply, twistedEval_finsetSum,
    twistedEval_finsetSum_right p hS, twistedEval_mul p hF hS]
  exact Finset.sum_comm

/-- For `p > 1`, a matrix of twisted polynomials is determined by its coordinate map. -/
theorem vectorGroupHom_injective (hp : 1 < p) (b : Basis κ R M) (c : Basis η R N) :
    Function.Injective (vectorGroupHom p b c) := by
  refine fun A B h ↦ Matrix.ext fun i ↦
    congrFun (sum_twistedEval_mvPolynomialX_right_injective hp ?_)
  simp only [← equivMvPolynomial_vectorGroupHom_ι p b c, h]

end CommSemiring

section CommRing

variable [CommRing R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  (p : ℕ) [Fact p.Prime]

/-- **Homomorphisms of vector groups are matrices over `R{F}`.** Over a ring in which a prime `p`
vanishes, the coordinate map `vectorGroupHom p b c A` of every matrix `A` of twisted polynomials
is a bialgebra map, and every bialgebra map `Sym(N) → Sym(M)`, that is, every homomorphism of
vector groups `𝔾ₐ^κ → 𝔾ₐ^η`, arises from exactly one matrix. -/
def vectorGroupHomEquiv (hR : (p : R) = 0) (b : Basis κ R M) (c : Basis η R N) :
    Matrix η κ (SkewPolynomial R) ≃ (SymmetricAlgebra R N →ₐc[R] SymmetricAlgebra R M) :=
  Matrix.of.symm.trans <|
    (Equiv.piCongrRight fun _ ↦ piEquivPPolynomial (Fact.out : p.Prime).one_lt).trans
      (bialgHomEquivPPolynomial p hR b c).symm

/-- As an algebra map, `vectorGroupHomEquiv p hR b c A` is `vectorGroupHom p b c A`. -/
@[simp]
theorem coe_vectorGroupHomEquiv (hR : (p : R) = 0) (b : Basis κ R M) (c : Basis η R N)
    (A : Matrix η κ (SkewPolynomial R)) :
    (vectorGroupHomEquiv p hR b c A : SymmetricAlgebra R N →ₐ[R] SymmetricAlgebra R M) =
      vectorGroupHom p b c A := by
  refine algHom_ext (c.ext fun i ↦ (equivMvPolynomial b).injective ?_)
  simp only [LinearMap.comp_apply, LinearMap.coe_ofClass, equivMvPolynomial_vectorGroupHom_ι]
  simp [vectorGroupHomEquiv]

@[simp]
theorem vectorGroupHomEquiv_apply (hR : (p : R) = 0) (b : Basis κ R M) (c : Basis η R N)
    (A : Matrix η κ (SkewPolynomial R)) (x : SymmetricAlgebra R N) :
    vectorGroupHomEquiv p hR b c A x = vectorGroupHom p b c A x :=
  DFunLike.congr_fun (coe_vectorGroupHomEquiv p hR b c A) x

/-- The matrix of a bialgebra map `φ` is read off from the images of the coordinates: the `n`-th
coefficient of the entry `(i, j)` is the coefficient of `x_j ^ p ^ n` in `φ y_i`. -/
@[simp]
theorem coeff_vectorGroupHomEquiv_symm_apply (hR : (p : R) = 0) (b : Basis κ R M)
    (c : Basis η R N) (φ : SymmetricAlgebra R N →ₐc[R] SymmetricAlgebra R M) (i : η) (j : κ)
    (n : ℕ) :
    ((vectorGroupHomEquiv p hR b c).symm φ i j).coeff n =
      (equivMvPolynomial b (φ (ι R N (c i)))).coeff (Finsupp.single j (p ^ n)) := by
  simp [vectorGroupHomEquiv]

/-- **The group of homomorphisms of vector groups is the additive group of matrices over `R{F}`.**
Pointwise addition of homomorphisms `𝔾ₐ^κ → 𝔾ₐ^η` is convolution of bialgebra maps, written
additively here, and it corresponds to addition of matrices under `vectorGroupHomEquiv`. -/
def vectorGroupHomAddEquiv (hR : (p : R) = 0) (b : Basis κ R M) (c : Basis η R N) :
    Matrix η κ (SkewPolynomial R) ≃+
      Additive (WithConv (SymmetricAlgebra R N →ₐc[R] SymmetricAlgebra R M)) where
  toEquiv := (vectorGroupHomEquiv p hR b c).trans
    ((WithConv.equiv _).symm.trans Additive.ofMul)
  map_add' A B := by
    refine Additive.toMul.injective (WithConv.ext (BialgHom.coe_toAlgHom_injective ?_))
    refine WithConv.toConv_injective ?_
    simpa using toConv_vectorGroupHom_add p b c A B

@[simp]
theorem vectorGroupHomAddEquiv_apply (hR : (p : R) = 0) (b : Basis κ R M) (c : Basis η R N)
    (A : Matrix η κ (SkewPolynomial R)) :
    vectorGroupHomAddEquiv p hR b c A = .ofMul (toConv (vectorGroupHomEquiv p hR b c A)) :=
  (rfl)

@[simp]
theorem vectorGroupHomAddEquiv_symm_apply (hR : (p : R) = 0) (b : Basis κ R M) (c : Basis η R N)
    (φ : Additive (WithConv (SymmetricAlgebra R N →ₐc[R] SymmetricAlgebra R M))) :
    (vectorGroupHomAddEquiv p hR b c).symm φ =
      (vectorGroupHomEquiv p hR b c).symm φ.toMul.ofConv :=
  (rfl)

variable [MulSemiringAction (Multiplicative ℕ) R]

/-- **The endomorphisms of a vector group are the square matrices over `R{F}`.** Sending a matrix
to its coordinate map turns the matrix product into composition in the opposite order, because
coordinate rings are contravariant. -/
def vectorGroupEndMulEquiv
    (hF : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p) (hR : (p : R) = 0)
    (b : Basis κ R M) :
    Matrix κ κ (SkewPolynomial R) ≃*
      (SymmetricAlgebra R M →ₐc[R] SymmetricAlgebra R M)ᵐᵒᵖ where
  toEquiv := (vectorGroupHomEquiv p hR b b).trans MulOpposite.opEquiv
  map_mul' A B := MulOpposite.unop_injective <| BialgHom.ext fun x ↦ by
    simp [vectorGroupHom_mul p hF hR b b b]

@[simp]
theorem unop_vectorGroupEndMulEquiv_apply
    (hF : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p) (hR : (p : R) = 0)
    (b : Basis κ R M) (A : Matrix κ κ (SkewPolynomial R)) :
    (vectorGroupEndMulEquiv p hF hR b A).unop = vectorGroupHomEquiv p hR b b A :=
  (rfl)

@[simp]
theorem vectorGroupEndMulEquiv_symm_apply
    (hF : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p) (hR : (p : R) = 0)
    (b : Basis κ R M) (φ : (SymmetricAlgebra R M →ₐc[R] SymmetricAlgebra R M)ᵐᵒᵖ) :
    (vectorGroupEndMulEquiv p hF hR b).symm φ = (vectorGroupHomEquiv p hR b b).symm φ.unop :=
  (rfl)

/-- **The automorphisms of a vector group are the invertible matrices over `R{F}`.** A square
matrix of twisted polynomials gives an isomorphism of coordinate rings exactly when it is
invertible over `R{F}`. -/
theorem bijective_vectorGroupHom_iff [DecidableEq κ]
    (hF : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p) (hR : (p : R) = 0)
    (b : Basis κ R M) {A : Matrix κ κ (SkewPolynomial R)} :
    Function.Bijective (vectorGroupHom p b b A) ↔ IsUnit A := by
  constructor
  · intro h
    have h' : Function.Bijective (vectorGroupHomEquiv p hR b b A) := by
      rwa [funext (vectorGroupHomEquiv_apply p hR b b A)]
    -- The inverse of a bijective bialgebra map is a bialgebra map, so `A` is a unit because its
    -- image under `vectorGroupEndMulEquiv` is one.
    let e := BialgEquiv.ofBijective _ h'
    have he : e.toBialgHom = vectorGroupHomEquiv p hR b b A :=
      BialgHom.ext fun x ↦ congrFun (BialgEquiv.coe_ofBijective _ h') x
    rw [← MulEquiv.isUnit_map (vectorGroupEndMulEquiv p hF hR b), ← isUnit_unop,
      unop_vectorGroupEndMulEquiv_apply, ← he]
    exact isUnit_iff_exists.2 ⟨e.symm.toBialgHom, e.comp_symm, e.symm_comp⟩
  · rintro ⟨u, rfl⟩
    refine Function.bijective_iff_has_inverse.2 ⟨vectorGroupHom p b b ↑u⁻¹, ?_, ?_⟩ <;>
      intro x <;>
      rw [← AlgHom.comp_apply, ← vectorGroupHom_mul p hF hR b b b] <;>
      simp

end CommRing

end AdditiveGroup

end TauCeti
