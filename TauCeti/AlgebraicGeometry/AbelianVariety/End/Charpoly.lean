/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.RationalDegree
public import TauCeti.RingTheory.PolynomialLaw.Determinant
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite
import TauCeti.RingTheory.PolynomialLaw.Aeval
import TauCeti.RingTheory.PolynomialLaw.Determinant.Integral
import TauCeti.RingTheory.PolynomialLaw.Determinant.RootProducts
import TauCeti.RingTheory.PolynomialLaw.Ground

/-!
# The characteristic polynomial and the trace of an endomorphism of an abelian variety

Let `A` be an abelian variety of dimension `g` over a field, and let `α` be an endomorphism of `A`.
There is a unique monic polynomial `P_α` of degree `2g` with integer coefficients such that
`P_α(n) = deg (α - n)` for every integer `n` (`End.existsUnique_charpoly`). It is the
characteristic polynomial `End.charpoly α`. For `g > 0` the negative of its coefficient of
`X ^ (2g - 1)` is the trace of `α`, and the trace is an additive map `End.trace A : End A → ℤ`. In
dimension zero the characteristic polynomial is `1` and the trace is `0`.

The characteristic polynomial `End.charpolyRat` and the trace `End.traceRat` are also defined on
`End⁰(A) = ℚ ⊗ End A`, where the trace is `ℚ`-linear.

## The construction

The degree on `End⁰(A)` is multiplicative and is a homogeneous polynomial function of degree `2g`
with rational coefficients. Since `ℚ` is an infinite field, it underlies a unique polynomial law,
and this law is multiplicative after every scalar extension. So the degree is a `2g`-dimensional
determinant on `End⁰(A)` in the sense of Chenevier (`End.degDeterminant`), and
`P_x(X) = deg (X - x)` is its characteristic polynomial. That `P_x` is monic of degree `2g`, that
the trace is linear, and the formula `deg p(x) = ∏ᵢ p(aᵢ)` over the roots `aᵢ` of `P_x`
(`End.algebraMap_degRat_aeval_eq_prod_aroots`) hold for every determinant.

An endomorphism `α` is integral over `ℤ`, because `End A` is finitely generated. If `f(α) = 0` for a
monic `f ∈ ℤ[X]`, then `P_α` divides `f ^ (2g)`, so its coefficients are integers.

The characteristic polynomial is not constructed here from the action on a Tate module. Tate modules
enter only through the finite generation of `End A`.

## Main declarations

* `End.charpoly`, with `End.charpoly_monic`, `End.natDegree_charpoly`, `End.eval_charpoly` and the
  uniqueness `End.eq_charpoly_of_forall_eval`.
* `End.coeff_zero_charpoly`: the constant coefficient of `P_α` is `deg α`.
* `End.charpoly_intCast`: the characteristic polynomial of `[n]` is `(X - n) ^ (2g)`.
* `End.trace`, with `End.trace_intCast`: the trace of `[n]` is `2gn`.
* `End.charpoly_of_dim_eq_zero`, `End.trace_of_dim_eq_zero`: the values in dimension zero.
* `End.charpoly_mul_comm`, `End.trace_mul_comm`: `αβ` and `βα` have the same characteristic
  polynomial and trace.
* `End.charpolyRat_map_of_forall_degRat_map`, `End.traceRat_map_of_forall_degRat_map`: an additive
  map `End⁰(A) → End⁰(B)` which preserves `1` and the degree preserves characteristic polynomials
  and traces.
* `IsIsogeny.charpoly_eq_of_comp_eq_comp`, `IsIsogeny.charpolyRat_end0AlgEquiv` and
  `End.charpoly_baseChange`: invariance under isogenies and under extension of the ground field.

## References

* J. S. Milne, *Abelian Varieties*, version 2.00 (2008), §10: Theorem 10.9 for the characteristic
  polynomial, Proposition 10.13 for the polynomiality of the degree, and Lemma 10.22 for the
  formula over the roots.
* D. Mumford, *Abelian Varieties*, §19, Theorem 4.
* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1](https://arxiv.org/abs/0809.0415), for
  determinants.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct Polynomial

namespace TauCeti.AlgebraicGeometry.AbelianVariety.End

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {g : ℕ}

noncomputable section

/-! ### The degree as a determinant on `End⁰(A)` -/

/-- The degree on `End⁰(A)` is the ground map of a homogeneous polynomial law. -/
private theorem exists_law (hg : A.dim = g) : ∃ f : End0 A →ₚₗ[ℚ] ℚ,
    f.IsHomogeneousOfDegree (2 * g) ∧ f.ground = degRat A := by
  let b := Module.finBasis ℚ (End0 A)
  obtain ⟨P, hP, hdeg⟩ := exists_isHomogeneous_eval_eq_degRat hg b
  -- `IsHomogeneous` is by definition `IsWeightedHomogeneous 1`.
  have hP' : P.IsWeightedHomogeneous (fun _ ↦ 1) (2 * g) := hP
  refine ⟨.aeval (fun k ↦ (b.coord k).toPolynomialLaw) P, ?_, funext fun x ↦ ?_⟩
  · exact PolynomialLaw.isHomogeneousOfDegree_aeval
      (fun k ↦ (b.coord k).isHomogeneousOfDegree_toPolynomialLaw) hP'
  · simpa [b.sum_repr, MvPolynomial.aeval_eq_eval] using hdeg (b.repr x)

/-- The degree on `End⁰(A)` as a determinant of dimension `2 dim A` in the sense of Chenevier: the
homogeneous polynomial law of degree `2 dim A`, multiplicative after every scalar extension, whose
values on `End⁰(A)` are the degrees (`End.degDeterminant_apply`). -/
def degDeterminant (hg : A.dim = g) : Determinant ℚ (End0 A) (2 * g) where
  toLaw := (exists_law hg).choose
  isHomogeneousOfDegree := (exists_law hg).choose_spec.1
  isMultiplicative := PolynomialLaw.isMultiplicative_of_ground
    (by simp [(exists_law hg).choose_spec.2]) (by simp [(exists_law hg).choose_spec.2])

/-- The value of the degree determinant at `x` is the degree of `x`. -/
@[simp]
theorem degDeterminant_apply (hg : A.dim = g) (x : End0 A) :
    degDeterminant hg x = degRat A x := by
  rw [← Determinant.ground_toLaw, degDeterminant, (exists_law hg).choose_spec.2]

/-- The degree determinant is the only determinant on `End⁰(A)` whose values are the degrees. -/
theorem eq_degDeterminant (hg : A.dim = g) {D : Determinant ℚ (End0 A) (2 * g)}
    (h : ∀ x, D x = degRat A x) : D = degDeterminant hg :=
  Determinant.ext (PolynomialLaw.ground_injective (funext fun x ↦ by simp [h]))

/-! ### The characteristic polynomial on `End⁰(A)` -/

/-- The characteristic polynomial of an element `x` of `End⁰(A)`: the monic polynomial of degree
`2 dim A` over `ℚ` whose value at a rational number `q` is `deg (q - x)` (`End.eval_charpolyRat`).
-/
def charpolyRat (x : End0 A) : ℚ[X] :=
  (degDeterminant (finrank_tangentSpace_eq_dim A).symm).charpoly x

/-- The characteristic polynomial on `End⁰(A)` is that of the degree determinant, for any
expression `g` of the dimension of `A` as a natural number. -/
theorem charpolyRat_eq_charpoly_degDeterminant (hg : A.dim = g) (x : End0 A) :
    charpolyRat x = (degDeterminant hg).charpoly x := by
  obtain rfl : Module.finrank K A.TangentSpace = g :=
    mod_cast (finrank_tangentSpace_eq_dim A).trans hg
  rw [charpolyRat]

/-- The value of the characteristic polynomial of `x` at a rational number `q` is the degree of
`q - x`. -/
@[simp]
theorem eval_charpolyRat (q : ℚ) (x : End0 A) :
    (charpolyRat x).eval q = degRat A (q • 1 - x) := by
  rw [charpolyRat, Determinant.eval_charpoly (R := End0 A), degDeterminant_apply,
    Algebra.algebraMap_eq_smul_one]

/-- The characteristic polynomial on `End⁰(A)` is monic. -/
theorem charpolyRat_monic (x : End0 A) : (charpolyRat x).Monic := by
  rw [charpolyRat]
  exact Determinant.charpoly_monic _ x

/-- The characteristic polynomial on `End⁰(A)` has degree `2 dim A`. -/
theorem natDegree_charpolyRat (hg : A.dim = g) (x : End0 A) :
    (charpolyRat x).natDegree = 2 * g := by
  rw [charpolyRat_eq_charpoly_degDeterminant hg, Determinant.charpoly_natDegree_eq_dim]

/-- The constant coefficient of the characteristic polynomial of `x` is the degree of `x`. -/
@[simp]
theorem coeff_zero_charpolyRat (x : End0 A) : (charpolyRat x).coeff 0 = degRat A x := by
  rw [coeff_zero_eq_eval_zero, eval_charpolyRat, zero_smul, zero_sub, degRat_neg]

/-- The characteristic polynomial of a rational number `q` is `(X - q) ^ (2 dim A)`. -/
theorem charpolyRat_smul_one (hg : A.dim = g) (q : ℚ) :
    charpolyRat (q • (1 : End0 A)) = (X - C q) ^ (2 * g) := by
  rw [charpolyRat_eq_charpoly_degDeterminant hg, ← Algebra.algebraMap_eq_smul_one (A := End0 A) q,
    Determinant.charpoly_algebraMap]

/-- The characteristic polynomial of zero in `End⁰(A)` is `X ^ (2 dim A)`. -/
theorem charpolyRat_zero (hg : A.dim = g) : charpolyRat (0 : End0 A) = X ^ (2 * g) := by
  simpa using charpolyRat_smul_one hg 0

/-- The characteristic polynomial of the identity in `End⁰(A)` is `(X - 1) ^ (2 dim A)`. -/
theorem charpolyRat_one (hg : A.dim = g) : charpolyRat (1 : End0 A) = (X - 1) ^ (2 * g) := by
  simpa using charpolyRat_smul_one hg 1

/-- The products `x y` and `y x` have the same characteristic polynomial. -/
theorem charpolyRat_mul_comm (x y : End0 A) : charpolyRat (x * y) = charpolyRat (y * x) := by
  rw [charpolyRat, charpolyRat, Determinant.charpoly_mul_comm]

/-- Scaling `x` by `q` scales the roots of its characteristic polynomial by `q`. In particular, for
an endomorphism `α` with characteristic polynomial `P` and a nonzero integer `n`, the characteristic
polynomial of `α / n` is `n ^ (-2 dim A) P(n X)`. -/
@[simp]
theorem charpolyRat_smul_eq_scaleRoots (q : ℚ) (x : End0 A) :
    charpolyRat (q • x) = (charpolyRat x).scaleRoots q := by
  rw [charpolyRat, charpolyRat, Determinant.charpoly_smul_eq_scaleRoots]

/-- Negating `x` negates the roots of its characteristic polynomial. -/
@[simp]
theorem charpolyRat_neg (x : End0 A) : charpolyRat (-x) = (charpolyRat x).scaleRoots (-1) := by
  rw [← charpolyRat_smul_eq_scaleRoots, neg_one_smul]

/-- An additive map `φ : End⁰(A) → End⁰(B)` which preserves `1` and the degree preserves
characteristic polynomials. The ground fields of `A` and `B` may differ, and `φ` need not preserve
products: it may also reverse them. -/
theorem charpolyRat_map_of_forall_degRat_map {K' : Type*} [Field K'] {B : AbelianVariety K'}
    {F : Type*} [FunLike F (End0 A) (End0 B)] [AddMonoidHomClass F (End0 A) (End0 B)] (φ : F)
    (h1 : φ 1 = 1) (hφ : ∀ x, degRat B (φ x) = degRat A x) (x : End0 A) :
    charpolyRat (φ x) = charpolyRat x :=
  Polynomial.funext fun q ↦ by
    rw [eval_charpolyRat, eval_charpolyRat, ← hφ, map_sub φ, map_rat_smul φ, h1]

/-- The characteristic polynomial on `End⁰(A)` is unchanged by extension of the ground field. -/
@[simp]
theorem charpolyRat_baseChange (x : End0 A) (L : Type u) [Field L] [Algebra K L] :
    charpolyRat (tensorEndBaseChange ℚ A L x) = charpolyRat x :=
  charpolyRat_map_of_forall_degRat_map (tensorEndBaseChange ℚ A L)
    (by simp [Algebra.TensorProduct.one_def]) (degRat_baseChange · L) x

/-- The isomorphism `End⁰(A) ≃ End⁰(B)` induced by an isogeny `A ⟶ B` preserves characteristic
polynomials. -/
@[simp]
theorem _root_.TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.charpolyRat_end0AlgEquiv
    {f : A ⟶ B} (hf : IsIsogeny f) (x : End0 A) :
    charpolyRat (hf.end0AlgEquiv x) = charpolyRat x :=
  charpolyRat_map_of_forall_degRat_map hf.end0AlgEquiv (map_one _) hf.degRat_end0AlgEquiv x

/-- **The degree of a polynomial in `x` is a product over the roots of the characteristic
polynomial of `x`**: if `P_x` splits over an extension `S` of `ℚ` with roots `a₁, …, a_{2g}`, then
`deg (p(x)) = ∏ᵢ p(aᵢ)` for every rational polynomial `p`. -/
theorem algebraMap_degRat_aeval_eq_prod_aroots {S : Type*} [CommRing S] [IsDomain S]
    [Algebra ℚ S] (x : End0 A) (hx : ((charpolyRat x).map (algebraMap ℚ S)).Splits) (p : ℚ[X]) :
    algebraMap ℚ S (degRat A (aeval x p)) =
      (((charpolyRat x).aroots S).map fun a ↦ aeval a p).prod := by
  rw [← degDeterminant_apply (finrank_tangentSpace_eq_dim A).symm]
  rw [charpolyRat] at hx ⊢
  exact Determinant.algebraMap_apply_aeval_eq_prod_aroots _ x hx p

/-! ### The trace on `End⁰(A)` -/

variable (A) in
/-- The trace on `End⁰(A)`, a `ℚ`-linear form: the trace of `x` is the negative of the coefficient
of `X ^ (2 dim A - 1)` in the characteristic polynomial of `x` (`End.traceRat_eq_neg_nextCoeff`),
and is zero if `A` has dimension zero. -/
def traceRat : End0 A →ₗ[ℚ] ℚ :=
  (degDeterminant (finrank_tangentSpace_eq_dim A).symm).trace

/-- The trace on `End⁰(A)` is that of the degree determinant, for any expression `g` of the
dimension of `A` as a natural number. -/
theorem traceRat_eq_trace_degDeterminant (hg : A.dim = g) :
    traceRat A = (degDeterminant hg).trace := by
  obtain rfl : Module.finrank K A.TangentSpace = g :=
    mod_cast (finrank_tangentSpace_eq_dim A).trans hg
  rw [traceRat]

/-- The trace is the negative of the second highest coefficient of the characteristic
polynomial. -/
theorem traceRat_eq_neg_nextCoeff (x : End0 A) : traceRat A x = -(charpolyRat x).nextCoeff := by
  rw [traceRat, charpolyRat, Determinant.trace_eq_neg_charpoly_nextCoeff]

/-- In positive dimension, the trace is the negative of the coefficient of `X ^ (2 dim A - 1)` in
the characteristic polynomial. -/
theorem traceRat_eq_neg_coeff (hg : A.dim = g) (h : 0 < g) (x : End0 A) :
    traceRat A x = -(charpolyRat x).coeff (2 * g - 1) := by
  have hd := natDegree_charpolyRat hg x
  rw [traceRat_eq_neg_nextCoeff, nextCoeff_of_natDegree_pos (by lia), hd]

/-- The products `x y` and `y x` have the same trace. -/
theorem traceRat_mul_comm (x y : End0 A) : traceRat A (x * y) = traceRat A (y * x) := by
  rw [traceRat, Determinant.trace_mul_comm]

/-- The trace of the identity is `2 dim A`. -/
theorem traceRat_one (hg : A.dim = g) : traceRat A 1 = 2 * g := by
  rw [traceRat_eq_trace_degDeterminant hg, Determinant.trace_one, Nat.cast_mul, Nat.cast_ofNat]

/-- An additive map `φ : End⁰(A) → End⁰(B)` which preserves `1` and the degree preserves traces.
The ground fields of `A` and `B` may differ. -/
theorem traceRat_map_of_forall_degRat_map {K' : Type*} [Field K'] {B : AbelianVariety K'}
    {F : Type*} [FunLike F (End0 A) (End0 B)] [AddMonoidHomClass F (End0 A) (End0 B)] (φ : F)
    (h1 : φ 1 = 1) (hφ : ∀ x, degRat B (φ x) = degRat A x) (x : End0 A) :
    traceRat B (φ x) = traceRat A x := by
  rw [traceRat_eq_neg_nextCoeff, traceRat_eq_neg_nextCoeff,
    charpolyRat_map_of_forall_degRat_map φ h1 hφ]

/-- The trace on `End⁰(A)` is unchanged by extension of the ground field. -/
@[simp]
theorem traceRat_baseChange (x : End0 A) (L : Type u) [Field L] [Algebra K L] :
    traceRat (A.baseChange L) (tensorEndBaseChange ℚ A L x) = traceRat A x :=
  traceRat_map_of_forall_degRat_map (tensorEndBaseChange ℚ A L)
    (by simp [Algebra.TensorProduct.one_def]) (degRat_baseChange · L) x

/-- The isomorphism `End⁰(A) ≃ End⁰(B)` induced by an isogeny `A ⟶ B` preserves traces. -/
@[simp]
theorem _root_.TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.traceRat_end0AlgEquiv
    {f : A ⟶ B} (hf : IsIsogeny f) (x : End0 A) :
    traceRat B (hf.end0AlgEquiv x) = traceRat A x :=
  traceRat_map_of_forall_degRat_map hf.end0AlgEquiv (map_one _) hf.degRat_end0AlgEquiv x

/-! ### The characteristic polynomial on `End A` -/

/-- The characteristic polynomial of the image of `α` in `End⁰(A)` has integer coefficients. -/
private theorem exists_map_eq_charpolyRat (α : End A) :
    ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = charpolyRat ((1 : ℚ) ⊗ₜ[ℤ] α) := by
  have hα : IsIntegral ℤ ((1 : ℚ) ⊗ₜ[ℤ] α) := by
    simpa only [Algebra.TensorProduct.includeRight_apply] using
      (IsIntegral.of_finite ℤ α).map (Algebra.TensorProduct.includeRight : End A →ₐ[ℤ] End0 A)
  rw [← mem_lifts, lifts_iff_coeff_lifts, charpolyRat]
  intro i
  simpa using IsIntegrallyClosed.isIntegral_iff.mp
    (Determinant.isIntegral_coeff_charpoly (degDeterminant (finrank_tangentSpace_eq_dim A).symm)
      hα i)

/-- The characteristic polynomial of an endomorphism `α` of an abelian variety `A`: the monic
polynomial of degree `2 dim A` with integer coefficients whose value at an integer `n` is
`deg (n - α)` (`End.eval_charpoly`). -/
def charpoly (α : End A) : ℤ[X] :=
  (exists_map_eq_charpolyRat α).choose

/-- The characteristic polynomial on `End⁰(A)` extends that of endomorphisms. -/
theorem charpolyRat_one_tmul (α : End A) :
    charpolyRat ((1 : ℚ) ⊗ₜ[ℤ] α) = (charpoly α).map (Int.castRingHom ℚ) := by
  rw [charpoly, (exists_map_eq_charpolyRat α).choose_spec]

/-- The value of the characteristic polynomial of `α` at an integer `n` is the degree of
`n - α`. -/
@[simp]
theorem eval_charpoly (n : ℤ) (α : End A) :
    (charpoly α).eval n = deg (toHom ((n : End A) - α)) := by
  have h : (n : ℚ) • (1 : End0 A) - (1 : ℚ) ⊗ₜ[ℤ] α = 1 ⊗ₜ ((n : End A) - α) := by
    rw [tmul_sub, ← Algebra.TensorProduct.includeRight_apply (R := ℤ) (A := ℚ) (n : End A),
      map_intCast, Int.cast_smul_eq_zsmul, zsmul_one]
  apply Int.cast_injective (α := ℚ)
  simpa [h] using congr(eval (n : ℚ) $(charpolyRat_one_tmul α)).symm

/-- The characteristic polynomial of `q ⊗ α` is that of `α` with its roots scaled by `q`. -/
@[simp]
theorem charpolyRat_tmul (q : ℚ) (α : End A) :
    charpolyRat (q ⊗ₜ[ℤ] α) = ((charpoly α).map (Int.castRingHom ℚ)).scaleRoots q := by
  rw [← charpolyRat_one_tmul, ← charpolyRat_smul_eq_scaleRoots, smul_tmul', smul_eq_mul, mul_one]

/-- The characteristic polynomial of `α` is the only integer polynomial with value `deg (n - α)` at
every integer `n`. -/
theorem eq_charpoly_of_forall_eval {α : End A} {P : ℤ[X]}
    (h : ∀ n : ℤ, P.eval n = deg (toHom ((n : End A) - α))) : P = charpoly α :=
  Polynomial.funext fun n ↦ (h n).trans (eval_charpoly n α).symm

/-- The characteristic polynomial of an endomorphism is monic. -/
theorem charpoly_monic (α : End A) : (charpoly α).Monic :=
  monic_of_injective (RingHom.injective_int (Int.castRingHom ℚ))
    (charpolyRat_one_tmul α ▸ charpolyRat_monic _)

/-- The characteristic polynomial of an endomorphism has degree `2 dim A`. -/
theorem natDegree_charpoly (hg : A.dim = g) (α : End A) : (charpoly α).natDegree = 2 * g := by
  rw [← natDegree_charpolyRat hg (1 ⊗ₜ α), charpolyRat_one_tmul,
    natDegree_map_eq_of_injective (RingHom.injective_int _)]

/-- **The characteristic polynomial of an endomorphism of an abelian variety.** If `A` has dimension
`g`, then for every endomorphism `α` of `A` there is a unique monic polynomial `P` of degree `2g`
with integer coefficients such that `P(n) = deg (α - n)` for every integer `n`. It is
`End.charpoly α`. -/
theorem existsUnique_charpoly (hg : A.dim = g) (α : End A) :
    ∃! P : ℤ[X], P.Monic ∧ P.natDegree = 2 * g ∧
      ∀ n : ℤ, P.eval n = deg (toHom (α - (n : End A))) := by
  have h (n : ℤ) : deg (toHom (α - (n : End A))) = deg (toHom ((n : End A) - α)) := by
    rw [← neg_sub, toHom_neg, deg_inv]
  simp only [h]
  exact ⟨charpoly α, ⟨charpoly_monic α, natDegree_charpoly hg α, fun n ↦ eval_charpoly n α⟩,
    fun _ hP ↦ eq_charpoly_of_forall_eval hP.2.2⟩

/-- In dimension zero the characteristic polynomial of every endomorphism is `1`. -/
theorem charpoly_of_dim_eq_zero (hA : A.dim = 0) (α : End A) : charpoly α = 1 :=
  (charpoly_monic α).natDegree_eq_zero.mp <| by
    simpa using natDegree_charpoly (g := 0) (by simpa using hA) α

/-- The constant coefficient of the characteristic polynomial of `α` is the degree of `α`. -/
@[simp]
theorem coeff_zero_charpoly (α : End A) : (charpoly α).coeff 0 = deg (toHom α) := by
  rw [coeff_zero_eq_eval_zero, eval_charpoly, Int.cast_zero, zero_sub, toHom_neg, deg_inv]

/-- The characteristic polynomial of multiplication by an integer `n` is `(X - n) ^ (2 dim A)`. -/
theorem charpoly_intCast (hg : A.dim = g) (n : ℤ) :
    charpoly (n : End A) = (X - C n) ^ (2 * g) := by
  refine (eq_charpoly_of_forall_eval fun m ↦ ?_).symm
  rw [← Int.cast_sub, toHom_intCast, ← mulBy_eq_zpow, deg_mulBy_of_dim_eq A hg]
  simp [(even_two_mul g).pow_abs]

/-- The characteristic polynomial of the zero endomorphism is `X ^ (2 dim A)`. -/
theorem charpoly_zero (hg : A.dim = g) : charpoly (0 : End A) = X ^ (2 * g) := by
  simpa using charpoly_intCast hg 0

/-- The characteristic polynomial of the identity is `(X - 1) ^ (2 dim A)`. -/
theorem charpoly_one (hg : A.dim = g) : charpoly (1 : End A) = (X - 1) ^ (2 * g) := by
  simpa using charpoly_intCast hg 1

/-- The composites `α β` and `β α` have the same characteristic polynomial. -/
theorem charpoly_mul_comm (α β : End A) : charpoly (α * β) = charpoly (β * α) := by
  apply map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))
  simpa only [charpolyRat_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one] using
    charpolyRat_mul_comm ((1 : ℚ) ⊗ₜ[ℤ] α) (1 ⊗ₜ β)

/-- Multiplying an endomorphism by an integer `n` scales the roots of its characteristic polynomial
by `n`. -/
@[simp]
theorem charpoly_intCast_mul (n : ℤ) (α : End A) :
    charpoly ((n : End A) * α) = (charpoly α).scaleRoots n := by
  apply map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))
  have h : (1 : ℚ) ⊗ₜ[ℤ] ((n : End A) * α) = (n : ℚ) ⊗ₜ α := by
    rw [← zsmul_eq_mul, tmul_smul, smul_tmul', zsmul_one]
  rw [map_scaleRoots _ _ _ (by simp [(charpoly_monic α).leadingCoeff]), ← charpolyRat_one_tmul, h,
    charpolyRat_tmul, eq_intCast]

/-- Multiplying an endomorphism by a natural number `n` scales the roots of its characteristic
polynomial by `n`. -/
@[simp]
theorem charpoly_natCast_mul (n : ℕ) (α : End A) :
    charpoly ((n : End A) * α) = (charpoly α).scaleRoots n := by
  rw [← charpoly_intCast_mul, Int.cast_natCast]

/-- Negating an endomorphism negates the roots of its characteristic polynomial. -/
@[simp]
theorem charpoly_neg (α : End A) : charpoly (-α) = (charpoly α).scaleRoots (-1) := by
  rw [← charpoly_intCast_mul, Int.cast_neg, Int.cast_one, neg_one_mul]

/-- The characteristic polynomial of an endomorphism is unchanged by extension of the ground
field. -/
@[simp]
theorem charpoly_baseChange (α : End A) (L : Type u) [Field L] [Algebra K L] :
    charpoly (End.baseChange A L α) = charpoly α :=
  eq_charpoly_of_forall_eval fun n ↦ by
    rw [eval_charpoly, ← map_intCast (End.baseChange A L), ← map_sub, toHom_baseChange,
      deg_baseChange]

/-- **Endomorphisms intertwined by an isogeny have the same characteristic polynomial.** -/
theorem _root_.TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.charpoly_eq_of_comp_eq_comp
    {f : A ⟶ B} (hf : IsIsogeny f) {α : End A} {β : End B}
    (h : toHom α ≫ f = f ≫ toHom β) : charpoly α = charpoly β :=
  eq_charpoly_of_forall_eval fun n ↦ by
    rw [eval_charpoly, hf.deg_eq_of_comp_eq_comp (y := toHom ((n : End B) - β))
      (by simp [h, toHom_intCast])]

/-- Conjugation by an isomorphism preserves characteristic polynomials. -/
@[simp]
theorem charpoly_congr (e : A ≅ B) (α : End A) : charpoly (congr e α) = charpoly α :=
  ((isIsogeny_of_isIso e.hom).charpoly_eq_of_comp_eq_comp (by simp)).symm

/-! ### The trace on `End A` -/

/-- The second highest coefficient of `charpoly α`, compared with the trace on `End⁰(A)`. -/
private theorem intCast_neg_nextCoeff_charpoly (α : End A) :
    ((-(charpoly α).nextCoeff : ℤ) : ℚ) = traceRat A (1 ⊗ₜ α) := by
  rw [traceRat_eq_neg_nextCoeff, charpolyRat_one_tmul, nextCoeff_map (RingHom.injective_int _),
    Int.cast_neg, eq_intCast]

variable (A) in
/-- The trace of endomorphisms of an abelian variety `A`, an additive map to the integers: the trace
of `α` is the negative of the coefficient of `X ^ (2 dim A - 1)` in the characteristic polynomial of
`α` (`End.trace_eq_neg_nextCoeff`), and is zero if `A` has dimension zero. -/
def trace : End A →ₗ[ℤ] ℤ :=
  AddMonoidHom.toIntLinearMap <| .mk' (fun α ↦ -(charpoly α).nextCoeff) fun α β ↦ by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add]
    simp only [intCast_neg_nextCoeff_charpoly, tmul_add, map_add]

/-- The trace is the negative of the second highest coefficient of the characteristic
polynomial. -/
theorem trace_eq_neg_nextCoeff (α : End A) : trace A α = -(charpoly α).nextCoeff := by
  simp [trace]

/-- In positive dimension, the trace is the negative of the coefficient of `X ^ (2 dim A - 1)` in
the characteristic polynomial. -/
theorem trace_eq_neg_coeff (hg : A.dim = g) (h : 0 < g) (α : End A) :
    trace A α = -(charpoly α).coeff (2 * g - 1) := by
  have hd := natDegree_charpoly hg α
  rw [trace_eq_neg_nextCoeff, nextCoeff_of_natDegree_pos (by lia), hd]

/-- In dimension zero the trace of every endomorphism is zero. -/
theorem trace_of_dim_eq_zero (hA : A.dim = 0) (α : End A) : trace A α = 0 := by
  rw [trace_eq_neg_nextCoeff, charpoly_of_dim_eq_zero hA, ← C_1, nextCoeff_C_eq_zero, neg_zero]

/-- The trace on `End⁰(A)` extends the trace of endomorphisms. -/
theorem traceRat_one_tmul (α : End A) : traceRat A (1 ⊗ₜ α) = trace A α := by
  rw [trace_eq_neg_nextCoeff, intCast_neg_nextCoeff_charpoly]

/-- The trace of `q ⊗ α` is `q` times the trace of `α`. -/
@[simp]
theorem traceRat_tmul (q : ℚ) (α : End A) : traceRat A (q ⊗ₜ α) = q * trace A α := by
  have h : q ⊗ₜ[ℤ] α = q • (1 ⊗ₜ α) := by rw [smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul, traceRat_one_tmul, smul_eq_mul]

/-- The trace is compatible with multiplication by an integer. -/
@[simp]
theorem trace_intCast_mul (n : ℤ) (α : End A) : trace A (n * α) = n * trace A α := by
  rw [← zsmul_eq_mul, map_smul, smul_eq_mul]

/-- The trace is compatible with multiplication by a natural number. -/
@[simp]
theorem trace_natCast_mul (n : ℕ) (α : End A) : trace A (n * α) = n * trace A α := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- The composites `α β` and `β α` have the same trace. -/
theorem trace_mul_comm (α β : End A) : trace A (α * β) = trace A (β * α) := by
  rw [trace_eq_neg_nextCoeff, trace_eq_neg_nextCoeff, charpoly_mul_comm]

/-- The trace of the identity is `2 dim A`. -/
theorem trace_one (hg : A.dim = g) : trace A 1 = 2 * g := by
  apply Int.cast_injective (α := ℚ)
  rw [← traceRat_one_tmul, ← Algebra.TensorProduct.one_def, traceRat_one hg]
  simp

/-- The trace of multiplication by an integer `n` is `2 n dim A`. -/
theorem trace_intCast (hg : A.dim = g) (n : ℤ) : trace A n = 2 * g * n := by
  rw [← zsmul_one, map_smul, trace_one hg, smul_eq_mul, mul_comm]

/-- The trace of an endomorphism is unchanged by extension of the ground field. -/
@[simp]
theorem trace_baseChange (α : End A) (L : Type u) [Field L] [Algebra K L] :
    trace (A.baseChange L) (End.baseChange A L α) = trace A α := by
  rw [trace_eq_neg_nextCoeff, trace_eq_neg_nextCoeff, charpoly_baseChange]

/-- Endomorphisms intertwined by an isogeny have the same trace. -/
theorem _root_.TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.trace_eq_of_comp_eq_comp
    {f : A ⟶ B} (hf : IsIsogeny f) {α : End A} {β : End B}
    (h : toHom α ≫ f = f ≫ toHom β) : trace A α = trace B β := by
  rw [trace_eq_neg_nextCoeff, trace_eq_neg_nextCoeff, hf.charpoly_eq_of_comp_eq_comp h]

/-- Conjugation by an isomorphism preserves traces. -/
@[simp]
theorem trace_congr (e : A ≅ B) (α : End A) : trace B (congr e α) = trace A α := by
  rw [trace_eq_neg_nextCoeff, trace_eq_neg_nextCoeff, charpoly_congr]

end

end TauCeti.AlgebraicGeometry.AbelianVariety.End
