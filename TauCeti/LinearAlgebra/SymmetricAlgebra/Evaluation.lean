/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Polynomial.Module.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType

/-!
# Evaluations of elements of a symmetric algebra

Let `M` be a free module over an infinite integral domain `R`. Every linear form `f : M → R`
extends to the evaluation `SymmetricAlgebra.lift f : S(M) →ₐ[R] R`, and an element of `S(M)` is a
polynomial function on the dual of `M` through these evaluations. This file shows that the function
determines the element: two elements of `S(M)` with the same value at every linear form are equal.
In a basis of `M`, `S(M)` is a polynomial algebra (`SymmetricAlgebra.equivMvPolynomial`) and the
evaluations are the evaluations of polynomials at all points, which separate polynomials over an
infinite domain (`MvPolynomial.funext`).

Far fewer linear forms suffice. Over any integral domain, two elements of `S(M)` agreeing at every
linear form whose values on a basis lie in prescribed infinite sets are equal, since polynomials
agreeing on a box with infinite sides are equal (`MvPolynomial.funext_set`). For a semisimple Lie
algebra over a field of characteristic zero, where the natural numbers form an infinite set of
scalars, this is how polynomial functions on the weights are tested on the dominant integral
weights alone, whose values on the simple coroots are the natural numbers.

The function is polynomial in the usual sense along every affine line of linear forms, over any
commutative semiring and without freeness: for `p : S(M)` and linear forms `f`, `g`, the values
`SymmetricAlgebra.lift (f + t • g) p` are the values at `t` of one polynomial in `R[X]`, namely the
image of `p` under the evaluation at the `R[X]`-valued linear form `f + X • g`. Over a domain, this
is how an identity between two such functions known at infinitely many points of a line is
extended to the whole line. More generally, the values of `p` along any polynomial curve of linear
forms, an element `γ` of `PolynomialModule R (M →ₗ[R] R)` evaluated at `t`, are the values of one
polynomial in `t`.

This gives an irreducibility criterion. Over an infinite integral domain, if any two linear forms
of a set `Z` are joined by a polynomial curve inside `Z`, then the ideal of the elements of `S(M)`
vanishing at every linear form of `Z` is prime: a product vanishing along such a curve is a product
of two polynomials in one variable, one of which must vanish identically. In geometric language,
the Zariski closure of a set of points that is polynomially path-connected is irreducible.

The elements of `S(M*)` are also evaluated at the vectors of a scalar extension `A ⊗[R] M`, with
values in `A`. If `M` is projective, these evaluations determine the vector, and if `M` is moreover
finite, every algebra homomorphism `S(M*) →ₐ[R] A` is such an evaluation.

For a Cartan subalgebra `H` of a semisimple Lie algebra, `S(H)` is the algebra of polynomial
functions on the weights `H*`, and this is how an identity in `S(H)` is checked one weight at a
time.

## Main results

* `Module.Basis.lift_apply_eq_aeval_equivMvPolynomial`: algebra-valued evaluation in coordinates.
* `Module.Basis.lift_apply_eq_eval_equivMvPolynomial`: in the coordinates of a basis,
  the evaluation at a linear form is the evaluation of a polynomial at the values of the form on
  the basis.
* `Module.Basis.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis`: dually, an element of
  `S(M*)`, a polynomial function on `M`, is a polynomial in the coordinates of a finite basis of
  `M`, and its value at `x : M` is that polynomial evaluated at the coordinates of `x`.
* `SymmetricAlgebra.exists_polynomial_eval_eq_lift_add_smul` and
  `SymmetricAlgebra.exists_polynomial_eval_eq_lift_eval`: along an affine line, or more generally
  along a polynomial curve, of linear forms, the evaluations of an element of `S(M)` are the values
  of a polynomial.
* `SymmetricAlgebra.isPrime_ker_lift` and `SymmetricAlgebra.isMaximal_ker_lift`: the kernel of
  `SymmetricAlgebra.lift f` into a nontrivial commutative `R`-algebra without zero divisors is
  prime, and into a field `K` (for `f : M →ₗ[K] K`) is maximal.
* `Module.Basis.symmetricAlgebra_funext_set`: two elements of `S(M)` agreeing at every linear
  form whose values on a basis lie in given infinite sets are equal.
* `TauCeti.SymmetricAlgebra.eq_of_forall_lift_apply_eq`: two elements of `S(M)` on which every
  evaluation `SymmetricAlgebra.lift f` agrees are equal, and
  `TauCeti.SymmetricAlgebra.matrix_eq_of_forall_map_lift_eq` is the same for matrices over `S(M)`.
* `TauCeti.SymmetricAlgebra.map_eq_zero_of_forall_dual_comp_eq`: if every linear form on `N`,
  pulled back along `g : M → N`, factors through one of the maps `f i : M → Q i`, then an element
  of `S(M)` killed by every `S(f i)` is killed by `S(g)`.
* `TauCeti.SymmetricAlgebra.eq_of_forall_lift_eval_eq`: over an infinite field, a polynomial
  function on `M`, that is an element of `S(M*)`, is determined by its values at the points of `M`.
* `TauCeti.SymmetricAlgebra.exists_eq_lift_eval`: for a finite-dimensional vector space `M`, every
  `K`-valued point of `S(M*)` is the evaluation at a point of `M`.
* `SymmetricAlgebra.lift_eval_map_dualMap`: evaluating a pulled-back polynomial function at `m`
  is evaluating it at `f m`.
* `SymmetricAlgebra.lift_flip_baseChange_injective`: polynomial functions separate the vectors of a
  scalar extension of a projective module.
* `SymmetricAlgebra.lift_flip_baseChange_tensorComponentEquiv_symm`: algebra maps out of the
  polynomial functions on a finite projective module are evaluations at vectors.
* `SymmetricAlgebra.lift_flip_baseChange_map_dualMap`: evaluating a pulled-back polynomial
  function at a vector of a scalar extension is evaluating it at the image of the vector.
* `AlgHom.lift_flip_baseChange_rTensor`: evaluation of polynomial functions at vectors of a scalar
  extension is natural in the coefficient algebra.
* `TauCeti.SymmetricAlgebra.isPrime_iInf_ker_lift`: the ideal of the elements of `S(M)` vanishing
  on a nonempty set of linear forms, any two of which are joined by a polynomial curve inside the
  set, is prime.
-/

public section

namespace Module.Basis

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- **Algebra-valued evaluation in coordinates.** Through the polynomial algebra structure
induced by a basis `b`, evaluating at a linear map `f` into a commutative algebra is evaluating
the corresponding polynomial at the values of `f` on `b`. -/
theorem lift_apply_eq_aeval_equivMvPolynomial {A : Type*} [CommSemiring A] [Algebra R A]
    (b : Module.Basis ι R M) (f : M →ₗ[R] A) (p : SymmetricAlgebra R M) :
    SymmetricAlgebra.lift f p =
      MvPolynomial.aeval (fun i ↦ f (b i)) (SymmetricAlgebra.equivMvPolynomial b p) := by
  have h : SymmetricAlgebra.lift f = (MvPolynomial.aeval fun i ↦ f (b i)).comp
      (SymmetricAlgebra.equivMvPolynomial b : SymmetricAlgebra R M →ₐ[R] MvPolynomial ι R) :=
    SymmetricAlgebra.algHom_ext <| b.ext fun i ↦ by simp
  exact AlgHom.congr_fun h p

/-- **Evaluation in coordinates.** Through the polynomial algebra structure induced by a basis `b`,
evaluating an element of the symmetric algebra at the linear form `f` is evaluating the
corresponding polynomial at the values of `f` on `b`. -/
theorem lift_apply_eq_eval_equivMvPolynomial (b : Module.Basis ι R M) (f : M →ₗ[R] R)
    (p : SymmetricAlgebra R M) :
    SymmetricAlgebra.lift f p =
      MvPolynomial.eval (fun i ↦ f (b i)) (SymmetricAlgebra.equivMvPolynomial b p) := by
  rw [b.lift_apply_eq_aeval_equivMvPolynomial, MvPolynomial.aeval_eq_eval]

/-- **Polynomial functions in coordinates.** For a finite basis `b` of `M`, an element `p` of the
algebra `S(M*)` of polynomial functions on `M` is a polynomial in the coordinate functions of `b`
(through the dual basis), and its value at `x : M` is that polynomial evaluated at the
coordinates `b.equivFun x` of `x`. -/
theorem lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (x : M) (p : SymmetricAlgebra R (Module.Dual R M)) :
    SymmetricAlgebra.lift (Module.Dual.eval R M x) p =
      MvPolynomial.eval (b.equivFun x) (SymmetricAlgebra.equivMvPolynomial b.dualBasis p) := by
  have hx : (fun i ↦ Module.Dual.eval R M x (b.dualBasis i)) = b.equivFun x :=
    funext fun i ↦ by simp
  rw [b.dualBasis.lift_apply_eq_eval_equivMvPolynomial, hx]

end Module.Basis

namespace SymmetricAlgebra

/-- For any `R`-linear map `f : M →ₗ[R] A` into a nontrivial commutative `R`-algebra without zero
divisors, the kernel of `SymmetricAlgebra.lift f` is a prime ideal. -/
instance isPrime_ker_lift {R A M : Type*} [CommSemiring R] [CommSemiring A] [Nontrivial A]
    [NoZeroDivisors A] [Algebra R A] [AddCommMonoid M] [Module R M] (f : M →ₗ[R] A) :
    (RingHom.ker (SymmetricAlgebra.lift f : SymmetricAlgebra R M →+* A)).IsPrime :=
  RingHom.ker_isPrime _

/-- Over a field, the kernel of the evaluation `SymmetricAlgebra.lift f` at a linear form
`f : M →ₗ[K] K` is a maximal ideal: the evaluation is surjective onto `K`. -/
instance isMaximal_ker_lift {K M : Type*} [Field K] [AddCommMonoid M] [Module K M]
    (f : M →ₗ[K] K) :
    (RingHom.ker (SymmetricAlgebra.lift f : SymmetricAlgebra K M →+* K)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap K _ c, by simp⟩

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- **An element of the symmetric algebra is a polynomial function along every affine line** of
linear forms: for `p : S(M)` and linear forms `f`, `g` there is a polynomial `q` with
`q.eval t = SymmetricAlgebra.lift (f + t • g) p` for every `t : R`. -/
theorem exists_polynomial_eval_eq_lift_add_smul (p : SymmetricAlgebra R M) (f g : M →ₗ[R] R) :
    ∃ q : Polynomial R, ∀ t : R, q.eval t = SymmetricAlgebra.lift (f + t • g) p := by
  -- the evaluation at the `R[X]`-valued linear form `f + X • g`, followed by `X ↦ t`
  let φ : M →ₗ[R] Polynomial R := Polynomial.monomial 0 ∘ₗ f + Polynomial.monomial 1 ∘ₗ g
  refine ⟨SymmetricAlgebra.lift φ p, fun t ↦ ?_⟩
  have hcomp : (Polynomial.aeval t).comp (SymmetricAlgebra.lift φ) =
      SymmetricAlgebra.lift (f + t • g) := by
    ext x
    simp [φ, mul_comm]
  rw [← Polynomial.coe_aeval_eq_eval, ← hcomp, AlgHom.comp_apply]

variable (R)

/-- Evaluating the pullback of a polynomial function along `f` at `m` is evaluating the
polynomial function at `f m`. -/
-- Not `@[simp]`: `lift_map_apply` and `Module.Dual.eval_comp_dualMap` simplify the LHS.
theorem lift_eval_map_dualMap {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (m : M)
    (p : SymmetricAlgebra R (Module.Dual R N)) :
    lift (Module.Dual.eval R M m) (map R f.dualMap p) = lift (Module.Dual.eval R N (f m)) p := by
  rw [lift_map_apply, Module.Dual.eval_comp_dualMap]

section BaseChange

open scoped TensorProduct

/-- If `M` is projective, a vector of the scalar extension `A ⊗[R] M` is determined by the values of
the polynomial functions on `M` at it. -/
theorem lift_flip_baseChange_injective (A : Type*) [CommSemiring A] [Algebra R A]
    [Module.Projective R M] :
    Function.Injective fun z : A ⊗[R] M ↦ lift ((Module.Dual.baseChange A).flip z) :=
  fun _ _ h ↦ TauCeti.Module.Dual.eq_of_baseChange_eq fun φ ↦ by
    simpa using LinearMap.congr_fun (lift.injective h) φ

/-- If `M` is finite projective, every algebra map `f` out of the algebra of polynomial functions on
`M` is evaluation at a vector of a scalar extension of `M`, the vector whose coordinates are the
values of `f` on linear functions. -/
@[simp]
theorem lift_flip_baseChange_tensorComponentEquiv_symm {A : Type*} [CommSemiring A] [Algebra R A]
    [Module.Finite R M] [Module.Projective R M]
    (f : SymmetricAlgebra R (Module.Dual R M) →ₐ[R] A) :
    lift ((Module.Dual.baseChange A).flip
      (LinearMap.tensorComponentEquiv.symm (f.toLinearMap ∘ₗ ι R (Module.Dual R M)))) = f := by
  rw [← LinearMap.tensorComponentEquiv_eq_flip_baseChange, LinearEquiv.apply_symm_apply]
  ext φ
  simp

/-- Evaluating the pullback of a polynomial function along `f` at a vector `z` of the scalar
extension `A ⊗[R] M` is evaluating the polynomial function at the image of `z`. The value at `z` is
the value of the algebra map that extends the coordinates `φ ↦ φ(z)`. -/
-- Not `@[simp]`: `lift_map_apply` and `Module.Dual.flip_baseChange_comp_dualMap` simplify the LHS.
theorem lift_flip_baseChange_map_dualMap {N A : Type*} [AddCommMonoid N] [Module R N]
    [CommSemiring A] [Algebra R A] (f : M →ₗ[R] N) (z : A ⊗[R] M)
    (p : SymmetricAlgebra R (Module.Dual R N)) :
    lift ((Module.Dual.baseChange A).flip z) (map R f.dualMap p) =
      lift ((Module.Dual.baseChange A).flip (f.baseChange A z)) p := by
  rw [lift_map_apply, Module.Dual.flip_baseChange_comp_dualMap]

variable {R} in
/-- Evaluation of polynomial functions at a vector `z` of the scalar extension `A ⊗[R] M` is natural
in `A`: the evaluation at the image of `z` along `f : A →ₐ[R] B` is `f` of the evaluation at `z`. -/
@[simp]
theorem _root_.AlgHom.lift_flip_baseChange_rTensor {A B : Type*} [CommSemiring A] [Algebra R A]
    [CommSemiring B] [Algebra R B] (f : A →ₐ[R] B) (z : A ⊗[R] M) :
    lift ((Module.Dual.baseChange B).flip (f.toLinearMap.rTensor M z)) =
      f.comp (lift ((Module.Dual.baseChange A).flip z)) := by
  ext φ
  simpa [TauCeti.Module.Dual.baseChangeEvaluation_one_tmul] using
    f.baseChangeEvaluation_rTensor (1 ⊗ₜ[R] φ) z

end BaseChange

end SymmetricAlgebra

namespace SymmetricAlgebra

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- **An element of the symmetric algebra is a polynomial function along every polynomial curve**
of linear forms: for `p : S(M)` and a polynomial `γ` whose coefficients are linear forms on `M`,
there is a polynomial `q` with `q.eval t = SymmetricAlgebra.lift (γ.eval t) p` for every `t : R`.
-/
theorem exists_polynomial_eval_eq_lift_eval (p : SymmetricAlgebra R M)
    (γ : PolynomialModule R (M →ₗ[R] R)) :
    ∃ q : Polynomial R, ∀ t : R,
      q.eval t = SymmetricAlgebra.lift (PolynomialModule.eval t γ) p := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨Polynomial.C r, fun t ↦ by simp⟩
  | ι x =>
    -- the coefficients of `γ`, evaluated at `x`
    refine ⟨PolynomialModule.equivPolynomial
      (PolynomialModule.map R (LinearMap.applyₗ x) γ), fun t ↦ ?_⟩
    simpa using PolynomialModule.eval_map R (LinearMap.applyₗ x) γ t
  | mul a b ha hb =>
    obtain ⟨qa, hqa⟩ := ha
    obtain ⟨qb, hqb⟩ := hb
    exact ⟨qa * qb, fun t ↦ by simp [hqa, hqb]⟩
  | add a b ha hb =>
    obtain ⟨qa, hqa⟩ := ha
    obtain ⟨qb, hqb⟩ := hb
    exact ⟨qa + qb, fun t ↦ by simp [hqa, hqb]⟩

end SymmetricAlgebra

namespace Module.Basis

variable {R M ι : Type*} [CommRing R] [IsDomain R] [AddCommMonoid M] [Module R M]

/-- **Elements of the symmetric algebra agreeing on a box of linear forms are equal.** Let `b` be a
basis of `M` over an integral domain and let `s i` be an infinite set of scalars for each basis
index `i`. If `SymmetricAlgebra.lift f p = SymmetricAlgebra.lift f q` for every linear form `f`
with `f (b i) ∈ s i` for all `i`, then `p = q`. -/
theorem symmetricAlgebra_funext_set (b : Module.Basis ι R M) {s : ι → Set R}
    (hs : ∀ i, (s i).Infinite) {p q : SymmetricAlgebra R M}
    (h : ∀ f : Module.Dual R M, (∀ i, f (b i) ∈ s i) →
      SymmetricAlgebra.lift f p = SymmetricAlgebra.lift f q) :
    p = q := by
  refine (SymmetricAlgebra.equivMvPolynomial b).injective <|
    MvPolynomial.funext_set s hs fun x hx ↦ ?_
  -- the point `x` is the coordinate vector of the linear form `b.constr R x`
  have hfx : ∀ i, b.constr R x (b i) ∈ s i := fun i ↦ by
    simpa only [Module.Basis.constr_basis] using hx i (Set.mem_univ i)
  have hcoord (r : SymmetricAlgebra R M) :=
    b.lift_apply_eq_eval_equivMvPolynomial (b.constr R x) r
  simp only [Module.Basis.constr_basis] at hcoord
  rw [← hcoord, ← hcoord, h _ hfx]

end Module.Basis

namespace TauCeti.SymmetricAlgebra

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommMonoid M] [Module R M]

/-- **An element of the symmetric algebra of a free module over an infinite domain is determined by
its values at all linear forms**: if `SymmetricAlgebra.lift f p = SymmetricAlgebra.lift f q` for
every `f : Module.Dual R M`, then `p = q`. -/
theorem eq_of_forall_lift_apply_eq [Infinite R] [Module.Free R M] {p q : SymmetricAlgebra R M}
    (h : ∀ f : Module.Dual R M, SymmetricAlgebra.lift f p = SymmetricAlgebra.lift f q) :
    p = q :=
  (Module.Free.chooseBasis R M).symmetricAlgebra_funext_set (s := fun _ ↦ Set.univ)
    (fun _ ↦ Set.infinite_univ) fun f _ ↦ h f

/-- **Matrices over the symmetric algebra of a free module over an infinite domain are determined by
their values at all linear forms**, where a matrix is evaluated entry by entry. -/
theorem matrix_eq_of_forall_map_lift_eq [Infinite R] [Module.Free R M] {m n : Type*}
    {P Q : Matrix m n (SymmetricAlgebra R M)}
    (h : ∀ f : Module.Dual R M,
      P.map (SymmetricAlgebra.lift f) = Q.map (SymmetricAlgebra.lift f)) : P = Q :=
  Matrix.ext fun i j ↦ eq_of_forall_lift_apply_eq fun f ↦ congr_fun₂ (h f) i j

/-- **A polynomial function on a vector space over an infinite field is determined by its values**:
if `p, q ∈ S(M*)` take the same value at every point of `M`, then `p = q`. The space `M` may be
infinite-dimensional. -/
theorem eq_of_forall_lift_eval_eq {K M : Type*} [Field K] [Infinite K] [AddCommGroup M]
    [Module K M] {p q : SymmetricAlgebra K (Module.Dual K M)}
    (h : ∀ x : M, SymmetricAlgebra.lift (Module.Dual.eval K M x) p =
      SymmetricAlgebra.lift (Module.Dual.eval K M x) q) : p = q := by
  rw [← sub_eq_zero]
  refine eq_of_forall_lift_apply_eq fun f ↦ ?_
  -- Only a finite-dimensional space `N` of linear forms on `M` occurs in `p - q`, and on `N` the
  -- functional `f` is the evaluation at a point of `M`.
  obtain ⟨N, hN, hpq⟩ := SymmetricAlgebra.exists_fg_mem_adjoin_image_ι K (Module.Dual K M) (p - q)
  have := Module.Finite.iff_fg.2 hN
  obtain ⟨x, hx⟩ := (Subspace.quotDualCoannihilatorToDual_bijective N).surjective (f ∘ₗ N.subtype)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hfx : Set.EqOn (SymmetricAlgebra.lift f) (SymmetricAlgebra.lift (Module.Dual.eval K M x))
      (Algebra.adjoin K (SymmetricAlgebra.ι K (Module.Dual K M) '' N)) := by
    refine AlgHom.eqOn_adjoin_iff.2 ?_
    rintro _ ⟨φ, hφ, rfl⟩
    simpa using (LinearMap.congr_fun hx ⟨φ, hφ⟩).symm
  rw [hfx hpq, map_sub, h, sub_self, map_zero]

/-- **The `K`-points of the algebra of polynomial functions are the points.** For a
finite-dimensional vector space `M` over a field `K`, every `K`-algebra homomorphism
`S(M*) →ₐ[K] K` is the evaluation `SymmetricAlgebra.lift (Module.Dual.eval K M x)` at some
`x : M`. -/
theorem exists_eq_lift_eval {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] (f : SymmetricAlgebra K (Module.Dual K M) →ₐ[K] K) :
    ∃ x : M, f = SymmetricAlgebra.lift (Module.Dual.eval K M x) := by
  obtain ⟨x, hx⟩ :=
    (Module.evalEquiv K M).surjective (f.toLinearMap ∘ₗ SymmetricAlgebra.ι K (Module.Dual K M))
  refine ⟨x, SymmetricAlgebra.algHom_ext (LinearMap.ext fun φ ↦ ?_)⟩
  simpa using (LinearMap.congr_fun hx φ).symm

/-- **A set of linear forms joined by polynomial curves has a prime vanishing ideal.** Over an
infinite integral domain, let `Z` be a nonempty set of linear forms on `M` such that any two of
them are the values at `0` and `1` of a polynomial curve `γ` of linear forms whose values all lie
in `Z`. Then the ideal of the elements of `S(M)` vanishing at every linear form of `Z` is prime:
the Zariski closure of `Z` is irreducible. -/
theorem isPrime_iInf_ker_lift [Infinite R] {Z : Set (M →ₗ[R] R)} (hZ : Z.Nonempty)
    (h : ∀ f ∈ Z, ∀ g ∈ Z, ∃ γ : PolynomialModule R (M →ₗ[R] R),
      PolynomialModule.eval 0 γ = f ∧ PolynomialModule.eval 1 γ = g ∧
        ∀ t, PolynomialModule.eval t γ ∈ Z) :
    (⨅ f ∈ Z, RingHom.ker (SymmetricAlgebra.lift f : SymmetricAlgebra R M →+* R)).IsPrime := by
  refine ⟨fun htop ↦ ?_, fun {p q} hpq ↦ ?_⟩
  · obtain ⟨f, hf⟩ := hZ
    have h1 : (1 : SymmetricAlgebra R M) ∈
        ⨅ f ∈ Z, RingHom.ker (SymmetricAlgebra.lift f : SymmetricAlgebra R M →+* R) :=
      htop ▸ Submodule.mem_top
    simp only [Ideal.mem_iInf, RingHom.mem_ker, map_one] at h1
    exact one_ne_zero (h1 f hf)
  simp only [Ideal.mem_iInf, RingHom.mem_ker, RingHom.coe_coe, map_mul] at hpq ⊢
  by_contra! hne
  obtain ⟨⟨f, hf, hfp⟩, g, hg, hgq⟩ := hne
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := h f hf g hg
  -- along the curve `γ`, the values of `p` and `q` are polynomials `P` and `Q` with `P * Q = 0`
  obtain ⟨P, hP⟩ := SymmetricAlgebra.exists_polynomial_eval_eq_lift_eval p γ
  obtain ⟨Q, hQ⟩ := SymmetricAlgebra.exists_polynomial_eval_eq_lift_eval q γ
  have hPQ : P * Q = 0 := Polynomial.funext fun t ↦ by
    rw [Polynomial.eval_mul, hP, hQ, hpq _ (hγ t), Polynomial.eval_zero]
  rcases mul_eq_zero.1 hPQ with hP0 | hQ0
  · exact hfp (by rw [← hγ0, ← hP, hP0, Polynomial.eval_zero])
  · exact hgq (by rw [← hγ1, ← hQ, hQ0, Polynomial.eval_zero])

/-- **Vanishing on a union of subspaces.** Let `g : M → N` and `f i : M → Q i` be linear maps such
that the pullback along `g` of every linear form on `N` is the pullback along some `f i` of a linear
form on `Q i`. Then an element of `S(M)` killed by every `S(f i)` is killed by `S(g)`.

In terms of polynomial functions on `M*`: if the images of the transposes of the `f i` cover the
image of the transpose of `g`, then a function vanishing on all of the former vanishes on the
latter. -/
theorem map_eq_zero_of_forall_dual_comp_eq [Infinite R] {ι' N : Type*} {Q : ι' → Type*}
    [AddCommMonoid N] [Module R N] [Module.Projective R N] [∀ i, AddCommMonoid (Q i)]
    [∀ i, Module R (Q i)] (f : ∀ i, M →ₗ[R] Q i) (g : M →ₗ[R] N)
    (h : ∀ φ : Module.Dual R N, ∃ i, ∃ ψ : Module.Dual R (Q i), φ ∘ₗ g = ψ ∘ₗ f i)
    {p : SymmetricAlgebra R M} (hp : ∀ i, SymmetricAlgebra.map R (f i) p = 0) :
    SymmetricAlgebra.map R g p = 0 := by
  -- Embed `N` as a direct summand of a free module, where linear forms separate the elements of the
  -- symmetric algebra.
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective R N›
  suffices hsg : SymmetricAlgebra.map R (s ∘ₗ g) p = 0 by
    rw [← LinearMap.id_comp g, ← hs, LinearMap.comp_assoc, ← SymmetricAlgebra.map_comp_map,
      AlgHom.comp_apply, hsg, map_zero]
  refine eq_of_forall_lift_apply_eq fun φ ↦ ?_
  obtain ⟨i, ψ, hψ⟩ := h (φ ∘ₗ s)
  rw [SymmetricAlgebra.lift_map_apply, ← LinearMap.comp_assoc, hψ,
    ← SymmetricAlgebra.lift_map_apply, hp, map_zero, map_zero]

end TauCeti.SymmetricAlgebra
