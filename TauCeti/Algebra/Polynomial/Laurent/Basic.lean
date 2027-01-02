/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Int.Cast.Lemmas
import TauCeti.Algebra.Algebra.Hom

/-!
# Laurent polynomial maps and evaluation

Coefficient maps preserve the Laurent variable and map constant Laurent polynomials through the
coefficient homomorphism. The lemmas `LaurentPolynomial.mapAlgHom_C` and
`LaurentPolynomial.mapAlgHom_T` record these identities for algebra homomorphisms, and
`LaurentPolynomial.mapRingHom_C` and `LaurentPolynomial.mapRingHom_T` for ring homomorphisms;
ring homomorphisms also commute with the inversion `T ↦ T⁻¹`
(`LaurentPolynomial.mapRingHom_invert`), and the inversion negates `T 1 - T (-1)`
(`LaurentPolynomial.invert_T_one_sub_T_neg_one`). Laurent inversion is its own inverse,
so it can serve as the scalar twist in a semilinear equivalence.

Mathlib's `LaurentPolynomial.eval₂` substitutes a unit of a *commutative* semiring into a Laurent
polynomial.  The Laurent coefficient ring of graded `K`-theory has to act on abelian groups, so it
has to be substituted into endomorphism rings, which are not commutative.  This file supplies that
evaluation.

For a unit `u` of an `R`-algebra `A`, `TauCeti.laurentEval u : R[T;T⁻¹] →ₐ[R] A` is the algebra map
sending `T` to `u` and `T⁻¹` to `u⁻¹`.  It is the algebra map attached by
`AddMonoidAlgebra.lift` to the monoid homomorphism `n ↦ uⁿ` out of `Multiplicative ℤ`, so it exists
for an arbitrary semiring `A` and is the unique algebra map with the prescribed value at `T`.
Consequently `TauCeti.laurentEvalEquiv` identifies the units of `A` with the `R`-algebra maps out of
`R[T;T⁻¹]`: the Laurent polynomial ring is the free `R`-algebra on one invertible generator.

The module-theoretic use is `TauCeti.laurentTAut`: multiplication by `T` -- written `q` in the
graded `K`-theory literature -- is an automorphism of the underlying additive monoid. This only
requires a distributive action of the Laurent polynomial monoid, so it applies in particular to
every `R[T;T⁻¹]`-module. That automorphism is what a shift-compatible invariant is compared against.

## Main definitions

* `TauCeti.laurentEval`: evaluation of a Laurent polynomial at a unit of an `R`-algebra.
* `TauCeti.laurentEvalEquiv`: the units of `A` are the `R`-algebra maps `R[T;T⁻¹] →ₐ[R] A`.
* `TauCeti.separatedLaurentEquiv`: the `R`-algebra equivalence identifying
  `A[T;T⁻¹][T;T⁻¹]` with `MonoidAlgebra A (Multiplicative (ℤ × ℤ))`.
* `LaurentPolynomial.genericUnit`: the Laurent variable as a unit, with its value, inverse,
  integer powers, and behavior under Laurent algebra maps.
* `TauCeti.laurentTAut`: the action of `T` as an additive automorphism under a
  `DistribMulAction (LaurentPolynomial R) N`; Laurent modules are a specialization.
* `LaurentPolynomial.rescale`: the rescaling `T ↦ c T` by a unit `c` of the coefficients; it
  multiplies the coefficient of `Tⁿ` by `cⁿ` (`LaurentPolynomial.coeff_rescale`).
* `LaurentPolynomial.comulRingHom`: the comultiplication `u(s) ↦ u(t s)` from `A[s;s⁻¹]` to
  `A[t;t⁻¹][s;s⁻¹]`, the iterated-Laurent form of the bialgebra comultiplication.

## Main results

* `LaurentPolynomial.T_sum`: the monomial of a finite sum of exponents is the product of the
  monomials.
* `LaurentPolynomial.T_mul_mul_T_neg`: multiplying by `Tⁿ` and by `T⁻ⁿ` cancel.
* `LaurentPolynomial.mapDomainAlgHom_mulRight_T` and
  `LaurentPolynomial.mapDomainAlgHom_mulRight_comp_toAlgHom`: the substitution `T ↦ Tⁿ` sends
  `Tᵐ` to `T^{mn}` and fixes constants. It is injective for `n ≠ 0`
  (`LaurentPolynomial.mapDomainAlgHom_mulRight_injective`).
* `TauCeti.laurentEval_unique`: an algebra map out of `R[T;T⁻¹]` is determined by its value at `T`;
  `LaurentPolynomial.algHom_ext` is the form comparing two algebra maps, and
  `LaurentPolynomial.ringHom_ext'` compares two ring homomorphisms.
* `TauCeti.laurentEval_toLaurent`: evaluation at `u` extends evaluation of polynomials at `u`.
* `AlgHom.apply_laurentPolynomial_C` and `AlgHom.apply_laurentPolynomial_T_of_apply_T_one`: an
  algebra map out of `R[T;T⁻¹]` sends a constant `C x` to `algebraMap R A x`, and, if it sends
  `T 1` to a unit `u`, sends `T n` to `u ^ n` (`AlgHom.apply_laurentPolynomial_T_neg_one` is the
  case `n = -1`); `AlgHom.apply_laurentPolynomial_C_self` is the form for a ring mapping to itself.
* `TauCeti.laurentEval_comp_mapDomainAlgHom_mulRight`: evaluating after `T ↦ Tⁿ` is evaluating
  at the `n`-th power.
* `TauCeti.comp_laurentEval`: evaluation at a unit is natural in the target algebra;
  `RingHom.map_laurentEval` is the form for a ring homomorphism and integral coefficients.
* `TauCeti.laurentEval_eq_eval₂`: over a commutative target, this evaluation is Mathlib's
  `LaurentPolynomial.eval₂`.
* `LaurentPolynomial.hom_eval₂`: a ring homomorphism commutes with `LaurentPolynomial.eval₂`.
* `LaurentPolynomial.algebraMap_T_zpow`: into a division ring, `T n` maps to the `n`-th power of
  the image of `T`.
* `LaurentPolynomial.laurentEval_one_eq_sum`: evaluating a Laurent polynomial at `1` sums its
  coefficients.
* `LaurentPolynomial.eval₂_id_one_eq_sum_coeff`: so does `LaurentPolynomial.eval₂` at `T = 1`.
* `TauCeti.eval₂_C_injective_of_val_eq_T`: the substitution `T ↦ Tᵏ` is injective for `k ≠ 0`.
* `TauCeti.mul_laurentEval`: an element commuting with a unit `u` up to a scalar `c` moves past
  evaluation at `u` by rescaling by `c`.
* `TauCeti.eval₂_C_inv_pow_injective`: in particular `T ↦ T⁻ᵏ` is injective for `k ≠ 0`.
* `TauCeti.laurentPolynomialC_smul`: a constant Laurent polynomial `C a` acts as the coefficient
  `a`; over `ℤ`, by integer scalar multiplication.
* `TauCeti.map_smul_eq_laurentEval_smul`: a linear map turning `T` into a unit turns every
  Laurent scalar into its value at that unit.
* `LinearMap.map_smul_of_map_T_one_smul`: compatibility with a Laurent algebra map can be
  checked on the variable.
-/

public section

namespace LaurentPolynomial

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
variable [Algebra R A] [Algebra R B]

/-- The semilinear map of Laurent inversion acts by the substitution `T ↦ T⁻¹`. -/
@[simp↓]
theorem invert_toSemilinearMap_apply (p : R[T;T⁻¹]) :
    (invert (R := R)).toRingEquiv.toRingHom.toSemilinearMap p = invert p := by
  rw [RingHom.toSemilinearMap_apply, RingHom.toFun_eq_coe, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, AlgEquiv.coe_toRingEquiv]

/-- Laurent inversion is its own inverse, so it can twist scalars in both directions
of a semilinear equivalence. -/
instance : RingHomInvPair (invert (R := R)).toRingEquiv.toRingHom
    (invert (R := R)).toRingEquiv.toRingHom :=
  ⟨RingHom.ext fun p ↦ involutive_invert p, RingHom.ext fun p ↦ involutive_invert p⟩

/-- A map of Laurent coefficient algebras maps constant Laurent polynomials coefficientwise. -/
@[simp]
theorem mapAlgHom_C (φ : A →ₐ[R] B) (a : A) :
    (AddMonoidAlgebra.mapAlgHom ℤ φ) (C a) = C (φ a) := by
  simp only [← single_eq_C, AddMonoidAlgebra.mapAlgHom_single]

/-- A map of Laurent coefficient algebras fixes every Laurent monomial. -/
@[simp]
theorem mapAlgHom_T (φ : A →ₐ[R] B) (n : ℤ) :
    (AddMonoidAlgebra.mapAlgHom ℤ φ) (T n) = T n := by
  simp only [T, AddMonoidAlgebra.mapAlgHom_single, map_one]

/-- A map of Laurent coefficient rings maps constant Laurent polynomials coefficientwise. -/
@[simp]
theorem mapRingHom_C (f : A →+* B) (a : A) :
    AddMonoidAlgebra.mapRingHom ℤ f (C a) = C (f a) := by
  rw [← single_eq_C, AddMonoidAlgebra.mapRingHom_single, single_eq_C]

/-- A map of Laurent coefficient rings commutes with the inclusion of constants. -/
theorem mapRingHom_comp_C (f : A →+* B) :
    (AddMonoidAlgebra.mapRingHom ℤ f).comp C = C.comp f :=
  RingHom.ext (mapRingHom_C f)

/-- A map of Laurent coefficient rings fixes every Laurent monomial. -/
@[simp]
theorem mapRingHom_T (f : A →+* B) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ f (T n) = T n := by
  simp only [T, AddMonoidAlgebra.mapRingHom_single, map_one]

/-- A map of Laurent coefficient rings commutes with the inversion `T ↦ T⁻¹`. -/
@[simp]
theorem mapRingHom_invert {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (p : A[T;T⁻¹]) :
    AddMonoidAlgebra.mapRingHom ℤ f (invert p) = invert (AddMonoidAlgebra.mapRingHom ℤ f p) :=
  LaurentPolynomial.ext_iff.mpr fun n ↦ by simp [invert_apply, AddMonoidAlgebra.coeff_mapRingHom]

/-- The inversion `T n ↦ T (-n)` negates the normalized Hecke parameter `v - v⁻¹`. -/
theorem invert_T_one_sub_T_neg_one {R : Type*} [CommRing R] :
    (invert (R := R) : R[T;T⁻¹] →+* R[T;T⁻¹]) (T 1 - T (-1)) = -(T 1 - T (-1)) := by
  simp

/-- The Laurent monomial of a finite sum of exponents is the product of the monomials. -/
theorem T_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (T (∑ i ∈ s, f i) : LaurentPolynomial R) = ∏ i ∈ s, T (f i) := by
  simpa only [single_eq_C_mul_T, Finset.prod_const_one, map_one, one_mul] using
    (AddMonoidAlgebra.prod_single s f (fun _ ↦ (1 : R))).symm

/-- Distinct Laurent monomials have nonzero difference over a nontrivial ring. -/
theorem T_sub_T_ne_zero {R : Type*} [Ring R] [Nontrivial R] {m n : ℤ} (h : m ≠ n) :
    (T m - T n : R[T;T⁻¹]) ≠ 0 := by
  intro hzero
  have hc := congrArg (fun p : R[T;T⁻¹] => p.coeff m) hzero
  simp [AddMonoidAlgebra.coeff_sub, h] at hc

/-- Multiplying by `Tⁿ` and by `T⁻ⁿ` cancel. -/
theorem T_mul_mul_T_neg {R : Type*} [Semiring R] (n : ℤ) (f : R[T;T⁻¹]) :
    T n * f * T (-n) = f := by
  rw [T_mul, mul_T_assoc, add_neg_cancel, T_zero, mul_one]

/-- The substitution `T ↦ Tⁿ` sends the Laurent monomial `Tᵐ` to `T^{mn}`. -/
theorem mapDomainAlgHom_mulRight_T (n m : ℤ) :
    AddMonoidAlgebra.mapDomainAlgHom R A (AddMonoidHom.mulRight n) (T m) = T (m * n) := by
  simp only [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidHom.coe_mulRight, T,
    AddMonoidAlgebra.mapDomain_single]

/-- The substitution `T ↦ Tⁿ` fixes the constant Laurent polynomials. -/
@[simp]
theorem mapDomainAlgHom_mulRight_comp_toAlgHom {S : Type*} [CommSemiring S] [Algebra R S]
    (n : ℤ) :
    (AddMonoidAlgebra.mapDomainAlgHom R S (AddMonoidHom.mulRight n)).comp
        (IsScalarTower.toAlgHom R S (LaurentPolynomial S)) =
      IsScalarTower.toAlgHom R S (LaurentPolynomial S) :=
  AlgHom.ext fun a ↦ (AddMonoidAlgebra.mapDomainAlgHom S S (AddMonoidHom.mulRight n)).commutes a

/-- The substitution `T ↦ Tⁿ` is injective for `n ≠ 0`. -/
theorem mapDomainAlgHom_mulRight_injective {n : ℤ} (hn : n ≠ 0) :
    Function.Injective (AddMonoidAlgebra.mapDomainAlgHom R A (AddMonoidHom.mulRight n)) :=
  fun _ _ h ↦ AddMonoidAlgebra.mapDomain_injective (mul_left_injective₀ hn)
    (by simpa only [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidHom.coe_mulRight] using h)

/-- A ring homomorphism commutes with evaluation of Laurent polynomials: applying `g` after
evaluating at the unit `x` along `f` is evaluating at the unit `g x` along `g ∘ f`. This is the
Laurent analogue of `Polynomial.hom_eval₂`. -/
theorem hom_eval₂ {R S U : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring U] (p : R[T;T⁻¹])
    (f : R →+* S) (g : S →+* U) (x : Sˣ) :
    g (eval₂ f x p) = eval₂ (g.comp f) (Units.map (g : S →* U) x) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a => simp [eval₂_C_mul_T, ← map_zpow]

/-- In a division ring `B` that is an `R[T;T⁻¹]`-algebra, the Laurent monomial `T n` maps to the
`n`-th integer power of the image of `T`. -/
theorem algebraMap_T_zpow {R B : Type*} [CommSemiring R] [DivisionRing B] [Algebra R[T;T⁻¹] B]
    (n : ℤ) : algebraMap R[T;T⁻¹] B (T n) = algebraMap R[T;T⁻¹] B (T 1) ^ n := by
  have h₀ : algebraMap R[T;T⁻¹] B (T 1) ≠ 0 := ((isUnit_T 1).map _).ne_zero
  have h₁ : algebraMap R[T;T⁻¹] B (T (-1)) = (algebraMap R[T;T⁻¹] B (T 1))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one])
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [T_add, map_mul, ih, zpow_add_one₀ h₀]
  | pred n ih => rw [sub_eq_add_neg, T_add, map_mul, ih, h₁, zpow_add₀ h₀, zpow_neg_one]

/-- `C (u^a) * C (u^(-a)) = 1` in `K[T;T⁻¹]` for `u ≠ 0`. -/
theorem C_zpow_mul_C_zpow_neg {K : Type*} [Field K] {u : K} (hu : u ≠ 0) (a : ℤ) :
    C (u ^ a) * C (u ^ (-a)) = (1 : K[T;T⁻¹]) := by
  rw [← map_mul, ← zpow_add₀ hu, add_neg_cancel, zpow_zero, map_one]

end LaurentPolynomial

namespace TauCeti

open LaurentPolynomial

section Eval

variable {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]

/-- **Evaluation of a Laurent polynomial at a unit** `u` of an `R`-algebra `A`: the `R`-algebra
map `R[T;T⁻¹] →ₐ[R] A` sending `T` to `u`, hence `T⁻¹` to `u⁻¹`.

Unlike `LaurentPolynomial.eval₂` this does not ask `A` to be commutative, because the intended
targets are endomorphism rings.  The construction is the universal property of the group algebra
`R[ℤ]`: an integer power of a unit is a monoid homomorphism out of `Multiplicative ℤ`. -/
noncomputable def laurentEval (u : Aˣ) : R[T;T⁻¹] →ₐ[R] A :=
  AddMonoidAlgebra.lift R A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ u))

/-- Evaluation at `u` sends the Laurent monomial `T n` to the integer power `u ^ n`. -/
@[simp]
lemma laurentEval_T (u : Aˣ) (n : ℤ) : laurentEval (R := R) u (T n) = ((u ^ n : Aˣ) : A) := by
  simp only [laurentEval, T, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply,
    zpowersHom_apply, toAdd_ofAdd, Units.coeHom_apply]

/-- The generator `T` evaluates to the chosen unit. -/
lemma laurentEval_T_one (u : Aˣ) : laurentEval (R := R) u (T 1) = (u : A) := by
  simp

/-- **An `R`-algebra map out of `R[T;T⁻¹]` is determined by its value at `T`.** -/
theorem laurentEval_unique (u : Aˣ) (f : R[T;T⁻¹] →ₐ[R] A) (hf : f (T 1) = (u : A)) :
    f = laurentEval u :=
  (AddMonoidAlgebra.lift R A ℤ).symm.injective <|
    MonoidHom.ext_mint <| by
      rw [AddMonoidAlgebra.lift_symm_apply, AddMonoidAlgebra.lift_symm_apply]
      exact hf.trans (laurentEval_T_one u).symm

/-- Evaluation at `u` extends evaluation of polynomials at `u`. -/
@[simp]
theorem laurentEval_comp_toLaurentAlg (u : Aˣ) :
    (laurentEval u).comp Polynomial.toLaurentAlg = Polynomial.aeval (R := R) (u : A) :=
  Polynomial.algHom_ext <| by simp

/-- Evaluation at `u` extends evaluation of polynomials at `u`. -/
@[simp]
theorem laurentEval_toLaurent (u : Aˣ) (p : Polynomial R) :
    laurentEval u p.toLaurent = Polynomial.aeval (u : A) p := by
  rw [← Polynomial.toLaurentAlg_apply, ← AlgHom.comp_apply, laurentEval_comp_toLaurentAlg]

/-- An `R`-algebra map out of `R[T;T⁻¹]` sends a constant `C x` to `algebraMap R A x`. -/
@[simp]
theorem _root_.AlgHom.apply_laurentPolynomial_C (φ : R[T;T⁻¹] →ₐ[R] A) (x : R) :
    φ (C x) = algebraMap R A x := by
  rw [C_eq_algebraMap, AlgHom.commutes]

/-- An `R`-algebra map out of `R[T;T⁻¹]` sending `T 1` to a unit `u` sends `T n` to `u ^ n`. -/
theorem _root_.AlgHom.apply_laurentPolynomial_T_of_apply_T_one {φ : R[T;T⁻¹] →ₐ[R] A} {u : Aˣ}
    (h : φ (T 1) = u) (n : ℤ) : φ (T n) = ↑(u ^ n) := by
  rw [laurentEval_unique u φ h, laurentEval_T]

/-- An `R`-algebra map from `R[T;T⁻¹]` to `R` fixes constants. -/
theorem _root_.AlgHom.apply_laurentPolynomial_C_self {K : Type*} [CommSemiring K]
    (φ : K[T;T⁻¹] →ₐ[K] K) (x : K) : φ (C x) = x := by
  rw [AlgHom.apply_laurentPolynomial_C, Algebra.algebraMap_self_apply]

/-- An `R`-algebra map out of `R[T;T⁻¹]` sending `T 1` to a unit `u` sends `T (-1)` to the inverse
unit `u⁻¹`. -/
theorem _root_.AlgHom.apply_laurentPolynomial_T_neg_one {φ : R[T;T⁻¹] →ₐ[R] A} {u : Aˣ}
    (h : φ (T 1) = u) : φ (T (-1)) = ↑(u⁻¹) := by
  rw [AlgHom.apply_laurentPolynomial_T_of_apply_T_one h, zpow_neg_one]

/-- **The Laurent polynomial ring is the free `R`-algebra on one invertible generator**: its
`R`-algebra maps to `A` are exactly the units of `A`, through evaluation at `T`. -/
noncomputable def laurentEvalEquiv : Aˣ ≃ (R[T;T⁻¹] →ₐ[R] A) where
  toFun := laurentEval
  invFun f :=
    { val := f (T 1)
      inv := f (T (-1))
      val_inv := by rw [← map_mul, ← T_add]; simp
      inv_val := by rw [← map_mul, ← T_add]; simp }
  left_inv u := Units.ext <| by simp
  right_inv f := (laurentEval_unique _ f rfl).symm

@[simp]
lemma laurentEvalEquiv_apply (u : Aˣ) : laurentEvalEquiv (R := R) u = laurentEval u :=
  (rfl)

/-- Reading the unit from its Laurent evaluation recovers that unit. -/
@[simp]
lemma laurentEvalEquiv_symm_laurentEval (u : Aˣ) :
    laurentEvalEquiv.symm (laurentEval (R := R) u) = u := by
  simpa only [laurentEvalEquiv_apply] using (laurentEvalEquiv (R := R)).symm_apply_apply u

/-- Evaluating at the unit represented by a Laurent algebra map recovers that map. -/
-- Cancel before `laurentEvalEquiv_symm_comp` rewrites a composed map inside the unit.
@[simp↓]
lemma laurentEval_laurentEvalEquiv_symm (f : R[T;T⁻¹] →ₐ[R] A) :
    laurentEval (laurentEvalEquiv.symm f) = f := by
  simpa only [laurentEvalEquiv_apply] using (laurentEvalEquiv (R := R)).apply_symm_apply f

@[simp]
lemma laurentEvalEquiv_symm_apply (f : R[T;T⁻¹] →ₐ[R] A) :
    ((laurentEvalEquiv.symm f : Aˣ) : A) = f (T 1) :=
  (rfl)

/-- The inverse of the unit represented by a Laurent evaluation map is its value at `T⁻¹`. -/
@[simp]
lemma laurentEvalEquiv_symm_apply_inv (f : R[T;T⁻¹] →ₐ[R] A) :
    (((laurentEvalEquiv.symm f : Aˣ)⁻¹ : Aˣ) : A) = f (T (-1)) :=
  (rfl)

/-- `R`-algebra maps out of `R[T;T⁻¹]` that agree at `T` are equal. -/
@[ext high]
theorem _root_.LaurentPolynomial.algHom_ext {f g : R[T;T⁻¹] →ₐ[R] A} (h : f (T 1) = g (T 1)) :
    f = g :=
  laurentEvalEquiv.symm.injective <| Units.ext <| by
    rw [laurentEvalEquiv_symm_apply, laurentEvalEquiv_symm_apply, h]

/-- Ring homomorphisms out of `R[T;T⁻¹]` that agree on constants and at `T` are equal. This is the
Laurent analogue of `Polynomial.ringHom_ext'`. -/
-- The priority is that of `Polynomial.ringHom_ext'`, above `AddMonoidAlgebra.ringHom_ext'`.
@[ext high + 1]
theorem _root_.LaurentPolynomial.ringHom_ext' {R A : Type*} [Semiring R] [Semiring A]
    {f g : R[T;T⁻¹] →+* A} (hC : f.comp C = g.comp C) (hT : f (T 1) = g (T 1)) : f = g :=
  -- `C` is by definition the inclusion of the monomials of exponent zero.
  AddMonoidAlgebra.ringHom_ext' hC
    (MonoidHom.ext_mint (by
      simpa only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, AddMonoidAlgebra.of_apply,
        toAdd_ofAdd, T] using hT))

/-- Reading a Laurent algebra map as a unit is natural in the target algebra. -/
@[simp]
theorem laurentEvalEquiv_symm_comp {B : Type*} [Semiring B] [Algebra R B]
    (g : A →ₐ[R] B) (f : R[T;T⁻¹] →ₐ[R] A) :
    laurentEvalEquiv.symm (g.comp f) = Units.map (g : A →* B) (laurentEvalEquiv.symm f) := by
  ext
  simp

/-- Evaluation at a unit is natural in the target algebra. -/
@[simp]
theorem comp_laurentEval {B : Type*} [Semiring B] [Algebra R B] (g : A →ₐ[R] B) (u : Aˣ) :
    g.comp (laurentEval u) = laurentEval (Units.map (g : A →* B) u) :=
  laurentEval_unique _ _ <| by simp

/-- **A ring homomorphism commutes with the evaluation of integral Laurent polynomials**: it sends
the value at `u` to the value at the image of `u`. The `ℤ`-algebra structures are arbitrary. For
algebra homomorphisms and general coefficients see `TauCeti.comp_laurentEval`. -/
@[simp]
theorem _root_.RingHom.map_laurentEval {A B : Type*} [Ring A] [Ring B] [Algebra ℤ A] [Algebra ℤ B]
    (f : A →+* B) (u : Aˣ) (p : ℤ[T;T⁻¹]) :
    f (laurentEval u p) = laurentEval (Units.map (f : A →* B) u) p := by
  have h : Units.map (f : A →* B) u = Units.map (f.toIntAlgHom' : A →* B) u := Units.ext (by simp)
  rw [h, ← comp_laurentEval, AlgHom.comp_apply, RingHom.coe_toIntAlgHom']

/-- **Evaluating after the involution `T ↦ T⁻¹` is evaluating at the inverse unit.** -/
@[simp]
theorem laurentEval_invert (u : Aˣ) (p : R[T;T⁻¹]) :
    laurentEval u (invert p) = laurentEval u⁻¹ p := by
  rw [← AlgEquiv.coe_toAlgHom, ← AlgHom.comp_apply,
    laurentEval_unique u⁻¹ ((laurentEval u).comp invert.toAlgHom) (by simp)]

/-- **Evaluating after the substitution `T ↦ Tⁿ` is evaluating at the `n`-th power.** -/
@[simp]
theorem laurentEval_comp_mapDomainAlgHom_mulRight (u : Aˣ) (n : ℤ) :
    (laurentEval (R := R) u).comp
        (AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.mulRight n)) =
      laurentEval (u ^ n) :=
  laurentEval_unique _ _ <| by
    rw [AlgHom.comp_apply, mapDomainAlgHom_mulRight_T, one_mul, laurentEval_T]

/-- **Over a commutative target this is Mathlib's `LaurentPolynomial.eval₂`.**  The two
constructions are separate only because `LaurentPolynomial.eval₂` is built by localization and so
needs a commutative codomain. -/
theorem laurentEval_eq_eval₂ {S : Type*} [CommSemiring S] [Algebra R S] (u : Sˣ)
    (p : R[T;T⁻¹]) : laurentEval u p = eval₂ (algebraMap R S) u p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a => simp

/-- Evaluating a Laurent polynomial at `1` sums its coefficients. -/
theorem _root_.LaurentPolynomial.laurentEval_one_eq_sum (f : R[T;T⁻¹]) :
    laurentEval (1 : Rˣ) f = f.coeff.sum fun _ c ↦ c := by
  simp [laurentEval, AddMonoidAlgebra.lift_apply']

/-- Evaluating a Laurent polynomial at `T = 1` sums its coefficients. -/
theorem _root_.LaurentPolynomial.eval₂_id_one_eq_sum_coeff (p : R[T;T⁻¹]) :
    eval₂ (RingHom.id R) 1 p = ∑ n ∈ p.coeff.support, p.coeff n := by
  rw [← Algebra.algebraMap_self, eval₂_eq_smeval, smeval_eq_sum, Finsupp.sum]
  simp

/-- **Substituting a nonzero power of `T` is injective.**  Evaluating a Laurent polynomial at a
unit of `R[T;T⁻¹]` whose value is `T k` substitutes `Tᵏ` for `T`; for `k ≠ 0` this sends distinct
monomials to distinct monomials, so it loses no information. -/
theorem eval₂_C_injective_of_val_eq_T {u : R[T;T⁻¹]ˣ} {k : ℤ} (hu : (u : R[T;T⁻¹]) = T k)
    (hk : k ≠ 0) : Function.Injective (eval₂ C u) := by
  have h : ⇑(eval₂ C u) = ⇑(AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.mulRight k)) := by
    rw [laurentEval_unique u (AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.mulRight k))
      (by rw [mapDomainAlgHom_mulRight_T, one_mul, hu])]
    funext p
    rw [laurentEval_eq_eval₂, ← RingHom.ext C_eq_algebraMap]
  rw [h]
  exact mapDomainAlgHom_mulRight_injective hk

/-- The `k`-th power of the inverse of the unit `T n` is the monomial `T (-(n * k))`. -/
theorem val_isUnit_T_unit_inv_pow {R : Type*} [Semiring R] (n : ℤ) (k : ℕ) :
    (((isUnit_T (R := R) n).unit⁻¹ ^ k : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T (-(n * k)) := by
  rw [Units.val_pow_eq_pow_val, Units.inv_eq_of_mul_eq_one_right (a := T (-n))
    (by rw [IsUnit.unit_spec, ← T_add]; simp), T_pow]
  simp [mul_comm]

/-- **Substituting `T⁻ᵏ` for `T` is injective** for `k ≠ 0`: a Laurent polynomial is determined by
its evaluation at the `k`-th power of the inverse of the generator. -/
theorem eval₂_C_inv_pow_injective {k : ℕ} (hk : k ≠ 0) :
    Function.Injective (eval₂ C ((isUnit_T (R := R) 1).unit⁻¹ ^ k)) :=
  eval₂_C_injective_of_val_eq_T (val_isUnit_T_unit_inv_pow 1 k) (by simpa using hk)

end Eval

/-- **A constant Laurent polynomial acts through the coefficient action**: for an action of
`R[T;T⁻¹]` compatible with an action of `R`, `C a` acts as `a`. For `R = ℤ` and a `ℤ[T;T⁻¹]`-module
`N` the compatibility instance is automatic, and `C a` acts by the integer scalar multiplication
of the abelian group `N`.

Not `@[simp]`: in that integer case `LaurentPolynomial.C a` is not in simp-normal form, because
`eq_intCast` rewrites the ring homomorphism `C : ℤ →+* ℤ[T;T⁻¹]` to the integer cast; the normal
form of the statement there is Mathlib's own `Int.cast_smul_eq_zsmul`. -/
lemma laurentPolynomialC_smul {R : Type*} [Semiring R] {N : Type*} [MulAction R[T;T⁻¹] N]
    [SMul R N] [IsScalarTower R R[T;T⁻¹] N] (a : R) (x : N) :
    (C a : R[T;T⁻¹]) • x = a • x := by
  rw [← mul_one (C a), ← smul_eq_C_mul, smul_assoc, one_smul]

section ScalarCompatibility

variable {R : Type*} [CommSemiring R] {N : Type*} [AddCommMonoid N]
  [Module R[T;T⁻¹] N] [Module R N] [IsScalarTower R R[T;T⁻¹] N]
  {A : Type*} [AddCommMonoid A] [Module R A]
  {S : Type*} [Semiring S] [Algebra R S] [Module S A] [IsScalarTower R S A]

/-- **Scalar compatibility with the specialization at `ε`.**  An `R`-linear map turning
multiplication by `q` into multiplication by a unit `ε` of an `R`-algebra `S` turns every Laurent
scalar into its value at `ε`. The target algebra need not be commutative. -/
theorem map_smul_eq_laurentEval_smul (ε : Sˣ) (f : N →ₗ[R] A)
    (hf : ∀ x, f ((T 1 : R[T;T⁻¹]) • x) = (ε : S) • f x) (p : R[T;T⁻¹]) (x : N) :
    f (p • x) = laurentEval ε p • f x := by
  have hinv : ∀ x, f ((T (-1) : R[T;T⁻¹]) • x) = ((ε⁻¹ : Sˣ) : S) • f x := fun x => by
    have hx := hf ((T (-1) : R[T;T⁻¹]) • x)
    rw [smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul] at hx
    rw [hx, smul_smul, Units.inv_mul, one_smul]
  have hT : ∀ (n : ℤ) (x : N), f ((T n : R[T;T⁻¹]) • x) = ((ε ^ n : Sˣ) : S) • f x := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
        intro x
        rw [T_add, mul_smul, ih, hf, smul_smul, zpow_add_one, Units.val_mul]
    | pred k ih =>
        intro x
        rw [sub_eq_add_neg, T_add, mul_smul, ih, hinv, smul_smul, zpow_add,
          zpow_neg_one, Units.val_mul]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [add_smul, hp, hq]
  | C_mul_T n a =>
      rw [mul_smul, laurentPolynomialC_smul]
      simp [hT, mul_smul, algebraMap_smul]

/-- An `R`-linear map respects all Laurent scalars through `φ` if it respects the action
of the Laurent variable. The target algebra need not be commutative. -/
theorem _root_.LinearMap.map_smul_of_map_T_one_smul (f : N →ₗ[R] A) (φ : R[T;T⁻¹] →ₐ[R] S)
    (hf : ∀ x, f ((T 1 : R[T;T⁻¹]) • x) = φ (T 1) • f x) (p : R[T;T⁻¹]) (x : N) :
    f (p • x) = φ p • f x := by
  rw [map_smul_eq_laurentEval_smul (laurentEvalEquiv.symm φ) f
    (fun y => by rw [laurentEvalEquiv_symm_apply, hf]), laurentEval_laurentEvalEquiv_symm]

end ScalarCompatibility

section TAut

variable (R : Type*) [Semiring R] (N : Type*) [AddMonoid N]
  [DistribMulAction (LaurentPolynomial R) N]

/-- **Action of the variable**, as an automorphism of an additive monoid with a distributive
`R[T;T⁻¹]`-action. In the graded `K`-theory notation the variable is `q`, so this is the operator
`x ↦ q • x` against which a shift-compatible invariant is compared. -/
noncomputable def laurentTAut : AddAut N :=
  DistribMulAction.toAddEquiv N (unitOfInvertible (T 1 : LaurentPolynomial R))

@[simp]
lemma laurentTAut_apply (x : N) : laurentTAut R N x = (T 1 : LaurentPolynomial R) • x := by
  simp only [laurentTAut, DistribMulAction.toAddEquiv_apply, Units.smul_def, val_unitOfInvertible]

@[simp]
lemma laurentTAut_symm_apply (x : N) :
    (laurentTAut R N).symm x = (T (-1) : LaurentPolynomial R) • x := by
  simp only [laurentTAut, DistribMulAction.toAddEquiv_symm_apply, Units.smul_def,
    val_inv_unitOfInvertible, invOf_T]

end TAut

section SeparatedLaurent

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- **Two-variable Laurent polynomials as the group algebra of `ℤ × ℤ`.** Iterated Laurent
polynomials `A[T;T⁻¹][T;T⁻¹]` are `R`-algebra isomorphic to
`MonoidAlgebra A (Multiplicative (ℤ × ℤ))`, sending the outer variable to the first coordinate
and the inner variable to the second. -/
noncomputable def separatedLaurentEquiv :
    LaurentPolynomial (LaurentPolynomial A) ≃ₐ[R] MonoidAlgebra A (Multiplicative (ℤ × ℤ)) :=
  (AddMonoidAlgebra.curryAlgEquiv (M := ℤ) (N := ℤ) R).symm.trans
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv R A (ℤ × ℤ))

variable {R A}

/-- The two-variable Laurent equivalence sends nested singletons to the product-exponent
monomial.

Not `@[simp]`: Mathlib's `LaurentPolynomial.single_eq_C_mul_T` rewrites `AddMonoidAlgebra.single`
on `LaurentPolynomial` to `C _ * T _`, so the `simp`-normal forms are `separatedLaurentEquiv_T`,
`separatedLaurentEquiv_C_T`, and `separatedLaurentEquiv_C_C`. -/
theorem separatedLaurentEquiv_single (m n : ℤ) (a : A) :
    separatedLaurentEquiv R A (AddMonoidAlgebra.single m (AddMonoidAlgebra.single n a)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (m, n)) a := by
  simp only [separatedLaurentEquiv, AlgEquiv.trans_apply,
    AddMonoidAlgebra.curryAlgEquiv_symm_single, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single]

/-- The two-variable Laurent equivalence sends an outer Laurent monomial `T m` to `(m, 0)`. -/
@[simp]
theorem separatedLaurentEquiv_T (m : ℤ) :
    separatedLaurentEquiv R A (T m) =
      MonoidAlgebra.single (Multiplicative.ofAdd (m, (0 : ℤ))) (1 : A) := by
  simpa only [LaurentPolynomial.T, AddMonoidAlgebra.one_def] using
    separatedLaurentEquiv_single (R := R) m 0 (1 : A)

/-- The two-variable Laurent equivalence sends an inner Laurent monomial `C (T n)` to `(0, n)`. -/
@[simp]
theorem separatedLaurentEquiv_C_T (n : ℤ) :
    separatedLaurentEquiv R A (C (T n)) =
      MonoidAlgebra.single (Multiplicative.ofAdd ((0 : ℤ), n)) (1 : A) := by
  simpa only [← LaurentPolynomial.single_eq_C, LaurentPolynomial.T] using
    separatedLaurentEquiv_single (R := R) 0 n (1 : A)

/-- The two-variable Laurent equivalence sends a nested constant `C (C a)` to the identity
monomial. -/
@[simp]
theorem separatedLaurentEquiv_C_C (a : A) :
    separatedLaurentEquiv R A (C (C a)) = MonoidAlgebra.single 1 a := by
  simpa only [← LaurentPolynomial.single_eq_C, Prod.mk_zero_zero, ofAdd_zero] using
    separatedLaurentEquiv_single (R := R) 0 0 a

/-- The inverse two-variable Laurent equivalence sends a product-exponent singleton to the
corresponding iterated Laurent monomial. -/
@[simp]
theorem separatedLaurentEquiv_symm_single (m n : ℤ) (a : A) :
    (separatedLaurentEquiv R A).symm (MonoidAlgebra.single (Multiplicative.ofAdd (m, n)) a) =
      C (C a) * C (T n) * T m := by
  apply (separatedLaurentEquiv R A).injective
  rw [AlgEquiv.apply_symm_apply, ← map_mul, ← LaurentPolynomial.single_eq_C_mul_T,
    ← LaurentPolynomial.single_eq_C_mul_T, separatedLaurentEquiv_single]

end SeparatedLaurent

end TauCeti

namespace LaurentPolynomial

open TauCeti
open scoped LaurentPolynomial

section GenericUnit

variable (A : Type*) [Semiring A]

/-- The Laurent variable `T`, as a unit of `A[T;T⁻¹]`. -/
noncomputable def genericUnit : (LaurentPolynomial A)ˣ :=
  unitOfInvertible (LaurentPolynomial.T 1)

/-- The generic unit is the Laurent variable `T`. -/
@[simp]
theorem genericUnit_val : (genericUnit A : LaurentPolynomial A) = LaurentPolynomial.T 1 := by
  simp [genericUnit]

/-- The generic unit acts by the Laurent variable on any type with a Laurent action. -/
@[simp]
theorem genericUnit_smul {M : Type*} [SMul A[T;T⁻¹] M] (x : M) :
    genericUnit A • x = (T 1 : A[T;T⁻¹]) • x := by
  rw [Units.smul_def, genericUnit_val]

/-- The inverse of the generic unit is the inverse Laurent variable. -/
@[simp]
theorem genericUnit_inv : (((genericUnit A)⁻¹ : (LaurentPolynomial A)ˣ) :
    LaurentPolynomial A) = LaurentPolynomial.T (-1) := by
  simp [genericUnit]

/-- An integer power of the generic unit is the corresponding Laurent monomial. -/
@[simp]
theorem genericUnit_zpow_val (n : ℤ) :
    ((genericUnit A ^ n : (LaurentPolynomial A)ˣ) : LaurentPolynomial A) =
      LaurentPolynomial.T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
      rw [zpow_add_one, Units.val_mul, ih, genericUnit_val, ← LaurentPolynomial.T_add]
  | pred n ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, genericUnit_inv,
        ← LaurentPolynomial.T_add]

variable {A} in
/-- Substitution of `Tⁿ` for `T` sends the generic unit to its `n`th power. -/
@[simp]
theorem units_map_mapDomainAlgHom_mulRight_genericUnit {R : Type*} [CommSemiring R]
    [Algebra R A] (n : ℤ) :
    Units.map (AddMonoidAlgebra.mapDomainAlgHom R A (AddMonoidHom.mulRight n) : _ →* _)
      (genericUnit A) = genericUnit A ^ n := by
  apply Units.ext
  simp only [Units.coe_map, genericUnit_val, genericUnit_zpow_val, MonoidHom.coe_ofClass,
    mapDomainAlgHom_mulRight_T, one_mul]

variable {A} in
/-- A map of coefficient rings sends the generic unit to the generic unit. -/
@[simp]
theorem units_map_mapRingHom_genericUnit {B : Type*} [Semiring B] (f : A →+* B) :
    Units.map (AddMonoidAlgebra.mapRingHom ℤ f : A[T;T⁻¹] →* B[T;T⁻¹]) (genericUnit A) =
      genericUnit B :=
  Units.ext <| by
    simp only [Units.coe_map, MonoidHom.coe_ofClass, genericUnit_val]
    exact mapRingHom_T f 1

end GenericUnit

/-- Evaluating at a unit `x` sends the generic unit to `x`. -/
@[simp]
theorem units_map_eval₂_genericUnit {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (x : Bˣ) : Units.map (eval₂ f x : A[T;T⁻¹] →* B) (genericUnit A) = x :=
  Units.ext <| by simp [eval₂_T]

variable (A : Type*) [CommSemiring A]

/-- Mapping the generic unit along a Laurent-polynomial algebra map gives the unit represented
by that map. -/
@[simp]
theorem map_genericUnit {B : Type*} [Semiring B] [Algebra A B]
    (φ : A[T;T⁻¹] →ₐ[A] B) :
    Units.map φ (genericUnit A) = laurentEvalEquiv.symm φ := by
  apply Units.ext
  simp

/-- Rescaling the Laurent variable by a unit `c` of the coefficients: the `A`-algebra map
sending `T` to `c T`, hence `Tⁿ` to `cⁿ Tⁿ` for every integer `n`. -/
noncomputable def rescale (c : Aˣ) : A[T;T⁻¹] →ₐ[A] A[T;T⁻¹] :=
  laurentEval (Units.map (C : A →+* A[T;T⁻¹]).toMonoidHom c * genericUnit A)

variable {A}

/-- Rescaling by `c` multiplies the monomial `Tⁿ` by `cⁿ`. -/
@[simp]
theorem rescale_T (c : Aˣ) (n : ℤ) : rescale A c (T n) = C ((c ^ n : Aˣ) : A) * T n := by
  simp [rescale, mul_zpow, ← map_zpow]

/-- Rescaling fixes the constants. -/
theorem rescale_C (c : Aˣ) (a : A) : rescale A c (C a) = C a := by
  rw [C_eq_algebraMap, AlgHom.commutes]

/-- Rescaling by `d` and then by `c` is rescaling by `c d`. -/
@[simp]
theorem rescale_rescale (c d : Aˣ) (p : A[T;T⁻¹]) :
    rescale A c (rescale A d p) = rescale A (c * d) p := by
  have h : (rescale A c).comp (rescale A d) = rescale A (c * d) :=
    laurentEval_unique _ _ <| by
      simp only [AlgHom.coe_comp, Function.comp_apply, rescale_T, zpow_one, map_mul, rescale_C,
        Units.val_mul, Units.coe_map, genericUnit_val, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass]
      ring
  exact DFunLike.congr_fun h p

/-- Rescaling by one is the identity. -/
@[simp]
theorem rescale_one : rescale A 1 = AlgHom.id A A[T;T⁻¹] :=
  (laurentEval_unique _ _ (by simp)).symm

/-- Rescaling is a monoid homomorphism from `Aˣ` to the algebra automorphisms of
`A[T;T⁻¹]`. At `c` its forward map is `rescale A c` and its inverse is `rescale A c⁻¹`. -/
noncomputable def rescaleEquiv : Aˣ →* (A[T;T⁻¹] ≃ₐ[A] A[T;T⁻¹]) where
  toFun c := AlgEquiv.ofAlgHom (rescale A c) (rescale A c⁻¹)
    (AlgHom.ext fun p ↦ by simp) (AlgHom.ext fun p ↦ by simp)
  map_one' := AlgEquiv.ext fun p ↦ DFunLike.congr_fun (rescale_one (A := A)) p
  map_mul' c d := AlgEquiv.ext fun p ↦ (rescale_rescale c d p).symm

@[simp] theorem rescaleEquiv_apply (c : Aˣ) (p : A[T;T⁻¹]) :
    rescaleEquiv c p = rescale A c p := by rfl

@[simp] theorem rescaleEquiv_symm_apply (c : Aˣ) (p : A[T;T⁻¹]) :
    (rescaleEquiv c).symm p = rescale A c⁻¹ p := by rfl

/-- Rescaling by `c` multiplies the coefficient of `Tⁿ` by `cⁿ`. -/
@[simp]
theorem coeff_rescale (c : Aˣ) (p : A[T;T⁻¹]) (n : ℤ) :
    (rescale A c p).coeff n = ((c ^ n : Aˣ) : A) * p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p r hp hr => simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hr,
      mul_add]
  | C_mul_T m a =>
    rw [map_mul, rescale_C, rescale_T, ← mul_assoc, ← map_mul]
    simp only [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h <;> simp [h, mul_comm]

variable (A) in
/-- The comultiplication `u(s) ↦ u(t s)` of the Laurent ring, from `A[s;s⁻¹]` to
`A[t;t⁻¹][s;s⁻¹]` with `t` the inner and `s` the outer variable: it sends `a Tⁿ` to
`(a Tⁿ) Tⁿ` (`LaurentPolynomial.comulRingHom_C` and `LaurentPolynomial.comulRingHom_T`). -/
noncomputable def comulRingHom : A[T;T⁻¹] →+* A[T;T⁻¹][T;T⁻¹] :=
  (rescale A[T;T⁻¹] (genericUnit A)).toRingHom.comp (AddMonoidAlgebra.mapRingHom ℤ C)

/-- The comultiplication maps the coefficients into the inner Laurent ring and then rescales the
outer variable by the inner one. -/
theorem comulRingHom_apply (u : A[T;T⁻¹]) :
    comulRingHom A u = rescale A[T;T⁻¹] (genericUnit A) (AddMonoidAlgebra.mapRingHom ℤ C u) :=
  (rfl)

/-- The comultiplication sends a constant `a` to the constant `C a` of the outer ring. -/
@[simp]
theorem comulRingHom_C (a : A) : comulRingHom A (C a) = C (C a) := by
  rw [comulRingHom_apply, mapRingHom_C, rescale_C]

/-- The comultiplication sends `Tⁿ` to `Tⁿ Tⁿ`, inner variable first. -/
@[simp]
theorem comulRingHom_T (n : ℤ) : comulRingHom A (T n) = C (T n) * T n := by
  rw [comulRingHom_apply, mapRingHom_T, rescale_T, genericUnit_zpow_val]

/-- The coefficient of `sᵉ` in `u(t s)` is `uₑ tᵉ`. -/
@[simp]
theorem coeff_comulRingHom (u : A[T;T⁻¹]) (e : ℤ) :
    (comulRingHom A u).coeff e = C (u.coeff e) * T e := by
  rw [comulRingHom_apply, coeff_rescale, genericUnit_zpow_val, AddMonoidAlgebra.coeff_mapRingHom,
    mul_comm]

/-- If `x` commutes with a unit `u` up to the scalar `c`, that is `x u = c u x`, then moving `x`
past the evaluation of a Laurent polynomial `p` at `u` rescales `p` by `c`. -/
theorem _root_.TauCeti.mul_laurentEval {B : Type*} [Semiring B] [Algebra A B] {u : Bˣ} {x : B}
    {c : Aˣ} (h : x * u = (c : A) • (u * x)) (p : A[T;T⁻¹]) :
    x * laurentEval u p = laurentEval u (rescale A c p) * x := by
  -- `x` semiconjugates `u` to `c u`, hence each `u ^ n` to `(c u) ^ n = cⁿ uⁿ`.
  let v : Bˣ := Units.map (algebraMap A B).toMonoidHom c
  have hv : Commute v u := Units.ext <| by simp [v, Algebra.commutes]
  have hs : SemiconjBy x u ↑(v * u) := by
    simpa [SemiconjBy, v, Algebra.smul_def, mul_assoc] using h
  have hpow (n : ℤ) : x * ↑(u ^ n) = ((c ^ n : Aˣ) : A) • (↑(u ^ n) * x) := by
    rw [(hs.units_zpow_right n).eq, hv.mul_zpow, Units.val_mul, mul_assoc, Algebra.smul_def]
    simp [v, ← map_zpow]
  induction p using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, map_add, mul_add, add_mul, hp, hr]
  | C_mul_T n a =>
    simp only [map_mul, rescale_C, rescale_T]
    simp only [AlgHom.apply_laurentPolynomial_C, laurentEval_T,
      ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, hpow, smul_smul, mul_comm a]

end LaurentPolynomial
