/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Coalgebra.Convolution

/-!
# The Milnor Hopf algebra

Let `R` be a commutative ring of exponential characteristic `p` (so `p` is a prime and `R` has
characteristic `p`, or `p = 1` and `R` has characteristic zero). The polynomial ring
`R[ξ₁, ξ₂, …]` in countably many variables is a commutative Hopf algebra over `R` for Milnor's
comultiplication

`Δ ξₙ = ∑_{i + j = n} ξᵢ ^ p ^ j ⊗ ξⱼ`,

with the convention `ξ₀ = 1`, and the counit vanishing on `ξₙ` for `n ≥ 1`; the bialgebra
structure only needs `R` to be a commutative semiring. This is Milnor's description of the dual
of the Steenrod algebra: for `R = 𝔽₂` and `p = 2` it is the dual Steenrod algebra
`A_* = H_*(H𝔽₂; 𝔽₂)`, with `ξₙ` in degree `2ⁿ - 1`; for an odd prime `p` and `R = 𝔽_p` it is the
sub-Hopf algebra `P_* = 𝔽_p[ξ₁, ξ₂, …]` of the dual Steenrod algebra, with `ξₙ` in degree
`2(pⁿ - 1)`, the exterior generators `τᵢ` being the rest of it. The construction here is purely
algebraic; identifying it with the homology of the mod-`p` Eilenberg–MacLane spectrum is Milnor's
theorem. For `p = 1` the comultiplication `Δ ξₙ = ∑_{i + j = n} ξᵢ ⊗ ξⱼ` is that of
the coordinate ring of the group of power series `1 + ξ₁ t + ξ₂ t² + ⋯` under multiplication.

Coassociativity reduces, on each `ξₙ`, to the reindexing of the sum over the triples
`i + j + k = n` together with the additivity of the iterated Frobenius `x ↦ x ^ p ^ k` in
exponential characteristic `p`: both `(Δ ⊗ id) Δ ξₙ` and `(id ⊗ Δ) Δ ξₙ` are
`∑_{i + j + k = n} ξᵢ ^ p ^ (j + k) ⊗ ξⱼ ^ p ^ k ⊗ ξₖ`.

The antipode is Milnor's conjugation `χ`. It is determined by the recursion
`∑_{i + j = n} ξᵢ ^ p ^ j χ(ξⱼ) = 0` for `n ≥ 1`, and it also satisfies the mirrored recursion
`∑_{i + j = n} χ(ξᵢ) ^ p ^ j ξⱼ = 0`; the two are left and right inverses of the identity for the
convolution product, hence equal. For instance `χ(ξ₁) = -ξ₁` and `χ(ξ₂) = ξ₁ ^ (p + 1) - ξ₂`.

The number `p` is a parameter of the type `TauCeti.MilnorHopfAlgebra R p`, since the
comultiplication depends on it; as a commutative `R`-algebra the type is the polynomial ring
`MvPolynomial ℕ R`, with the variable `X n` corresponding to `ξ (n + 1)`
(`TauCeti.MilnorHopfAlgebra.mvPolynomialEquiv`).

## Main definitions

* `TauCeti.MilnorHopfAlgebra R p`: the Milnor Hopf algebra over `R`.
* `TauCeti.MilnorHopfAlgebra.xi`: Milnor's generators `ξ n`, with `ξ 0 = 1`.
* `TauCeti.MilnorHopfAlgebra.lift`: the algebra homomorphism prescribed on the `ξ (n + 1)`.
* `TauCeti.MilnorHopfAlgebra.comulAlgHom`, `TauCeti.MilnorHopfAlgebra.counitAlgHom`: Milnor's
  comultiplication and the counit, as algebra homomorphisms.
* `TauCeti.MilnorHopfAlgebra.antipodeSeq`: the values of the conjugation on the generators, by
  Milnor's recursion.
* `TauCeti.MilnorHopfAlgebra.instBialgebra`, `TauCeti.MilnorHopfAlgebra.instHopfAlgebra`: the
  bialgebra and Hopf algebra structures.

## Main results

* `TauCeti.MilnorHopfAlgebra.comul_xi`: `Δ ξₙ = ∑_{i + j = n} ξᵢ ^ p ^ j ⊗ ξⱼ`.
* `TauCeti.MilnorHopfAlgebra.comul_xi_pow`:
  `Δ (ξₙ ^ p ^ k) = ∑_{i + j = n} ξᵢ ^ p ^ (j + k) ⊗ ξⱼ ^ p ^ k`.
* `TauCeti.MilnorHopfAlgebra.counit_xi_succ`: the counit vanishes on `ξ (n + 1)`.
* `TauCeti.MilnorHopfAlgebra.counit_xi_pow`: the counit of `ξₙ ^ p ^ k`.
* `TauCeti.MilnorHopfAlgebra.counit_eq_coeff_zero`: the counit is the constant coefficient.
* `TauCeti.MilnorHopfAlgebra.comul_xi_one`: `ξ₁` is primitive.
* `TauCeti.MilnorHopfAlgebra.sum_xi_pow_mul_antipode_xi`,
  `TauCeti.MilnorHopfAlgebra.sum_antipode_xi_pow_mul_xi`: the two recursions for the conjugation.
* `TauCeti.MilnorHopfAlgebra.antipode_xi_succ`: the conjugation of `ξ (n + 1)` in terms of the
  conjugations of the earlier generators.
* `TauCeti.MilnorHopfAlgebra.antipode_xi_one`, `TauCeti.MilnorHopfAlgebra.antipode_xi_two`:
  `χ(ξ₁) = -ξ₁` and `χ(ξ₂) = ξ₁ ^ (p + 1) - ξ₂`.

## References

* J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), 150–171.
* D. C. Ravenel, *Complex cobordism and stable homotopy groups of spheres*, 2nd ed., AMS Chelsea
  Publishing, 2004, Theorem 3.1.1.
-/

public section

open Finset TensorProduct

namespace TauCeti

universe u

/-- **The Milnor Hopf algebra** `R[ξ₁, ξ₂, …]` over a commutative semiring `R`: the polynomial
ring on generators `ξ (n + 1)`, with Milnor's comultiplication
`Δ ξₙ = ∑_{i + j = n} ξᵢ ^ p ^ j ⊗ ξⱼ` when `R` has exponential characteristic `p`, and with
Milnor's conjugation as antipode when `R` is moreover a ring. As a commutative `R`-algebra it is
`MvPolynomial ℕ R`; the number `p` only enters the coalgebra structure. -/
structure MilnorHopfAlgebra (R : Type u) [CommSemiring R] (p : ℕ) : Type u where
  /-- The element of the Milnor Hopf algebra given by a polynomial in the generators. -/
  ofMvPolynomial ::
  /-- The polynomial in the generators underlying an element of the Milnor Hopf algebra. -/
  toMvPolynomial : MvPolynomial ℕ R

namespace MilnorHopfAlgebra

variable (R : Type u) [CommSemiring R] (p : ℕ)

/-- The semiring structure of the polynomial ring `MvPolynomial ℕ R`. -/
noncomputable instance instCommSemiring : CommSemiring (MilnorHopfAlgebra R p) :=
  (⟨toMvPolynomial, ofMvPolynomial, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    MilnorHopfAlgebra R p ≃ MvPolynomial ℕ R).commSemiring

/-- The ring structure of the polynomial ring `MvPolynomial ℕ R`, over a commutative ring. -/
noncomputable instance instCommRing {R : Type u} [CommRing R] :
    CommRing (MilnorHopfAlgebra R p) :=
  (⟨toMvPolynomial, ofMvPolynomial, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    MilnorHopfAlgebra R p ≃ MvPolynomial ℕ R).commRing

/-- The `R`-algebra structure of the polynomial ring `MvPolynomial ℕ R`. -/
noncomputable instance instAlgebra : Algebra R (MilnorHopfAlgebra R p) :=
  (⟨toMvPolynomial, ofMvPolynomial, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    MilnorHopfAlgebra R p ≃ MvPolynomial ℕ R).algebra R

/-- **The Milnor Hopf algebra is a polynomial ring**: the `R`-algebra isomorphism from the
polynomial ring in the variables `X n`, `n : ℕ`, sending `X n` to the generator `ξ (n + 1)`. -/
noncomputable def mvPolynomialEquiv : MvPolynomial ℕ R ≃ₐ[R] MilnorHopfAlgebra R p where
  toFun := ofMvPolynomial
  invFun := toMvPolynomial
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R p}

/-- The isomorphism `mvPolynomialEquiv` is the constructor `ofMvPolynomial`. -/
theorem mvPolynomialEquiv_apply (x : MvPolynomial ℕ R) :
    mvPolynomialEquiv R p x = ofMvPolynomial x := (rfl)

/-- The inverse of `mvPolynomialEquiv` is the projection `toMvPolynomial`. -/
theorem mvPolynomialEquiv_symm_apply (y : MilnorHopfAlgebra R p) :
    (mvPolynomialEquiv R p).symm y = toMvPolynomial y := (rfl)

/-- **Milnor's generators**: `ξ 0 = 1`, and `ξ (n + 1)` is the generator corresponding to the
variable `X n` of the polynomial ring. -/
noncomputable def xi : ℕ → MilnorHopfAlgebra R p
  | 0 => 1
  | n + 1 => mvPolynomialEquiv R p (MvPolynomial.X n)

@[simp]
theorem xi_zero : (xi 0 : MilnorHopfAlgebra R p) = 1 := (rfl)

@[simp]
theorem mvPolynomialEquiv_X (n : ℕ) :
    mvPolynomialEquiv R p (MvPolynomial.X n) = xi (n + 1) := (rfl)

@[simp]
theorem mvPolynomialEquiv_symm_xi_succ (n : ℕ) :
    (mvPolynomialEquiv R p).symm (xi (n + 1)) = MvPolynomial.X n := by
  rw [← mvPolynomialEquiv_X, AlgEquiv.symm_apply_apply]

/-- The isomorphism `mvPolynomialEquiv` sends the monomial with exponents `c` and coefficient `a` to
`a` times the product of the powers `ξ (s + 1) ^ c s`. -/
theorem mvPolynomialEquiv_monomial (c : ℕ →₀ ℕ) (a : R) :
    mvPolynomialEquiv R p (MvPolynomial.monomial c a) =
      a • c.prod fun s k ↦ (xi (s + 1) : MilnorHopfAlgebra R p) ^ k := by
  rw [MvPolynomial.monomial_eq, ← MvPolynomial.smul_eq_C_mul, map_smul, map_finsuppProd]
  simp

variable (R p) in
/-- **The monomial basis** of the Milnor Hopf algebra, consisting of the products
`∏ ξ (s + 1) ^ c s`. -/
noncomputable def monomialBasis : Module.Basis (ℕ →₀ ℕ) R (MilnorHopfAlgebra R p) :=
  (MvPolynomial.basisMonomials ℕ R).map (mvPolynomialEquiv R p).toLinearEquiv

@[simp]
theorem monomialBasis_apply (c : ℕ →₀ ℕ) :
    monomialBasis R p c = c.prod fun s k ↦ xi (s + 1) ^ k := by
  simp [monomialBasis, mvPolynomialEquiv_monomial]

/-- The coordinates in the monomial basis are the coefficients. -/
@[simp]
theorem monomialBasis_repr (x : MilnorHopfAlgebra R p) (c : ℕ →₀ ℕ) :
    (monomialBasis R p).repr x c = ((mvPolynomialEquiv R p).symm x).coeff c := by
  simp [monomialBasis, MvPolynomial.basisMonomials]

/-- Two algebra homomorphisms out of the Milnor Hopf algebra agree once they agree on every
generator `ξ (n + 1)`. -/
@[ext]
theorem algHom_ext {B : Type*} [Semiring B] [Algebra R B] {f g : MilnorHopfAlgebra R p →ₐ[R] B}
    (h : ∀ n, f (xi (n + 1)) = g (xi (n + 1))) : f = g := by
  have : f.comp (mvPolynomialEquiv R p).toAlgHom = g.comp (mvPolynomialEquiv R p).toAlgHom :=
    MvPolynomial.algHom_ext fun n ↦ by simpa using h n
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (mvPolynomialEquiv R p).surjective x
  exact AlgHom.congr_fun this y

section Lift

variable {B : Type*} [CommSemiring B] [Algebra R B]

/-- The algebra homomorphism from the Milnor Hopf algebra sending each generator `ξ (n + 1)` to
`a n`. -/
noncomputable def lift (a : ℕ → B) : MilnorHopfAlgebra R p →ₐ[R] B :=
  (MvPolynomial.aeval a).comp (mvPolynomialEquiv R p).symm.toAlgHom

@[simp]
theorem lift_xi_succ (a : ℕ → B) (n : ℕ) : lift a (xi (n + 1) : MilnorHopfAlgebra R p) = a n := by
  simp [lift, ← mvPolynomialEquiv_X]

/-- The range of `lift a` is the subalgebra generated by the elements `a n`. -/
theorem range_lift (a : ℕ → B) :
    (lift a : MilnorHopfAlgebra R p →ₐ[R] B).range = Algebra.adjoin R (Set.range a) := by
  rw [Algebra.adjoin_range_eq_range_aeval, lift, AlgHom.range_comp,
    (AlgHom.range_eq_top _).2 (mvPolynomialEquiv R p).symm.surjective, Algebra.map_top]

end Lift

/-! ### The bialgebra structure -/

section Bialgebra

/- The comultiplication and the counit are the algebra homomorphisms
`ξ (n + 1) ↦ ∑_{i + j = n + 1} ξᵢ ^ p ^ j ⊗ ξⱼ` and `ξ (n + 1) ↦ 0`. -/

variable (R p) in
/-- Milnor's comultiplication `ξ (n + 1) ↦ ∑_{i + j = n + 1} ξᵢ ^ p ^ j ⊗ ξⱼ`, as an algebra
homomorphism; it is the comultiplication of `instBialgebra` (`comulAlgHom_toLinearMap`). -/
noncomputable def comulAlgHom :
    MilnorHopfAlgebra R p →ₐ[R] MilnorHopfAlgebra R p ⊗[R] MilnorHopfAlgebra R p :=
  lift fun n ↦ ∑ q ∈ antidiagonal (n + 1),
    (xi q.1 ^ p ^ q.2 : MilnorHopfAlgebra R p) ⊗ₜ[R] (xi q.2 : MilnorHopfAlgebra R p)

variable (R p) in
/-- The counit `ξ (n + 1) ↦ 0`, as an algebra homomorphism; it is the counit of `instBialgebra`
(`counitAlgHom_toLinearMap`). -/
noncomputable def counitAlgHom : MilnorHopfAlgebra R p →ₐ[R] R :=
  lift fun _ ↦ 0

/-- Milnor's comultiplication on the generators: `ξₙ ↦ ∑_{i + j = n} ξᵢ ^ p ^ j ⊗ ξⱼ`. -/
@[simp]
theorem comulAlgHom_xi (n : ℕ) :
    comulAlgHom R p (xi n) = ∑ q ∈ antidiagonal n,
      (xi q.1 ^ p ^ q.2 : MilnorHopfAlgebra R p) ⊗ₜ[R] (xi q.2 : MilnorHopfAlgebra R p) := by
  cases n with
  | zero => simp [comulAlgHom, Algebra.TensorProduct.one_def]
  | succ n => simp [comulAlgHom]

/-- The counit on the generators: `ξ₀ ↦ 1` and `ξ (n + 1) ↦ 0`. -/
@[simp]
theorem counitAlgHom_xi (n : ℕ) :
    counitAlgHom R p (xi n) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => simp [counitAlgHom]

private theorem lTensor_counit_xi (n : ℕ) :
    Algebra.TensorProduct.map (.id R (MilnorHopfAlgebra R p)) (counitAlgHom R p)
        (comulAlgHom R p (xi n)) = xi n ⊗ₜ[R] 1 := by
  rw [comulAlgHom_xi, map_sum, Finset.sum_eq_single_of_mem (n, 0) (by simp) fun q hq hne ↦ ?_]
  · simp
  · have hq2 : q.2 ≠ 0 := fun h ↦ hne (Prod.ext (by simpa [h] using mem_antidiagonal.mp hq) h)
    simp [counitAlgHom_xi, hq2]

variable [ExpChar R p]

private theorem rTensor_counit_xi (n : ℕ) :
    Algebra.TensorProduct.map (counitAlgHom R p) (.id R (MilnorHopfAlgebra R p))
        (comulAlgHom R p (xi n)) = 1 ⊗ₜ[R] xi n := by
  rw [comulAlgHom_xi, map_sum, Finset.sum_eq_single_of_mem (0, n) (by simp) fun q hq hne ↦ ?_]
  · simp
  · have hq1 : q.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simpa [h] using mem_antidiagonal.mp hq))
    simp [counitAlgHom_xi, hq1, (expChar_pos R p).ne']

private theorem coassoc_xi (n : ℕ) :
    Algebra.TensorProduct.assoc R R R (MilnorHopfAlgebra R p) (MilnorHopfAlgebra R p)
        (MilnorHopfAlgebra R p)
      (Algebra.TensorProduct.map (comulAlgHom R p) (.id R (MilnorHopfAlgebra R p))
        (comulAlgHom R p (xi n))) =
      Algebra.TensorProduct.map (.id R (MilnorHopfAlgebra R p)) (comulAlgHom R p)
        (comulAlgHom R p (xi n)) := by
  simp only [comulAlgHom_xi, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_pow,
    sum_pow_expChar_pow_of_ringHom (algebraMap R _), Algebra.TensorProduct.tmul_pow, sum_tmul,
    tmul_sum, Algebra.TensorProduct.assoc_tmul, ← pow_mul, ← pow_add]
  -- Both sides are now sums over `i + j + k = n` of `ξᵢ ^ p ^ (j + k) ⊗ ξⱼ ^ p ^ k ⊗ ξₖ`.
  rw [Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n fun i j k ↦
    (xi i ^ p ^ (j + k) : MilnorHopfAlgebra R p) ⊗ₜ[R]
      ((xi j ^ p ^ k : MilnorHopfAlgebra R p) ⊗ₜ[R] (xi k : MilnorHopfAlgebra R p))]
  refine sum_congr rfl fun P _ ↦ sum_congr rfl fun Q hQ ↦ ?_
  rw [mem_antidiagonal] at hQ
  rw [hQ]

/-- **The bialgebra structure of the Milnor Hopf algebra**: the comultiplication sends `ξₙ` to
`∑_{i + j = n} ξᵢ ^ p ^ j ⊗ ξⱼ`, and the counit vanishes on `ξ (n + 1)`. -/
noncomputable instance instBialgebra : Bialgebra R (MilnorHopfAlgebra R p) :=
  -- The laws are checked on the generators, after unfolding the compositions.
  .ofAlgHom (comulAlgHom R p) (counitAlgHom R p)
    (algHom_ext fun n ↦ by
      simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] using coassoc_xi (n + 1))
    (algHom_ext fun n ↦ by
      simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
        Algebra.TensorProduct.lid_symm_apply] using rTensor_counit_xi (n + 1))
    (algHom_ext fun n ↦ by
      simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
        Algebra.TensorProduct.rid_symm_apply] using lTensor_counit_xi (n + 1))

/-- The comultiplication of the Milnor Hopf algebra is `comulAlgHom`. -/
theorem comulAlgHom_toLinearMap :
    (comulAlgHom R p).toLinearMap = Coalgebra.comul (R := R) (A := MilnorHopfAlgebra R p) :=
  rfl

/-- The counit of the Milnor Hopf algebra is `counitAlgHom`. -/
theorem counitAlgHom_toLinearMap :
    (counitAlgHom R p).toLinearMap = Coalgebra.counit (R := R) (A := MilnorHopfAlgebra R p) :=
  rfl

/-- **Milnor's coproduct**: `Δ ξₙ = ∑_{i + j = n} ξᵢ ^ p ^ j ⊗ ξⱼ`. -/
@[simp]
theorem comul_xi (n : ℕ) :
    Coalgebra.comul (R := R) (xi n : MilnorHopfAlgebra R p) =
      ∑ q ∈ antidiagonal n, (xi q.1 ^ p ^ q.2 : MilnorHopfAlgebra R p) ⊗ₜ[R]
        (xi q.2 : MilnorHopfAlgebra R p) := by
  rw [← comulAlgHom_toLinearMap, AlgHom.toLinearMap_apply, comulAlgHom_xi]

/-- Milnor's coproduct on the `p`-power powers of the generators:
`Δ (ξₙ ^ p ^ k) = ∑_{i + j = n} ξᵢ ^ p ^ (j + k) ⊗ ξⱼ ^ p ^ k`. -/
theorem comul_xi_pow (n k : ℕ) :
    Coalgebra.comul (R := R) (xi n ^ p ^ k : MilnorHopfAlgebra R p) =
      ∑ q ∈ antidiagonal n, (xi q.1 ^ p ^ (q.2 + k) : MilnorHopfAlgebra R p) ⊗ₜ[R]
        (xi q.2 ^ p ^ k : MilnorHopfAlgebra R p) := by
  rw [Bialgebra.comul_pow, comul_xi, sum_pow_expChar_pow_of_ringHom (algebraMap R _)]
  simp only [Algebra.TensorProduct.tmul_pow, ← pow_mul, ← pow_add]

/-- The counit vanishes on the generators `ξ (n + 1)`. -/
@[simp]
theorem counit_xi_succ (n : ℕ) :
    Coalgebra.counit (R := R) (xi (n + 1) : MilnorHopfAlgebra R p) = 0 := by
  rw [← counitAlgHom_toLinearMap, AlgHom.toLinearMap_apply, counitAlgHom_xi,
    ite_eq_right n.succ_ne_zero]

/-- The counit on the `p`-power powers of the generators. -/
theorem counit_xi_pow (n k : ℕ) :
    Coalgebra.counit (R := R) (xi n ^ p ^ k : MilnorHopfAlgebra R p) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => simp [Bialgebra.counit_pow, (expChar_pos R p).ne']

/-- The counit is the constant coefficient. -/
theorem counit_eq_coeff_zero (x : MilnorHopfAlgebra R p) :
    Coalgebra.counit (R := R) x = ((mvPolynomialEquiv R p).symm x).coeff 0 := by
  have h : counitAlgHom R p =
      (MvPolynomial.aeval fun _ ↦ 0).comp (mvPolynomialEquiv R p).symm.toAlgHom :=
    algHom_ext fun n ↦ by simp [counitAlgHom_xi]
  rw [← counitAlgHom_toLinearMap, AlgHom.toLinearMap_apply, h, AlgHom.comp_apply,
    MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq]
  simp

/-- The first generator is primitive: `Δ ξ₁ = ξ₁ ⊗ 1 + 1 ⊗ ξ₁`. -/
theorem comul_xi_one :
    Coalgebra.comul (R := R) (xi 1 : MilnorHopfAlgebra R p) = xi 1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] xi 1 := by
  simp [Finset.Nat.antidiagonal_succ, add_comm]

end Bialgebra

/-! ### The antipode -/

section HopfAlgebra

variable {R : Type u} [CommRing R] {p : ℕ}

/- The antipode is the algebra homomorphism determined on the generators by Milnor's recursion
`χ ξ₀ = 1` and `χ ξₙ = -∑_{k < n} ξ_{n - k} ^ p ^ k χ ξₖ` for `n ≥ 1`. The mirrored recursion
`χ' ξₙ = -∑_{k < n} (χ' ξₖ) ^ p ^ (n - k) ξ_{n - k}` defines a second algebra homomorphism; the two
are a right and a left inverse of the identity for the convolution product, hence equal. -/

variable (R p) in
/-- The values `χ(ξₙ)` of the antipode on the generators, by Milnor's recursion
`χ(ξ₀) = 1` and `χ(ξₙ) = -∑_{k < n} ξ_{n - k} ^ p ^ k χ(ξₖ)` for `n ≥ 1`. -/
noncomputable def antipodeSeq : ℕ → MilnorHopfAlgebra R p
  | 0 => 1
  | n + 1 => -∑ k : Fin (n + 1), xi (n + 1 - k) ^ p ^ (k : ℕ) * antipodeSeq k

variable (R p) in
/-- The values on the generators of the left convolution inverse of the identity. -/
private noncomputable def antipodeSeq' : ℕ → MilnorHopfAlgebra R p
  | 0 => 1
  | n + 1 => -∑ k : Fin (n + 1), antipodeSeq' k ^ p ^ (n + 1 - k) * xi (n + 1 - k)

/-- The antipode recursion starts with `χ(ξ₀) = 1`. -/
theorem antipodeSeq_zero : antipodeSeq R p 0 = 1 := by
  rw [antipodeSeq]

/-- Milnor's recursion `χ(ξ (n + 1)) = -∑_{k ≤ n} ξ (n + 1 - k) ^ p ^ k χ(ξₖ)` for the values
of the antipode on the generators. -/
theorem antipodeSeq_succ (n : ℕ) :
    antipodeSeq R p (n + 1) =
      -∑ k ∈ range (n + 1), xi (n + 1 - k) ^ p ^ k * antipodeSeq R p k := by
  rw [antipodeSeq, Fin.sum_univ_eq_sum_range (fun k ↦ xi (n + 1 - k) ^ p ^ k * antipodeSeq R p k)]

private theorem antipodeSeq'_zero : antipodeSeq' R p 0 = 1 := by
  rw [antipodeSeq']

private theorem antipodeSeq'_succ (n : ℕ) :
    antipodeSeq' R p (n + 1) =
      -∑ k ∈ range (n + 1), antipodeSeq' R p k ^ p ^ (n + 1 - k) * xi (n + 1 - k) := by
  rw [antipodeSeq',
    Fin.sum_univ_eq_sum_range (fun k ↦ antipodeSeq' R p k ^ p ^ (n + 1 - k) * xi (n + 1 - k))]

/-- Milnor's recursion: `∑_{i + j = n} ξᵢ ^ p ^ j χ ξⱼ` is `1` for `n = 0` and `0` otherwise. -/
private theorem sum_xi_pow_mul_antipodeSeq (n : ℕ) :
    ∑ q ∈ antidiagonal n, xi q.1 ^ p ^ q.2 * antipodeSeq R p q.2 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [antipodeSeq_zero]
  | succ n =>
    rw [← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ xi j ^ p ^ i * antipodeSeq R p i)]
    simp [sum_range_succ, antipodeSeq_succ]

/-- The mirrored recursion: `∑_{i + j = n} (χ' ξᵢ) ^ p ^ j ξⱼ` is `1` for `n = 0` and `0`
otherwise. -/
private theorem sum_antipodeSeq'_pow_mul_xi (n : ℕ) :
    ∑ q ∈ antidiagonal n, antipodeSeq' R p q.1 ^ p ^ q.2 * xi q.2 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [antipodeSeq'_zero]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ antipodeSeq' R p i ^ p ^ j * xi j)]
    simp [sum_range_succ, antipodeSeq'_succ]

private theorem lift_antipodeSeq_xi (n : ℕ) :
    lift (fun n ↦ antipodeSeq R p (n + 1)) (xi n : MilnorHopfAlgebra R p) = antipodeSeq R p n := by
  cases n with
  | zero => simp [antipodeSeq_zero]
  | succ n => simp

private theorem lift_antipodeSeq'_xi (n : ℕ) :
    lift (fun n ↦ antipodeSeq' R p (n + 1)) (xi n : MilnorHopfAlgebra R p) =
      antipodeSeq' R p n := by
  cases n with
  | zero => simp [antipodeSeq'_zero]
  | succ n => simp

variable [ExpChar R p]

private theorem lift_id_antipodeSeq_comp_comul :
    (Algebra.TensorProduct.lift (.id R (MilnorHopfAlgebra R p))
        (lift fun n ↦ antipodeSeq R p (n + 1)) fun _ _ ↦ .all _ _).comp
          (Bialgebra.comulAlgHom R (MilnorHopfAlgebra R p)) =
      (Algebra.ofId R (MilnorHopfAlgebra R p)).comp
        (Bialgebra.counitAlgHom R (MilnorHopfAlgebra R p)) := by
  refine algHom_ext fun n ↦ ?_
  simp [lift_antipodeSeq_xi, sum_xi_pow_mul_antipodeSeq]

private theorem lift_antipodeSeq'_id_comp_comul :
    (Algebra.TensorProduct.lift (lift fun n ↦ antipodeSeq' R p (n + 1))
        (.id R (MilnorHopfAlgebra R p)) fun _ _ ↦ .all _ _).comp
          (Bialgebra.comulAlgHom R (MilnorHopfAlgebra R p)) =
      (Algebra.ofId R (MilnorHopfAlgebra R p)).comp
        (Bialgebra.counitAlgHom R (MilnorHopfAlgebra R p)) := by
  refine algHom_ext fun n ↦ ?_
  simp [lift_antipodeSeq'_xi, sum_antipodeSeq'_pow_mul_xi]

/-- The left and the right convolution inverses of the identity agree. -/
private theorem lift_antipodeSeq'_eq :
    (lift fun n ↦ antipodeSeq' R p (n + 1) : MilnorHopfAlgebra R p →ₐ[R] _) =
      lift fun n ↦ antipodeSeq R p (n + 1) :=
  WithConv.toConv_injective <| left_inv_eq_right_inv
    ((AlgHom.toConv_mul_toConv _ _).trans <|
      (congrArg WithConv.toConv lift_antipodeSeq'_id_comp_comul).trans AlgHom.convOne_def.symm)
    ((AlgHom.toConv_mul_toConv _ _).trans <|
      (congrArg WithConv.toConv lift_id_antipodeSeq_comp_comul).trans AlgHom.convOne_def.symm)

/-- **The Hopf algebra structure of the Milnor Hopf algebra**: its antipode is Milnor's
conjugation, determined by `∑_{i + j = n} ξᵢ ^ p ^ j χ(ξⱼ) = 0` for `n ≥ 1`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (MilnorHopfAlgebra R p) :=
  .ofAlgHom (lift fun n ↦ antipodeSeq R p (n + 1))
    (by rw [← lift_antipodeSeq'_eq]; exact lift_antipodeSeq'_id_comp_comul)
    (by exact lift_id_antipodeSeq_comp_comul)

private theorem antipode_apply (x : MilnorHopfAlgebra R p) :
    HopfAlgebra.antipode R x = lift (fun n ↦ antipodeSeq R p (n + 1)) x := by
  -- This is the unfolding of `HopfAlgebra.ofAlgHom`.
  rfl

/-- The antipode takes the generator `ξₙ` to `antipodeSeq`'s value at `n`. -/
theorem antipode_xi (n : ℕ) :
    HopfAlgebra.antipode R (xi n : MilnorHopfAlgebra R p) = antipodeSeq R p n := by
  rw [antipode_apply, lift_antipodeSeq_xi]

/-- **Milnor's recursion for the conjugation**: `∑_{i + j = n} ξᵢ ^ p ^ j χ(ξⱼ) = 0` for
`n ≠ 0`. -/
theorem sum_xi_pow_mul_antipode_xi {n : ℕ} (hn : n ≠ 0) :
    ∑ q ∈ antidiagonal n, (xi q.1 ^ p ^ q.2 : MilnorHopfAlgebra R p) *
      HopfAlgebra.antipode R (xi q.2 : MilnorHopfAlgebra R p) = 0 := by
  simp only [antipode_xi, sum_xi_pow_mul_antipodeSeq, hn, ↓reduceIte]

/-- **The mirrored recursion for the conjugation**: `∑_{i + j = n} χ(ξᵢ) ^ p ^ j ξⱼ = 0` for
`n ≠ 0`. -/
theorem sum_antipode_xi_pow_mul_xi {n : ℕ} (hn : n ≠ 0) :
    ∑ q ∈ antidiagonal n, HopfAlgebra.antipode R (xi q.1 : MilnorHopfAlgebra R p) ^ p ^ q.2 *
      (xi q.2 : MilnorHopfAlgebra R p) = 0 := by
  simp only [antipode_apply, ← lift_antipodeSeq'_eq, lift_antipodeSeq'_xi,
    sum_antipodeSeq'_pow_mul_xi, hn, ↓reduceIte]

/-- The conjugation of a generator in terms of the conjugations of the earlier generators:
`χ(ξ (n + 1)) = -∑_{k ≤ n} ξ (n + 1 - k) ^ p ^ k χ(ξₖ)`. -/
theorem antipode_xi_succ (n : ℕ) :
    HopfAlgebra.antipode R (xi (n + 1) : MilnorHopfAlgebra R p) =
      -∑ k ∈ range (n + 1), (xi (n + 1 - k) ^ p ^ k : MilnorHopfAlgebra R p) *
        HopfAlgebra.antipode R (xi k : MilnorHopfAlgebra R p) := by
  simp only [antipode_xi, antipodeSeq_succ]

/-- The first generator, being primitive, is negated by the conjugation: `χ(ξ₁) = -ξ₁`. -/
@[simp]
theorem antipode_xi_one : HopfAlgebra.antipode R (xi 1 : MilnorHopfAlgebra R p) = -xi 1 := by
  simp [antipode_xi_succ]

/-- The conjugation of the second generator: `χ(ξ₂) = ξ₁ ^ (p + 1) - ξ₂`. -/
theorem antipode_xi_two :
    HopfAlgebra.antipode R (xi 2 : MilnorHopfAlgebra R p) = xi 1 ^ (p + 1) - xi 2 := by
  rw [antipode_xi_succ]
  simp [sum_range_succ, pow_succ, sub_eq_add_neg]

end HopfAlgebra

end MilnorHopfAlgebra

end TauCeti
