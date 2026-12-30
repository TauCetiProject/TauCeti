/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Poisson
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Regular
public import TauCeti.RingTheory.Poisson.Conormal
public import TauCeti.RingTheory.Poisson.LaurentCoordinateAlgebra
public import TauCeti.RingTheory.Poisson.Reduction
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# The coisotropic locus of regular `PGL₂`-opers

Let `R` be a commutative ring in which `2` is invertible. In canonical form a `PGL₂`-oper on the
punctured formal disc is a Laurent series `q = ∑ q_j X ^ j`, and it is regular, that is, an oper on
the disc, when `q` is a power series. The functions on opers form the topological algebra
`TauCeti.LaurentCoordinateAlgebra Unit R`, a completion of the polynomials in the coefficients
`q_j`.

The Poisson bracket of the polynomials, `TauCeti.ProjectiveGeneralLinear.operPoisson`, extends to a
jointly continuous bracket on this algebra. Let `I` be the ideal of the functions vanishing on
regular opers, `TauCeti.LaurentCoordinateAlgebra.regularIdeal Unit R`; it is topologically generated
by the `q_j` with `j < 0`. This file proves that the regular opers form a coisotropic subspace,

`{I, I} ⊆ I`,

although `I` is not a Poisson ideal, since `{q_(-1), q_0} = q_1`. So the bracket does not descend to
regular opers. What remains of it is the conormal Lie–Rinehart algebra `I ⧸ I ^ 2` over the
functions on regular opers. For a polynomial `a`, the function `H_a = Res(a q dX)` lies in `I`, and
its class is a conormal vector `[H_a]`. These satisfy

`⁅[H_a], [H_b]⁆ = [H_(a' b - a b')]`,

without the cocycle of the Virasoro algebra, and `[H_a]` acts on regular opers by the infinitesimal
change of coordinate `a ∂_X`.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.toOperCompletion R`: the inclusion of the polynomials in the
  coefficients of `q` into the topological algebra of functions on opers.
* `TauCeti.ProjectiveGeneralLinear.completedOperPoisson R`: the Poisson bracket on this algebra.
* `TauCeti.ProjectiveGeneralLinear.RegularOperConormal R`: the conormal Lie–Rinehart algebra of
  regular opers, `I ⧸ I ^ 2` for the ideal `I = regularIdeal Unit R`.
* `TauCeti.ProjectiveGeneralLinear.conormalVectorField R a`: the conormal vector `[H_a]`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.continuous_completedOperPoisson`,
  `TauCeti.ProjectiveGeneralLinear.isPoissonHom_toOperCompletion`: the bracket is jointly continuous
  and extends the bracket of the polynomials.
* `TauCeti.ProjectiveGeneralLinear.isCoisotropic_regularIdeal_completedOperPoisson`: regular opers
  are coisotropic.
* `TauCeti.ProjectiveGeneralLinear.exists_completedOperPoisson_notMem_regularIdeal`: the ideal of
  regular opers is not a Poisson ideal.
* `TauCeti.ProjectiveGeneralLinear.conormalVectorField_lie_conormalVectorField`: the bracket of the
  classes `[H_a]`.
* `TauCeti.ProjectiveGeneralLinear.regularEval_conormalVectorField_lie_coord`: the action of
  `[H_a]` on regular opers.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.4: Lemma 4.4.1 for the coisotropy of regular opers.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §8.3, for the Poisson structure on opers.
-/

public section

open scoped LaurentSeries LaurentPolynomial Polynomial PowerSeries
open MvPolynomial TauCeti.LaurentCoordinateAlgebra

namespace TauCeti.ProjectiveGeneralLinear

/-! ### Functions on opers -/

section Completion

variable (R : Type*) [CommRing R]

/-- The inclusion of the polynomials in the coefficients `q_j` of the coordinate of a `PGL₂`-oper
into the topological algebra of functions on opers. -/
noncomputable def toOperCompletion : MvPolynomial ℤ R →ₐ[R] LaurentCoordinateAlgebra Unit R :=
  (ofMvPolynomial Unit R).comp (renameEquiv R (Equiv.punitProd ℤ).symm).toAlgHom

/-- The inclusion sends the variable `X j` to the coordinate `q_j`. -/
@[simp]
theorem toOperCompletion_X (j : ℤ) : toOperCompletion R (X j) = coord () j := by
  simp [toOperCompletion]

/-- The polynomials in the coefficients embed in the algebra of functions on opers. -/
theorem toOperCompletion_injective : Function.Injective (toOperCompletion R) :=
  ofMvPolynomial_injective.comp (renameEquiv R (Equiv.punitProd ℤ).symm).injective

variable {R} in
/-- The value at `q` of a polynomial in the coefficients. -/
@[simp]
theorem eval_toOperCompletion {S : Type*} [CommRing S] [Algebra R S] {q : S⸨X⸩}
    (hq : ∃ N, IsPoleBound (fun _ : Unit ↦ q) N) (f : MvPolynomial ℤ R) :
    eval (fun _ ↦ q) hq (toOperCompletion R f) = aeval q.coeff f := by
  refine AlgHom.congr_fun (algHom_ext (f := (eval (fun _ ↦ q) hq).comp (toOperCompletion R))
    fun j ↦ ?_) f
  simp

variable {R}

/-- For a polynomial `a`, the function `H_a = Res(a q dX)` vanishes on regular opers. -/
theorem toOperCompletion_operFunctional_mem_regularIdeal (a : R[X]) :
    toOperCompletion R (operFunctional R (Polynomial.toLaurent a)) ∈ regularIdeal Unit R := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simpa only [map_add] using add_mem ha hb
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
      operFunctional_C_mul_T, map_mul, toOperCompletion_X]
    exact Ideal.mul_mem_left _ _ (coord_mem_regularIdeal () (by omega))

end Completion

/-! ### The Poisson bracket -/

section Bracket

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The bracket of the coefficients, as a bracket on the polynomials in the coordinates of the
one-term tuple `q`. -/
private noncomputable def operPoissonTuple : PoissonBracket R (MvPolynomial (Unit × ℤ) R) :=
  .congr (renameEquiv R (Equiv.punitProd ℤ).symm) (operPoisson R)

private theorem ofMvPolynomial_operPoissonTuple_X_X (p q : Unit × ℤ) :
    ofMvPolynomial Unit R (operPoissonTuple R (X p) (X q)) =
      toOperCompletion R (operPoisson R (X p.2) (X q.2)) := by
  simp [operPoissonTuple, toOperCompletion]

/-- The image in a stage of the bracket of two coefficients. -/
private theorem proj_toOperCompletion_operPoisson_X_X (N : ℕ) (i j : ℤ) :
    proj N (toOperCompletion R (operPoisson R (X i) (X j))) =
      C ((j - i : ℤ) : R) * proj N (coord () (i + j + 2)) +
        if i + j + 4 = 0 then C (⅟(2 : R) * ((i + 1) * (i + 2) * (i + 3) : ℤ)) else 0 := by
  rw [operPoisson_X_X, ← algebraMap_eq, ← algebraMap_eq]
  split_ifs <;> simp [-map_intCast, -algebraMap_eq, AlgHom.commutes]

private theorem hasPolarDecay_operPoissonTuple : HasPolarDecay (operPoissonTuple R) where
  exists_proj_X_X_eq_zero N := ⟨N + 2, fun p q hp hq ↦ by
    rw [ofMvPolynomial_operPoissonTuple_X_X, proj_toOperCompletion_operPoisson_X_X,
      proj_coord_of_lt () (by omega), ite_eq_right (by omega), mul_zero, add_zero]⟩
  exists_proj_X_eq_zero p N := ⟨N + p.2.natAbs + 4, fun q hq ↦ by
    rw [ofMvPolynomial_operPoissonTuple_X_X, proj_toOperCompletion_operPoisson_X_X,
      proj_coord_of_lt () (by omega), ite_eq_right (by omega), mul_zero, add_zero]⟩

/-- The **Poisson bracket on the functions of `PGL₂`-opers** on the punctured disc: the jointly
continuous extension of `TauCeti.ProjectiveGeneralLinear.operPoisson` to the topological algebra of
functions. -/
noncomputable def completedOperPoisson : PoissonBracket R (LaurentCoordinateAlgebra Unit R) :=
  extendPoisson (hasPolarDecay_operPoissonTuple R)

/-- The bracket on functions of opers is jointly continuous. -/
theorem continuous_completedOperPoisson :
    Continuous fun p : LaurentCoordinateAlgebra Unit R × LaurentCoordinateAlgebra Unit R ↦
      completedOperPoisson R p.1 p.2 :=
  continuous_extendPoisson _

/-- The scalar multiples of the Poisson bracket on the functions on opers are jointly continuous. -/
theorem continuous_smul_completedOperPoisson (r : R) :
    Continuous fun y : LaurentCoordinateAlgebra Unit R × LaurentCoordinateAlgebra Unit R ↦
      (r • completedOperPoisson R) y.1 y.2 := by
  simpa only [PoissonBracket.smul_apply, _root_.smul_apply] using
    (continuous_completedOperPoisson R).fun_const_smul r

/-- The inclusion of the polynomials in the coefficients is a Poisson homomorphism. -/
theorem isPoissonHom_toOperCompletion :
    PoissonBracket.IsPoissonHom (operPoisson R) (completedOperPoisson R) (toOperCompletion R) :=
  (isPoissonHom_ofMvPolynomial _).comp (PoissonBracket.isPoissonHom_congr _ _)

variable {R} in
/-- The bracket of two polynomials in the coefficients. -/
@[simp]
theorem completedOperPoisson_toOperCompletion (f g : MvPolynomial ℤ R) :
    completedOperPoisson R (toOperCompletion R f) (toOperCompletion R g) =
      toOperCompletion R (operPoisson R f g) :=
  ((isPoissonHom_toOperCompletion R).map_apply f g).symm

/-- The bracket of two coordinates. -/
@[simp]
theorem completedOperPoisson_coord_coord (i j : ℤ) :
    completedOperPoisson R (coord () i) (coord () j) =
      toOperCompletion R (operPoisson R (X i) (X j)) := by
  simpa only [toOperCompletion_X] using completedOperPoisson_toOperCompletion (R := R) (X i) (X j)

variable {R}

/-! ### Coisotropy -/

/-- **Regular opers are coisotropic**: the bracket of two functions vanishing on regular opers
vanishes on regular opers. -/
theorem isCoisotropic_regularIdeal_completedOperPoisson :
    (completedOperPoisson R).IsCoisotropic (regularIdeal Unit R) := by
  refine (PoissonBracket.isCoisotropic_iff _).2 fun f hf g hg ↦ ?_
  rw [mem_regularIdeal_iff] at hf hg ⊢
  refine (forall_proj_extendPoisson_eq_zero_iff (hasPolarDecay_operPoissonTuple R) 0).2
    (fun ⟨_, i⟩ ⟨_, j⟩ hi hj ↦ ?_) f g hf hg
  rw [ofMvPolynomial_operPoissonTuple_X_X, proj_toOperCompletion_operPoisson_X_X]
  simp only [Nat.cast_zero, neg_zero] at hi hj ⊢
  -- the coefficient of `q_(i+j+2)` vanishes unless `i + j + 2 < 0`
  have h₁ : C ((j - i : ℤ) : R) * proj 0 (coord () (i + j + 2)) = 0 := by
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [proj_coord_of_lt () (by omega), mul_zero]
  -- the cocycle vanishes on `q_(-1)`, `q_(-2)` and `q_(-3)`
  have h₂ : i + j + 4 = 0 → (i + 1) * (i + 2) * (i + 3) = 0 := fun h ↦ by
    obtain rfl | rfl | rfl : i = -1 ∨ i = -2 ∨ i = -3 := by omega
    all_goals norm_num
  rw [h₁, zero_add]
  split_ifs with h
  · simp [h₂ h]
  · rfl

variable (R) in
/-- **The ideal of regular opers is not a Poisson ideal**: the function `q_(-1)` vanishes on regular
opers, and `{q_(-1), q_0} = q_1` does not. So the bracket does not descend to regular opers. -/
theorem exists_completedOperPoisson_notMem_regularIdeal [Nontrivial R] :
    ∃ f ∈ regularIdeal Unit R, ∃ g, completedOperPoisson R f g ∉ regularIdeal Unit R := by
  refine ⟨coord () (-1), coord_mem_regularIdeal () (by norm_num), coord () 0, ?_⟩
  have h : completedOperPoisson R (coord () (-1)) (coord () 0) = coord () 1 := by
    simp
  rw [h, coord_mem_regularIdeal_iff]
  norm_num

/-! ### The conormal Lie–Rinehart algebra -/

variable (R) in
/-- The **conormal Lie–Rinehart algebra of regular `PGL₂`-opers**, over the algebra of functions on
regular opers. -/
abbrev RegularOperConormal : Type _ :=
  (completedOperPoisson R).Conormal <| (PoissonBracket.isCoisotropic_iff _).1
    (isCoisotropic_regularIdeal_completedOperPoisson (R := R))

variable (R) in
/-- The conormal vector `[H_a]` of the vector field `a ∂_X`, for a polynomial `a`. -/
noncomputable def conormalVectorField : R[X] →ₗ[R] RegularOperConormal R :=
  ((completedOperPoisson R).toConormal _).restrictScalars R ∘ₗ
    ((toOperCompletion R).toLinearMap ∘ₗ operFunctional R ∘ₗ
      Polynomial.toLaurentAlg.toLinearMap).codRestrict
        ((regularIdeal Unit R).restrictScalars R)
        toOperCompletion_operFunctional_mem_regularIdeal

/-- The conormal vector of `a ∂_X` is the class of `H_a`. -/
theorem conormalVectorField_apply (a : R[X]) :
    conormalVectorField R a = (completedOperPoisson R).toConormal _
      ⟨toOperCompletion R (operFunctional R (Polynomial.toLaurent a)),
        toOperCompletion_operFunctional_mem_regularIdeal a⟩ := (rfl)

/-- **The bracket of conormal vectors** is `⁅[H_a], [H_b]⁆ = [H_(a' b - a b')]`. The cocycle
`(1/2) Res(b a''' dX)` in the bracket of `H_a` and `H_b` vanishes for polynomials. -/
@[simp]
theorem conormalVectorField_lie_conormalVectorField (a b : R[X]) :
    ⁅conormalVectorField R a, conormalVectorField R b⁆ =
      conormalVectorField R (a.derivative * b - a * b.derivative) := by
  have h : (Polynomial.toLaurent b *
      LaurentPolynomial.derivative^[3] (Polynomial.toLaurent a)).coeff (-1) = 0 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      LaurentPolynomial.derivative_toLaurent, ← map_mul]
    exact LaurentPolynomial.coeff_toLaurent_eq_zero_of_neg _ (by norm_num)
  rw [conormalVectorField_apply, conormalVectorField_apply, conormalVectorField_apply,
    PoissonBracket.toConormal_lie_toConormal]
  refine congrArg _ (Subtype.ext ?_)
  simp only [completedOperPoisson_toOperCompletion, operPoisson_operFunctional_operFunctional, h,
    mul_zero, map_zero, sub_zero, map_sub, map_mul, LaurentPolynomial.derivative_toLaurent]

/-- **The action of conormal vectors on regular opers**: at the regular oper `q`, the value of
`⁅[H_a], q_j⁆` is the coefficient of `X ^ j` in the infinitesimal change `δ_a q` of `q` along
`a ∂_X`. -/
theorem regularEval_conormalVectorField_lie_coord {S : Type*} [CommRing S] [Algebra R S]
    [Invertible (2 : S)] (a : R[X]) (q : S⟦X⟧) (j : ℤ) :
    regularEval (fun _ ↦ q)
        ⁅conormalVectorField R a, Ideal.Quotient.mk (regularIdeal Unit R) (coord () j)⁆ =
      (operLieDeriv (((a.map (algebraMap R S) : S[X]) : S⟦X⟧) : S⸨X⸩) q).coeff j := by
  rw [conormalVectorField_apply, PoissonBracket.toConormal_lie_mk, regularEval_mk,
    ← toOperCompletion_X, completedOperPoisson_toOperCompletion, eval_toOperCompletion,
    aeval_operPoisson_operFunctional_X]
  simp [LaurentPolynomial.toLaurentSeries_toLaurent, HahnSeries.mapRingHom_apply]

end Bracket

end TauCeti.ProjectiveGeneralLinear
