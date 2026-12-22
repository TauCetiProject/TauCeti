/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Coleman.Topology
public import TauCeti.RingTheory.PowerSeries.Frobenius.Norm
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import Mathlib.Algebra.CharP.Quotient
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.PowerSeries.Jacobson
public import TauCeti.RingTheory.PowerSeries.Weierstrass.AevalRoot
import TauCeti.RingTheory.Iwasawa.CharacterPrime
import TauCeti.RingTheory.PowerSeries.Weierstrass.AlgHom.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Evaluating series at integral cyclotomic levels

Let p be a rational prime nonzero in the algebraically closed ambient field. Over a
p-adically complete base, Weierstrass division gives evaluation at the chosen root
minus one. Evaluation is continuous for compact Hausdorff topological coefficients
when addition and the scalar action on the ambient field are continuous.
More generally, over such a base, any primitive root of positive p-power order
in a domain with continuous addition and scalar action is topologically nilpotent
after subtracting one.

For an integrally closed base embedded in the field with p a prime element of the
base, the translated cyclotomic polynomial generates the kernel. Modulo p these
generators are powers of X of unbounded degree, so the evaluations together
separate series by p-adic separation. Under the same
hypotheses the norm comparison specializes Coleman's formula
(*Division Values in Local Fields*, Corollary 12(ii)) in the relative integral basis.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace TauCeti.Coleman

section Topology

variable (p : ℕ) (R Ω : Type*) [CommRing R] [CommRing Ω] [Algebra R Ω]
variable [TopologicalSpace R] [CompactSpace R] [TopologicalSpace Ω] [ContinuousSMul R Ω]
variable [Fact p.Prime] [IsDomain Ω] [HasEnoughRootsOfUnity Ω p]
  [IsAdicComplete (Ideal.span {(p : R)}) R] [T2Space R] [IsTopologicalRing R] [ContinuousAdd Ω]

variable {p Ω} in
include R in
omit [HasEnoughRootsOfUnity Ω p] in
/-- A primitive root of order `p^(n+1)` minus one admits convergent evaluation. -/
theorem _root_.IsPrimitiveRoot.hasEval_sub_one {ζ : Ω} {n : ℕ}
    (h : IsPrimitiveRoot ζ (p ^ (n + 1))) : HasEval (ζ - 1) :=
  (Polynomial.cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p
    (Ideal.mem_span_singleton_self (p : R)) (n + 1)).hasEval h.aeval_cyclotomic_comp_X_add_one

/-- The first root minus one admits convergent evaluation without algebraic closure. -/
theorem hasEval_root_zero_sub_one : HasEval (root p R Ω 0 - 1) :=
  IsPrimitiveRoot.hasEval_sub_one R (p := p) (n := 0)
    (by simpa using isPrimitiveRoot_root_zero p R Ω)

end Topology

variable (p : ℕ) [Fact p.Prime] (R Ω : Type*) [CommRing R] [Field Ω] [Algebra R Ω]
  [IsAlgClosed Ω]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

local notation "F" n:max =>
  Polynomial.comp (Polynomial.cyclotomic (p ^ (n + 1)) R) (Polynomial.X + 1)

section Evaluation

variable [hΩ : NeZero (p : Ω)]

omit [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R] in
/-- The chosen root minus one is a zero of the translated cyclotomic polynomial. -/
theorem aeval_root_sub_one (n : ℕ) :
    Polynomial.aeval (root p R Ω n - 1) (F n) = 0 := by
  have : NeZero p := ⟨(NeZero.pos_of_neZero_natCast Ω).ne'⟩
  exact (isPrimitiveRoot_root p R Ω n).aeval_cyclotomic_comp_X_add_one

/-- Evaluation at the chosen root minus one. -/
noncomputable def eval (n : ℕ) : R⟦X⟧ →ₐ[R] level p R Ω n :=
  (Polynomial.cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p
    (Ideal.mem_span_singleton_self (p : R)) (n + 1)).aevalRoot (aeval_root_sub_one p R Ω n)

/-- Evaluation is the Weierstrass algebra map for the translated cyclotomic polynomial. -/
theorem eval_def (n : ℕ) :
    eval p R Ω n = (Polynomial.cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p
      (Ideal.mem_span_singleton_self (p : R)) (n + 1)).aevalRoot (aeval_root_sub_one p R Ω n) :=
  (rfl)

/-- The image of `X` characterizes evaluation at the chosen root minus one. -/
theorem eq_eval (n : ℕ) {φ : R⟦X⟧ →ₐ[R] level p R Ω n} (h : φ X = root p R Ω n - 1) :
    φ = eval p R Ω n := by
  rw [eval_def]
  exact Polynomial.IsDistinguishedAt.eq_aevalRoot _ _ h

@[simp]
theorem eval_coe (n : ℕ) (f : Polynomial R) :
    eval p R Ω n f = Polynomial.aeval (root p R Ω n - 1) f :=
  Polynomial.IsDistinguishedAt.aevalRoot_coe _ _ _

@[simp]
theorem eval_X (n : ℕ) : eval p R Ω n X = root p R Ω n - 1 :=
  Polynomial.IsDistinguishedAt.aevalRoot_X _ _

@[simp]
theorem eval_C (n : ℕ) (a : R) :
    eval p R Ω n (C a) = algebraMap R (level p R Ω n) a :=
  (eval p R Ω n).commutes a

/-- Every element at a single level is the value of a polynomial. -/
theorem exists_polynomial_lift (n : ℕ) (x : level p R Ω n) :
    ∃ f : Polynomial R, eval p R Ω n f = x := by
  simp only [eval_coe]
  exact Algebra.adjoin_mem_exists_aeval R (root p R Ω n - 1)
    (by rw [adjoin_root_sub_one_eq_top]; exact Algebra.mem_top)

/-- Evaluation maps the series ring onto each integral level. -/
theorem eval_surjective (n : ℕ) : Function.Surjective (eval p R Ω n) := by
  intro x
  obtain ⟨f, hf⟩ := exists_polynomial_lift p R Ω n x
  exact ⟨f, hf⟩

/-- If the algebra map to the level is local, every unit there lifts to a polynomial
that is a unit as a series. -/
theorem exists_polynomial_unit_lift (n : ℕ) [IsLocalHom (algebraMap R (level p R Ω n))]
    (u : (level p R Ω n)ˣ) :
    ∃ f : Polynomial R, IsUnit (f : R⟦X⟧) ∧ eval p R Ω n f = u := by
  obtain ⟨f, hf⟩ := exists_polynomial_lift p R Ω n u
  have : RingHomSurjective (eval p R Ω n).toRingHom := ⟨eval_surjective p R Ω n⟩
  have hx : root p R Ω n - 1 ∈ Ring.jacobson (level p R Ω n) := by
    rw [← eval_X p R Ω]
    exact Ring.le_comap_jacobson (eval p R Ω n).toRingHom
      (PowerSeries.mem_jacobson_iff.mpr (by simp))
  refine ⟨f, ?_, hf⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    ← f.isUnit_aeval_iff_isUnit_coeff_zero_of_mem_jacobson hx, ← eval_coe p R Ω, hf]
  exact u.isUnit

/-- Evaluation at the next level after Frobenius substitution includes the current value. -/
@[simp]
theorem eval_frobeniusSubst (n : ℕ) (f : R⟦X⟧) :
    eval p R Ω (n + 1) (frobeniusSubst R p f) =
      algebraMap (level p R Ω n) (level p R Ω (n + 1)) (eval p R Ω n f) := by
  have h := Polynomial.cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p
    (Ideal.mem_span_singleton_self (p : R)) (n + 1)
  refine DFunLike.congr_fun (h.algHom_ext
    (φ := (IsScalarTower.toAlgHom R (level p R Ω n) (level p R Ω (n + 1))).comp
      (eval p R Ω n))
    (ψ := (eval p R Ω (n + 1)).comp (frobeniusSubst R p)) ?_ ?_).symm f
  · rw [AlgHom.comp_apply, eval_coe, aeval_root_sub_one p R Ω, map_zero]
  · simp

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [TopologicalSpace Ω] [ContinuousAdd Ω] [ContinuousSMul R Ω]

/-- Evaluation is continuous for the coefficientwise topology. -/
theorem continuous_eval (n : ℕ) : Continuous (eval p R Ω n) := by
  rw [eval_def]
  exact Polynomial.IsDistinguishedAt.continuous_aevalRoot _ _

/-- The chosen root minus one is topologically nilpotent in its integral level. -/
theorem hasEval_root_sub_one (n : ℕ) : HasEval (root p R Ω n - 1) :=
  (isPrimitiveRoot_root p R Ω n).hasEval_sub_one R

/-- The algebraic evaluation agrees with summing the series in the integral level. -/
theorem hasSum_eval (n : ℕ) (f : R⟦X⟧) :
    HasSum (fun k ↦ coeff k f • (root p R Ω n - 1) ^ k) (eval p R Ω n f) := by
  simpa only [Function.comp_def, monomial_eq_C_mul_X_pow, map_mul, eval_C, map_pow,
    eval_X, Algebra.smul_def] using
      (PowerSeries.hasSum_of_monomials_self f).map (eval p R Ω n)
        (continuous_eval p R Ω n)

end Evaluation

variable [FaithfulSMul R Ω] [IsIntegrallyClosed R] (hp : Prime (p : R))

include hp

local notation "ev" =>
  eval p R Ω (hΩ := @NeZero.of_faithfulSMul R Ω _ _ _ _ _ p (NeZero.mk hp.ne_zero))

/-- Evaluation kills exactly the multiples of the translated cyclotomic polynomial. -/
theorem ker_eval (n : ℕ) :
    RingHom.ker (ev n).toRingHom = Ideal.span {(F n : R⟦X⟧)} := by
  have : NeZero (p : R) := ⟨hp.ne_zero⟩
  have := NeZero.of_faithfulSMul R Ω p
  have := IsDomain.of_faithfulSMul R Ω
  rw [← RingHom.ker_comp_of_injective _ (f := (level p R Ω n).val.toRingHom)
    Subtype.val_injective, AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
    ← AlgHom.comp_toRingHom]
  refine TauCeti.Iwasawa.ker_eq_span_cyclotomic_prime_pow_comp_X_add_one
    (Ideal.mem_span_singleton_self (p : R)) hp (isPrimitiveRoot_compatibleCyclotomicRoot n) ?_
  simp

/-- Over an integrally closed base with p prime, the evaluations separate series
without a dimension bound on the base. -/
theorem pi_eval_injective_of_prime : Function.Injective fun f ↦ fun n ↦ ev n f := by
  have : NeZero (p : R) := ⟨hp.ne_zero⟩
  have := NeZero.of_faithfulSMul R Ω p
  have := CharP.quotient R p hp.not_isUnit
  have hprime := (Fact.out : p.Prime)
  have hd (f : R⟦X⟧) (hf : ∀ n, ev n f = 0) : C (p : R) ∣ f := by
    rw [C_dvd_iff_map_mk_eq_zero, ← forall_coeff_eq_zero]
    intro i
    have hi : f ∈ RingHom.ker (ev i).toRingHom := RingHom.mem_ker.mpr (hf i)
    rw [ker_eval p R Ω hp, Ideal.mem_span_singleton] at hi
    have h := _root_.map_dvd (map (Ideal.Quotient.mk (Ideal.span {(p : R)}))) hi
    rw [← Polynomial.polynomial_map_coe, Polynomial.map_comp, Polynomial.map_cyclotomic,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      Polynomial.cyclotomic_prime_pow_comp_X_add_one_eq_X_pow, Polynomial.coe_pow,
      Polynomial.coe_X, Nat.totient_prime_pow_succ hprime] at h
    exact X_pow_dvd_iff.mp h i ((Nat.lt_pow_self hprime.one_lt).trans_le
      (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hprime.one_lt)))
  intro f g h
  have he (n : ℕ) : ev n (f - g) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrFun h n
  apply eq_of_forall_C_pow_dvd_sub (p : R)
  intro k
  induction k with
  | zero => simpa using hd _ he
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    rw [ha, pow_succ]
    refine mul_dvd_mul_left _ (hd a fun n ↦ ?_)
    have hn := he n
    rw [ha, map_mul, map_pow, eval_C, map_natCast] at hn
    have := FaithfulSMul.tower_bot R (level p R Ω n) Ω
    have := NeZero.of_faithfulSMul R (level p R Ω n) p
    exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ (NeZero.ne _))

/-- The Coleman norm specializes to the norm between successive integral levels. -/
theorem eval_norm (n : ℕ) (f : R⟦X⟧) :
    ev n (@Algebra.norm R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p) f) =
      Algebra.norm (level p R Ω n) (ev (n + 1) f) := by
  have : NeZero (p : R) := ⟨hp.ne_zero⟩
  have := NeZero.of_faithfulSMul R Ω p
  have := IsDomain.of_faithfulSMul R Ω
  refine map_norm_frobeniusAlgebra_eq_norm_of_powerBasis p (.of_ne_zero hp.ne_zero)
    (relativePowerBasis p R Ω hp n)
    (relativePowerBasis_dim p R Ω hp n) (ev n).toRingHom
    (ev (n + 1)).toRingHom (eval_frobeniusSubst p R Ω n) ?_ f
  simp

end TauCeti.Coleman
