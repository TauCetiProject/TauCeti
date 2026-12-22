/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Coleman.Topology
public import TauCeti.RingTheory.PowerSeries.Frobenius.Norm
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import Mathlib.Algebra.Regular.Pi
import TauCeti.RingTheory.AdicCompletion.Multiplicity
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.PowerSeries.Jacobson
public import TauCeti.RingTheory.PowerSeries.Weierstrass.AevalRoot
import TauCeti.RingTheory.PowerSeries.Weierstrass.Minpoly
import TauCeti.RingTheory.PowerSeries.Weierstrass.AlgHom.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Evaluating series at integral cyclotomic levels

For prime p nonzero in the algebraically closed ambient field, evaluate at the chosen
root minus one over a p-adically complete base. For compact Hausdorff topological coefficients
this is continuous when addition and scalar multiplication in the field are continuous.
If the base embeds, is integrally closed and has p prime, the kernels reduce modulo p to
powers of X of unbounded degree, so evaluation separates series. The norm then specializes
to the relative integral norm (Coleman, *Division Values in Local Fields*, Corollary 12(ii)).
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology
namespace TauCeti.Coleman
variable (p : ℕ) (R Ω : Type*) [CommRing R] [CommRing Ω] [Algebra R Ω]
  [TopologicalSpace R] [CompactSpace R] [TopologicalSpace Ω] [ContinuousSMul R Ω]
  [Fact p.Prime] [HasEnoughRootsOfUnity Ω p]
  [IsAdicComplete (Ideal.span {(p : R)}) R] [T2Space R] [IsTopologicalRing R] [ContinuousAdd Ω] in
/-- Over compact Hausdorff p-adically complete coefficients, the first root minus one
is topologically nilpotent for continuous addition and scalar action. -/
theorem hasEval_root_zero_sub_one : HasEval (root p R Ω 0 - 1) :=
  hasEval_sub_one_of_pow_prime_pow_eq_one (n := 1) (Ideal.mem_span_singleton_self (p : R))
    (by simpa only [pow_one] using (isPrimitiveRoot_root_zero p R Ω
      (HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω p)).pow_eq_one)

variable (p : ℕ) [Fact p.Prime] (R Ω : Type*) [CommRing R] [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]
  [IsAdicComplete (Ideal.span {(p : R)}) R]
local notation "F" n:max =>
  Polynomial.comp (Polynomial.cyclotomic (p ^ (n + 1)) R) (Polynomial.X + 1)
local notation "distinguished" n:max =>
  Polynomial.cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p
    (Ideal.mem_span_singleton_self (p : R)) (n + 1)
section Evaluation
variable [hΩ : NeZero (p : Ω)]

omit [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R] in
/-- The chosen root minus one is a zero of the translated cyclotomic polynomial. -/
theorem aeval_root_sub_one_cyclotomic_comp_X_add_one (n : ℕ) :
    Polynomial.aeval (root p R Ω n - 1) (F n) = 0 := by
  have : NeZero p := ⟨(NeZero.pos_of_neZero_natCast Ω).ne'⟩
  exact (isPrimitiveRoot_root p R Ω n).aeval_cyclotomic_comp_X_add_one

/-- Evaluation at the chosen root minus one. -/
noncomputable def eval (n : ℕ) : R⟦X⟧ →ₐ[R] level p R Ω n :=
  (distinguished n).aevalRoot (aeval_root_sub_one_cyclotomic_comp_X_add_one p R Ω n)

/-- Evaluation is the Weierstrass algebra map for the translated cyclotomic polynomial. -/
theorem eval_def (n : ℕ) : eval p R Ω n =
    (distinguished n).aevalRoot (aeval_root_sub_one_cyclotomic_comp_X_add_one p R Ω n) := (rfl)

/-- The image of `X` characterizes evaluation at the chosen root minus one. -/
theorem eq_eval (n : ℕ) {φ : R⟦X⟧ →ₐ[R] level p R Ω n} (h : φ X = root p R Ω n - 1) :
    φ = eval p R Ω n := by
  rw [eval_def]
  exact Polynomial.IsDistinguishedAt.eq_aevalRoot _ _ h

@[simp] theorem eval_coe (n : ℕ) (f : Polynomial R) :
    eval p R Ω n f = Polynomial.aeval (root p R Ω n - 1) f :=
  Polynomial.IsDistinguishedAt.aevalRoot_coe _ _ _

@[simp] theorem eval_X (n : ℕ) : eval p R Ω n X = root p R Ω n - 1 :=
  Polynomial.IsDistinguishedAt.aevalRoot_X _ _

@[simp] theorem eval_C (n : ℕ) (a : R) :
    eval p R Ω n (C a) = algebraMap R (level p R Ω n) a :=
  (eval p R Ω n).commutes a

/-- Every element at a single level is the value of a polynomial. -/
theorem exists_polynomial_lift_eval (n : ℕ) (x : level p R Ω n) :
    ∃ f : Polynomial R, eval p R Ω n f = x := by
  simp only [eval_coe]
  exact Algebra.adjoin_mem_exists_aeval R (root p R Ω n - 1)
    (by rw [adjoin_root_sub_one_eq_top]; exact Algebra.mem_top)

/-- Evaluation maps the series ring onto each integral level. -/
theorem eval_surjective (n : ℕ) : Function.Surjective (eval p R Ω n) :=
  fun x ↦ (exists_polynomial_lift_eval p R Ω n x).imp' (fun f : Polynomial R ↦ ↑f) fun _ h ↦ h

/-- If the algebra map to the level is local, every unit there lifts to a polynomial
that is a unit as a series. -/
theorem exists_polynomial_lift_eval_isUnit_coe (n : ℕ) [IsLocalHom (algebraMap R (level p R Ω n))]
    (u : (level p R Ω n)ˣ) : ∃ f : Polynomial R, IsUnit (f : R⟦X⟧) ∧ eval p R Ω n f = u := by
  obtain ⟨f, hf⟩ := exists_polynomial_lift_eval p R Ω n u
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
@[simp] theorem eval_frobeniusSubst (n : ℕ) (f : R⟦X⟧) :
    eval p R Ω (n + 1) (frobeniusSubst R p f) =
      algebraMap (level p R Ω n) (level p R Ω (n + 1)) (eval p R Ω n f) := by
  refine DFunLike.congr_fun ((distinguished n).algHom_ext
    (φ := (IsScalarTower.toAlgHom R (level p R Ω n) (level p R Ω (n + 1))).comp
      (eval p R Ω n))
    (ψ := (eval p R Ω (n + 1)).comp (frobeniusSubst R p)) ?_ ?_).symm f
  · rw [AlgHom.comp_apply, eval_coe, aeval_root_sub_one_cyclotomic_comp_X_add_one p R Ω, map_zero]
  · simp

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [TopologicalSpace Ω] [ContinuousAdd Ω] [ContinuousSMul R Ω]

/-- Evaluation is continuous for the coefficientwise topology. -/
theorem continuous_eval (n : ℕ) : Continuous (eval p R Ω n) := by
  rw [eval_def]
  exact Polynomial.IsDistinguishedAt.continuous_aevalRoot _ _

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

local notation "hpΩ" => @NeZero.of_faithfulSMul R Ω _ _ _ _ _ p (NeZero.mk hp.ne_zero)
local notation "ev" => eval p R Ω (hΩ := hpΩ)

/-- For an integrally closed p-adically complete base embedded in the field with p prime
in the base, the translated cyclotomic polynomial generates the evaluation kernel. -/
theorem ker_eval (n : ℕ) : RingHom.ker (ev n).toRingHom = Ideal.span {(F n : R⟦X⟧)} := by
  have := hpΩ
  have := IsDomain.of_faithfulSMul R Ω
  have := FaithfulSMul.tower_bot R (level p R Ω n) Ω
  rw [AlgHom.toRingHom_eq_coe, (distinguished n).ker_eq_span_minpoly (φ := ev n)
    (by rw [eval_X, aeval_root_sub_one_cyclotomic_comp_X_add_one]), eval_X,
    minpoly_root_sub_one p R Ω hp]

/-- Over an integrally closed base with p prime, the evaluations separate series
without a dimension bound on the base. -/
theorem pi_eval_injective_of_prime : Function.Injective fun f ↦ fun n ↦ ev n f := by
  have : NeZero (p : R) := ⟨hp.ne_zero⟩
  have := hpΩ
  have := (algebraMap R Ω).domain_nontrivial
  have := isHausdorff_comap_constantCoeff (Ideal.span {(p : R)})
  have : IsHausdorff (Ideal.span {C (p : R)}) R⟦X⟧ :=
    IsHausdorff.of_le (I := (Ideal.span {(p : R)}).comap constantCoeff) (by simp [Ideal.mem_comap])
  let ψ := RingHom.pi fun n ↦ (ev n).toRingHom
  refine ψ.injective_of_ker_le_span_singleton (ϖ := C (p : R)) ?_ ?_
  · rw [← isLeftRegular_iff, Pi.isLeftRegular_iff]
    intro n
    have := FaithfulSMul.tower_bot R (level p R Ω n) Ω
    have := NeZero.of_faithfulSMul R (level p R Ω n) p
    simpa [ψ] using (IsRegular.of_ne_zero (NeZero.ne (p : level p R Ω n))).left
  intro f hf
  rw [Ideal.mem_span_singleton, C_dvd_iff_map_mk_eq_zero, ← forall_coeff_eq_zero]
  intro i
  have hi := (show f ∈ RingHom.ker (ev i).toRingHom from
    RingHom.mem_ker.mpr (congrFun (RingHom.mem_ker.mp hf) i))
  rw [ker_eval p R Ω hp, Ideal.mem_span_singleton] at hi
  have h := _root_.map_dvd (map (Ideal.Quotient.mk (Ideal.span {(p : R)}))) hi
  have hprime := (Fact.out : p.Prime)
  rw [(distinguished i).map_coe_eq_X_pow, Polynomial.natDegree_cyclotomic_comp_X_add_one,
    Nat.totient_prime_pow_succ hprime] at h
  exact X_pow_dvd_iff.mp h i ((Nat.lt_pow_self hprime.one_lt).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hprime.one_lt)))

/-- The Coleman norm specializes to the norm between successive integral levels. -/
theorem eval_norm_frobeniusAlgebra_eq_norm (n : ℕ) (f : R⟦X⟧) :
    ev n (@Algebra.norm R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p) f) =
      Algebra.norm (level p R Ω n) (ev (n + 1) f) := by
  have := hpΩ
  have := IsDomain.of_faithfulSMul R Ω
  refine map_norm_frobeniusAlgebra_eq_norm_of_powerBasis p (.of_ne_zero hp.ne_zero)
    (relativePowerBasis p R Ω hp n)
    (relativePowerBasis_dim p R Ω hp n) (ev n).toRingHom
    (ev (n + 1)).toRingHom (eval_frobeniusSubst p R Ω n) ?_ f
  simp

end TauCeti.Coleman
