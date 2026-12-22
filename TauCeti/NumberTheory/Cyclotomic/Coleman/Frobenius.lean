/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Coleman.Evaluation
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.Topology.Algebra.MulAction.Basic

/-!
# Coefficient automorphisms on the integral cyclotomic tower

Let the integrally closed, p-adically complete base embed in an algebraically
closed field, with p a prime element of the base. Every coefficient automorphism
preserves the translated cyclotomic polynomial and extends to each integral
level fixing the chosen root. The lifts commute with consecutive inclusions
and relative norms. This generalizes
the lift of arithmetic Frobenius in Sharifi, *Iwasawa Theory*, §5.4, immediately
before Proposition 5.4.6 and in Notation 5.4.10.
-/

public section

open PowerSeries

namespace TauCeti.Coleman

variable (p : ℕ) [Fact p.Prime] (R Ω : Type*) [CommRing R] [Field Ω] [Algebra R Ω]
  [IsAlgClosed Ω] [FaithfulSMul R Ω]
  [IsAdicComplete (Ideal.span {(p : R)}) R] (hp : Prime (p : R))
  (σ : R ≃+* R) (n : ℕ)

include hp

variable [IsIntegrallyClosed R]

local notation "ev" =>
  eval p R Ω (hΩ := @NeZero.of_faithfulSMul R Ω _ _ _ _ _ p (NeZero.mk hp.ne_zero)) n

private theorem ker_eval_le :
    RingHom.ker (ev).toRingHom ≤
      RingHom.ker ((ev).toRingHom.comp (map σ.toRingHom)) := by
  rw [← RingHom.comap_ker, ker_eval p R Ω hp, Ideal.span_singleton_le_iff_mem,
    Ideal.mem_comap, ← Polynomial.polynomial_map_coe]
  simp only [Polynomial.map_comp, Polynomial.map_cyclotomic, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one]
  exact Ideal.mem_span_singleton_self _

private noncomputable def liftHom (hp : Prime (p : R)) (σ : R ≃+* R) (n : ℕ) :
    level p R Ω n →+* level p R Ω n :=
  haveI : NeZero (p : R) := ⟨hp.ne_zero⟩
  haveI := NeZero.of_faithfulSMul R Ω p
  RingHom.liftOfSurjective (eval p R Ω n).toRingHom (eval_surjective p R Ω n)
    ⟨(eval p R Ω n).toRingHom.comp (map σ.toRingHom), ker_eval_le p R Ω hp σ n⟩

private theorem liftHom_eval (f : R⟦X⟧) :
    liftHom p R Ω hp σ n (ev f) = ev (map σ.toRingHom f) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _

private theorem liftHom_comp_symm :
    (liftHom p R Ω hp σ n).comp (liftHom p R Ω hp σ.symm n) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  have : NeZero (p : R) := ⟨hp.ne_zero⟩
  have := NeZero.of_faithfulSMul R Ω p
  obtain ⟨f, rfl⟩ := eval_surjective p R Ω n x
  rw [RingHom.comp_apply, liftHom_eval, liftHom_eval, RingHom.id_apply]
  exact congrArg (ev) (map_map_symm σ f)

/-- The extension of a coefficient automorphism fixing the chosen root of unity. -/
noncomputable def liftEquiv (hp : Prime (p : R)) (σ : R ≃+* R) (n : ℕ) :
    level p R Ω n ≃+* level p R Ω n :=
  RingEquiv.ofRingHom (liftHom p R Ω hp σ n) (liftHom p R Ω hp σ.symm n)
    (liftHom_comp_symm p R Ω hp σ n) (liftHom_comp_symm p R Ω hp σ.symm n)

@[simp]
theorem liftEquiv_symm : (liftEquiv p R Ω hp σ n).symm = liftEquiv p R Ω hp σ.symm n := by
  rw [liftEquiv, liftEquiv]
  exact RingEquiv.ofRingHom_symm _ _ _ _

@[simp]
theorem liftEquiv_symm_liftEquiv (x : level p R Ω n) :
    liftEquiv p R Ω hp σ.symm n (liftEquiv p R Ω hp σ n x) = x := by
  rw [← liftEquiv_symm, RingEquiv.symm_apply_apply]

@[simp]
theorem liftEquiv_liftEquiv_symm (x : level p R Ω n) :
    liftEquiv p R Ω hp σ n (liftEquiv p R Ω hp σ.symm n x) = x := by
  rw [← liftEquiv_symm, RingEquiv.apply_symm_apply]

/-- The lift acts on an evaluated series by acting on its coefficients. -/
@[simp↓]
theorem liftEquiv_eval (f : R⟦X⟧) :
    liftEquiv p R Ω hp σ n (ev f) = ev (map σ.toRingHom f) := by
  rw [liftEquiv]
  exact (RingEquiv.ofRingHom_apply _ _ _ _ _).trans (liftHom_eval p R Ω hp σ n f)

-- On polynomial inputs, `eval_coe` otherwise fires before `liftEquiv_symm` can
-- expose the redex for `liftEquiv_eval`.
@[simp↓]
theorem liftEquiv_symm_eval (f : R⟦X⟧) :
    (liftEquiv p R Ω hp σ n).symm (ev f) = ev (map σ.symm.toRingHom f) := by
  rw [liftEquiv_symm, liftEquiv_eval]

@[simp]
theorem liftEquiv_algebraMap (a : R) :
    liftEquiv p R Ω hp σ n (algebraMap R (level p R Ω n) a) =
      algebraMap R (level p R Ω n) (σ a) := by
  have : NeZero (p : R) := ⟨hp.ne_zero⟩
  have := NeZero.of_faithfulSMul R Ω p
  simpa [-liftEquiv_eval] using liftEquiv_eval p R Ω hp σ n (C a)

@[simp]
theorem liftEquiv_root : liftEquiv p R Ω hp σ n (root p R Ω n) = root p R Ω n := by
  have h := liftEquiv_eval p R Ω hp σ n X
  rw [map_X, eval_X, map_sub, map_one] at h
  exact sub_left_inj.mp h

/-- A ring map acting by `σ` on coefficients and fixing the chosen root is the lift. -/
theorem eq_liftEquiv {φ : level p R Ω n →+* level p R Ω n}
    (h : ∀ a, φ (algebraMap R (level p R Ω n) a) = algebraMap R (level p R Ω n) (σ a))
    (hζ : φ (root p R Ω n) = root p R Ω n) : φ = (liftEquiv p R Ω hp σ n).toRingHom := by
  ext x : 1
  have hx : x ∈ Algebra.adjoin R {root p R Ω n} := by rw [adjoin_root_eq_top]; exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; simp [hζ]
  | algebraMap => simp [h]
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul _ _ _ _ ha hb => rw [map_mul, map_mul, ha, hb]

/-- Lifting the identity on coefficients fixes the entire level. -/
@[simp]
theorem liftEquiv_refl : liftEquiv p R Ω hp (RingEquiv.refl R) n = RingEquiv.refl _ :=
  RingEquiv.toRingHom_injective (eq_liftEquiv p R Ω hp _ n (φ := (RingEquiv.refl _).toRingHom)
    (by simp) (by simp)).symm

/-- Lifting coefficient automorphisms preserves composition. -/
theorem liftEquiv_trans (τ : R ≃+* R) :
    liftEquiv p R Ω hp (σ.trans τ) n = (liftEquiv p R Ω hp σ n).trans (liftEquiv p R Ω hp τ n) := by
  symm
  apply RingEquiv.toRingHom_injective
  apply eq_liftEquiv <;> simp

/-- The root-fixing lifts agree on consecutive levels. -/
@[simp]
theorem liftEquiv_algebraMap_succ (x : level p R Ω n) :
    liftEquiv p R Ω hp σ (n + 1) (algebraMap (level p R Ω n) (level p R Ω (n + 1)) x) =
      algebraMap (level p R Ω n) (level p R Ω (n + 1)) (liftEquiv p R Ω hp σ n x) := by
  have : NeZero (p : R) := ⟨hp.ne_zero⟩
  have := NeZero.of_faithfulSMul R Ω p
  obtain ⟨f, rfl⟩ := eval_surjective p R Ω n x
  rw [← eval_frobeniusSubst, liftEquiv_eval, map_frobeniusSubst, eval_frobeniusSubst,
    liftEquiv_eval]

/-- The root-fixing lifts commute with the relative norm. -/
@[simp]
theorem liftEquiv_norm (x : level p R Ω (n + 1)) :
    liftEquiv p R Ω hp σ n (Algebra.norm (level p R Ω n) x) =
      Algebra.norm (level p R Ω n) (liftEquiv p R Ω hp σ (n + 1) x) := by
  have : NeZero (p : R) := ⟨hp.ne_zero⟩
  have := NeZero.of_faithfulSMul R Ω p
  have := IsDomain.of_faithfulSMul R Ω
  have hr : IsSMulRegular R (p : R) := .of_ne_zero hp.ne_zero
  obtain ⟨f, rfl⟩ := eval_surjective p R Ω (n + 1) x
  rw [← eval_norm p R Ω hp, liftEquiv_eval, map_norm_frobeniusAlgebra p hr hr,
    eval_norm p R Ω hp, liftEquiv_eval]

open scoped PowerSeries.WithPiTopology

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [TopologicalSpace Ω] [ContinuousAdd Ω] [T2Space Ω] [ContinuousSMul R Ω]

/-- A continuous coefficient automorphism lifts continuously to every integral level. -/
theorem continuous_liftEquiv (hc : Continuous σ) : Continuous (liftEquiv p R Ω hp σ n) := by
  have := T2Space.of_faithfulSMul R Ω
  have : NeZero (p : R) := ⟨hp.ne_zero⟩
  have := NeZero.of_faithfulSMul R Ω p
  have he := continuous_eval p R Ω n
  rw [(Topology.IsQuotientMap.of_surjective_continuous (eval_surjective p R Ω n) he).continuous_iff]
  simp_rw [Function.comp_def, liftEquiv_eval]
  exact he.comp (WithPiTopology.continuous_map (φ := σ.toRingHom) (by simpa using hc))

end TauCeti.Coleman
