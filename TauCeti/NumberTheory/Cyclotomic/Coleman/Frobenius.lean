/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Coleman.Evaluation
import Mathlib.RingTheory.Norm.Basic
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Coefficient automorphisms on the integral cyclotomic tower

Let a rational prime p stay prime in a p-adically complete integrally closed base in an
algebraically closed field. Coefficient automorphisms lift uniquely to each level
fixing the root and respecting inclusions and relative norms. This generalizes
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
local notation "hpΩ" => @NeZero.of_faithfulSMul R Ω _ _ _ _ _ p (NeZero.mk hp.ne_zero)
local notation "ev" => eval p R Ω (hΩ := hpΩ) n

private theorem ker_eval_le_ker_eval_comp_map (φ : R →+* R) :
    RingHom.ker (ev).toRingHom ≤
      RingHom.ker ((ev).toRingHom.comp (map φ)) := by
  rw [← RingHom.comap_ker, ker_eval p R Ω hp, Ideal.span_singleton_le_iff_mem,
    Ideal.mem_comap, ← Polynomial.polynomial_map_coe]
  simp only [Polynomial.map_comp, Polynomial.map_cyclotomic, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one]
  exact Ideal.mem_span_singleton_self _

private noncomputable def liftHom (hp : Prime (p : R)) (σ : R ≃+* R) (n : ℕ) :
    level p R Ω n →+* level p R Ω n :=
  haveI := @NeZero.of_faithfulSMul R Ω _ _ _ _ _ p (NeZero.mk hp.ne_zero)
  RingHom.liftOfSurjective (eval p R Ω n).toRingHom (eval_surjective p R Ω n)
    ⟨(eval p R Ω n).toRingHom.comp (map σ.toRingHom),
      ker_eval_le_ker_eval_comp_map p R Ω hp n σ.toRingHom⟩

private theorem liftHom_eval (f : R⟦X⟧) :
    liftHom p R Ω hp σ n (ev f) = ev (map σ.toRingHom f) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _

private theorem liftHom_comp_symm :
    (liftHom p R Ω hp σ n).comp (liftHom p R Ω hp σ.symm n) = RingHom.id _ := by
  ext x : 1
  have := hpΩ
  obtain ⟨f, rfl⟩ := eval_surjective p R Ω n x
  rw [RingHom.comp_apply, liftHom_eval, liftHom_eval, RingHom.id_apply]
  exact congrArg (ev) (map_map_symm σ f)

/-- The extension of a coefficient automorphism fixing the chosen root of unity. -/
noncomputable def liftEquiv (hp : Prime (p : R)) (σ : R ≃+* R) (n : ℕ) :
    level p R Ω n ≃+* level p R Ω n :=
  RingEquiv.ofRingHom (liftHom p R Ω hp σ n) (liftHom p R Ω hp σ.symm n)
    (liftHom_comp_symm p R Ω hp σ n) (liftHom_comp_symm p R Ω hp σ.symm n)

@[simp] theorem liftEquiv_symm : (liftEquiv p R Ω hp σ n).symm = liftEquiv p R Ω hp σ.symm n := by
  rw [liftEquiv, liftEquiv]
  exact RingEquiv.ofRingHom_symm _ _ _ _

/-- The lift acts on an evaluated series by acting on its coefficients. -/
@[simp↓] theorem liftEquiv_eval (f : R⟦X⟧) :
    liftEquiv p R Ω hp σ n (ev f) = ev (map σ.toRingHom f) := by
  rw [liftEquiv]
  exact (RingEquiv.ofRingHom_apply _ _ _ _ _).trans (liftHom_eval p R Ω hp σ n f)

-- On polynomial inputs, `eval_coe` otherwise fires before `liftEquiv_symm` can
-- expose the redex for `liftEquiv_eval`.
@[simp↓] theorem liftEquiv_symm_eval (f : R⟦X⟧) :
    (liftEquiv p R Ω hp σ n).symm (ev f) = ev (map σ.symm.toRingHom f) := by
  rw [liftEquiv_symm, liftEquiv_eval]

@[simp] theorem liftEquiv_algebraMap (a : R) :
    liftEquiv p R Ω hp σ n (algebraMap R (level p R Ω n) a) =
      algebraMap R (level p R Ω n) (σ a) := by
  have := hpΩ
  simpa [-liftEquiv_eval] using liftEquiv_eval p R Ω hp σ n (C a)

@[simp] theorem liftEquiv_root : liftEquiv p R Ω hp σ n (root p R Ω n) = root p R Ω n := by
  have h := liftEquiv_eval p R Ω hp σ n X
  rw [map_X, eval_X, map_sub, map_one] at h
  exact sub_left_inj.mp h

/-- A ring map acting by `σ` on coefficients and fixing the chosen root is the lift. -/
theorem eq_liftEquiv {φ : level p R Ω n →+* level p R Ω n}
    (h : ∀ a, φ (algebraMap R (level p R Ω n) a) = algebraMap R (level p R Ω n) (σ a))
    (hζ : φ (root p R Ω n) = root p R Ω n) : φ = (liftEquiv p R Ω hp σ n).toRingHom := by
  apply RingHom.eq_of_eqOn_set_dense (s := Set.range (algebraMap R _) ∪ {root p R Ω n})
  · rw [← Algebra.adjoin_eq_ring_closure, adjoin_root_eq_top, Algebra.top_toSubring]
  · exact Set.EqOn.union (by rintro _ ⟨a, rfl⟩; simp [h]) (Set.eqOn_singleton.mpr (by simp [hζ]))

/-- Lifting the identity on coefficients fixes the entire level. -/
@[simp] theorem liftEquiv_refl : liftEquiv p R Ω hp (RingEquiv.refl R) n = RingEquiv.refl _ :=
  RingEquiv.toRingHom_injective (eq_liftEquiv p R Ω hp _ n (φ := (RingEquiv.refl _).toRingHom)
    (by simp) (by simp)).symm

/-- Lifting coefficient automorphisms preserves composition. -/
theorem liftEquiv_trans (τ : R ≃+* R) :
    liftEquiv p R Ω hp (σ.trans τ) n = (liftEquiv p R Ω hp σ n).trans (liftEquiv p R Ω hp τ n) := by
  refine RingEquiv.toRingHom_injective (eq_liftEquiv p R Ω hp _ n ?_ ?_).symm <;> simp

/-- The root-fixing lifts agree on consecutive levels. -/
@[simp] theorem liftEquiv_algebraMap_succ (x : level p R Ω n) :
    liftEquiv p R Ω hp σ (n + 1) (algebraMap (level p R Ω n) (level p R Ω (n + 1)) x) =
      algebraMap (level p R Ω n) (level p R Ω (n + 1)) (liftEquiv p R Ω hp σ n x) := by
  have := hpΩ
  obtain ⟨f, rfl⟩ := eval_surjective p R Ω n x
  rw [← eval_frobeniusSubst, liftEquiv_eval, map_frobeniusSubst, eval_frobeniusSubst,
    liftEquiv_eval]

/-- The root-fixing lifts commute with the relative norm. -/
@[simp] theorem liftEquiv_norm (x : level p R Ω (n + 1)) :
    liftEquiv p R Ω hp σ n (Algebra.norm (level p R Ω n) x) =
      Algebra.norm (level p R Ω n) (liftEquiv p R Ω hp σ (n + 1) x) := by
  rw [Algebra.norm_eq_of_equiv_equiv (liftEquiv p R Ω hp σ n) (liftEquiv p R Ω hp σ (n + 1))
    (RingHom.ext fun y ↦ (liftEquiv_algebraMap_succ p R Ω hp σ n y).symm) x,
    RingEquiv.apply_symm_apply]

end TauCeti.Coleman
