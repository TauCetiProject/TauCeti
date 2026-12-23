/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Coleman.Frobenius
public import TauCeti.NumberTheory.Cyclotomic.Coleman.Interpolation
public import TauCeti.NumberTheory.Cyclotomic.Coleman.UnitNormLimit
import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.Ring.Compact
public import TauCeti.Topology.Algebra.MulAction.Basic

/-!
# Twisted evaluation and Coleman interpolation

At level n, apply the inverse coefficient automorphism n times before evaluation.
Over a compact integrally closed Noetherian local topological ring with p prime and
an automorphism lifting Frobenius, these maps invert `colemanInterpolation`.
The ambient algebraically closed field is Hausdorff with continuous addition and a faithful,
continuous scalar action.
See Coleman, *Division Values in Local Fields*, Theorem 16 and Corollary 17,
and Sharifi, *Iwasawa Theory*, Theorem 5.4.9 and Definition 5.4.12.
-/

public section

open PowerSeries Function
open scoped PowerSeries.WithPiTopology
namespace TauCeti.Coleman
variable (p : ℕ) (R Ω : Type*) [CommRing R] [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]
  [Fact p.Prime] (hp : Prime (p : R)) (σ : R ≃+* R)
section Evaluation
variable [IsAdicComplete (Ideal.span {(p : R)}) R] [hΩ : NeZero (p : Ω)]

/-- Evaluate at level n after applying the inverse coefficient automorphism n times. -/
noncomputable def twistedEval (n : ℕ) : R⟦X⟧ˣ →* (level p R Ω n)ˣ :=
  Units.map ((eval p R Ω n).toRingHom.toMonoidHom.comp
    ((map σ.symm.toRingHom) ^ n).toMonoidHom)

/-- The underlying value of twisted evaluation is evaluation of the twisted series. -/
@[simp] theorem twistedEval_eq_eval_iterate (n : ℕ) (u : R⟦X⟧ˣ) :
    (twistedEval p R Ω σ n u : level p R Ω n) =
      eval p R Ω n ((map σ.symm.toRingHom)^[n] u) := by
  simp [twistedEval, RingHom.coe_pow]

/-- When the scalar map is local, every level unit is the twisted value of a series unit. -/
theorem twistedEval_surjective (n : ℕ) [IsLocalHom (algebraMap R (level p R Ω n))] :
    Surjective (twistedEval p R Ω σ n) := by
  have hσ : Bijective σ.symm.toRingHom := by
    rw [RingEquiv.coe_toRingHom]
    exact σ.symm.bijective
  have hb : Bijective (map σ.symm.toRingHom) :=
    ⟨PowerSeries.map_injective _ hσ.injective, PowerSeries.map_surjective _ hσ.surjective⟩
  rw [twistedEval, Units.map_comp, MonoidHom.coe_comp]
  refine Surjective.comp ?_ (Units.map_bijective ?_).surjective
  · intro u
    obtain ⟨f, hf, h⟩ := exists_polynomial_lift_eval_isUnit_coe p R Ω n u
    exact ⟨hf.unit, Units.ext (by simpa using h)⟩
  · simpa [RingHom.coe_pow] using hb.iterate n

/-- Over a compact Hausdorff topological base with continuous addition and scalar action
on the ambient field, continuity of the inverse coefficient action suffices. -/
theorem continuous_twistedEval [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
    [T2Space R] [TopologicalSpace Ω] [ContinuousAdd Ω] [ContinuousSMul R Ω]
    (hc : Continuous σ.symm) (n : ℕ) : Continuous (twistedEval p R Ω σ n) := by
  rw [MonoidHom.continuous_iff_continuous_val]
  simp_rw [twistedEval_eq_eval_iterate]
  exact (continuous_eval p R Ω n).comp
    (((WithPiTopology.continuous_map (φ := σ.symm.toRingHom)
      (by rwa [RingEquiv.coe_toRingHom])).iterate n).comp Units.continuous_val)

end Evaluation

local notation "hpΩ" => @NeZero.of_faithfulSMul R Ω _ _ _ _ _ p (NeZero.mk hp.ne_zero)
local notation "ev" => eval p R Ω (hΩ := hpΩ)
local notation "tw" => twistedEval p R Ω (hΩ := hpΩ) σ
section Complete
variable [IsAdicComplete (Ideal.span {(p : R)}) R] [FaithfulSMul R Ω] [IsIntegrallyClosed R]
include hp

/-- With the root-fixing lift available, one can twist the value after evaluation. -/
theorem coe_twistedEval (n : ℕ) (u : R⟦X⟧ˣ) :
    (tw n u : level p R Ω n) = (liftEquiv p R Ω hp σ n).symm^[n] (ev n u) := by
  have h : Semiconj (ev n) (map σ.symm.toRingHom) (liftEquiv p R Ω hp σ n).symm :=
    fun f ↦ (liftEquiv_symm_eval p R Ω hp σ n f).symm
  rw [twistedEval_eq_eval_iterate]
  exact h.iterate_right n u

/-- Twisting by the level automorphisms preserves separation of arbitrary series units. -/
theorem pi_twistedEval_injective : Injective fun u ↦ fun n ↦ tw n u := by
  intro u v h
  refine Units.ext (pi_eval_injective_of_prime p R Ω hp (funext fun n ↦ ?_))
  have he := congrArg Units.val (congrFun h n)
  simp only [coe_twistedEval p R Ω hp] at he
  exact ((liftEquiv p R Ω hp σ n).symm.injective.iterate n) he

/-- Twisted evaluation intertwines the corrected norm and the arithmetic norm. -/
theorem unitNormTower_twistedEval (n : ℕ) (u : R⟦X⟧ˣ) :
    unitNormTower p R Ω n (tw (n + 1) u) =
      tw n (correctedNorm p σ u) := by
  have h : Semiconj (Algebra.norm (level p R Ω n))
      (liftEquiv p R Ω hp σ (n + 1)).symm (liftEquiv p R Ω hp σ n).symm := by
    rw [liftEquiv_symm, liftEquiv_symm]
    exact fun x ↦ (liftEquiv_norm p R Ω hp σ.symm n x).symm
  apply Units.ext
  rw [coe_unitNormTower_apply, coe_twistedEval p R Ω hp, h.iterate_right (n + 1) _,
    iterate_succ_apply, ← eval_norm_frobeniusAlgebra_eq_norm p R Ω hp, liftEquiv_symm_eval,
    coe_twistedEval p R Ω hp, coe_correctedNorm]

end Complete

variable [FaithfulSMul R Ω] [IsIntegrallyClosed R] [IsLocalRing R] [IsNoetherianRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [TopologicalSpace Ω] [ContinuousAdd Ω] [T2Space Ω] [ContinuousSMul R Ω]
  (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom)
local notation "complete" h:max =>
  @IsLocalRing.isAdicComplete_of_ne_top_of_compactSpace R _ _ _ _
    (T2Space.of_faithfulSMul R Ω fun _ ↦ continuous_id.smul continuous_const) _ _ _
    (Ideal.span_singleton_ne_top (Prime.not_isUnit h))

/-- Coleman interpolation over a compact integrally closed Noetherian local base
with p prime and a Frobenius-lifting automorphism. -/
noncomputable def colemanInterpolation (hp : Prime (p : R)) (σ : R ≃+* R)
    (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom) :
    unitNormLimit p R Ω ≃ₜ* correctedNormFixedUnits p σ :=
  haveI := T2Space.of_faithfulSMul R Ω fun _ ↦ continuous_id.smul continuous_const
  haveI := complete hp
  haveI := IsDomain.of_faithfulSMul R Ω
  haveI : NeZero (p : R) := ⟨hp.ne_zero⟩
  haveI := NeZero.of_faithfulSMul R Ω p
  have hc := σ.symm.continuous_of_compactSpace_of_isNoetherianRing_of_isLocalRing
  (unitNormTower p R Ω).colemanInterpolation p σ (twistedEval p R Ω σ)
    (unitNormTower_twistedEval p R Ω hp σ) (.of_ne_zero hp.ne_zero) hσ
    hc (continuous_twistedEval p R Ω σ hc)
    (fun n ↦
      haveI := FaithfulSMul.tower_bot R (level p R Ω n) Ω
      Set.subset_range_of_surjective (twistedEval_surjective p R Ω σ n) _)
    ((pi_twistedEval_injective p R Ω hp σ).comp Subtype.val_injective)

include hp hσ

/-- Inverse interpolation applies the inverse lift of `σ` to the values `n` times. -/
@[simp] theorem coe_colemanInterpolation_symm (f : correctedNormFixedUnits p σ) (n : ℕ) :
    letI := complete hp
    ((colemanInterpolation p R Ω hp σ hσ).symm f).val n = tw n f := by
  have := T2Space.of_faithfulSMul R Ω fun _ ↦ continuous_id.smul continuous_const
  rw [colemanInterpolation, GroupTower.coe_colemanInterpolation_symm]

/-- Twisted evaluation of the interpolant recovers the given unit at each level. -/
@[simp] theorem twistedEval_colemanInterpolation (u : unitNormLimit p R Ω) (n : ℕ) :
    letI := complete hp
    tw n (colemanInterpolation p R Ω hp σ hσ u) = u.val n := by
  have := T2Space.of_faithfulSMul R Ω fun _ ↦ continuous_id.smul continuous_const
  rw [colemanInterpolation, GroupTower.eval_colemanInterpolation, GroupTower.proj_apply]

/-- At level `n` the series recovers the `n`-fold root-fixing lift of `σ` applied to the unit. -/
@[simp] theorem eval_colemanInterpolation (u : unitNormLimit p R Ω) (n : ℕ) :
    letI := complete hp
    ev n (colemanInterpolation p R Ω hp σ hσ u : R⟦X⟧ˣ) =
      (liftEquiv p R Ω hp σ n)^[n] (u.val n).val := by
  have he := congrArg Units.val (twistedEval_colemanInterpolation p R Ω hp σ hσ u n)
  rw [coe_twistedEval p R Ω hp] at he
  have := complete hp
  let τ := liftEquiv p R Ω hp σ n
  exact ((show LeftInverse τ τ.symm from τ.apply_symm_apply).iterate n _).symm.trans
    (congrArg (τ^[n]) he)

/-- The interpolation formula determines the whole series, even among arbitrary series. -/
theorem colemanInterpolation_eq_iff (u : unitNormLimit p R Ω) (f : R⟦X⟧) :
    letI := complete hp
    ((colemanInterpolation p R Ω hp σ hσ u : R⟦X⟧ˣ) : R⟦X⟧) = f ↔
      ∀ n, ev n f = (liftEquiv p R Ω hp σ n)^[n] (u.val n).val := by
  have := complete hp
  refine ⟨?_, fun h ↦ pi_eval_injective_of_prime p R Ω hp (funext fun n ↦ ?_)⟩
  · rintro rfl n
    exact eval_colemanInterpolation p R Ω hp σ hσ u n
  · exact (eval_colemanInterpolation p R Ω hp σ hσ u n).trans (h n).symm

/-- The signed roots interpolate to `1 + X` at odd primes and to `-(1 + X)` at 2. -/
@[simp] theorem colemanInterpolation_signedRoot :
    ((colemanInterpolation p R Ω hp σ hσ (signedRoot p R Ω hp) : R⟦X⟧ˣ) : R⟦X⟧) =
      (-1) ^ (p + 1) * (1 + X) := by
  rw [colemanInterpolation_eq_iff]
  intro n
  rw [coe_signedRoot_apply, iterate_fixed (by simp)]
  simp

end TauCeti.Coleman
