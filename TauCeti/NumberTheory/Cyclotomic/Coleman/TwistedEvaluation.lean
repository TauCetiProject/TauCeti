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
import TauCeti.Topology.Algebra.Ring.Compact
import TauCeti.Topology.Algebra.MulAction.Basic

/-!
# Twisted evaluation and Coleman interpolation

At level `n`, apply the inverse of the coefficient automorphism `σ` a total of
`n` times, either on coefficients or via its root-fixing lift on values. When
`σ` is arithmetic Frobenius, this is the inverse Frobenius twist.
Over a compact topological discrete valuation ring with uniformizer p and a
Frobenius-lifting automorphism `σ`, embed the base in an algebraically closed
Hausdorff field with continuous addition and scalar action. Twisted evaluation
is the inverse of the topological group isomorphism
`colemanInterpolation : unitNormLimit p R Ω ≃ₜ* twistedNormFixedUnits p σ`.
The values at all levels characterize the interpolant by `colemanInterpolation_eq_iff`.
See Coleman, *Division Values in Local Fields*, Theorem 16 and Corollary 17,
and Sharifi, *Iwasawa Theory*, Theorem 5.4.9 and Definition 5.4.12.
-/

public section

open PowerSeries Function
open scoped PowerSeries.WithPiTopology

namespace TauCeti.Coleman

variable (p : ℕ) (R Ω : Type*) [CommRing R] [Field Ω] [Algebra R Ω]
  [IsAlgClosed Ω]

variable [Fact p.Prime] [FaithfulSMul R Ω]
  [IsAdicComplete (Ideal.span {(p : R)}) R] (hp : Prime (p : R)) (σ : R ≃+* R)

local notation "ev" =>
  eval p R Ω (hΩ := @NeZero.of_faithfulSMul R Ω _ _ _ _ _ p (NeZero.mk hp.ne_zero))

section Evaluation

variable [IsIntegrallyClosed R]

/-- Evaluation followed by `n` applications of the inverse of the root-fixing lift of `σ`. -/
noncomputable def twistedEval (hp : Prime (p : R)) (σ : R ≃+* R) (n : ℕ) :
    R⟦X⟧ˣ →* (level p R Ω n)ˣ :=
  haveI : NeZero (p : R) := ⟨hp.ne_zero⟩
  haveI := NeZero.of_faithfulSMul R Ω p
  Units.map (((liftEquiv p R Ω hp σ n).symm ^ n).toRingHom.toMonoidHom.comp
    (eval p R Ω n).toRingHom.toMonoidHom)

include hp

@[simp]
theorem coe_twistedEval (n : ℕ) (u : R⟦X⟧ˣ) :
    (twistedEval p R Ω hp σ n u : level p R Ω n) =
      (liftEquiv p R Ω hp σ n).symm^[n] (ev n u) := by
  simp [twistedEval]

/-- Equivalently, twist the coefficients first. -/
theorem twistedEval_eq_eval_iterate (n : ℕ) (u : R⟦X⟧ˣ) :
    (twistedEval p R Ω hp σ n u : level p R Ω n) =
      ev n ((map σ.symm.toRingHom)^[n] u) := by
  have h : Semiconj (ev n) (map σ.symm.toRingHom) (liftEquiv p R Ω hp σ n).symm :=
    fun f ↦ (liftEquiv_symm_eval p R Ω hp σ n f).symm
  rw [coe_twistedEval]
  exact (h.iterate_right n u).symm

/-- Every unit at a single level is the twisted value of a power series unit. -/
theorem twistedEval_surjective (n : ℕ) : Surjective (twistedEval p R Ω hp σ n) := by
  have : NeZero (p : R) := ⟨hp.ne_zero⟩
  have := NeZero.of_faithfulSMul R Ω p
  have := FaithfulSMul.tower_bot R (level p R Ω n) Ω
  rw [twistedEval, Units.map_comp, MonoidHom.coe_comp]
  refine Surjective.comp (Units.map_bijective ?_).surjective ?_
  · simpa using ((liftEquiv p R Ω hp σ n).symm ^ n).bijective
  · intro u
    obtain ⟨f, hf, h⟩ := exists_polynomial_unit_lift p R Ω n u
    exact ⟨hf.unit, Units.ext (by simpa using h)⟩

/-- Twisting by the level automorphisms preserves separation of arbitrary series units. -/
theorem pi_twistedEval_injective :
    Injective fun u ↦ fun n ↦ twistedEval p R Ω hp σ n u := by
  intro u v h
  refine Units.ext (pi_eval_injective_of_prime p R Ω hp (funext fun n ↦ ?_))
  have he := congrArg Units.val (congrFun h n)
  simp only [coe_twistedEval] at he
  exact ((liftEquiv p R Ω hp σ n).symm.injective.iterate n) he

end Evaluation

include hp

/-- Twisted evaluation intertwines the corrected norm and the arithmetic norm. -/
theorem unitNormTower_twistedEval [IsIntegrallyClosed R] (n : ℕ) (u : R⟦X⟧ˣ) :
    unitNormTower p R Ω n (twistedEval p R Ω hp σ (n + 1) u) =
      twistedEval p R Ω hp σ n (correctedNorm p σ u) := by
  have h : Semiconj (Algebra.norm (level p R Ω n))
      (liftEquiv p R Ω hp σ (n + 1)).symm (liftEquiv p R Ω hp σ n).symm := by
    rw [liftEquiv_symm, liftEquiv_symm]
    exact fun x ↦ (liftEquiv_norm p R Ω hp σ.symm n x).symm
  apply Units.ext
  rw [coe_unitNormTower_apply, coe_twistedEval, h.iterate_right (n + 1) _,
    iterate_succ_apply, ← eval_norm p R Ω hp, liftEquiv_symm_eval, coe_twistedEval,
    coe_correctedNorm]

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [TopologicalSpace Ω] [ContinuousAdd Ω] [T2Space Ω] [ContinuousSMul R Ω]

/-- Twisted evaluation is continuous when the inverse coefficient action is continuous. -/
theorem continuous_twistedEval [IsIntegrallyClosed R] (hc : Continuous σ.symm) (n : ℕ) :
    Continuous (twistedEval p R Ω hp σ n) := by
  have := T2Space.of_faithfulSMul R Ω
  have : NeZero (p : R) := ⟨hp.ne_zero⟩
  have := NeZero.of_faithfulSMul R Ω p
  rw [MonoidHom.continuous_iff_continuous_val]
  simp_rw [coe_twistedEval, liftEquiv_symm]
  exact ((continuous_liftEquiv p R Ω hp σ.symm n hc).iterate n).comp
    ((continuous_eval p R Ω n).comp Units.continuous_val)

variable [IsDomain R] [IsDiscreteValuationRing R]
  (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom)

omit [IsAdicComplete (Ideal.span {(p : R)}) R] in
/-- Coleman interpolation over a compact Hausdorff topological DVR with uniformizer p
and Frobenius-lifting automorphism σ. The base embeds in an algebraically closed
field with a Hausdorff topology, continuous addition and continuous scalar action. -/
noncomputable def colemanInterpolation (hp : Prime (p : R)) (σ : R ≃+* R)
    (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom) :
    unitNormLimit p R Ω ≃ₜ* twistedNormFixedUnits p σ :=
  haveI := T2Space.of_faithfulSMul R Ω
  haveI := IsLocalRing.isAdicComplete_span_singleton_of_compactSpace R hp.not_isUnit
  have hc := σ.symm.continuous_of_isLocalRing
  (unitNormTower p R Ω).colemanInterpolation p σ (twistedEval p R Ω hp σ)
    (unitNormTower_twistedEval p R Ω hp σ) (.of_ne_zero hp.ne_zero) hσ
    hc (continuous_twistedEval p R Ω hp σ hc)
    (fun n ↦ Set.subset_range_of_surjective (twistedEval_surjective p R Ω hp σ n) _)
    ((pi_twistedEval_injective p R Ω hp σ).comp Subtype.val_injective)

include hσ

/-- Inverse interpolation applies the inverse lift of `σ` to the values `n` times. -/
@[simp]
theorem coe_colemanInterpolation_symm (f : twistedNormFixedUnits p σ) (n : ℕ) :
    ((colemanInterpolation p R Ω hp σ hσ).symm f).val n =
      twistedEval p R Ω hp σ n f := by
  have := T2Space.of_faithfulSMul R Ω
  rw [colemanInterpolation]
  apply GroupTower.coe_colemanInterpolation_symm

/-- Twisted evaluation of the interpolant recovers the given unit at each level. -/
@[simp]
theorem twistedEval_colemanInterpolation (u : unitNormLimit p R Ω) (n : ℕ) :
    twistedEval p R Ω hp σ n (colemanInterpolation p R Ω hp σ hσ u) = u.val n := by
  rw [← coe_colemanInterpolation_symm p R Ω hp σ hσ, ContinuousMulEquiv.symm_apply_apply]

/-- At level `n` the series recovers the `n`-fold root-fixing lift of `σ` applied to the unit. -/
@[simp]
theorem eval_colemanInterpolation (u : unitNormLimit p R Ω) (n : ℕ) :
    ev n (colemanInterpolation p R Ω hp σ hσ u : R⟦X⟧ˣ) =
      (liftEquiv p R Ω hp σ n)^[n] (u.val n).val := by
  have he := congrArg Units.val (twistedEval_colemanInterpolation p R Ω hp σ hσ u n)
  rw [coe_twistedEval] at he
  let τ := liftEquiv p R Ω hp σ n
  exact ((show LeftInverse τ τ.symm from τ.apply_symm_apply).iterate n _).symm.trans
    (congrArg (τ^[n]) he)

/-- The interpolation formula determines the whole series, even among arbitrary series. -/
theorem colemanInterpolation_eq_iff (u : unitNormLimit p R Ω) (f : R⟦X⟧) :
    ((colemanInterpolation p R Ω hp σ hσ u : R⟦X⟧ˣ) : R⟦X⟧) = f ↔
      ∀ n, ev n f = (liftEquiv p R Ω hp σ n)^[n] (u.val n).val := by
  refine ⟨?_, fun h ↦ pi_eval_injective_of_prime p R Ω hp (funext fun n ↦ ?_)⟩
  · rintro rfl n
    exact eval_colemanInterpolation p R Ω hp σ hσ u n
  · exact (eval_colemanInterpolation p R Ω hp σ hσ u n).trans (h n).symm

end TauCeti.Coleman
