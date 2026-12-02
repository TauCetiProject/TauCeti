/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Kummer.Basic
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Topology
import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# The topological limit Kummer comparison

The group `kummerH1Limit p K` carries the subspace topology from the product of the discrete
cohomology groups `DiscreteH1 G_K μ_(p^m)`. When the power-class quotients of `K` are discrete,
the existing limit Kummer isomorphism and its inverse are continuous. In particular this gives
a homeomorphism for every mixed-characteristic nonarchimedean local field, whether its residue
characteristic equals `p` or not. Its target is compact and totally disconnected.

The comparison is packaged as a continuous `ℤ_p`-linear equivalence. Its coordinates are the
finite-level Kummer class maps; its inverse recovers the power classes. This compares inverse
limits of finite-level cohomology groups, without identifying their limit with continuous
cohomology of the compact Tate module.

## References

* K. Rubin, *Euler Systems*, Appendix B, §2, Proposition 2.7.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

variable (p : ℕ) (K : Type*) [Field K]

/-- The intrinsic `ℤ_p`-action on the inverse limit of the discrete Kummer groups is jointly
continuous; each coordinate depends only on the scalar modulo `p^m`. -/
instance kummerH1LimitContinuousSMul [Fact p.Prime] :
    ContinuousSMul ℤ_[p] (kummerH1Limit p K) := by
  refine ⟨Continuous.subtype_mk (continuous_pi fun m ↦ ?_) _⟩
  have hn : Continuous (fun z : ZMod (p ^ m) ×
      DiscreteH1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m)) ↦ z.1.val • z.2) :=
    continuous_of_discreteTopology
  have hc : Continuous fun z : ℤ_[p] × kummerH1Limit p K ↦
      (PadicInt.toZModPow m z.1, z.2.val m) :=
    ((PadicInt.continuous_toZModPow m).comp continuous_fst).prodMk
      ((continuous_apply m).comp (continuous_subtypeVal.comp continuous_snd))
  exact (hn.comp hc).congr fun z ↦ by
    simp only [Function.comp_apply, PadicInt.val_toZModPow_eq_appr]

variable [TopologicalSpace K]

section DiscretePowerClasses

variable [∀ m : ℕ, DiscreteTopology
  (Kˣ ⧸ (powMonoidHom (p ^ m) : Kˣ →* Kˣ).range)]

/-- The limit Kummer map is continuous for the product of the discrete cohomology topologies
when the power-class quotients are discrete. -/
theorem continuous_padicKummerMap (hp : IsUnit (p : K)) :
    Continuous (padicKummerMap p K hp) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro m
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  have hc : Continuous fun y : Additive (padicCompletionUnits p K) ↦ y.toMul.val m :=
    (continuous_apply m).comp (continuous_subtypeVal.comp continuous_toMul)
  filter_upwards [(IsLocallyConstant.iff_continuous _).2 hc |>.eventually_eq x] with y hy
  exact (padicKummerMap_apply_eq_iff hp y x m).2 hy

variable [Fact p.Prime]

omit [∀ m : ℕ, DiscreteTopology
  (Kˣ ⧸ (powMonoidHom (p ^ m) : Kˣ →* Kˣ).range)] in
/-- The inverse limit Kummer isomorphism is continuous: every recovered power-class coordinate
is determined by its discrete cohomology coordinate. -/
theorem continuous_padicKummerEquiv_symm (hp : IsUnit (p : K)) :
    Continuous (padicKummerEquiv p K hp).symm := by
  apply continuous_ofMul.comp
  apply Continuous.subtype_mk
  apply continuous_pi
  intro m
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  have hc : Continuous fun y : kummerH1Limit p K ↦ y.val m :=
    (continuous_apply m).comp continuous_subtypeVal
  filter_upwards [(IsLocallyConstant.iff_continuous _).2 hc |>.eventually_eq x] with y hy
  apply (padicKummerMap_apply_eq_iff hp _ _ m).1
  rw [← padicKummerEquiv_apply, ← padicKummerEquiv_apply]
  simpa only [LinearEquiv.invFun_eq_symm, LinearEquiv.apply_symm_apply] using hy

/-- The limit Kummer isomorphism as a continuous `ℤ_p`-linear equivalence for discrete
power-class quotients. In particular its underlying map is a homeomorphism. -/
def padicKummerContinuousLinearEquiv (hp : IsUnit (p : K)) :
    Additive (padicCompletionUnits p K) ≃L[ℤ_[p]] kummerH1Limit p K where
  toLinearEquiv := padicKummerEquiv p K hp
  continuous_toFun := (continuous_padicKummerMap p K hp).congr
    (fun x ↦ (padicKummerEquiv_apply hp x).symm)
  continuous_invFun := continuous_padicKummerEquiv_symm p K hp

/-- The topological comparison has the existing algebraic limit Kummer isomorphism as its
underlying linear equivalence. -/
@[simp]
theorem padicKummerContinuousLinearEquiv_toLinearEquiv (hp : IsUnit (p : K)) :
    (padicKummerContinuousLinearEquiv p K hp).toLinearEquiv = padicKummerEquiv p K hp :=
  (rfl)

/-- The topological Kummer comparison has the original limit Kummer map as its function. -/
@[simp]
theorem padicKummerContinuousLinearEquiv_apply (hp : IsUnit (p : K))
    (x : Additive (padicCompletionUnits p K)) :
    padicKummerContinuousLinearEquiv p K hp x = padicKummerMap p K hp x :=
  padicKummerEquiv_apply hp x

/-- The inverse topological Kummer comparison is the inverse algebraic Kummer isomorphism. -/
theorem padicKummerContinuousLinearEquiv_symm_apply (hp : IsUnit (p : K))
    (y : kummerH1Limit p K) :
    (padicKummerContinuousLinearEquiv p K hp).symm y = (padicKummerEquiv p K hp).symm y :=
  (rfl)

end DiscretePowerClasses

section LocalField

variable [Fact p.Prime]

variable [ValuativeRel K] [IsNonarchimedeanLocalField K] [CharZero K]

/-- The inverse limit of the local Kummer cohomology groups is compact for the product of
finite discrete cohomology topologies. -/
instance kummerH1LimitCompactSpace : CompactSpace (kummerH1Limit p K) := by
  have hp : IsUnit (p : K) := isUnit_iff_ne_zero.2
    (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  exact Function.Surjective.compactSpace (continuous_padicKummerMap p K hp)
    (padicKummerMap_surjective hp)

end LocalField

end TauCeti
