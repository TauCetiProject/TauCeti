/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Kummer.Cohomology
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Kummer.Topology
import all TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Kummer.Cohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Topology

/-!
# The topology of compact Tate Kummer cohomology

The quotient topology on continuous `H¹(G_K, ℤ_p(1))` agrees with the inverse-limit topology
of the discrete finite-level Kummer cohomology groups. Consequently, if the power-class
quotients of `Kˣ` are discrete, the p-adic Kummer equivalence with the multiplicative completion
is a homeomorphism. Over a nonarchimedean local field in which `p` is invertible, the
power-class quotients are finite and discrete, so this compares the profinite topologies.

## References

* K. Rubin, *Euler Systems*, Appendix B, §2, Propositions 2.3 and 2.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopRep Topology Filter

namespace TauCeti

open ContCohomology

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]

private theorem compactTateH1CoeffLimitEquiv_coord (hp : IsUnit (p : K)) (m : ℕ)
    (x : continuousCohomology 1 (compactTateCoefficients p K)) :
    (explicitH1IsoContinuousCohomology _ _).hom ((compactTateH1LimitEquiv p K hp x).val m) =
      ContinuousCohomology.coeffMap (limit.π (kummerCoeffTower p K) (op m)) 1
        (compactTateH1CoeffLimitEquiv p K x) := by
  rw [explicitH1IsoContinuousCohomology_hom_apply, compactTateH1LimitEquiv_apply,
    coeffMap_compactTateH1CoeffLimitEquiv]

private theorem continuous_compactTateH1LimitEquiv (hp : IsUnit (p : K)) :
    Continuous (compactTateH1LimitEquiv p K hp) := by
  refine continuous_induced_rng.2 (continuous_pi fun m ↦ ?_)
  let e := (explicitH1IsoContinuousCohomology (AbsoluteGaloisGroup K)
    (KummerCoeff K (p ^ m))).toContinuousLinearEquiv
  apply e.toHomeomorph.isInducing.continuous_iff.2
  let f := ContinuousCohomology.coeffMap (limit.π (kummerCoeffTower p K) (op m)) 1
  refine (f.hom.continuous.comp (compactTateH1CoeffLimitEquiv p K).continuous).congr fun x ↦ ?_
  exact (compactTateH1CoeffLimitEquiv_coord p K hp m x).symm

private theorem continuous_compactTateH1LimitEquiv_symm (hp : IsUnit (p : K)) :
    Continuous (compactTateH1LimitEquiv p K hp).symm := by
  let e := compactTateH1LimitEquiv p K hp
  let h := compactTateH1CoeffLimitEquiv p K
  apply continuous_of_tendsto_nhds_zero e.symm
  have ht : Tendsto (fun y ↦ h (e.symm y)) (𝓝 0) (𝓝 0) := by
    have hb := ContinuousCohomology.hasBasis_nhds_zero_coeffMap_ker (kummerCoeffTower p K)
      (continuous_kummerCoeffTower_action p K) (kummerCoeffTower_map_surjective hp) 1
    apply hb.tendsto_right_iff.2
    intro m _
    have hm : Continuous (fun y : kummerH1Limit p K ↦ y.val m) :=
      (continuous_apply m).comp continuous_subtypeVal
    filter_upwards [hm.continuousAt.preimage_mem_nhds
        (by exact (isOpen_discrete ({0} : Set (DiscreteH1 _ _))).mem_nhds rfl)] with y hy
    have hcoord := compactTateH1CoeffLimitEquiv_coord p K hp m (e.symm y)
    rw [e.apply_symm_apply, Set.mem_singleton_iff.mp (Set.mem_preimage.mp hy)] at hcoord
    exact hcoord.symm.trans (_root_.map_zero (explicitH1IsoContinuousCohomology _ _).hom.hom)
  have hs := h.symm.continuous.tendsto 0
  rw [_root_.map_zero h.symm] at hs
  exact (hs.comp ht).congr fun y ↦ h.symm_apply_apply (e.symm y)

/-- Continuous cohomology of the compact Tate twist and the limit of the finite-level Kummer
cohomology groups are continuously linearly equivalent. -/
def compactTateH1LimitContinuousLinearEquiv (hp : IsUnit (p : K)) :
    continuousCohomology 1 (compactTateCoefficients p K) ≃L[ℤ_[p]] kummerH1Limit p K where
  toLinearEquiv := compactTateH1LimitEquiv p K hp
  continuous_toFun := continuous_compactTateH1LimitEquiv p K hp
  continuous_invFun := continuous_compactTateH1LimitEquiv_symm p K hp

/-- The continuous comparison has the usual algebraic comparison as its underlying map. -/
@[simp]
theorem compactTateH1LimitContinuousLinearEquiv_toLinearEquiv (hp : IsUnit (p : K)) :
    (compactTateH1LimitContinuousLinearEquiv p K hp).toLinearEquiv =
      compactTateH1LimitEquiv p K hp :=
  (rfl)

/-- The continuous comparison acts by the algebraic comparison. -/
@[simp]
theorem compactTateH1LimitContinuousLinearEquiv_apply (hp : IsUnit (p : K))
    (x : continuousCohomology 1 (compactTateCoefficients p K)) :
    compactTateH1LimitContinuousLinearEquiv p K hp x = compactTateH1LimitEquiv p K hp x :=
  (rfl)

/-- The inverse continuous comparison acts by the inverse algebraic comparison. -/
@[simp]
theorem compactTateH1LimitContinuousLinearEquiv_symm_apply (hp : IsUnit (p : K))
    (y : kummerH1Limit p K) :
    (compactTateH1LimitContinuousLinearEquiv p K hp).symm y =
      (compactTateH1LimitEquiv p K hp).symm y :=
  (rfl)

variable [TopologicalSpace K]
  [∀ m : ℕ, DiscreteTopology (Kˣ ⧸ (powMonoidHom (p ^ m) : Kˣ →* Kˣ).range)]

/-- For discrete power-class quotients, the p-adic Kummer isomorphism identifies the
quotient topology on continuous cohomology with the topology on the multiplicative
completion. -/
def padicKummerCohomologyContinuousLinearEquiv (hp : IsUnit (p : K)) :
    continuousCohomology 1 (compactTateCoefficients p K) ≃L[ℤ_[p]]
      Additive (padicCompletionUnits p K) :=
  (compactTateH1LimitContinuousLinearEquiv p K hp).trans
    (padicKummerContinuousLinearEquiv p K hp).symm

/-- The topological Kummer equivalence has the usual algebraic Kummer map as its
underlying linear equivalence. -/
@[simp]
theorem padicKummerCohomologyContinuousLinearEquiv_toLinearEquiv (hp : IsUnit (p : K)) :
    (padicKummerCohomologyContinuousLinearEquiv p K hp).toLinearEquiv =
      padicKummerCohomologyEquiv p K hp := by
  simp only [padicKummerCohomologyContinuousLinearEquiv, ContinuousLinearEquiv.trans_toLinearEquiv,
    compactTateH1LimitContinuousLinearEquiv_toLinearEquiv, ContinuousLinearEquiv.toLinearEquiv_symm,
    padicKummerContinuousLinearEquiv_toLinearEquiv]
  apply LinearEquiv.ext
  intro x
  apply (padicKummerEquiv p K hp).injective
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, padicKummerEquiv_apply,
    padicKummerMap_padicKummerCohomologyEquiv]

/-- The continuous Kummer equivalence acts by the algebraic Kummer map. -/
@[simp]
theorem padicKummerCohomologyContinuousLinearEquiv_apply (hp : IsUnit (p : K))
    (x : continuousCohomology 1 (compactTateCoefficients p K)) :
    padicKummerCohomologyContinuousLinearEquiv p K hp x = padicKummerCohomologyEquiv p K hp x :=
  congrArg (fun e : _ ≃ₗ[ℤ_[p]] _ ↦ e x)
    (padicKummerCohomologyContinuousLinearEquiv_toLinearEquiv p K hp)

/-- The inverse continuous Kummer equivalence acts by the inverse algebraic Kummer map. -/
@[simp]
theorem padicKummerCohomologyContinuousLinearEquiv_symm_apply (hp : IsUnit (p : K))
    (a : Additive (padicCompletionUnits p K)) :
    (padicKummerCohomologyContinuousLinearEquiv p K hp).symm a =
      (padicKummerCohomologyEquiv p K hp).symm a :=
  congrArg (fun e : _ ≃ₗ[ℤ_[p]] _ ↦ e.symm a)
    (padicKummerCohomologyContinuousLinearEquiv_toLinearEquiv p K hp)

end TauCeti
