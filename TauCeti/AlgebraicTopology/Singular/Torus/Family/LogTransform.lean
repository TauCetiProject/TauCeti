/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.LogGauge.FundamentalGroup
public import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# The first homology of the cyclic quotient of a logarithmic transform

Let `Q = X / C_m` be the orbit space of the family `X` of tori with periods `z ↦ P (z ^ m)` over a
disc, under the translation action of the `m`-th roots of unity attached to a period `l ∈ Λ`
(`TauCeti.logTranslationMulAction`). When the action is free, `Q` is the local model of a
logarithmic transform of multiplicity `m`; the results here hold for every `l`. The first integral
homology of `Q` is the lattice

`H₁(Q; ℤ) ≃ P₀ Λ + ℤ · P₀ l / m`

of the central fibre of `Q`, where `P₀ = P 0`. The isomorphism comes from the homotopy equivalence
of `Q` with that fibre, and agrees on the class of a loop with the isomorphism
`TauCeti.logTranslationQuotientFundamentalGroupEquiv` on fundamental groups. Hence the punctured
family `Y* ≃ Q* ⊆ Q` sends the homology class of the loop with period `μ` which winds `k` times
around the puncture to `P₀ μ + k · P₀ l / m`.

Singular chains with integer coefficients are defined on spaces in the lowest universe, so `E` is a
type in `Type`.

## Main declarations

* `TauCeti.logTranslationQuotientFirstHomologyEquiv`: the isomorphism
  `H₁(Q; ℤ) ≃ₗ[ℤ] P₀ Λ + ℤ · P₀ l / m`.
* `TauCeti.logTranslationQuotientFirstHomologyEquiv_apply`,
  `TauCeti.logTranslationQuotientFirstHomologyEquiv_symm_apply`: the isomorphism and its inverse
  through the retraction and the inclusion of the central fibre.
* `TauCeti.logTranslationQuotientFirstHomologyEquiv_loopClass`: its agreement with the
  identification of the fundamental group.
* `TauCeti.logTranslationQuotientFirstHomologyEquiv_singularHomologyMap_torusFamilyPuncturedLoop`:
  the homology classes of the standard loops of the punctured family.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, *Compact Complex Surfaces*, second
  edition, Springer (2004), Chapter V, section *Logarithmic transformations*.
* A. Hatcher, *Algebraic Topology*, Theorem 2A.1 for the Hurewicz isomorphism in degree one.
-/

public section

noncomputable section

open MulAction Complex TauCeti.HurewiczOne
open scoped Real ContinuousMap

namespace TauCeti

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l : Λ)
  [∀ t, DiscreteTopology (LinearMap.range (P t))]
  [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
  (hcont : ∀ l, Continuous fun t ↦ P t l) (hinj : ∀ t, Function.Injective (P t))
  {u₀ : rootsOfUnityBall m r} (hu₀ : (u₀ : ℂ) = 0)

/-- **The first homology of the cyclic quotient is a lattice.** The first integral homology of
`Q = X / C_m` is the lattice `P₀ Λ + ℤ · P₀ l / m` of the multiple fibre, by the homotopy
equivalence `TauCeti.logTranslationQuotientHomotopyEquiv` of `Q` with that fibre. -/
def logTranslationQuotientFirstHomologyEquiv :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ((singularChains ℤ).obj (TopCat.of (orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))))).homology 1 ≃ₗ[ℤ]
      (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
        ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) : Submodule ℤ E) :=
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := logTranslationMulAction P l
  (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
    ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) :
      Submodule ℤ E).toAddSubgroup.firstHomologyEquivOfHomotopyEquiv
    (logTranslationQuotientHomotopyEquiv P l hcont hinj hu₀).symm

/-- `TauCeti.logTranslationQuotientFirstHomologyEquiv` moves a class to the multiple fibre along the
retraction `TauCeti.logTranslationQuotientRetraction`, and applies
`AddSubgroup.orbitRelQuotientFirstHomologyEquiv` there. -/
theorem logTranslationQuotientFirstHomologyEquiv_apply
    (c : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      ((singularChains ℤ).obj (TopCat.of (orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))))).homology 1) :
    logTranslationQuotientFirstHomologyEquiv P l hcont hinj hu₀ c =
      (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
        ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) :
          Submodule ℤ E).toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
        (ContinuousMap.singularHomologyMap ℤ 1
          (logTranslationQuotientRetraction P l hcont hinj u₀) c) := by
  rw [logTranslationQuotientFirstHomologyEquiv,
    ← logTranslationQuotientHomotopyEquiv_toFun P l hcont hinj hu₀]
  -- The homotopy inverse of `e.symm` is the forward map of `e`.
  exact AddSubgroup.firstHomologyEquivOfHomotopyEquiv_apply _ _ c

/-- The inverse of `TauCeti.logTranslationQuotientFirstHomologyEquiv` sends a lattice element to its
class on the multiple fibre, carried to `Q` by the inclusion
`TauCeti.logTranslationQuotientCentralInclusion`. -/
theorem logTranslationQuotientFirstHomologyEquiv_symm_apply
    (a : (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
      ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) : Submodule ℤ E)) :
    (logTranslationQuotientFirstHomologyEquiv P l hcont hinj hu₀).symm a =
      ContinuousMap.singularHomologyMap ℤ 1 (logTranslationQuotientCentralInclusion P l hu₀)
        ((LinearMap.range (powPullbackPeriod m r P u₀) ⊔
          ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) :
            Submodule ℤ E).toAddSubgroup.orbitRelQuotientFirstHomologyEquiv.symm a) := by
  rw [logTranslationQuotientFirstHomologyEquiv,
    ← logTranslationQuotientHomotopyEquiv_invFun P l hcont hinj hu₀]
  -- The forward map of `e.symm` is the homotopy inverse of `e`.
  exact AddSubgroup.firstHomologyEquivOfHomotopyEquiv_symm_apply
    (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
      ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) : Submodule ℤ E).toAddSubgroup _ a

/-- **The homology class of a loop.** The class in `H₁(Q; ℤ)` of a loop at any point `q` of `Q`
and its class in `π₁(Q, q)` correspond to the same element of the lattice of the multiple fibre. So
the formulas for `TauCeti.logTranslationQuotientFundamentalGroupEquiv` on loops, in particular
`TauCeti.logTranslationQuotientFundamentalGroupEquiv_fromPath`, compute homology classes too. -/
theorem logTranslationQuotientFirstHomologyEquiv_loopClass
    {q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))}
    (γ : Path q q) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    logTranslationQuotientFirstHomologyEquiv P l hcont hinj hu₀
        (H₁AddEquivHomology ℤ (TopCat.of (orbitRel.Quotient (rootsOfUnity m ℂ)
          (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))))
          (loopClass ℤ (X := TopCat.of (orbitRel.Quotient (rootsOfUnity m ℂ)
            (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)))) γ)) =
      (logTranslationQuotientFundamentalGroupEquiv P l hcont hinj hu₀ q
        (.fromPath (.mk γ))).toAdd := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  rw [logTranslationQuotientFundamentalGroupEquiv_apply, FundamentalGroup.map_fromPath,
    logTranslationQuotientFirstHomologyEquiv]
  refine (AddSubgroup.firstHomologyEquivOfHomotopyEquiv_apply _ _ _).trans ?_
  rw [ContinuousMap.singularHomologyMap_loopClass, ← hurewiczHomologyAddEquiv_ofMul_of_mk]
  exact AddSubgroup.orbitRelQuotientFirstHomologyEquiv_hurewiczHomologyAddEquiv _ _ _

/-- **The gauge identification on the first homology of the standard loops.** The map induced on
first homology by `Y* ≃ Q* ⊆ Q` sends the class of the standard loop of the punctured family with
period `μ` and winding number `k` to `P₀ μ + k · P₀ l / m`. In particular the class of the meridian
of the original family, `μ = 0` and `k = 1`, goes to `P₀ l / m`. -/
theorem logTranslationQuotientFirstHomologyEquiv_singularHomologyMap_torusFamilyPuncturedLoop
    {t₀ : Metric.ball (0 : ℂ) (r ^ m)} {v₀ : E}
    (hy₀ : letI := periodAddAction P
      ((torusFamilyProjection P (Quotient.mk _ (t₀, v₀)) : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0)
    (μ : Λ) (k : ℤ) :
    letI := periodAddAction P
    (logTranslationQuotientFirstHomologyEquiv P l hcont hinj hu₀
        (ContinuousMap.singularHomologyMap ℤ 1
          (torusFamilyLogGaugeSymmInclusion P l (rootsOfUnityBall.radius_pos u₀).le hcont)
          (H₁AddEquivHomology ℤ
            (TopCat.of {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) //
              ((torusFamilyProjection P y : Metric.ball (0 : ℂ) (r ^ m)) : ℂ) ≠ 0})
            (loopClass ℤ (torusFamilyPuncturedLoop P hy₀ μ (hcont μ) k)))) : E) =
      powPullbackPeriod m r P u₀ μ + k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) := by
  rw [ContinuousMap.singularHomologyMap_loopClass]
  refine (congrArg Subtype.val
    (logTranslationQuotientFirstHomologyEquiv_loopClass P l hcont hinj hu₀ _)).trans ?_
  rw [← logTranslationQuotientFundamentalGroupEquiv_map_torusFamilyPuncturedLoop P l hcont hinj hu₀
    hy₀ μ k, FundamentalGroup.map_fromPath]

end TauCeti
