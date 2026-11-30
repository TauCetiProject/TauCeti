/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Circle.PathLoop
public import TauCeti.AlgebraicTopology.DGLocalSystem.CircleResolution.Coefficients
public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.EssImage
public import TauCeti.Algebra.Homology.DG.Twisted.TwoGenerators

/-!
# DG Morse homology of the circle with coefficients in degree zero

Let `X` be a pseudo-gradient adapted to the height function `circleCos` of the circle
`S¹ = ℝ ⧸ 2πℤ`, with its maximum at `0` and its minimum at `π`, and let `S` be a twisting chain
system on its trajectory spaces, graded with the maximum in index `1` and the minimum in index `0`.
Through a map `θ` from the circle to a space `Y` sending both critical points to `y₀`, the
Barraud–Cornea cocycle of `S` (`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`) has a
single entry `x = m(0, π)`, a `0`-chain of Moore loops at `y₀`. This file computes the DG Morse
complex `𝓕 ⊗ ⟨0, π⟩` when the DG local system `𝓕` is concentrated in degree zero, as the DG local
system of a classical local system or of a covering map is.

The complex is `𝓕 → 𝓕`, `α ↦ α x`, in degrees `-1` and `0`, so its homology is the kernel and the
cokernel of right multiplication by `x`
(`TauCeti.TwistingCocycle.homologyNegOneLinearEquivOfIsConcentratedInDegreeZero`,
`TauCeti.TwistingCocycle.homologyZeroLinearEquivOfIsConcentratedInDegreeZero`). When `S` gives
the two trajectories from the maximum to the minimum opposite coefficients `r` and `-r`, the image
of `x` in the group ring `R[π₁(Y, y₀)]` is `(1 - t) g r`, where `t` is the image under `θ` of the
class of the loop once around the circle and `g` the class of the loop traced by `θ` along the
upper half-circle
(`IsAdaptedPseudoGradient.loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_one_sub_mul`).
A DG local system concentrated in degree zero is acted on through the group ring, so `x` acts as
`α ↦ r g⁻¹ (α - T α)`, where `T` is the action of `t⁻¹`
(`TauCeti.IsAdaptedPseudoGradient.op_barraudCorneaCocycle_m_circleCos_smul`). When `r` is a unit,
`r g⁻¹` is invertible, and, through the grading bridge `C^{-q} = C_q`:

* `H₀(S¹; 𝓕)` is the module of coinvariants `𝓕 ⧸ range (T - 1)`
  (`TauCeti.IsAdaptedPseudoGradient.circleCosHomologyZeroLinearEquiv`);
* `H₁(S¹; 𝓕)` is the module of invariants `ker (T - 1)`
  (`TauCeti.IsAdaptedPseudoGradient.circleCosHomologyNegOneLinearEquiv`);
* all other homology vanishes
  (`TauCeti.TwistingCocycle.isZero_twistedCochainComplex_homology_of_isConcentratedInDegreeZero`).

These are the modules of Brown's twisted complex of the circle
(`TauCeti.loopCellCocycleHomologyZeroIso`, `TauCeti.loopCellCocycleHomologyNegOneIso`), for a
Moore loop of class `t`: on coefficients in degree zero, the DG Morse complex of the height
function and Brown's model compute the same homology.

**The double cover.** Take `Y = ℝ ⧸ ℤ` and the DG local system of the double cover `x ↦ 2 • x`,
the permutation module `R²` on which the generator of `π₁` acts by the swap
(`TauCeti.representation_liftingLocalSystemEquiv_addCircleDoubleCover`). If `θ` carries the loop
once around `S¹` to the generator, as the collapse of the upper half-circle followed by the
rescaling `ℝ ⧸ 2πℤ ≃ₜ ℝ ⧸ ℤ` does (`TauCeti.circleCosArcCollapseUnit`,
`TauCeti.mapOfEq_circleCosArcCollapseUnit_fundamentalGroupHom_circleCosLoop`), the DG Morse
homology is `R` in degrees `0` and `-1`
(`TauCeti.IsAdaptedPseudoGradient.nonempty_circleCos_homology_linearEquiv_addCircleDoubleCover`):
the homology of the total space `S¹` of the cover, as the fibration theorem
`H_*(B; C_*(F)) ≅ H_*(E)` of Barraud, Damian, Humilière and Oancea predicts. With the trivial
action of the loops on `R²` it would be `R²` in both degrees, the homology of `S¹ ⊔ S¹`. The
fibration theorem itself takes the chains on the fibre of the Moore-path replacement as
coefficients; transport identifies these with the DG local system of the covering up to
quasi-isomorphism of DG Morse complexes
(`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom`).

The lemmas in the namespace `TauCeti.IsAdaptedPseudoGradient` are abbreviated below.

## Main definitions

* `TauCeti.circleCosArcCollapseUnit`: the collapse of the upper half-circle, as a map to
  `ℝ ⧸ ℤ`.
* `circleCosHomologyZeroLinearEquiv`, `circleCosHomologyNegOneLinearEquiv`: the DG Morse homology
  of the circle with coefficients concentrated in degree zero is the coinvariants of `T` in degree
  `0` and its invariants in degree `-1`.

## Main results

* `op_barraudCorneaCocycle_m_circleCos_smul`: the entry of the cocycle acts on a DG local system
  concentrated in degree zero as `α ↦ r g⁻¹ (α - T α)`.
* `circleCosHomologyZeroLinearEquiv_homologyπ`, `coe_circleCosHomologyNegOneLinearEquiv_homologyπ`:
  the two equivalences read off the value of a cycle at the minimum, respectively the maximum.
* `TauCeti.mapOfEq_circleCosArcCollapseUnit_fundamentalGroupHom_circleCosLoop`: that collapse
  sends the loop once around the circle to the generator of `π₁(ℝ ⧸ ℤ)`.
* `nonempty_circleCos_homology_linearEquiv_addCircleDoubleCover`: with coefficients in the double
  cover, the DG Morse homology of the circle is `R` in degrees `0` and `-1`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (the fibration
  theorem).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H (homology with
  local coefficients).
-/

public section

universe u w

open CategoryTheory MonoidAlgebra MulOpposite Set
open scoped Manifold Real

namespace TauCeti

local instance morseDGCircleClassicalTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### The collapse onto `ℝ ⧸ ℤ` -/

/-- **The collapse of the upper half-circle onto `ℝ ⧸ ℤ`**: the collapse
`TauCeti.circleCosArcCollapse` of the upper half-circle of `ℝ ⧸ 2πℤ`, followed by the rescaling
homeomorphism `ℝ ⧸ 2πℤ ≃ₜ ℝ ⧸ ℤ`. It sends both critical points of the cosine to `0` and the loop
once around the circle to the generator of `π₁(ℝ ⧸ ℤ)`
(`TauCeti.mapOfEq_circleCosArcCollapseUnit_fundamentalGroupHom_circleCosLoop`). -/
noncomputable def circleCosArcCollapseUnit : C(AddCircle (2 * π), TopCat.of (AddCircle (1 : ℝ))) :=
  (AddCircle.homeomorphAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero :
    C(AddCircle (2 * π), AddCircle (1 : ℝ))).comp circleCosArcCollapse

/-- The collapse onto `ℝ ⧸ ℤ` is at `max 0 (2 (φ - π)) / 2π` at the angle `φ ∈ [0, 2π)`. -/
theorem circleCosArcCollapseUnit_coe {φ : ℝ} (hφ : φ ∈ Ico 0 (2 * π)) :
    circleCosArcCollapseUnit φ = ((max 0 (2 * (φ - π)) / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [circleCosArcCollapseUnit, ContinuousMap.comp_apply, circleCosArcCollapse_coe hφ,
    ContinuousMap.coe_ofClass, AddCircle.homeomorphAddCircle_apply_mk, mul_one, div_eq_mul_inv]

/-- The collapse onto `ℝ ⧸ ℤ` sends both critical points of the cosine to `0`. -/
theorem circleCosArcCollapseUnit_apply_criticalPoints (x : criticalPoints 𝓘(ℝ) circleCos) :
    circleCosArcCollapseUnit x = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [circleCosArcCollapseUnit, ContinuousMap.comp_apply, circleCosArcCollapse_apply_criticalPoints,
    ContinuousMap.coe_ofClass, ← AddCircle.coe_zero, AddCircle.homeomorphAddCircle_apply_mk,
    zero_mul]

/-- **The collapse onto `ℝ ⧸ ℤ` sends the loop once around the circle to the generator** `[t ↦ t]`
of `π₁(ℝ ⧸ ℤ)`, the class of `AddCircle.zsmulLoop 1 0 1`: both have winding number `1`. -/
theorem mapOfEq_circleCosArcCollapseUnit_fundamentalGroupHom_circleCosLoop :
    FundamentalGroup.mapOfEq circleCosArcCollapseUnit
        (circleCosArcCollapseUnit_apply_criticalPoints circleCosMaxCrit)
        (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 1)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine (AddCircle.windingNumberIso _).injective (Multiplicative.toAdd.injective ?_)
  simp only [AddCircle.windingNumberIso_apply, toAdd_ofAdd]
  have hc₀ := circleCosArcCollapse_apply_criticalPoints circleCosMaxCrit
  -- `circleCosArcCollapseUnit` is by definition the rescaling composed with
  -- `circleCosArcCollapse`, and the carrier of `TopCat.of (AddCircle 1)` is `AddCircle 1`, so its
  -- value at the maximum is the rescaled value of the collapse: `h₀` is
  -- `circleCosArcCollapseUnit_apply_criticalPoints` read through this unfolding.
  have h₀ : AddCircle.homeomorphAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero
      (circleCosArcCollapse circleCosMaxCrit) = ((0 : ℝ) : AddCircle (1 : ℝ)) :=
    circleCosArcCollapseUnit_apply_criticalPoints circleCosMaxCrit
  -- The collapse onto `ℝ ⧸ ℤ` is the collapse followed by the rescaling.
  have hcomp := FundamentalGroup.mapOfEq_comp
    (AddCircle.homeomorphAddCircle (2 * π) 1 Real.two_pi_pos.ne' one_ne_zero :
      C(AddCircle (2 * π), AddCircle (1 : ℝ))) circleCosArcCollapse hc₀ (hc₀ ▸ h₀)
    (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop)
  rw [AddCircle.windingNumber_zsmulLoop]
  -- By the same unfolding, `mapOfEq circleCosArcCollapseUnit` is the `mapOfEq` of the composition
  -- that `hcomp` rewrites.
  refine (congrArg AddCircle.windingNumber hcomp.symm).trans ?_
  rw [AddCircle.windingNumber_mapOfEq_homeomorphAddCircle]
  exact (congrArg AddCircle.windingNumber
    (FundamentalGroup.mapOfEq_apply_eq_self_of_homotopicRel hc₀ (Set.mem_singleton _)
      homotopicRel_circleCosArcCollapse _)).trans windingNumber_fundamentalGroupHom_circleCosLoop

namespace IsAdaptedPseudoGradient

variable {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX : IsAdaptedPseudoGradient circleCos X) {ι : Type*} {c : ι → ℝ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c))

section General

variable {Y : TopCat.{u}} {θ : C(AddCircle (2 * π), Y)} {y₀ : Y}
  {R : Type u} [CommRing R] {ind : criticalPoints 𝓘(ℝ) circleCos → ℤ}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)
  (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R) {r : R}
  (hS₁ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c 1) = r)
  (hS₂ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c (-1)) = -r)
  {𝓕 : DGLocalSystem.{w} Y y₀ R} (h𝓕 : 𝓕.IsConcentratedInDegreeZero)

/-! ### The action of the cocycle -/

include hS₁ hS₂ h𝓕 in
/-- **The entry of the Barraud–Cornea cocycle of the cosine acts by `r g⁻¹ (1 - T)`.** On a DG
local system concentrated in degree zero, when `S` gives the two trajectories from the maximum to
the minimum opposite coefficients `r` and `-r`, the entry `x` from the maximum to the minimum acts
as `α ↦ r g⁻¹ (α - t⁻¹ α)`, where `t` is the image under `θ` of the class of the loop once around
the circle and `g` is the class of the loop traced by `θ` along the upper half-circle. -/
theorem op_barraudCorneaCocycle_m_circleCos_smul (α : 𝓕) :
    op ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m circleCosMaxCrit
        circleCosMinCrit) • α =
      r • h𝓕.representation (MooreLoopSpace.fundamentalGroupHom y₀
          (circleCosHalfLoop θ (hθ circleCosMaxCrit) (hθ circleCosMinCrit) 1))⁻¹
        (α - h𝓕.representation (FundamentalGroup.mapOfEq θ (hθ circleCosMaxCrit)
          (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop))⁻¹ α) := by
  have hg (g : FundamentalGroup Y y₀) (β : 𝓕) :
      (h𝓕.groupAlgebraAction (single g r)).unop β =
        r • (h𝓕.groupAlgebraAction (single g 1)).unop β := by
    rw [← mul_one r, ← smul_single', map_smul, unop_smul, LinearMap.smul_apply, mul_one]
  rw [← h𝓕.groupAlgebraAction_loopChainToGroupAlgebra,
    hX.loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_one_sub_mul hdense hθ hc S hS₁
      hS₂]
  simp [DGRightModuleCat.IsConcentratedInDegreeZero.representation_apply, hg, smul_sub]

/-! ### The homology -/

section Homology

variable (hmax : ind circleCosMaxCrit = 1) (hmin : ind circleCosMinCrit = 0) (hr : IsUnit r)

include hS₁ hS₂ hr in
/-- Right multiplication by the entry of the cocycle is `r g⁻¹ ∘ (1 - T)`, where the invertible
factor `r g⁻¹` is the action of `g⁻¹` followed by the scalar `r`. -/
private theorem toLinearMap_op_barraudCorneaCocycle_m_circleCos_eq :
    DistribSMul.toLinearMap R 𝓕 (op ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m
        circleCosMaxCrit circleCosMinCrit)) =
      (((LinearMap.GeneralLinearGroup.generalLinearEquiv R 𝓕 (h𝓕.representation.asGroupHom
          (MooreLoopSpace.fundamentalGroupHom y₀
            (circleCosHalfLoop θ (hθ circleCosMaxCrit) (hθ circleCosMinCrit) 1))⁻¹)).trans
          (LinearEquiv.smulOfUnit hr.unit) : 𝓕 ≃ₗ[R] 𝓕) : 𝓕 →ₗ[R] 𝓕) ∘ₗ
        (1 - h𝓕.representation (FundamentalGroup.mapOfEq θ (hθ circleCosMaxCrit)
          (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop))⁻¹) :=
  LinearMap.ext fun α ↦ by
    rw [DistribSMul.toLinearMap_apply,
      hX.op_barraudCorneaCocycle_m_circleCos_smul hdense hθ hc S hS₁ hS₂ h𝓕]
    simp [LinearEquiv.smulOfUnit, Units.smul_def, Representation.asGroupHom_apply]

/-- **The DG Morse homology of the circle in degree `0` is the module of coinvariants.** Let `S`
give the two trajectories from the maximum to the minimum opposite unit coefficients `r` and `-r`,
and let `𝓕` be a DG local system on `(Y, y₀)` concentrated in degree zero. Then the homology of
degree `0` of the DG Morse complex of the cosine with coefficients in `𝓕` is `𝓕 ⧸ range (T - 1)`,
where `T` is the action of `t⁻¹` and `t` is the image under `θ` of the class of the loop once
around the circle. -/
noncomputable def circleCosHomologyZeroLinearEquiv :
    ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
        𝓕.differential 𝓕.isDGRightModule).homology 0 ≃ₗ[R]
      𝓕 ⧸ LinearMap.range (h𝓕.representation (FundamentalGroup.mapOfEq θ (hθ circleCosMaxCrit)
        (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop))⁻¹ - 1) :=
  (TwistingCocycle.homologyZeroLinearEquivOfIsConcentratedInDegreeZero
      (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S)
      eq_circleCosMaxCrit_or_eq_circleCosMinCrit hmax hmin h𝓕).trans
    (Submodule.Quotient.equiv _ _ ((LinearMap.GeneralLinearGroup.generalLinearEquiv R 𝓕
        (h𝓕.representation.asGroupHom _⁻¹)).trans (LinearEquiv.smulOfUnit hr.unit)).symm
      ((Submodule.map_symm_eq_iff _).2 (by
        rw [hX.toLinearMap_op_barraudCorneaCocycle_m_circleCos_eq hdense hθ hc S hS₁ hS₂ h𝓕 hr,
          LinearMap.range_comp, ← neg_sub, LinearMap.range_neg])))

/-- **The DG Morse homology of the circle in degree `-1` is the module of invariants.** Let `S`
give the two trajectories from the maximum to the minimum opposite unit coefficients `r` and `-r`,
and let `𝓕` be a DG local system on `(Y, y₀)` concentrated in degree zero. Then the homology of
degree `-1` of the DG Morse complex of the cosine with coefficients in `𝓕` is `ker (T - 1)`,
where `T` is the action of `t⁻¹` and `t` is the image under `θ` of the class of the loop once
around the circle. -/
noncomputable def circleCosHomologyNegOneLinearEquiv :
    ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
        𝓕.differential 𝓕.isDGRightModule).homology (-1) ≃ₗ[R]
      LinearMap.ker (h𝓕.representation (FundamentalGroup.mapOfEq θ (hθ circleCosMaxCrit)
        (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop))⁻¹ - 1) :=
  (TwistingCocycle.homologyNegOneLinearEquivOfIsConcentratedInDegreeZero
      (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S)
      eq_circleCosMaxCrit_or_eq_circleCosMinCrit hmax hmin h𝓕).trans
    (LinearEquiv.ofEq _ _ (by
      rw [hX.toLinearMap_op_barraudCorneaCocycle_m_circleCos_eq hdense hθ hc S hS₁ hS₂ h𝓕 hr,
        LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, ← neg_sub,
        LinearMap.ker_neg]))

/-- The equivalence `circleCosHomologyZeroLinearEquiv` sends the class of a cycle to the class of
`r⁻¹ g v`, where `v` is the value of the cycle at the minimum and `g` is the class of the loop
traced by `θ` along the upper half-circle. -/
@[simp]
theorem circleCosHomologyZeroLinearEquiv_homologyπ
    (z : ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
      𝓕.differential 𝓕.isDGRightModule).cycles 0) :
    hX.circleCosHomologyZeroLinearEquiv hdense hθ hc S hS₁ hS₂ h𝓕 hmax hmin hr
        (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
          𝓕.differential 𝓕.isDGRightModule).homologyπ 0 z) =
      Submodule.Quotient.mk ((hr.unit⁻¹ : Rˣ) • h𝓕.representation
        (MooreLoopSpace.fundamentalGroupHom y₀
          (circleCosHalfLoop θ (hθ circleCosMaxCrit) (hθ circleCosMinCrit) 1))
        ((twistedCochainComplexXEquiv
          (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).mem_graded
          (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twisting 𝓕.isDGRightModule 0
          (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
            𝓕.differential 𝓕.isDGRightModule).iCycles 0 z) : _ → 𝓕) circleCosMinCrit)) := by
  rw [circleCosHomologyZeroLinearEquiv, LinearEquiv.trans_apply,
    TwistingCocycle.homologyZeroLinearEquivOfIsConcentratedInDegreeZero_homologyπ,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_coe]
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  simp [LinearEquiv.smulOfUnit, Representation.asGroupHom_apply]

/-- The equivalence `circleCosHomologyNegOneLinearEquiv` sends the class of a cycle to its value at
the maximum. -/
@[simp]
theorem coe_circleCosHomologyNegOneLinearEquiv_homologyπ
    (z : ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
      𝓕.differential 𝓕.isDGRightModule).cycles (-1)) :
    (hX.circleCosHomologyNegOneLinearEquiv hdense hθ hc S hS₁ hS₂ h𝓕 hmax hmin hr
        (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
          𝓕.differential 𝓕.isDGRightModule).homologyπ (-1) z) : 𝓕) =
      (twistedCochainComplexXEquiv
        (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).mem_graded
        (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twisting 𝓕.isDGRightModule (-1)
        (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
          𝓕.differential 𝓕.isDGRightModule).iCycles (-1) z) : _ → 𝓕) circleCosMaxCrit := by
  rw [circleCosHomologyNegOneLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    TwistingCocycle.coe_homologyNegOneLinearEquivOfIsConcentratedInDegreeZero_homologyπ]

end Homology

end General

/-! ### The double cover -/

section DoubleCover

variable {R : Type} [CommRing R] {ind : criticalPoints 𝓘(ℝ) circleCos → ℤ} {r : R}
  {θ : C(AddCircle (2 * π), TopCat.of (AddCircle (1 : ℝ)))}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = ((0 : ℝ) : AddCircle (1 : ℝ)))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)
  (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
  (hS₁ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c 1) = r)
  (hS₂ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c (-1)) = -r)
  (Φ : MooreLiftingFunction (B := TopCat.of (AddCircle (1 : ℝ))) addCircleDoubleCover)

include hS₁ hS₂ in
/-- **The DG Morse homology of the circle with coefficients in its double cover is the homology of
the circle.** Let `θ` send both critical points of the cosine to `0 ∈ ℝ ⧸ ℤ` and carry the class
of the loop once around `S¹ = ℝ ⧸ 2πℤ` to the generator `[t ↦ t]` of `π₁(ℝ ⧸ ℤ)`, and let `S`
give the two trajectories from the maximum (of index `1`) to the minimum (of index `0`) opposite
unit coefficients `r` and `-r`. With coefficients in the DG local system of the double cover
`x ↦ 2 • x` of `ℝ ⧸ ℤ`, which is `R²` with the generator swapping the two coordinates, the DG Morse
complex of the cosine has homology `R` in degrees `0` and `-1`: the coinvariants and the invariants
of the swap. Through the grading bridge `C^{-q} = C_q` this is the homology of the total space `S¹`
of the cover, as the fibration theorem predicts, and not `R²`, the homology of `S¹ ⊔ S¹` that the
trivial action would give. The homology in all other degrees vanishes
(`TauCeti.TwistingCocycle.isZero_twistedCochainComplex_homology_of_isConcentratedInDegreeZero`). -/
theorem nonempty_circleCos_homology_linearEquiv_addCircleDoubleCover
    (hmax : ind circleCosMaxCrit = 1) (hmin : ind circleCosMinCrit = 0) (hr : IsUnit r)
    (ht : FundamentalGroup.mapOfEq θ (hθ circleCosMaxCrit)
        (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 1))) :
    letI := (isCoveringMap_addCircleDoubleCover.isTransitive Φ).mulAction
      ((0 : ℝ) : AddCircle (1 : ℝ))
    letI := (isCoveringMap_addCircleDoubleCover.isTransitive Φ).continuousSMul
      ((0 : ℝ) : AddCircle (1 : ℝ))
    Nonempty (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
          (liftingLocalSystem (R := R) (isCoveringMap_addCircleDoubleCover.isTransitive Φ)
            ((0 : ℝ) : AddCircle (1 : ℝ))).differential
          (liftingLocalSystem (R := R) (isCoveringMap_addCircleDoubleCover.isTransitive Φ)
            ((0 : ℝ) : AddCircle (1 : ℝ))).isDGRightModule).homology 0 ≃ₗ[R] R) ∧
      Nonempty (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
          (liftingLocalSystem (R := R) (isCoveringMap_addCircleDoubleCover.isTransitive Φ)
            ((0 : ℝ) : AddCircle (1 : ℝ))).differential
          (liftingLocalSystem (R := R) (isCoveringMap_addCircleDoubleCover.isTransitive Φ)
            ((0 : ℝ) : AddCircle (1 : ℝ))).isDGRightModule).homology (-1) ≃ₗ[R] R) := by
  set h𝓕 := isCoveringMap_addCircleDoubleCover.isConcentratedInDegreeZero_liftingLocalSystem R Φ
    (B := TopCat.of (AddCircle (1 : ℝ))) ((0 : ℝ) : AddCircle (1 : ℝ))
  -- A Moore loop representing the generator, for which Brown's twisted complex of the circle has
  -- the same homology modules.
  obtain ⟨γ, hγ⟩ := MooreLoopSpace.fundamentalGroupHom_surjective
    (X := TopCat.of (AddCircle (1 : ℝ))) ((0 : ℝ) : AddCircle (1 : ℝ))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 1)))
  obtain ⟨⟨e₀⟩, ⟨e₁⟩⟩ := nonempty_loopCellCocycle_homology_iso_addCircleDoubleCover (R := R) Φ hγ
  have hT : FundamentalGroup.mapOfEq θ (hθ circleCosMaxCrit)
      (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop) =
        MooreLoopSpace.fundamentalGroupHom _ γ := ht.trans hγ.symm
  exact ⟨⟨(hX.circleCosHomologyZeroLinearEquiv hdense hθ hc S hS₁ hS₂ h𝓕 hmax hmin hr).trans <|
      (Submodule.quotEquivOfEq _ _ (by rw [hT])).trans <|
        (loopCellCocycleHomologyZeroIso h𝓕 γ).symm.toLinearEquiv.trans e₀.toLinearEquiv⟩,
    ⟨(hX.circleCosHomologyNegOneLinearEquiv hdense hθ hc S hS₁ hS₂ h𝓕 hmax hmin hr).trans <|
      (LinearEquiv.ofEq _ _ (by rw [hT])).trans <|
        (loopCellCocycleHomologyNegOneIso h𝓕 γ).symm.toLinearEquiv.trans e₁.toLinearEquiv⟩⟩

end DoubleCover

end IsAdaptedPseudoGradient

end TauCeti
