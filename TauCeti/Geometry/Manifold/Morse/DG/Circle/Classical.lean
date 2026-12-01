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
public import TauCeti.LinearAlgebra.Prod.Swap

/-!
# DG Morse homology of the circle with coefficients concentrated in degree zero

Let `X` be a pseudo-gradient adapted to the height function `circleCos` of the circle
`S¹ = ℝ ⧸ 2πℤ`, with its maximum at `0` and its minimum at `π`, and let `S` be a twisting chain
system on its trajectory spaces. Through a map `θ` from the circle to a space `Y` sending both
critical points to `y₀`, the Barraud–Cornea cocycle of `S`
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`) has a single nonzero entry `x = m(0, π)`,
a `0`-chain of Moore loops at `y₀`. This file computes the DG Morse complex `𝓕 ⊗ ⟨0, π⟩` for a DG
local system `𝓕` on `(Y, y₀)` concentrated in degree zero, such as the DG local system of a
classical local system or of a covering map
(`IsCoveringMap.isConcentratedInDegreeZero_liftingLocalSystem`). Such an `𝓕` is a representation
`ρ` of `π₁(Y, y₀)` (`TauCeti.DGRightModuleCat.IsConcentratedInDegreeZero.representation`), and the
differential of `𝓕` vanishes.

* **The differential.** The twisted differential only has a component from the maximum to the
  minimum, `D(α ⊗ 0) = α · x ⊗ π`
  (`TauCeti.IsAdaptedPseudoGradient.twistedDifferential_circleCos_of_isConcentratedInDegreeZero`).
  When `S` gives the two trajectories from the maximum to the minimum opposite coefficients `r`
  and `-r`, the image of `x` in the group ring is `(1 - t) g r`, where `t` is the image under `θ`
  of the class of the loop once around the circle and `g` the class of the loop traced by `θ`
  along the upper half-circle. So `α · x = r ρ(g⁻¹)(α - ρ(t⁻¹) α)`
  (`TauCeti.IsAdaptedPseudoGradient.op_smul_barraudCorneaCocycle_m_circleCos`).
* **Cycles are invariants.** For a unit `r`, a vector `u` of the complex is a cycle exactly when
  its coefficient at the maximum is fixed by `t`
  (`TauCeti.IsAdaptedPseudoGradient.twistedDifferential_circleCos_eq_zero_iff`).
* **Boundaries are the image of `t - 1`.** For a unit `r`, `u` is a boundary exactly when its
  coefficient at the maximum vanishes and `ρ(g)` sends its coefficient at the minimum into the
  range of `ρ(t) - 1`
  (`TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_circleCos_iff`).
  If moreover `g` commutes with `t`, for instance when `t` generates `π₁(Y, y₀)`, the coefficient
  at the minimum itself lies in that range
  (`TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_circleCos_iff_of_commute`).

So DG Morse homology `H_*(S¹; 𝓕)` is the module of invariants `ker (ρ(t) - 1)` in the degree of
the maximum and, through `ρ(g)`, the module of coinvariants `𝓕 ⧸ range (ρ(t) - 1)` in the degree
of the minimum, the classical homology of the circle with local coefficients. The class `g` is
trivial for instance when `θ` collapses the upper half-circle to `y₀`
(`TauCeti.fundamentalGroupHom_circleCosHalfLoop_one_eq_one`).

**The homology.** When `S` is graded with the maximum in index `1` and the minimum in index `0`,
the complex is `𝓕 → 𝓕`, `α ↦ α x`, in degrees `-1` and `0`, so its homology is the kernel and the
cokernel of right multiplication by `x`
(`TauCeti.TwistingCocycle.homologyNegOneLinearEquivOfIsConcentratedInDegreeZero`,
`TauCeti.TwistingCocycle.homologyZeroLinearEquivOfIsConcentratedInDegreeZero`). When `r` is a
unit, `r g⁻¹` is invertible, and, writing `T` for the action of `t⁻¹`, through the grading bridge
`C^{-q} = C_q`:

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

**The double cover.** This is the computation behind the fibration theorem for a covering of the
circle. The DG local system of the double cover `x ↦ 2 • x` of `ℝ ⧸ ℤ` is the permutation module
`R²`, with the generator of the fundamental group exchanging the two coordinates
(`TauCeti.representation_liftingLocalSystemEquiv_addCircleDoubleCover`). When `t` acts on
`𝓕 ≅ R²` by exchanging the two coordinates and `S` gives the two trajectories from the maximum to
the minimum opposite unit coefficients `r` and `-r`, a vector of the complex is a cycle exactly
when the two coordinates of its coefficient at the maximum agree
(`TauCeti.IsAdaptedPseudoGradient.twistedDifferential_circleCos_eq_zero_iff_of_swap`), and a
boundary exactly when its coefficient at the maximum vanishes and the two coordinates of the image
under `ρ(g)` of its coefficient at the minimum sum to zero
(`TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_circleCos_iff_of_swap`). If `θ`
carries the loop once around `S¹` to the generator, as the collapse of the upper half-circle
followed by the rescaling `ℝ ⧸ 2πℤ ≃ₜ ℝ ⧸ ℤ` does (`TauCeti.circleCosArcCollapseUnit`,
`TauCeti.mapOfEq_circleCosArcCollapseUnit_fundamentalGroupHom_circleCosLoop`), the DG Morse
homology with coefficients in the double cover is `R` in degrees `0` and `-1`
(`TauCeti.IsAdaptedPseudoGradient.nonempty_circleCos_homology_linearEquiv_addCircleDoubleCover`):
the homology of the total space `S¹` of the cover, as the fibration theorem
`H_*(B; C_*(F)) ≅ H_*(E)` of Barraud, Damian, Humilière and Oancea predicts. If instead `t` acts
trivially on `𝓕`, as the generator does on the DG local system `R²` of the trivial double cover
`S¹ ⊔ S¹`, and `S` gives the two trajectories opposite coefficients, the differential vanishes
(`TauCeti.IsAdaptedPseudoGradient.twistedDifferential_circleCos_eq_zero_of_representation_eq_one`)
and the homology is `𝓕` in both degrees, so the monodromy is visible in DG Morse homology. The
fibration theorem itself takes the chains on the fibre of the Moore-path replacement as
coefficients; transport identifies these with the DG local system of the covering up to
quasi-isomorphism of DG Morse complexes
(`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom`).

## Main definitions

* `TauCeti.circleCosArcCollapseUnit`: the collapse of the upper half-circle, as a map to
  `ℝ ⧸ ℤ`.
* `TauCeti.IsAdaptedPseudoGradient.circleCosHomologyZeroLinearEquiv`,
  `TauCeti.IsAdaptedPseudoGradient.circleCosHomologyNegOneLinearEquiv`: the DG Morse homology of
  the circle with coefficients concentrated in degree zero is the coinvariants of `T` in degree
  `0` and its invariants in degree `-1`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `twistedDifferential_circleCos_of_isConcentratedInDegreeZero`: the DG Morse differential of the
  cosine with coefficients concentrated in degree zero.
* `op_smul_barraudCorneaCocycle_m_circleCos`: the entry of the cocycle acts on a DG local system
  concentrated in degree zero as `α ↦ r ρ(g⁻¹)(α - ρ(t⁻¹) α)`.
* `twistedDifferential_circleCos_eq_zero_iff`: its cycles are the vectors whose coefficient at the
  maximum is invariant under `t`.
* `exists_twistedDifferential_eq_circleCos_iff`: its boundaries are the vectors supported at the
  minimum whose coefficient, moved by `ρ(g)`, lies in the range of `ρ(t) - 1`.
* `exists_twistedDifferential_eq_circleCos_iff_of_commute`: when `g` commutes with `t`, the
  boundaries are the vectors supported at the minimum with coefficient in the range of `ρ(t) - 1`.
* `twistedDifferential_circleCos_eq_zero_iff_of_swap`,
  `exists_twistedDifferential_eq_circleCos_iff_of_swap`: the case of `t` exchanging the two
  coordinates of `𝓕 ≅ R²`, as for the double cover, through the invariants and coinvariants of the
  swap (`TauCeti.LinearMap.ker_sub_one_eq_range_of_swap`,
  `TauCeti.LinearMap.range_sub_one_eq_ker_of_swap`).
* `twistedDifferential_circleCos_eq_zero_of_representation_eq_one`: with the trivial action of `t`
  the differential vanishes.
* `circleCosHomologyZeroLinearEquiv_homologyπ`, `coe_circleCosHomologyNegOneLinearEquiv_homologyπ`:
  the two equivalences read off the value of a cycle at the minimum, respectively the maximum.
* `TauCeti.mapOfEq_circleCosArcCollapseUnit_fundamentalGroupHom_circleCosLoop`: the collapse onto
  `ℝ ⧸ ℤ` sends the loop once around the circle to the generator of `π₁(ℝ ⧸ ℤ)`.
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

open Function MonoidAlgebra MulOpposite Set
open scoped Manifold Real

namespace TauCeti

local instance morseDGCircleDegreeZeroTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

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
  (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
  {𝓕 : DGLocalSystem.{w} Y y₀ R} (h𝓕 : 𝓕.IsConcentratedInDegreeZero)

/-! ### The differential -/

section Differential

variable (hind : ind circleCosMinCrit < ind circleCosMaxCrit)
include h𝓕 hind

/-- **The DG Morse differential of the cosine with coefficients concentrated in degree zero.** It
only has a component from the maximum to the minimum: `D u = (u 0 · x) ⊗ π`, where `x` is the entry
of the Barraud–Cornea cocycle from the maximum to the minimum. -/
theorem twistedDifferential_circleCos_of_isConcentratedInDegreeZero
    (u : criticalPoints 𝓘(ℝ) circleCos → 𝓕) :
    twistedDifferential (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m 𝓕.grading
        𝓕.differential u =
      Pi.single circleCosMinCrit
        (op ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m circleCosMaxCrit
          circleCosMinCrit) • u circleCosMaxCrit) := by
  funext y
  rcases eq_circleCosMaxCrit_or_eq_circleCosMinCrit y with rfl | rfl
  · rw [TwistingCocycle.twistedDifferential_apply_left_of_forall_eq_or_eq _
      eq_circleCosMaxCrit_or_eq_circleCosMinCrit _ hind, h𝓕.differential_eq_zero,
      Pi.single_eq_of_ne circleCosMaxCrit_ne_circleCosMinCrit, LinearMap.zero_apply]
  · rw [TwistingCocycle.twistedDifferential_apply_right_of_forall_eq_or_eq _
      eq_circleCosMaxCrit_or_eq_circleCosMinCrit, h𝓕.differential_eq_zero,
      koszulTwist_one_eq_negOnePow_smul (h𝓕.mem_grading_zero _), Pi.single_eq_same]
    simp

end Differential

/-! ### The action of the entry from the maximum to the minimum -/

section Action

variable {r : R}
  (hS₁ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c 1) = r)
  (hS₂ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c (-1)) = -r)

/-- The image under `θ` of the class of the loop once around the circle. -/
local notation "t" => FundamentalGroup.mapOfEq θ (hθ circleCosMaxCrit)
  (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop)

/-- The class of the loop traced by `θ` along the upper half-circle. -/
local notation "g" => MooreLoopSpace.fundamentalGroupHom y₀
  (circleCosHalfLoop θ (hθ circleCosMaxCrit) (hθ circleCosMinCrit) 1)

include h𝓕 hS₁ hS₂

/-- **The entry of the Barraud–Cornea cocycle of the cosine acts by `r ρ(g⁻¹)(1 - ρ(t⁻¹))`** on a
DG local system concentrated in degree zero, when `S` gives the trajectories from the maximum to
the minimum through the upper and the lower half-circle opposite coefficients `r` and `-r`. Here
`ρ` is the representation of the fundamental group on `𝓕`, `t` the image under `θ` of the class of
the loop once around the circle and `g` the class of the loop traced by `θ` along the upper
half-circle. -/
theorem op_smul_barraudCorneaCocycle_m_circleCos (α : 𝓕) :
    op ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m circleCosMaxCrit
        circleCosMinCrit) • α =
      r • h𝓕.representation g⁻¹ (α - h𝓕.representation t⁻¹ α) := by
  rw [← h𝓕.groupAlgebraAction_loopChainToGroupAlgebra,
    hX.loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_one_sub_mul hdense hθ hc S hS₁
      hS₂, ← mul_one r, ← smul_single', map_mul, map_smul, map_sub, map_one]
  simp only [unop_mul, unop_smul, unop_sub, unop_one, mul_apply_eq_comp, LinearMap.smul_apply,
    LinearMap.sub_apply, one_apply_eq_self, h𝓕.representation_apply, inv_inv,
    MonoidAlgebra.of_apply, mul_one]

/-- **With the trivial action, the DG Morse differential of the cosine vanishes.** If `t`, the image
under `θ` of the class of the loop once around the circle, acts trivially on a DG local system
concentrated in degree zero, as on the DG local system `R²` of the trivial double cover
`S¹ ⊔ S¹ → S¹`, and `S` gives the two trajectories from the maximum to the minimum opposite
coefficients, then the DG Morse complex of the cosine has zero differential. So its homology is
`𝓕` in the degrees of both critical points, the homology of the total space `S¹ ⊔ S¹`. -/
theorem twistedDifferential_circleCos_eq_zero_of_representation_eq_one
    (hind : ind circleCosMinCrit < ind circleCosMaxCrit) (h1 : h𝓕.representation t = 1)
    (u : criticalPoints 𝓘(ℝ) circleCos → 𝓕) :
    twistedDifferential (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m 𝓕.grading
        𝓕.differential u = 0 := by
  -- `t⁻¹` acts trivially too.
  have h1' (α : 𝓕) : h𝓕.representation t⁻¹ α = α := by
    simpa only [h1, one_apply_eq_self] using h𝓕.representation.inv_self_apply t α
  rw [hX.twistedDifferential_circleCos_of_isConcentratedInDegreeZero hdense hθ hc S h𝓕 hind,
    hX.op_smul_barraudCorneaCocycle_m_circleCos hdense hθ hc S h𝓕 hS₁ hS₂, h1', sub_self, map_zero,
    smul_zero, Pi.single_zero]

variable (hind : ind circleCosMinCrit < ind circleCosMaxCrit) (hr : IsUnit r)
include hind hr

/-- **The cycles of the DG Morse complex of the cosine with coefficients concentrated in degree
zero are the invariants.** When `S` gives the two trajectories from the maximum to the minimum
opposite unit coefficients `r` and `-r`, a vector `u` is a cycle exactly when its coefficient at the
maximum is fixed by `t`, the image under `θ` of the class of the loop once around the circle. -/
theorem twistedDifferential_circleCos_eq_zero_iff (u : criticalPoints 𝓘(ℝ) circleCos → 𝓕) :
    twistedDifferential (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m 𝓕.grading
        𝓕.differential u = 0 ↔
      h𝓕.representation t (u circleCosMaxCrit) = u circleCosMaxCrit := by
  rw [hX.twistedDifferential_circleCos_of_isConcentratedInDegreeZero hdense hθ hc S h𝓕 hind,
    Pi.single_eq_zero_iff, hX.op_smul_barraudCorneaCocycle_m_circleCos hdense hθ hc S h𝓕 hS₁ hS₂,
    hr.smul_eq_zero, LinearMap.map_eq_zero_iff _
      (LeftInverse.injective (h𝓕.representation.self_inv_apply g)), sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · conv_lhs => rw [h]
    exact h𝓕.representation.self_inv_apply _ _
  · conv_rhs => rw [← h]
    exact (h𝓕.representation.inv_self_apply _ _).symm

/-- **The boundaries of the DG Morse complex of the cosine with coefficients concentrated in degree
zero are the image of `t - 1`, up to `g`.** When `S` gives the two trajectories from the maximum to
the minimum opposite unit coefficients `r` and `-r`, a vector `u` is a boundary exactly when its
coefficient at the maximum vanishes and its coefficient at the minimum, moved by `ρ(g)`, lies in the
range of `ρ(t) - 1`. Here `t` is the image under `θ` of the class of the loop once around the circle
and `g` the class of the loop traced by `θ` along the upper half-circle. -/
theorem exists_twistedDifferential_eq_circleCos_iff (u : criticalPoints 𝓘(ℝ) circleCos → 𝓕) :
    (∃ v, twistedDifferential (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m
        𝓕.grading 𝓕.differential v = u) ↔
      u circleCosMaxCrit = 0 ∧
        h𝓕.representation g (u circleCosMinCrit) ∈ LinearMap.range (h𝓕.representation t - 1) := by
  simp only [hX.twistedDifferential_circleCos_of_isConcentratedInDegreeZero hdense hθ hc S h𝓕 hind,
    hX.op_smul_barraudCorneaCocycle_m_circleCos hdense hθ hc S h𝓕 hS₁ hS₂]
  refine ⟨?_, fun ⟨hmax, z, hz⟩ ↦ ?_⟩
  · -- `ρ(g) (r ρ(g⁻¹) (α - ρ(t⁻¹) α)) = (ρ(t) - 1) (r ρ(t⁻¹) α)`.
    rintro ⟨v, rfl⟩
    refine ⟨Pi.single_eq_of_ne circleCosMaxCrit_ne_circleCosMinCrit _,
      r • h𝓕.representation t⁻¹ (v circleCosMaxCrit), ?_⟩
    simp [smul_sub]
  · -- The coefficient `r⁻¹ ρ(t) z` at the maximum has boundary `ρ(g⁻¹) ((ρ(t) - 1) z)` at the
    -- minimum.
    refine ⟨Pi.single circleCosMaxCrit (((hr.unit⁻¹ : Rˣ) : R) • h𝓕.representation t z),
      funext fun y ↦ ?_⟩
    rcases eq_circleCosMaxCrit_or_eq_circleCosMinCrit y with rfl | rfl
    · rw [Pi.single_eq_of_ne circleCosMaxCrit_ne_circleCosMinCrit, hmax]
    · rw [← h𝓕.representation.inv_self_apply g (u circleCosMinCrit), ← hz]
      simp [← smul_sub, smul_smul]

/-- **The boundaries of the DG Morse complex of the cosine when `g` commutes with `t`.** When `S`
gives the two trajectories from the maximum to the minimum opposite unit coefficients `r` and `-r`,
and the class `g` of the loop traced by `θ` along the upper half-circle commutes with the image `t`
under `θ` of the class of the loop once around the circle, for instance when `g = 1`, a vector `u`
is a boundary exactly when its coefficient at the maximum vanishes and its coefficient at the
minimum lies in the range of `ρ(t) - 1`. -/
theorem exists_twistedDifferential_eq_circleCos_iff_of_commute (hgt : Commute g t)
    (u : criticalPoints 𝓘(ℝ) circleCos → 𝓕) :
    (∃ v, twistedDifferential (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m
        𝓕.grading 𝓕.differential v = u) ↔
      u circleCosMaxCrit = 0 ∧
        u circleCosMinCrit ∈ LinearMap.range (h𝓕.representation t - 1) := by
  set ρ := h𝓕.representation
  rw [hX.exists_twistedDifferential_eq_circleCos_iff hdense hθ hc S h𝓕 hS₁ hS₂ hind hr]
  -- An element commuting with `t` acts by a map commuting with `ρ(t) - 1`.
  have h (k) (hk : Commute k t) (z : 𝓕) : ρ k ((ρ t - 1) z) = (ρ t - 1) (ρ k z) :=
    LinearMap.congr_fun ((hk.map ρ).sub_right (Commute.one_right _)).eq z
  refine and_congr_right fun _ ↦ ⟨fun ⟨z, hz⟩ ↦ ⟨ρ g⁻¹ z, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨ρ g z, ?_⟩⟩
  · rw [← h _ hgt.inv_left, hz, ρ.inv_self_apply]
  · rw [← h _ hgt, hz]

/-! ### The double cover and the trivial double cover -/

/-- **With a swap of two basis vectors, the cycles at the maximum are the diagonal.** Let `t` act
on `𝓕 ≅ R²` by exchanging the two coordinates, as the generator of the fundamental group of the
circle does on the DG local system `R[ℤ/2]` of the double cover
(`TauCeti.representation_liftingLocalSystemEquiv_addCircleDoubleCover`). When `S` gives the two
trajectories from the maximum to the minimum opposite unit coefficients, a vector of the DG Morse
complex of the cosine is a cycle exactly when the two coordinates of its coefficient at the maximum
agree. -/
theorem twistedDifferential_circleCos_eq_zero_iff_of_swap (e : (R × R) ≃ₗ[R] 𝓕)
    (he : ∀ a b, h𝓕.representation t (e (a, b)) = e (b, a))
    (u : criticalPoints 𝓘(ℝ) circleCos → 𝓕) :
    twistedDifferential (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m 𝓕.grading
        𝓕.differential u = 0 ↔
      (e.symm (u circleCosMaxCrit)).1 = (e.symm (u circleCosMaxCrit)).2 := by
  rw [hX.twistedDifferential_circleCos_eq_zero_iff hdense hθ hc S h𝓕 hS₁ hS₂ hind hr]
  obtain ⟨⟨a, b⟩, hu⟩ := e.surjective (u circleCosMaxCrit)
  rw [← hu, e.symm_apply_apply, LinearMap.apply_eq_self_iff_of_swap he]

/-- **With a swap of two basis vectors, the boundaries at the minimum are the vectors of coordinate
sum zero, up to `g`.** Let `t` act on `𝓕 ≅ R²` by exchanging the two coordinates, as for the DG
local system `R[ℤ/2]` of the double cover of the circle. When `S` gives the two trajectories from
the maximum to the minimum opposite unit coefficients, a vector of the DG Morse complex of the
cosine is a boundary exactly when its coefficient at the maximum vanishes and the two coordinates
of its coefficient at the minimum, moved by `ρ(g)`, sum to zero. So the homology in the degree of
the minimum is `R`, through the sum of the coordinates after `ρ(g)`. -/
theorem exists_twistedDifferential_eq_circleCos_iff_of_swap (e : (R × R) ≃ₗ[R] 𝓕)
    (he : ∀ a b, h𝓕.representation t (e (a, b)) = e (b, a))
    (u : criticalPoints 𝓘(ℝ) circleCos → 𝓕) :
    (∃ v, twistedDifferential (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m
        𝓕.grading 𝓕.differential v = u) ↔
      u circleCosMaxCrit = 0 ∧
        (e.symm (h𝓕.representation g (u circleCosMinCrit))).1 +
          (e.symm (h𝓕.representation g (u circleCosMinCrit))).2 = 0 := by
  rw [hX.exists_twistedDifferential_eq_circleCos_iff hdense hθ hc S h𝓕 hS₁ hS₂ hind hr,
    LinearMap.range_sub_one_eq_ker_of_swap he]
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.add_apply,
    LinearMap.fst_apply, LinearMap.snd_apply]

end Action

/-! ### The homology with a unit coefficient -/

section Homology

variable {r : R}
  (hS₁ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c 1) = r)
  (hS₂ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c (-1)) = -r)
  (hmax : ind circleCosMaxCrit = 1) (hmin : ind circleCosMinCrit = 0) (hr : IsUnit r)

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
      hX.op_smul_barraudCorneaCocycle_m_circleCos hdense hθ hc S h𝓕 hS₁ hS₂]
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
        rw [hX.toLinearMap_op_barraudCorneaCocycle_m_circleCos_eq hdense hθ hc S h𝓕 hS₁ hS₂ hr,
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
      rw [hX.toLinearMap_op_barraudCorneaCocycle_m_circleCos_eq hdense hθ hc S h𝓕 hS₁ hS₂ hr,
        LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, ← neg_sub,
        LinearMap.ker_neg]))

/-- The equivalence `circleCosHomologyZeroLinearEquiv` sends the class of a cycle to the class of
`r⁻¹ g v`, where `v` is the value of the cycle at the minimum and `g` is the class of the loop
traced by `θ` along the upper half-circle. -/
@[simp]
theorem circleCosHomologyZeroLinearEquiv_homologyπ
    (z : ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
      𝓕.differential 𝓕.isDGRightModule).cycles 0) :
    hX.circleCosHomologyZeroLinearEquiv hdense hθ hc S h𝓕 hS₁ hS₂ hmax hmin hr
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
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  simp [LinearEquiv.smulOfUnit, Representation.asGroupHom_apply]

/-- The equivalence `circleCosHomologyNegOneLinearEquiv` sends the class of a cycle to its value at
the maximum. -/
@[simp]
theorem coe_circleCosHomologyNegOneLinearEquiv_homologyπ
    (z : ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
      𝓕.differential 𝓕.isDGRightModule).cycles (-1)) :
    (hX.circleCosHomologyNegOneLinearEquiv hdense hθ hc S h𝓕 hS₁ hS₂ hmax hmin hr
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

/-! ### The homology with coefficients in the double cover -/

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
  exact ⟨⟨(hX.circleCosHomologyZeroLinearEquiv hdense hθ hc S h𝓕 hS₁ hS₂ hmax hmin hr).trans <|
      (Submodule.quotEquivOfEq _ _ (by rw [hT])).trans <|
        (loopCellCocycleHomologyZeroIso h𝓕 γ).symm.toLinearEquiv.trans e₀.toLinearEquiv⟩,
    ⟨(hX.circleCosHomologyNegOneLinearEquiv hdense hθ hc S h𝓕 hS₁ hS₂ hmax hmin hr).trans <|
      (LinearEquiv.ofEq _ _ (by rw [hT])).trans <|
        (loopCellCocycleHomologyNegOneIso h𝓕 γ).symm.toLinearEquiv.trans e₁.toLinearEquiv⟩⟩

end DoubleCover

end IsAdaptedPseudoGradient

end TauCeti
