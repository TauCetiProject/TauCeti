/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Circle.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.EssImage
public import TauCeti.Algebra.Homology.DG.Twisted.TwoGenerators

/-!
# DG Morse homology of the circle with coefficients concentrated in degree zero

Let `X` be a pseudo-gradient adapted to the height function `circleCos` of the circle, with its
maximum at `0` and its minimum at `π`, and let `S` be a twisting chain system on its trajectory
spaces. Through a map `θ` from the circle to a space `Y` sending both critical points to `y₀`, the
Barraud–Cornea cocycle of `S` (`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`) has a
single nonzero entry `x = m(0, π)`, a `0`-chain of Moore loops at `y₀`. This file computes the DG
Morse complex `𝓕 ⊗ ⟨0, π⟩` for a DG local system `𝓕` on `(Y, y₀)` concentrated in degree zero,
such as the DG local system of a covering map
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
* **Boundaries are the image of `t - 1`.** If moreover `g` commutes with `t`, for instance when
  `t` generates `π₁(Y, y₀)`, then `u` is a boundary exactly when its coefficient at the maximum
  vanishes and its coefficient at the minimum lies in the range of `ρ(t) - 1`
  (`TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_circleCos_iff`).

So DG Morse homology `H_*(S¹; 𝓕)` is the module of invariants `ker (ρ(t) - 1)` in the degree of
the maximum and the module of coinvariants `𝓕 ⧸ range (ρ(t) - 1)` in the degree of the minimum,
the classical homology of the circle with local coefficients. The same modules are the homology of
the twisted complex of Brown's cocycle of the circle (`TauCeti.loopCellCocycleHomologyZeroIso`,
`TauCeti.loopCellCocycleHomologyNegOneIso`). The hypothesis that `g` commutes with `t` holds for
instance when `θ` collapses the upper half-circle to `y₀`, so that `g = 1`
(`TauCeti.fundamentalGroupHom_circleCosHalfLoop_one_eq_one`).

This is the computation behind the fibration theorem for a covering of the circle. The DG local
system of the double cover of the circle is `R²`, with the generator of the fundamental group
exchanging the two coordinates
(`TauCeti.representation_liftingLocalSystemEquiv_addCircleDoubleCover`).
For every `𝓕 ≅ R²` on which `t` acts by exchanging the two coordinates, a vector of the complex is
a cycle exactly when the two coordinates of its coefficient at the maximum agree
(`TauCeti.IsAdaptedPseudoGradient.twistedDifferential_circleCos_eq_zero_iff_of_swap`), and a
boundary exactly when its coefficient at the maximum vanishes and the two coordinates of its
coefficient at the minimum sum to zero
(`TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_circleCos_iff_of_swap`). So the
homology is `R` in the degrees of both critical points, that of the total space `S¹` of the double
cover. With the trivial action of `t` instead, as for the trivial double cover `S¹ ⊔ S¹`, the
differential vanishes
(`TauCeti.IsAdaptedPseudoGradient.twistedDifferential_circleCos_eq_zero_of_representation_eq_one`)
and the homology is `𝓕` in both degrees, so the monodromy is visible in DG Morse homology.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `twistedDifferential_circleCos_of_isConcentratedInDegreeZero`: the DG Morse differential of the
  cosine with coefficients concentrated in degree zero.
* `twistedDifferential_circleCos_eq_zero_iff`: its cycles are the vectors whose coefficient at the
  maximum is invariant under `t`.
* `exists_twistedDifferential_eq_circleCos_iff`: its boundaries are the vectors supported at the
  minimum with coefficient in the range of `ρ(t) - 1`.
* `twistedDifferential_circleCos_eq_zero_iff_of_swap`,
  `exists_twistedDifferential_eq_circleCos_iff_of_swap`: the case of `t` exchanging the two
  coordinates of `𝓕 ≅ R²`, as for the double cover.
* `twistedDifferential_circleCos_eq_zero_of_representation_eq_one`: with the trivial action of `t`
  the differential vanishes.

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

namespace IsAdaptedPseudoGradient

variable {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX : IsAdaptedPseudoGradient circleCos X) {ι : Type*} {c : ι → ℝ}
  {Y : TopCat.{u}} {θ : C(AddCircle (2 * π), Y)} {y₀ : Y}
  {R : Type u} [CommRing R] {ind : criticalPoints 𝓘(ℝ) circleCos → ℤ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c))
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
zero are the image of `t - 1`.** When `S` gives the two trajectories from the maximum to the minimum
opposite unit coefficients `r` and `-r`, and the class `g` of the loop traced by `θ` along the upper
half-circle commutes with the image `t` under `θ` of the class of the loop once around the circle,
a vector `u` is a boundary exactly when its coefficient at the maximum vanishes and its coefficient
at the minimum lies in the range of `ρ(t) - 1`. -/
theorem exists_twistedDifferential_eq_circleCos_iff (hgt : Commute g t)
    (u : criticalPoints 𝓘(ℝ) circleCos → 𝓕) :
    (∃ v, twistedDifferential (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m
        𝓕.grading 𝓕.differential v = u) ↔
      u circleCosMaxCrit = 0 ∧
        u circleCosMinCrit ∈ LinearMap.range (h𝓕.representation t - 1) := by
  set ρ := h𝓕.representation
  -- `ρ(g⁻¹)` commutes with `ρ(t)`.
  have hGT (z : 𝓕) : ρ t (ρ g⁻¹ z) = ρ g⁻¹ (ρ t z) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hgt.inv_left.eq]
  simp only [hX.twistedDifferential_circleCos_of_isConcentratedInDegreeZero hdense hθ hc S h𝓕 hind,
    hX.op_smul_barraudCorneaCocycle_m_circleCos hdense hθ hc S h𝓕 hS₁ hS₂]
  refine ⟨?_, fun ⟨hmax, z, hz⟩ ↦ ?_⟩
  · rintro ⟨v, rfl⟩
    refine ⟨Pi.single_eq_of_ne circleCosMaxCrit_ne_circleCosMinCrit _,
      r • ρ g⁻¹ (ρ t⁻¹ (v circleCosMaxCrit)), ?_⟩
    rw [Pi.single_eq_same, LinearMap.sub_apply, one_apply_eq_self, map_smul, hGT,
      ρ.self_inv_apply, map_sub, smul_sub]
  · -- The coefficient `r⁻¹ ρ(t g) z` at the maximum has boundary `(ρ(t) - 1) z` at the minimum.
    refine ⟨Pi.single circleCosMaxCrit (((hr.unit⁻¹ : Rˣ) : R) • ρ t (ρ g z)), funext fun y ↦ ?_⟩
    rcases eq_circleCosMaxCrit_or_eq_circleCosMinCrit y with rfl | rfl
    · rw [Pi.single_eq_of_ne circleCosMaxCrit_ne_circleCosMinCrit, hmax]
    · rw [Pi.single_eq_same, Pi.single_eq_same, ← hz, map_smul, ρ.inv_self_apply, ← smul_sub,
        map_smul, map_sub, ← hGT, ρ.inv_self_apply, smul_smul, IsUnit.mul_val_inv, one_smul,
        LinearMap.sub_apply, one_apply_eq_self]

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
  obtain ⟨⟨a, b⟩, hab⟩ := e.surjective (u circleCosMaxCrit)
  rw [← hab, he, e.symm_apply_apply, e.injective.eq_iff, Prod.mk.injEq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm, h⟩⟩

/-- **With a swap of two basis vectors, the boundaries at the minimum are the vectors of coordinate
sum zero.** Let `t` act on `𝓕 ≅ R²` by exchanging the two coordinates, as for the DG local system
`R[ℤ/2]` of the double cover of the circle. When `S` gives the two trajectories from the maximum to
the minimum opposite unit coefficients and `g` commutes with `t`, a vector of the DG Morse complex
of the cosine is a boundary exactly when its coefficient at the maximum vanishes and the two
coordinates of its coefficient at the minimum sum to zero. So the homology in the degree of the
minimum is `R`, through the sum of the coordinates. -/
theorem exists_twistedDifferential_eq_circleCos_iff_of_swap (hgt : Commute g t)
    (e : (R × R) ≃ₗ[R] 𝓕) (he : ∀ a b, h𝓕.representation t (e (a, b)) = e (b, a))
    (u : criticalPoints 𝓘(ℝ) circleCos → 𝓕) :
    (∃ v, twistedDifferential (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m
        𝓕.grading 𝓕.differential v = u) ↔
      u circleCosMaxCrit = 0 ∧
        (e.symm (u circleCosMinCrit)).1 + (e.symm (u circleCosMinCrit)).2 = 0 := by
  rw [hX.exists_twistedDifferential_eq_circleCos_iff hdense hθ hc S h𝓕 hS₁ hS₂ hind hr hgt]
  refine and_congr_right fun _ ↦ ?_
  obtain ⟨⟨a, b⟩, hab⟩ := e.surjective (u circleCosMinCrit)
  rw [← hab, e.symm_apply_apply]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ⟨e (0, a), ?_⟩⟩
  · obtain ⟨⟨a', b'⟩, rfl⟩ := e.surjective z
    rw [LinearMap.sub_apply, he, one_apply_eq_self, ← map_sub, e.injective.eq_iff,
      Prod.mk_sub_mk, Prod.mk.injEq] at hz
    rw [← hz.1, ← hz.2]
    ring
  · rw [LinearMap.sub_apply, he, one_apply_eq_self, ← map_sub, Prod.mk_sub_mk, sub_zero]
    congr 2
    linear_combination -h

end Action

end IsAdaptedPseudoGradient

end TauCeti
