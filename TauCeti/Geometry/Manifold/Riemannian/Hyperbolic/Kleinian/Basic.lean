/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.ProperAction
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.FixedPoint
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Kleinian groups and torsion-free Kleinian groups

A *Kleinian group* is a discrete subgroup of `PSL(2, ℂ)`. Through the Möbius action on hyperbolic
three-space `ℍ³ = UpperHalfSpace ℂ`, which is proper, a subgroup of `PSL(2, ℂ)` is discrete exactly
when it acts properly discontinuously on `ℍ³`
(`TauCeti.UpperHalfSpace.properlyDiscontinuousSMul_of_discrete`, and
`Subgroup.properlyDiscontinuousSMul_iff_discreteTopology` in general).

A subgroup `Γ` is a *torsion-free Kleinian group* (`Subgroup.IsTorsionFreeKleinian`) when it acts
on `ℍ³` properly discontinuously and freely; the quotient `Γ \ ℍ³` is then a hyperbolic
three-manifold. This is equivalent to `Γ` being discrete and torsion free
(`Subgroup.isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree`): the stabilizers of a
properly discontinuous action are finite, so freeness follows from torsion-freeness, and
conversely an element of finite order of `PSL(2, ℂ)` fixes a point of `ℍ³`
(`TauCeti.UpperHalfSpace.exists_smul_eq_self_of_isOfFinOrder`), so freeness forces
torsion-freeness. The property passes to subgroups and is invariant under conjugation.

## Main definitions

* `Subgroup.IsTorsionFreeKleinian`: a subgroup of `PSL(2, ℂ)` acting properly discontinuously
  and freely on `ℍ³`.

## Main results

* `TauCeti.UpperHalfSpace.properlyDiscontinuousSMul_of_discrete`: a discrete subgroup of
  `PSL(2, ℂ)` acts properly discontinuously on `ℍ³`.
* `TauCeti.UpperHalfSpace.countable_of_discrete`: a discrete subgroup of `PSL(2, ℂ)` is countable.
* `Subgroup.isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree`: a subgroup of
  `PSL(2, ℂ)` is a torsion-free Kleinian group iff it is discrete and torsion free.
* `Subgroup.IsTorsionFreeKleinian.of_le`, `Subgroup.isTorsionFreeKleinian_conjAct_smul_iff`:
  torsion-free Kleinian groups are closed under subgroups and conjugation.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups Acting on Hyperbolic Space*, Springer (1998),
  Chapter 2, §1 (discrete subgroups of `PSL(2, ℂ)` act properly discontinuously on `ℍ³`) and §2.
* A. F. Beardon, *The Geometry of Discrete Groups*, Springer GTM 91 (1983), §5.3.
* C. Maclachlan, A. W. Reid, *The Arithmetic of Hyperbolic 3-Manifolds*, Springer GTM 219
  (2003), §1.2 (Kleinian groups, and torsion-free Kleinian groups as fundamental groups of
  hyperbolic three-manifolds).
-/

public section

open scoped MatrixGroups Pointwise

namespace TauCeti.UpperHalfSpace

/-- **Kleinian groups act properly discontinuously.** A discrete subgroup of `PSL(2, ℂ)` acts
properly discontinuously on `ℍ³`, since the action of `PSL(2, ℂ)` is proper. -/
instance properlyDiscontinuousSMul_of_discrete (Γ : Subgroup PSL(2, ℂ)) [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ (UpperHalfSpace ℂ) :=
  (Γ.properlyDiscontinuousSMul_iff_discreteTopology).2 ‹_›

/-- A discrete subgroup of `PSL(2, ℂ)` is countable, since it acts properly discontinuously on
the σ-compact space `ℍ³`. -/
instance countable_of_discrete (Γ : Subgroup PSL(2, ℂ)) [DiscreteTopology Γ] : Countable Γ :=
  countable_of_properlyDiscontinuousSMul Γ (T := UpperHalfSpace ℂ)

end TauCeti.UpperHalfSpace

namespace Subgroup

open TauCeti TauCeti.UpperHalfSpace

/-- A subgroup `Γ` of `PSL(2, ℂ)` is a **torsion-free Kleinian group** when it acts on
hyperbolic three-space `ℍ³` properly discontinuously and freely, so that `Γ \ ℍ³` is a hyperbolic
three-manifold. Equivalently, `Γ` is discrete and torsion free
(`Subgroup.isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree`). -/
structure IsTorsionFreeKleinian (Γ : Subgroup PSL(2, ℂ)) : Prop where
  /-- `Γ` acts properly discontinuously on `ℍ³`. -/
  properlyDiscontinuousSMul : ProperlyDiscontinuousSMul Γ (UpperHalfSpace ℂ)
  /-- `Γ` acts freely on `ℍ³`: every stabilizer is trivial. -/
  stabilizer_eq_bot (p : UpperHalfSpace ℂ) : MulAction.stabilizer Γ p = ⊥

variable {Γ Δ : Subgroup PSL(2, ℂ)}

/-- A torsion-free Kleinian group is discrete. -/
theorem IsTorsionFreeKleinian.discreteTopology (hΓ : Γ.IsTorsionFreeKleinian) :
    DiscreteTopology Γ :=
  have := hΓ.properlyDiscontinuousSMul
  (Γ.properlyDiscontinuousSMul_iff_discreteTopology).1 this

/-- A torsion-free Kleinian group is torsion free: an element of finite order fixes a point of
`ℍ³`, so it lies in a stabilizer, which is trivial. -/
theorem IsTorsionFreeKleinian.isMulTorsionFree (hΓ : Γ.IsTorsionFreeKleinian) :
    IsMulTorsionFree Γ := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.2 fun g hg hfin ↦ hg ?_
  obtain ⟨p, hp⟩ := exists_smul_eq_self_of_isOfFinOrder (Submonoid.isOfFinOrder_coe.2 hfin)
  have hmem : g ∈ MulAction.stabilizer Γ p := by
    rwa [MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  rwa [hΓ.stabilizer_eq_bot p, mem_bot] at hmem

/-- **Torsion-free Kleinian groups are the discrete torsion-free subgroups of `PSL(2, ℂ)`.**
A discrete subgroup acts properly discontinuously, so its stabilizers are finite, hence trivial
when it is torsion free; conversely the action of a torsion-free Kleinian group is properly
discontinuous, hence the group is discrete, and free, hence the group is torsion free. -/
theorem isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree :
    Γ.IsTorsionFreeKleinian ↔ DiscreteTopology Γ ∧ IsMulTorsionFree Γ := by
  refine ⟨fun hΓ ↦ ⟨hΓ.discreteTopology, hΓ.isMulTorsionFree⟩, fun ⟨_, _⟩ ↦ ⟨inferInstance, ?_⟩⟩
  intro p
  rw [eq_bot_iff]
  intro g hg
  have hfin : IsOfFinOrder g :=
    Submonoid.isOfFinOrder_coe.2 (isOfFinOrder_of_finite (⟨g, hg⟩ : MulAction.stabilizer Γ p))
  exact mem_bot.2 hfin.eq_one'

/-- **Torsion-free Kleinian groups are closed under subgroups.** -/
theorem IsTorsionFreeKleinian.of_le (hΓ : Γ.IsTorsionFreeKleinian) (h : Δ ≤ Γ) :
    Δ.IsTorsionFreeKleinian := by
  have := hΓ.discreteTopology
  have := hΓ.isMulTorsionFree
  exact isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree.2
    ⟨.of_subset (s := (Γ : Set PSL(2, ℂ))) ‹_› h,
      (inclusion_injective h).isMulTorsionFree (inclusion h)⟩

/-- **Torsion-free Kleinian groups are closed under conjugation**: a conjugate `g Γ g⁻¹` of a
subgroup `Γ ≤ PSL(2, ℂ)` is a torsion-free Kleinian group exactly when `Γ` is. -/
@[simp]
theorem isTorsionFreeKleinian_conjAct_smul_iff (g : PSL(2, ℂ)) :
    (ConjAct.toConjAct g • Γ : Subgroup PSL(2, ℂ)).IsTorsionFreeKleinian ↔
      Γ.IsTorsionFreeKleinian := by
  suffices h : ∀ (Γ : Subgroup PSL(2, ℂ)) (g : PSL(2, ℂ)), Γ.IsTorsionFreeKleinian →
      (ConjAct.toConjAct g • Γ : Subgroup PSL(2, ℂ)).IsTorsionFreeKleinian by
    refine ⟨fun hΓ ↦ ?_, h Γ g⟩
    simpa [smul_smul, ← map_mul] using h _ g⁻¹ hΓ
  intro Γ g hΓ
  have := hΓ.discreteTopology
  have := hΓ.isMulTorsionFree
  exact isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree.2 ⟨inferInstance,
    (equivSMul (ConjAct.toConjAct g) Γ).symm.injective.isMulTorsionFree
      (equivSMul (ConjAct.toConjAct g) Γ).symm.toMonoidHom⟩

end Subgroup
