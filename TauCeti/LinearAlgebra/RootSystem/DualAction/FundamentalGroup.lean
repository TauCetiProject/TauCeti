/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coinvariants
public import TauCeti.LinearAlgebra.RootSystem.DualAction

/-!
# The action on the algebraic fundamental group of a root datum

Let `P` be an integral root datum with cocharacter lattice `N`, and let `Γ` act on it by
`μ : Γ →* P.Aut`. The coweight representation `P.dualGaloisRepresentation μ` permutes the coroots,
so it induces an action of `Γ` on the **algebraic fundamental group** `N ⧸ ℤΦ^∨`. For the root datum
of a reductive group over a field and `Γ` its absolute Galois group, this is Borovoi's fundamental
group `π₁(G)` with its Galois action.

The Weyl group acts trivially on `N ⧸ ℤΦ^∨`, so this action only depends on `μ` up to the Weyl
group. In particular a reductive group and its quasi-split inner form have the same algebraic
fundamental group with Galois action.

## Main definitions

* `RootPairing.fundamentalGroupRepresentation P μ`: the action of `Γ` on `N ⧸ ℤΦ^∨`.
* `RootPairing.fundamentalGroupMk P μ`: the projection `N → N ⧸ ℤΦ^∨` as an intertwining map.

## Main results

* `RootPairing.fundamentalGroupRepresentation_eq_of_forall_mul_inv_mem`: actions which differ by
  Weyl-group elements induce the same representation.

## References

* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §1.
-/

public section

open Representation

namespace RootPairing

variable {ι M N Γ : Type*} [AddCommGroup M] [AddCommGroup N] [Monoid Γ]

section

variable (P : RootPairing ι ℤ M N) (μ : Γ →* P.Aut)

/-- **The action on the algebraic fundamental group** `N ⧸ ℤΦ^∨` of a root datum induced by an
action `μ` on the root datum. -/
noncomputable def fundamentalGroupRepresentation : Representation ℤ Γ (N ⧸ P.corootSpan ℤ) :=
  (P.corootSubrepresentation (P.dualGaloisRepresentation μ)
    (P.mapsTo_dualGaloisRepresentation_range_coroot μ)).quotient

/-- The action on the algebraic fundamental group is the quotient of the coweight representation by
the coroot subrepresentation. -/
theorem fundamentalGroupRepresentation_eq_quotient :
    P.fundamentalGroupRepresentation μ = (P.corootSubrepresentation (P.dualGaloisRepresentation μ)
      (P.mapsTo_dualGaloisRepresentation_range_coroot μ)).quotient :=
  (rfl)

/-- An element of `Γ` acts on the class of a cocharacter through any representative. -/
@[simp]
theorem fundamentalGroupRepresentation_mk (σ : Γ) (x : N) :
    P.fundamentalGroupRepresentation μ σ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (P.dualGaloisRepresentation μ σ x) := by
  rw [fundamentalGroupRepresentation]
  -- The submodule underlying the coroot subrepresentation is `P.corootSpan ℤ` by definition.
  exact Subrepresentation.quotient_apply_mk _ σ x

/-- The action on the algebraic fundamental group of an action restricted along `f` is the
restricted action. -/
@[simp]
theorem fundamentalGroupRepresentation_comp {Γ' : Type*} [Monoid Γ'] (f : Γ' →* Γ) :
    P.fundamentalGroupRepresentation (μ.comp f) = (P.fundamentalGroupRepresentation μ).comp f :=
  MonoidHom.ext fun σ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, MonoidHom.comp_apply,
      fundamentalGroupRepresentation_mk, dualGaloisRepresentation_comp]

/-- The projection from cocharacters to the algebraic fundamental group, as an intertwining map. -/
noncomputable def fundamentalGroupMk :
    (P.dualGaloisRepresentation μ).IntertwiningMap (P.fundamentalGroupRepresentation μ) :=
  (P.corootSubrepresentation (P.dualGaloisRepresentation μ)
    (P.mapsTo_dualGaloisRepresentation_range_coroot μ)).mkQ

/-- The projection to the algebraic fundamental group is the quotient map on underlying
modules. -/
@[simp]
theorem toLinearMap_fundamentalGroupMk :
    (P.fundamentalGroupMk μ).toLinearMap = (P.corootSpan ℤ).mkQ := by
  rw [fundamentalGroupMk]
  -- The submodule underlying the coroot subrepresentation is `P.corootSpan ℤ` by definition.
  exact Subrepresentation.toLinearMap_mkQ _

/-- The projection to the algebraic fundamental group sends a cocharacter to its class. -/
@[simp]
theorem fundamentalGroupMk_apply (x : N) :
    P.fundamentalGroupMk μ x = Submodule.Quotient.mk x :=
  congr($(P.toLinearMap_fundamentalGroupMk μ) x)

/-- The projection to the algebraic fundamental group is surjective. -/
theorem fundamentalGroupMk_surjective : Function.Surjective (P.fundamentalGroupMk μ) := by
  rw [fundamentalGroupMk]
  exact Subrepresentation.mkQ_surjective _

end

variable {P : RootPairing ι ℤ M N}

/-- **Inner twisting does not change the action on the algebraic fundamental group**: two actions
which differ by Weyl-group elements, such as the Galois actions on the root datum of a reductive
group and of its quasi-split inner form, induce the same representation. -/
theorem fundamentalGroupRepresentation_eq_of_forall_mul_inv_mem {μ ν : Γ →* P.Aut}
    (h : ∀ σ, μ σ * (ν σ)⁻¹ ∈ P.weylGroup) :
    P.fundamentalGroupRepresentation μ = P.fundamentalGroupRepresentation ν := by
  refine MonoidHom.ext fun σ ↦ Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ ?_)
  have hσ : dualGaloisAction μ σ =
      (weylGroupFlipEquiv P ⟨_, h σ⟩ : P.flip.Aut) * dualGaloisAction ν σ := by
    rw [coe_weylGroupFlipEquiv_apply, dualGaloisAction_apply, dualGaloisAction_apply, ← map_mul,
      inv_mul_cancel_right]
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, fundamentalGroupRepresentation_mk]
  rw [dualGaloisRepresentation_apply, hσ, mul_smul, ← Subgroup.smul_def,
    dualGaloisRepresentation_apply]
  -- The coroot span of `P` is the root span of `P.flip` by definition.
  exact weylGroup.mk_rootSpan_smul _ _

end RootPairing
