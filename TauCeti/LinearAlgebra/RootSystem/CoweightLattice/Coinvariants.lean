/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Automorphism

/-!
# The coinvariants of `P∨ / Q∨`

Let `P` be a root pairing with coweight lattice `P∨` and coroot lattice `Q∨`, and let a monoid `Γ`
act on it by `μ : Γ →* P.Aut`. The automorphisms of `P` act on `P∨ / (P∨ ∩ Q∨)`
(`RootPairing.coweightQuotientHom`), which is `P∨ / Q∨` for a crystallographic pairing. This file
records the resulting representation of `Γ` and the class of a coweight in its coinvariants. For the
coinvariants of a single automorphism `σ` take `Γ = Subgroup.zpowers σ` with its inclusion.

The coinvariants are Mathlib's `Representation.Coinvariants`, so linear maps out of them are
constructed with `Representation.Coinvariants.lift` and compared with
`Representation.Coinvariants.hom_ext`. Over `ℤ`, the analogue for all of `N` in place of `P∨` is
`RootPairing.hodgeSharp`.

## Main definitions

* `RootPairing.coweightQuotientRepresentation`: the representation of `Γ` on `P∨ / (P∨ ∩ Q∨)`.
* `RootPairing.coweightCoinvariantsMk`: the class of an element of `P∨` in the coinvariants of
  `P∨ / (P∨ ∩ Q∨)`.

## Main results

* `RootPairing.ker_coweightCoinvariantsMk`: a coweight has the class zero exactly when it is the sum
  of an element of `Q∨` and of differences `γ z - z` with `z` in `P∨`.
-/

public section

open Representation

namespace RootPairing

variable {ι R M N Γ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Monoid Γ] (P : RootPairing ι R M N) (μ : Γ →* P.Aut)

/-- The representation of `Γ` on `P∨ / (P∨ ∩ Q∨)` induced by an action `μ` of `Γ` on the root
pairing. -/
noncomputable def coweightQuotientRepresentation :
    Representation ℤ Γ (P.coweightLattice ⧸ (P.corootSpan ℤ).comap P.coweightLattice.subtype) :=
  (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp P.coweightQuotientHom).comp μ

/-- An element `γ` of `Γ` acts on `P∨ / (P∨ ∩ Q∨)` as the automorphism `μ γ` does. -/
@[simp]
theorem coweightQuotientRepresentation_apply (γ : Γ)
    (q : P.coweightLattice ⧸ (P.corootSpan ℤ).comap P.coweightLattice.subtype) :
    P.coweightQuotientRepresentation μ γ q = P.coweightQuotientHom (μ γ) q :=
  (rfl)

/-- **The class of a coweight in the coinvariants** of `Γ` on `P∨ / (P∨ ∩ Q∨)`. -/
noncomputable def coweightCoinvariantsMk :
    P.coweightLattice →ₗ[ℤ] Coinvariants (P.coweightQuotientRepresentation μ) :=
  Coinvariants.mk _ ∘ₗ ((P.corootSpan ℤ).comap P.coweightLattice.subtype).mkQ

/-- The class of a coweight in the coinvariants is the coinvariant class of its class modulo
coroots. -/
theorem coweightCoinvariantsMk_apply (x : P.coweightLattice) :
    P.coweightCoinvariantsMk μ x =
      Coinvariants.mk (P.coweightQuotientRepresentation μ) (Submodule.Quotient.mk x) :=
  (rfl)

/-- Every class in the coinvariants is the class of a coweight. -/
theorem coweightCoinvariantsMk_surjective : Function.Surjective (P.coweightCoinvariantsMk μ) :=
  (Coinvariants.mk_surjective _).comp (Submodule.mkQ_surjective _)

/-- The action of `Γ` does not change the class of a coweight in the coinvariants. -/
@[simp]
theorem coweightCoinvariantsMk_coweightEquiv_symm (γ : Γ) (x : P.coweightLattice) :
    P.coweightCoinvariantsMk μ ⟨(μ γ).coweightEquiv.symm x,
        (μ γ).coweightEquiv_symm_apply_mem_coweightLattice x.property⟩ =
      P.coweightCoinvariantsMk μ x := by
  rw [coweightCoinvariantsMk_apply, ← coweightQuotientHom_mk,
    ← coweightQuotientRepresentation_apply, Coinvariants.mk_self_apply,
    coweightCoinvariantsMk_apply]

/-- **The kernel of the class map**: a coweight has the class zero in the coinvariants exactly when
it is the sum of an element of the coroot lattice and of differences `γ z - z` with `z` in the
coweight lattice. -/
theorem ker_coweightCoinvariantsMk :
    LinearMap.ker (P.coweightCoinvariantsMk μ) =
      (P.corootSpan ℤ).comap P.coweightLattice.subtype ⊔
        Submodule.span ℤ (Set.range fun p : Γ × P.coweightLattice ↦
          (⟨(μ p.1).coweightEquiv.symm p.2,
            (μ p.1).coweightEquiv_symm_apply_mem_coweightLattice p.2.property⟩ :
              P.coweightLattice) - p.2) := by
  have hspan : Coinvariants.ker (P.coweightQuotientRepresentation μ) =
      (Submodule.span ℤ (Set.range fun p : Γ × P.coweightLattice ↦
        (⟨(μ p.1).coweightEquiv.symm p.2,
          (μ p.1).coweightEquiv_symm_apply_mem_coweightLattice p.2.property⟩ :
            P.coweightLattice) - p.2)).map
        ((P.corootSpan ℤ).comap P.coweightLattice.subtype).mkQ := by
    rw [Submodule.map_span, ← Set.range_comp, Coinvariants.ker,
      ← (Function.surjective_id.prodMap (Submodule.mkQ_surjective _)).range_comp]
    refine congrArg _ (congrArg _ (funext fun p ↦ ?_))
    simp
  have hker : LinearMap.ker (P.coweightCoinvariantsMk μ) =
      (Coinvariants.ker (P.coweightQuotientRepresentation μ)).comap
        ((P.corootSpan ℤ).comap P.coweightLattice.subtype).mkQ :=
    Submodule.ext fun x ↦ by
      rw [LinearMap.mem_ker, coweightCoinvariantsMk_apply, Coinvariants.mk_eq_zero,
        Submodule.mem_comap, Submodule.mkQ_apply]
  rw [hker, hspan, Submodule.comap_map_eq, Submodule.ker_mkQ, sup_comm]

variable {P} in
/-- The elements of the coroot lattice have the class zero in the coinvariants. -/
theorem coweightCoinvariantsMk_eq_zero_of_mem_corootSpan {x : P.coweightLattice}
    (hx : (x : N) ∈ P.corootSpan ℤ) : P.coweightCoinvariantsMk μ x = 0 := by
  rw [← LinearMap.mem_ker, ker_coweightCoinvariantsMk]
  exact Submodule.mem_sup_left hx

end RootPairing
