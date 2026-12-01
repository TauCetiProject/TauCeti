/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
import TauCeti.Topology.Algebra.Group.CharacterAnnihilator
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Conductor ideal of a finite adele

For any number field `K` and finite adele `b ∈ 𝔸_f`, the conductor ideal
`TauCeti.finiteAdeleConductor K b = {v ∈ Ô : ∀ r ∈ Ô, ψ_f(b v r) = 1}` is the largest ideal of the
integral finite adeles `Ô = integralAdeles (𝓞 K) K` on which `v ↦ ψ_f(b v)` is trivial. It is open
in `Ô` (`TauCeti.isOpen_finiteAdeleConductor`) and therefore has finite index in `Ô`
(`TauCeti.cardQuot_finiteAdeleConductor_ne_zero`).

## Main definitions and results

* `TauCeti.finiteAdeleConductor`: the conductor ideal `I(b)` of `b : 𝔸ᶠ[K]` in `Ô`.
* `TauCeti.mem_finiteAdeleConductor_iff`: membership characterization of `finiteAdeleConductor K b`.
* `TauCeti.isOpen_finiteAdeleConductor`: `finiteAdeleConductor K b` is open in `Ô`.
* `TauCeti.cardQuot_finiteAdeleConductor_ne_zero`: `finiteAdeleConductor K b` has nonzero finite
  quotient cardinality `cardQuot`.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/Lib/SiegelWeil/Mass.lean`, generalized here to arbitrary number fields `K`
and arbitrary finite adeles `b : 𝔸ᶠ[K]`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

variable (K : Type*) [Field K] [NumberField K]

/-- The largest ideal of `Ô = integralAdeles (𝓞 K) K` on which `v ↦ ψ_f(b v)` is trivial:
`v ∈ finiteAdeleConductor K b ↔ ∀ r ∈ Ô, ψ_f(b (v r)) = 1`. -/
def finiteAdeleConductor (b : 𝔸ᶠ[K]) : Ideal (integralAdeles (𝓞 K) K) :=
  ((1 : Submodule (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]).characterAnnihilator
    (finiteAdeleAddChar K) (LinearMap.mul 𝔸ᶠ[K] 𝔸ᶠ[K])).comap
    ((LinearMap.mulLeft (integralAdeles (𝓞 K) K) b).comp
      (Algebra.linearMap (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]))

variable {K}

/-- Membership in `finiteAdeleConductor K b`. -/
@[simp]
theorem mem_finiteAdeleConductor_iff {b : 𝔸ᶠ[K]} {v : integralAdeles (𝓞 K) K} :
    v ∈ finiteAdeleConductor K b ↔
      ∀ r : integralAdeles (𝓞 K) K,
        finiteAdeleAddChar K (b * ((v : 𝔸ᶠ[K]) * (r : 𝔸ᶠ[K]))) = 1 := by
  simp only [finiteAdeleConductor, Submodule.mem_comap, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, Algebra.linearMap_apply, Submodule.mem_characterAnnihilator,
    Submodule.mem_one, LinearMap.mul_apply']
  have halg (x : integralAdeles (𝓞 K) K) :
      algebraMap (integralAdeles (𝓞 K) K) 𝔸ᶠ[K] x = (x : 𝔸ᶠ[K]) := rfl
  constructor
  · intro h r
    convert h (r : 𝔸ᶠ[K]) ⟨r, rfl⟩ using 2
    simp only [halg]
    ring
  · rintro h _ ⟨r, rfl⟩
    convert h r using 2
    simp only [halg]
    ring

/-- The conductor ideal `finiteAdeleConductor K b` is open in `Ô`. -/
theorem isOpen_finiteAdeleConductor (b : 𝔸ᶠ[K]) :
    IsOpen (finiteAdeleConductor K b : Set (integralAdeles (𝓞 K) K)) := by
  have h1 : ((1 : Submodule (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]).toAddSubgroup : Set 𝔸ᶠ[K]) =
      (integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]) := by
    ext x
    simp [Submodule.mem_one]
  have hA : IsOpen (((1 : Submodule (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]).characterAnnihilator
      (finiteAdeleAddChar K) (LinearMap.mul 𝔸ᶠ[K] 𝔸ᶠ[K]) : Set 𝔸ᶠ[K])) := by
    rw [Submodule.coe_characterAnnihilator]
    have hA' := AddSubgroup.isOpen_characterAnnihilator
      (U := (1 : Submodule (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]).toAddSubgroup)
      (ψ := finiteAdeleAddChar K) (L := LinearMap.mul 𝔸ᶠ[K] 𝔸ᶠ[K])
      (h1.symm ▸ isCompact_integralAdeles)
      ((continuous_finiteAdeleAddChar.comp continuous_mul).congr fun _ ↦ by simp)
    rwa [AddSubgroup.coe_characterAnnihilator] at hA'
  exact hA.preimage (continuous_const.mul continuous_subtypeVal)

/-- The conductor ideal `finiteAdeleConductor K b` has finite (nonzero) index in `Ô`. -/
theorem cardQuot_finiteAdeleConductor_ne_zero (b : 𝔸ᶠ[K]) :
    (finiteAdeleConductor K b).cardQuot ≠ 0 := by
  have : CompactSpace (integralAdeles (𝓞 K) K) :=
    isCompact_iff_compactSpace.mp isCompact_integralAdeles
  have : Finite (integralAdeles (𝓞 K) K ⧸ finiteAdeleConductor K b) :=
    AddSubgroup.quotient_finite_of_isOpen (finiteAdeleConductor K b).toAddSubgroup
      (isOpen_finiteAdeleConductor b)
  rw [Submodule.cardQuot_apply]
  exact Nat.card_pos.ne'

end TauCeti
