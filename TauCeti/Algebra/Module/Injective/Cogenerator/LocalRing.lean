/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Cogenerator.Basic
public import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Ideal.Quotient.Defs

/-!
# Injective cogenerators over a commutative local ring

Let `R` be a commutative local ring with residue field `κ`, and let `E` be an injective `R`-module
containing a copy of `κ` via an injective linear map `ι : κ →ₗ[R] E`. Because `R` has a unique
maximal ideal `𝔪` and `R ⧸ 𝔪 ≅ κ`, `E` receives a nonzero map from `R ⧸ 𝔪` for every maximal ideal
`𝔪` and therefore satisfies the cogenerator criteria of
`TauCeti/Algebra/Module/Injective/Cogenerator/Basic.lean`, without assuming finite length or an
injective envelope.

## Main results

* `TauCeti.injective_applyₗ_of_injective` and `TauCeti.exists_apply_ne_zero_of_injective`: the
  evaluation map `M → Hom_R(Hom_R(M, E), E)` is injective and `E` separates points for every
  module `M`, so `E` is a cogenerator.
* `TauCeti.isArtinian_of_isNoetherian_linearMap`: applying `TauCeti.dualAnnihilatorOrderEmbedding`,
  a module is Artinian when its `E`-dual is Noetherian over any commuting scalar semiring.
* `TauCeti.annihilator_torsionBySet_of_injective`: the annihilator of `E[J]` is `J` for every
  ideal `J`.
* `TauCeti.faithfulSMul_of_injective`: `R` acts faithfully on `E`.

## References

* The Stacks Project, Section 47.7, Matlis duality, Tag 08Z1.
* W. Bruns, J. Herzog, *Cohen–Macaulay rings*, Section 3.2.
-/

public section

noncomputable section

namespace TauCeti

open IsLocalRing LinearMap

universe u v w

variable {R : Type u} [CommRing R] [IsLocalRing R] {E : Type v} [AddCommGroup E] [Module R E]
  {ι : ResidueField R →ₗ[R] E}

/-- If `E` contains a copy of the residue field, then `R ⧸ 𝔪` has a nonzero linear map to `E` for
the maximal ideal `𝔪`: the hypothesis of the cogenerator test
`TauCeti.injective_applyₗ_of_forall_isMaximal`. -/
theorem nontrivial_quotient_linearMap_of_injective (hι : Function.Injective ι)
    (𝔪 : Ideal R) (h𝔪 : 𝔪.IsMaximal) : Nontrivial (R ⧸ 𝔪 →ₗ[R] E) :=
  ⟨ι ∘ₗ (quotientEquivResidueField h𝔪).toLinearMap, 0, fun h => one_ne_zero <| hι <| by
    simpa using LinearMap.congr_fun h ((quotientEquivResidueField h𝔪).symm 1)⟩

variable [Small.{v} R]

/-- If `E` is injective and contains a copy of the residue field, then `E` is a cogenerator: the
evaluation map `M → Hom_R(Hom_R(M, E), E)` is injective for every module `M`. -/
theorem injective_applyₗ_of_injective [Module.Injective R E] (hι : Function.Injective ι)
    {M : Type w} [AddCommGroup M] [Module R M] :
    Function.Injective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) :=
  injective_applyₗ_of_forall_isMaximal (nontrivial_quotient_linearMap_of_injective hι)

/-- If `E` is injective and contains a copy of the residue field, then `E` separates points: every
nonzero element of a module is detected by a linear map to `E`. -/
theorem exists_apply_ne_zero_of_injective [Module.Injective R E] (hι : Function.Injective ι)
    {M : Type w} [AddCommGroup M] [Module R M] {m : M} (hm : m ≠ 0) :
    ∃ f : M →ₗ[R] E, f m ≠ 0 :=
  exists_apply_ne_zero_of_forall_isMaximal (nontrivial_quotient_linearMap_of_injective hι) hm

/-- A module is Artinian if its dual into an injective module containing the residue field
is Noetherian, even for a commuting scalar action on the dual. -/
theorem isArtinian_of_isNoetherian_linearMap
    (S : Type*) [Semiring S] [Module S E] [SMulCommClass R S E] [Module.Injective R E]
    (hι : Function.Injective ι) {M : Type w} [AddCommGroup M] [Module R M]
    [IsNoetherian S (M →ₗ[R] E)] : IsArtinian R M :=
  isArtinian_of_isNoetherian_linearMap_of_forall_isMaximal
    (nontrivial_quotient_linearMap_of_injective hι) S

/-- If `E` is injective and contains a copy of the residue field, then the elements of `E`
killed by an ideal `J` have annihilator exactly `J`. -/
theorem annihilator_torsionBySet_of_injective [Module.Injective R E]
    (hι : Function.Injective ι) (J : Ideal R) : (Submodule.torsionBySet R E J).annihilator = J := by
  refine le_antisymm (fun r hr => ?_) fun r hr => Submodule.mem_annihilator.mpr fun x hx =>
    (Submodule.mem_torsionBySet_iff _ _).mp hx ⟨r, hr⟩
  -- `E` cogenerates `R ⧸ J`, so the class of `r` is detected by a map `R ⧸ J → E`; that map
  -- sends `1` into `E[J]`, which `r` kills.
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine (injective_iff_map_eq_zero _).mp
    (injective_applyₗ_of_injective (M := R ⧸ J) hι) _ (LinearMap.ext fun f => ?_)
  simpa [TauCeti.map_idealQuotient_mk_eq_smul_map_one f] using
    Submodule.mem_annihilator.mp hr _ (J.quotientLinearMapEquivTorsionBySet E f).prop

/-- If `E` is injective and contains a copy of the residue field, then `R` acts faithfully on
`E`. -/
theorem faithfulSMul_of_injective [Module.Injective R E] (hι : Function.Injective ι) :
    FaithfulSMul R E :=
  Module.annihilator_eq_bot.1 <| eq_bot_iff.2 fun _ hr =>
    (annihilator_torsionBySet_of_injective hι ⊥).le <|
      Submodule.mem_annihilator.2 fun x _ => Module.mem_annihilator.1 hr x

end TauCeti
