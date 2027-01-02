/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RepresentationTheory.Coinvariants
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.RepresentationTheory.Coinvariants

/-!
# Coinvariants of representations of Galois groups

Let `k ⊆ K ⊆ L` and `k ⊆ M ⊆ L` be field extensions with `M / k` normal. The group `Gal(L/K)` acts
on a representation `V` of `Gal(M/k)` through the restriction `Gal(L/K) → Gal(M/k)`.

## Main results

* `Representation.apply_restrictNormalHom_mem_coinvariantsKer`: an automorphism of `L / k` that
  extends one of `K / k` preserves the coinvariant kernel of `Gal(L/K)` on `V`.
-/

public section

namespace Representation

/-- **Coinvariants and extensions of field automorphisms.** Let `ρ` be a representation of
`Gal(M/k)`, for instance the one on the cocharacters of a torus, and let `Gal(L/K)` act on it by
restriction to `M`. If `φ` extends an automorphism of `K`, it normalizes `Gal(L/K)`, so its action
on `V` preserves the coinvariant kernel of `Gal(L/K)`. This makes the action of `φ` on the
coinvariants `V_{Gal(L/K)}` well defined. -/
theorem apply_restrictNormalHom_mem_coinvariantsKer {R V k K M L : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Field k] [Field K] [Field M] [Field L] [Algebra k K]
    [Algebra k M] [Algebra k L] [Algebra K L] [Algebra M L] [IsScalarTower k K L]
    [IsScalarTower k M L] [Normal k M] (ρ : Representation R (M ≃ₐ[k] M) V) {σ : K ≃ₐ[k] K}
    {φ : L ≃ₐ[k] L} (hφ : ∀ x, φ (algebraMap K L x) = algebraMap K L (σ x)) {v : V}
    (hv : v ∈ Coinvariants.ker
      (ρ.comp (IntermediateField.restrictRestrictAlgEquivMapHom k M K L))) :
    ρ (AlgEquiv.restrictNormalHom M φ) v ∈
      Coinvariants.ker (ρ.comp (IntermediateField.restrictRestrictAlgEquivMapHom k M K L)) :=
  coinvariantsKer_map_le _
    (ρ' := ρ.comp (IntermediateField.restrictRestrictAlgEquivMapHom k M K L))
    (RingEquiv.algAutCongr σ.toRingEquiv φ.toRingEquiv hφ)
    (ρ (AlgEquiv.restrictNormalHom M φ)) (fun γ v ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← mul_apply_eq_comp, ← map_mul,
        IntermediateField.restrictNormalHom_mul_restrictRestrictAlgEquivMapHom hφ, map_mul,
        mul_apply_eq_comp])
    (Submodule.mem_map_of_mem hv)

end Representation
