/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup
import TauCeti.Algebra.Bialgebra.Equiv
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# Homomorphisms from a diagonalizable group to a Weil restriction

For a commutative group `X` let `D(X)` be the diagonalizable group with character group `X`. Let
`L / k` be a finite projective extension of commutative rings and let `G₀` be an affine group over
`L` with coordinate ring `H`. A homomorphism `D(X) → Res G₀` over `k` is the same as a homomorphism
`D(X)_L → G₀` over `L`.

If `k` and `L` are fields, then one of them is a closed immersion if and only if the other one is.
Both kernels are diagonalizable. If `Y` is the subgroup of `X` for which the first homomorphism
factors through a closed immersion of `D(Y)`, then the second homomorphism factors through `D(Y)_L`,
and conversely. So each of the two conditions says that `Y = X`. The same argument with submonoids
`Y` proves the statement for affine monoids, that is, for bialgebras `H` and commutative monoids
`X`.

The criterion fails for a finite étale algebra `L` that is not a field: for `L = k × k` and
`G₀ = (𝔾ₘ, 1)` the Weil restriction is `𝔾ₘ`, but `𝔾ₘ` over `L` is not a closed subgroup of `G₀`.

## Main results

In the namespace `TauCeti.Algebra.WeilRestriction`:

* `bijective_monoidAlgebraBaseChange_comp_universalPointBialgHom`: every homomorphism `D(X)_L → G₀`
  comes from exactly one homomorphism `D(X) → Res G₀`.
* `surjective_monoidAlgebraBaseChange_comp_universalPointBialgHom_iff`: a homomorphism
  `D(X) → Res G₀` is a closed immersion if and only if the corresponding homomorphism `D(X)_L → G₀`
  is.

## References

* A. Borel, J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §6.
-/

public section

namespace TauCeti

namespace Algebra.WeilRestriction

section CommRing

variable {k L H X : Type*} [CommRing k] [CommRing L] [Algebra k L] [Module.Finite k L]
  [Module.Projective k L] [CommRing H] [Bialgebra L H] [CommMonoid X]

/-- **Homomorphisms from a diagonalizable group to a Weil restriction.** Every homomorphism
`D(X)_L → G₀` over `L` comes from exactly one homomorphism `D(X) → Res G₀` over `k`. This is the
adjunction `WeilRestriction.bialgHomEquiv` followed by the identification of `L ⊗[k] k[X]` with
`L[X]`. -/
theorem bijective_monoidAlgebraBaseChange_comp_universalPointBialgHom :
    Function.Bijective fun f : WeilRestriction k L H →ₐc[k] MonoidAlgebra k X ↦
      (f.monoidAlgebraBaseChange L).comp (universalPointBialgHom k L H) := by
  convert ((bialgHomEquiv k L H (MonoidAlgebra k X)).trans
    (BialgEquiv.arrowCongr (.refl L H) (MonoidAlgebra.scalarTensorBialgEquiv k L))).bijective
    using 2 with f
  ext x : 1
  have hx : (BialgEquiv.refl L H).symm x = x :=
    (BialgEquiv.refl_apply L H _).symm.trans ((BialgEquiv.refl L H).apply_symm_apply x)
  simp [bialgHomEquiv_apply, BialgHom.monoidAlgebraBaseChange_def, hx]

end CommRing

variable {k L H X : Type*} [Field k] [Field L] [Algebra k L] [Module.Finite k L] [CommRing H]
  [Bialgebra L H] [CommMonoid X]

/-- **Closed diagonalizable subgroups of a Weil restriction.** For a finite extension `L / k` of
fields, a homomorphism `D(X) → Res G₀` over `k` is a closed immersion if and only if the
corresponding homomorphism `D(X)_L → G₀` over `L` is a closed immersion. In terms of coordinate
rings, the morphism `f : k[Res G₀] → k[X]` corresponds to `H → L ⊗[k] k[Res G₀] → L[X]`. -/
theorem surjective_monoidAlgebraBaseChange_comp_universalPointBialgHom_iff
    (f : WeilRestriction k L H →ₐc[k] MonoidAlgebra k X) :
    Function.Surjective ((f.monoidAlgebraBaseChange L).comp (universalPointBialgHom k L H)) ↔
      Function.Surjective f := by
  constructor <;> intro h
  · obtain ⟨Y, f', hf', rfl⟩ := f.exists_submonoid_surjective_mapDomainBialgHom_comp_eq
    rw [BialgHom.monoidAlgebraBaseChange_mapDomainBialgHom_comp, BialgHom.comp_assoc,
      BialgHom.coe_comp] at h
    rw [BialgHom.coe_comp]
    exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k
      (MonoidAlgebra.surjective_of_mapDomainBialgHom_surjective h.of_comp)).comp hf'
  · obtain ⟨Y, g, hg, hgf⟩ := ((f.monoidAlgebraBaseChange L).comp
      (universalPointBialgHom k L H)).exists_submonoid_surjective_mapDomainBialgHom_comp_eq
    obtain ⟨f', rfl⟩ :=
      (bijective_monoidAlgebraBaseChange_comp_universalPointBialgHom (k := k)).surjective g
    rw [← BialgHom.comp_assoc, ← BialgHom.monoidAlgebraBaseChange_mapDomainBialgHom_comp] at hgf
    obtain rfl := bijective_monoidAlgebraBaseChange_comp_universalPointBialgHom.injective hgf
    rw [BialgHom.coe_comp] at h
    rw [BialgHom.monoidAlgebraBaseChange_mapDomainBialgHom_comp, BialgHom.comp_assoc,
      BialgHom.coe_comp]
    exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective L
      (MonoidAlgebra.surjective_of_mapDomainBialgHom_surjective h.of_comp)).comp hg

end Algebra.WeilRestriction

end TauCeti
