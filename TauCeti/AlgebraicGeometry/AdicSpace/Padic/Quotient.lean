/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Padic.ResidueField
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Plus.Quotient

import TauCeti.Data.Nat.Cast.IsUnit

/-!
# Integral structure sheaves modulo `p^n` over `Spa(ℚ_p, ℤ_p)`

For a homeomorphism `f : X ⟶ Y` of locally affinoid pre-adic spaces over `Spa(ℚ_p, ℤ_p)` inducing
surjective (hence bijective, valuation-subring-preserving) maps of completed residue fields
`K(f(x)) →+* K(x)` at every point `x ∈ X`, the prime `p` is invertible on `Y` and continuity of
the uncompleted residue-field maps follows automatically from
`TauCeti.PreAdicSpace.Hom.continuous_withValMap_residueFieldMap_of_hom_spaPadic`. Specializing
`TauCeti.PreAdicSpace.Hom.isIso_plusQuotientNatSheafMap` yields the isomorphism
`𝒪_Y⁺ / p^n ⟶ f_* (𝒪_X⁺ / p^n)` for every `n : ℕ`.

## Main results

* `TauCeti.PreAdicSpace.Hom.isIso_plusQuotientNatSheafMap_pow_of_hom_spaPadic`: for a
  homeomorphism `f : X ⟶ Y` of locally affinoid pre-adic spaces over `Spa(ℚ_p, ℤ_p)` inducing
  isomorphisms of completed residue fields, `𝒪_Y⁺ / p^n ⟶ f_* (𝒪_X⁺ / p^n)` is an isomorphism for
  every `n : ℕ`.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Lecture 10, §10.2, Lemma 10.2.2.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1.
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti.PreAdicSpace

/-- **Integral structure sheaves modulo `p^n` along a residue-preserving homeomorphism**
(Scholze–Weinstein, Lemma 10.2.2). Let `f : X ⟶ Y` be a morphism of locally affinoid pre-adic
spaces over `Spa(ℚ_p, ℤ_p)` that is a homeomorphism and induces, for every `x ∈ X`, a surjective
(hence bijective, valuation-subring-preserving) map of completed residue fields
`K(f(x)) →+* K(x)`. Then for every `n : ℕ`, the canonical map `𝒪_Y⁺ / p^n ⟶ f_* (𝒪_X⁺ / p^n)` is
an isomorphism of sheaves. -/
theorem Hom.isIso_plusQuotientNatSheafMap_pow_of_hom_spaPadic
    {p : ℕ} [Fact p.Prime] {X Y : PreAdicSpace.{0}}
    (hX : isLocallyAffinoid X) (hY : isLocallyAffinoid Y)
    (f : X ⟶ Y) (gY : Y ⟶ spaPadic p) (hf : IsHomeomorph f.base)
    (hsurj : ∀ x : X, Function.Surjective
      (f.completedResidueFieldMap x
        (f.continuous_withValMap_residueFieldMap_of_hom_spaPadic hX gY x)))
    (n : ℕ) :
    IsIso (f.plusQuotientNatSheafMap (p ^ n)) :=
  f.isIso_plusQuotientNatSheafMap hX hY hf (p ^ n)
    (fun x ↦
      (isUnit_natCast_stalk (isUnit_natCast_of_hom_spaPadic gY)
        (Opens.mem_top (f.base x))).natCast_pow n)
    (f.continuous_withValMap_residueFieldMap_of_hom_spaPadic hX gY)
    hsurj

end TauCeti.PreAdicSpace
