/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Padic.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ResidueField

/-!
# Continuity of residue-field maps over `Spa(ℚ_p, ℤ_p)`

For any morphism `f : X ⟶ Y` of pre-adic spaces over `Spa(ℚ_p, ℤ_p)` with `X` locally affinoid,
the prime `p` is a unit on `Y` and topologically nilpotent on `X`. Consequently, at every point
`x ∈ X`, the induced map of uncompleted residue fields `k(f(x)) → k(x)` is automatically continuous
for the valuation topologies
(`TauCeti.PreAdicSpace.Hom.continuous_withValMap_residueFieldMap_of_hom_spaPadic`), so it extends
to a continuous ring homomorphism between the completed residue fields.

## Main results

* `TauCeti.PreAdicSpace.Hom.continuous_withValMap_residueFieldMap_of_hom_spaPadic`: automatic
  continuity of uncompleted residue-field maps over `Spa(ℚ_p, ℤ_p)`.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Lecture 10, §10.2, Lemma 10.2.2.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1.
-/

public section

open CategoryTheory Opposite TopologicalSpace

namespace TauCeti.PreAdicSpace

universe u

/-- Applying the global-sections germ map at `x` to `(m : 𝒪_X(X))` yields `(m : 𝒪_{X,x})`.
The ring carrier of `(X.toPresheafedSpace.presheaf.obj (op ⊤)).obj` agrees definitionally with
`X.toRingPresheafedSpace.presheaf.obj (op ⊤)` after unfolding the forgetful functor from
`CompleteSeparatedTopCommRingCat` to `CommRingCat`. -/
private theorem germ_top_natCast (X : PreAdicSpace.{u}) (x : X) (m : ℕ) :
    X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)
      (m : (X.toPresheafedSpace.presheaf.obj (op ⊤)).obj) =
      (m : X.toRingPresheafedSpace.presheaf.stalk x) :=
  map_natCast (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)).hom m

private theorem isUnit_natCast_stalk {X : PreAdicSpace.{u}} {m : ℕ}
    (hm : IsUnit (m : (X.toPresheafedSpace.presheaf.obj (op ⊤)).obj)) (x : X) :
    IsUnit (m : X.toRingPresheafedSpace.presheaf.stalk x) :=
  germ_top_natCast X x m ▸
    hm.map (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)).hom

/-- For any morphism `f : X ⟶ Y` of pre-adic spaces over `Spa(ℚ_p, ℤ_p)` with `X` locally affinoid,
the induced residue-field map `k(f(x)) → k(x)` is continuous for the valuation topologies. -/
theorem Hom.continuous_withValMap_residueFieldMap_of_hom_spaPadic
    {p : ℕ} [Fact p.Prime] {X Y : PreAdicSpace.{0}} (hX : isLocallyAffinoid X)
    (f : X ⟶ Y) (gY : Y ⟶ spaPadic p) (x : X) :
    Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)) := by
  have hpY : IsUnit (p : IsLocalRing.ResidueField
      (Y.toRingPresheafedSpace.presheaf.stalk (f.base x))) := by
    have h1 := isUnit_natCast_stalk (isUnit_natCast_of_hom_spaPadic gY) (f.base x)
    have heq := map_natCast (IsLocalRing.residue
      (Y.toRingPresheafedSpace.presheaf.stalk (f.base x))) p
    exact heq ▸ h1.map (IsLocalRing.residue _)
  have hnil := isTopologicallyNilpotent_residue_germ hX (Opens.mem_top x)
    (isTopologicallyNilpotent_natCast_of_hom_spaPadicInt ((f ≫ gY) ≫ spaPadicToSpaPadicInt p))
  have hresEq : IsLocalRing.residue _
      (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)
        (p : (X.toPresheafedSpace.presheaf.obj (op ⊤)).obj)) =
      f.residueFieldMap x (p : IsLocalRing.ResidueField
        (Y.toRingPresheafedSpace.presheaf.stalk (f.base x))) := by
    rw [germ_top_natCast X x p, map_natCast, map_natCast]
  exact f.continuous_withValMap_residueFieldMap_of_isTopologicallyNilpotent x hpY.ne_zero
    (hresEq ▸ hnil)

end TauCeti.PreAdicSpace
