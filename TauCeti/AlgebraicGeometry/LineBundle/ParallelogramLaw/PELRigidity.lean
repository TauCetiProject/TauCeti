/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw.PELData
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# Homomorphisms that respect the pairings of classes with the class laws

Let `D` be PEL data over a CM field `E`, and let `G` and `G'` be commutative group schemes over `S`
with actions of `𝓞_E` and line bundle classes `c` and `c'` that have the class laws for `D`. A class
with the class laws is determined, up to its pull-back along the unit section, by its pairing. So a
homomorphism `f : G ⟶ G'` that commutes with `β` and carries the pairing of `c` to that of `c'`
pulls `c'` back to `c`, when the Picard group of `S` is trivial, for instance over a local ring.

If `c` and `c'` are the classes of line bundles with theta structures over a local ring and `f`
respects the points of the theta structures, the rigidity of theta structures shows that `f` matches
the coordinates up to a unit.

## Main results

* `TauCeti.PELData.HasClassLaws.eq_pullback_of_pairing_eq`: a homomorphism that commutes with `β`
  and respects the pairings pulls `c'` back to `c`.
* `TauCeti.PELData.HasClassLaws.exists_pullback_iso_of_pairing_eq`: over a local ring, such a
  homomorphism between theta structures matches the coordinates up to a unit.

## References

* Adapted from `New.ThetaObject.HasSpanningCoords.eq_and_comp_toFamily_eq_of_hom` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
  stated there for two objects of a theta family.
-/

public section

open CategoryTheory MonoidalCategory MonObj NumberField AlgebraicGeometry

open scoped CategoryTheory.MonObj

namespace TauCeti.PELData.HasClassLaws

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

universe u v w

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type v} [Fintype n] {D : PELData E Φ φ₀ n}

/-- **The pairing determines a class with the class laws.** Let `c` and `c'` have the class laws for
`D` on commutative group schemes `G` and `G'` over a base with trivial Picard group. A homomorphism
`f : G ⟶ G'` that commutes with `β` and carries the pairing of `c` to the pairing of `c'` pulls `c'`
back to `c`. -/
theorem eq_pullback_of_pairing_eq {S : Scheme.{w}}
    [Subsingleton (LineBundleClass S)] {G G' : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj G']
    [IsCommMonObj G'] {ρ : 𝓞 E →+* End (CommGrp.mk G)} {ρ' : 𝓞 E →+* End (CommGrp.mk G')}
    {c : LineBundleClass G.left} {c' : LineBundleClass G'.left} (h : D.HasClassLaws ρ c)
    (h' : D.HasClassLaws ρ' c') (f : G ⟶ G')
    (hf : (ρ D.beta).asHom.hom.hom.hom ≫ f = f ≫ (ρ' D.beta).asHom.hom.hom.hom)
    (hpair : ∀ ⦃T : Over S⦄ (x y : T ⟶ G), pairing c x y = pairing c' (x ≫ f) (y ≫ f)) :
    c = pullback f.left c' := by
  have hc := h.pullback_eq (𝟙 G)
  have hc' := h'.pullback_eq f
  rw [Over.id_left, pullback_id, Category.id_comp, hpair, Category.id_comp, hf] at hc
  -- the pull-backs along the unit points come from the base, whose Picard group is trivial
  rw [hc, hc', pullback_one_point (Subsingleton.elim (α := LineBundleClass S) _ _),
    pullback_one_point (Subsingleton.elim (α := LineBundleClass S) _ _)]

/-- **Rigidity for homomorphisms that respect the pairings.** Let `X` on `L` over `G` and `X'` on
`L'` over `G'` be theta structures over a local ring `R` for the same group `H` of odd order and the
same subgroup `Lg`, whose classes have the class laws for `D`. Let the coordinates `X t` span the
global sections of `L`, and let every global function on `G` come from `R`. If a homomorphism
`f : G ⟶ G'` commutes with `β`, carries the points `z s` to `z' s` and carries the pairing of `L` to
that of `L'`, then `f` matches the coordinates up to a unit: some isomorphism `f^* L' ≅ L` carries
the pull-back of every `X' s` to `a • X s`, for a single `a : R` whose image in the global functions
on `G` is a unit. -/
theorem exists_pullback_iso_of_pairing_eq {R : Type w} [CommRing R] [IsLocalRing R]
    {G G' : Over (Spec (.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G']
    [IsCommMonObj G'] {ρ : 𝓞 E →+* End (CommGrp.mk G)} {ρ' : 𝓞 E →+* End (CommGrp.mk G')}
    {H : Type*} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {z : Multiplicative H →* (𝟙_ (Over (Spec (.of R))) ⟶ G)}
    {z' : Multiplicative H →* (𝟙_ (Over (Spec (.of R))) ⟶ G')}
    {L : InvertibleSheaf G.left} {L' : InvertibleSheaf G'.left}
    {X : H → Γ(L.obj, ⊤)} {X' : H → Γ(L'.obj, ⊤)} {χ χ' : H → AddChar H R}
    (h : D.HasClassLaws ρ (LineBundleClass.mk L)) (h' : D.HasClassLaws ρ' (LineBundleClass.mk L'))
    (hX : IsThetaStructure Lg z L X χ) (hX' : IsThetaStructure Lg z' L' X' χ')
    (h_span : Submodule.span R (Set.range X) = ⊤)
    (hR : Function.Surjective
      (Scheme.Modules.baseRingToGlobalSections R G.left))
    (h_odd : Odd (Nat.card H)) (f : G ⟶ G') [IsMonHom f]
    (hf : (ρ D.beta).asHom.hom.hom.hom ≫ f = f ≫ (ρ' D.beta).asHom.hom.hom.hom)
    (hz : ∀ s, z s ≫ f = z' s)
    (hpair : ∀ ⦃T : Over (Spec (.of R))⦄ (x y : T ⟶ G),
      pairing (LineBundleClass.mk L) x y = pairing (LineBundleClass.mk L') (x ≫ f) (y ≫ f)) :
    ∃ (e : (Scheme.Modules.pullback f.left).obj L'.obj ≅ L.obj) (a : R),
      IsUnit (Scheme.Modules.baseRingToGlobalSections R G.left a) ∧
        ∀ s : H, e.hom.app ⊤ (f.left.pullbackSectionsLE L'.obj ⊤ ⊤ f.left.preimage_top.ge (X' s)) =
          a • X s :=
  hX.exists_pullback_iso_of_mk_eq_pullback hX' h_span hR h_odd f hz
    (h.eq_pullback_of_pairing_eq h' f hf hpair)

end TauCeti.PELData.HasClassLaws
