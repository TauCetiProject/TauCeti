/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange

/-!
# Inverse images of ideal sheaves along flat surjective morphisms

Let `g : Y ⟶ X` be a flat surjective morphism of schemes. Taking inverse images along `g` reflects
inclusion of ideal sheaves on `X` (`comap_le_comap_iff_of_flat_of_surjective`), so it is injective
(`comap_inj_of_flat_of_surjective`): two closed subschemes of `X`, for instance two effective
Cartier divisors, are equal as soon as their inverse images in `Y` are. This is the uniqueness
half of faithfully flat descent of closed subschemes, and it needs neither quasi-compactness of `g`
nor any finiteness hypothesis on the ideal sheaves. It holds more generally for a jointly surjective
family of flat morphisms (`ext_of_forall_exists_flat_comap_eq`).

Equalities of closed subschemes after a flat surjective base change, which is how scheme-theoretic
conditions such as Drinfeld level structures are stated, therefore already hold before it.

The first two results are the flat surjective cases of the corresponding statements for morphisms
all of whose base changes are scheme-theoretically dominant
(`comap_le_comap_iff_of_universally_isSchemeTheoreticallyDominant` and
`comap_injective_of_universally_isSchemeTheoreticallyDominant`, in
`TauCeti.AlgebraicGeometry.IdealSheaf.SchemeTheoreticallyDominant`), which apply since flat
surjective morphisms are universally scheme-theoretically dominant
(`AlgebraicGeometry.IsSchemeTheoreticallyDominant.universally_of_flat_of_surjective`, in
`TauCeti.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticallyDominant`).

For the existence half let `J` be an ideal sheaf on `Y` whose closed subscheme `V(J)` is
quasi-compact over `X`, which is automatic if `g` is quasi-compact. If the two inverse images of `J`
on `Y ×_X Y` agree, then `J` is the inverse image of its schematic image in `X`, because schematic
images commute with flat base change (`exists_comap_eq_iff_of_isPullback`). Here `g` need not be
surjective.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.comap_le_comap_iff_of_flat_of_surjective`: inverse
  images along a flat surjective morphism reflect inclusion.
* `AlgebraicGeometry.Scheme.IdealSheafData.comap_inj_of_flat_of_surjective`: two ideal sheaves are
  equal exactly when their inverse images along a flat surjective morphism are.
* `AlgebraicGeometry.Scheme.IdealSheafData.ext_of_forall_exists_flat_comap_eq`: ideal sheaves are
  equal if they agree along flat morphisms whose images cover `X`.
* `AlgebraicGeometry.Scheme.IdealSheafData.exists_comap_eq_iff_of_isPullback`: along a flat
  morphism `Y ⟶ X`, an ideal sheaf whose closed subscheme is quasi-compact over `X` descends exactly
  when its inverse images on the kernel pair agree.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.3.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} (g : Y ⟶ X) [Flat g] [Surjective g]

/-- **Inverse images along a flat surjective morphism reflect inclusion.** For `g : Y ⟶ X` flat
and surjective, `I.comap g ≤ J.comap g` exactly when `I ≤ J`. -/
@[simp]
theorem comap_le_comap_iff_of_flat_of_surjective {I J : X.IdealSheafData} :
    I.comap g ≤ J.comap g ↔ I ≤ J :=
  comap_le_comap_iff_of_universally_isSchemeTheoreticallyDominant g
    (IsSchemeTheoreticallyDominant.universally_of_flat_of_surjective g)

/-- **Equalities of closed subschemes descend along flat surjective morphisms.** Two ideal
sheaves are equal exactly when their inverse images along a flat surjective morphism are. -/
@[simp]
theorem comap_inj_of_flat_of_surjective {I J : X.IdealSheafData} :
    I.comap g = J.comap g ↔ I = J :=
  (comap_injective_of_universally_isSchemeTheoreticallyDominant g
    (IsSchemeTheoreticallyDominant.universally_of_flat_of_surjective g)).eq_iff

/-- **Ideal sheaves are determined on a jointly surjective family of flat morphisms.** Two ideal
sheaves on `X` are equal if every point of `X` lies in the image of a flat morphism along which
their inverse images agree. -/
theorem ext_of_forall_exists_flat_comap_eq {I J : X.IdealSheafData}
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (g : U ⟶ X), Flat g ∧ x ∈ Set.range g ∧
      I.comap g = J.comap g) : I = J := by
  choose U g hg hx hIJ using h
  have : Surjective (Sigma.desc g) := .sigmaDesc_of_union_range_eq_univ <|
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, hx x⟩
  refine (comap_inj_of_flat_of_surjective (Sigma.desc g)).1
    (ext_of_comap_openCover (sigmaOpenCover U) fun (x : X) ↦ ?_)
  have h : (sigmaOpenCover U).f x ≫ Sigma.desc g = g x := Sigma.ι_comp_desc _ _
  rw [← comap_comp, ← comap_comp, h]
  exact hIJ x

omit [Surjective g] in
/-- **Closed subschemes descend along flat morphisms.** Let `g : Y ⟶ X` be flat, with kernel pair
`a, b : W ⟶ Y`, and let `J` be an ideal sheaf on `Y` whose closed subscheme `V(J)` is quasi-compact
over `X`, as it is when `g` is quasi-compact. Then `J` is the inverse image of an ideal sheaf on `X`
exactly when its two inverse images on `W` agree. If `g` is moreover surjective, the ideal sheaf on
`X` is unique (`comap_inj_of_flat_of_surjective`). -/
theorem exists_comap_eq_iff_of_isPullback {J : Y.IdealSheafData} [QuasiCompact (J.subschemeι ≫ g)]
    {W : Scheme.{u}} {a b : W ⟶ Y} (H : IsPullback a b g g) :
    (∃ I : X.IdealSheafData, I.comap g = J) ↔ J.comap a = J.comap b := by
  refine ⟨?_, fun h ↦ ⟨J.map g, le_antisymm (comap_map_le _ _) ?_⟩⟩
  · rintro ⟨I, rfl⟩
    rw [← comap_comp, ← comap_comp, H.w]
  · rw [comap_map_of_isPullback_of_flat _ g H.flip, h]
    exact le_map_comap _ _

end AlgebraicGeometry.Scheme.IdealSheafData
