/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme

/-!
# Rigidity of abelian schemes over a locally Noetherian base

Let `π : A ⟶ S` be an abelian scheme over a locally Noetherian scheme `S`. Being proper and flat
with geometrically reduced and geometrically connected fibres, `π` satisfies `𝒪_S ≅ π_*𝒪_A`
(`AbelianScheme.isIso_app`). The relative rigidity lemma therefore applies to `A`, with the
following consequences.

* Every morphism of `S`-schemes from `A` to a separated group scheme over `S` is a homomorphism
  followed by a translation, and it is a homomorphism if it preserves the zero sections.
* The group law of `A` is commutative, and it is the only group law on `A` with the same zero
  section.

Combined with `AbelianScheme.isIso_app`, the base-change criteria stated under the hypothesis
`𝒪_S ≅ π_*𝒪_A` apply over every locally Noetherian base, reduced or not: restriction of
homomorphisms along a surjective morphism, for instance a nilpotent thickening, is injective
(`AbelianScheme.baseChangeFunctor_map_injective_of_isIso_app`), and a homomorphism is determined
by its restriction to one fibre in each connected component
(`AbelianScheme.eq_of_baseChange_eq_on_connectedComponents_of_isIso_app`).

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.isIso_app`: `Γ(S, V) ≅ Γ(A, π⁻¹ V)` for every open `V`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_isMonHom_comp_leftTranslation_hom_eq`: a
  morphism `f : A ⟶ G` over `S` is a unique homomorphism followed by translation by `f(0)`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isMonHom_of_zero_preserving`: zero-preserving morphisms
  to separated group schemes are homomorphisms.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isCommMonObj`: abelian schemes are commutative.
* `TauCeti.AlgebraicGeometry.AbelianScheme.grpObj_eq_of_one_eq`: the group law is determined by
  the zero section.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, Proposition 6.1 and
  Corollaries 6.4–6.5.
* J. S. Milne, *Abelian Varieties* (2022), Proposition 20.1 and Corollary 20.2.
* S. Kass, *Rigidity for abelian schemes*, Theorem 1.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {S : Scheme.{u}} [IsLocallyNoetherian S] (A : AbelianScheme S)

/-- **Regular functions on an abelian scheme come from the base.** Over a locally Noetherian base
`S`, the structure morphism `π` of an abelian scheme induces isomorphisms
`Γ(S, V) ≅ Γ(A, π⁻¹ V)` for all opens `V` of `S`, that is, `𝒪_S ≅ π_*𝒪_A`. -/
theorem isIso_app (V : S.Opens) : IsIso (A.toOver.hom.app V) :=
  A.toOver.hom.isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected V

/-- **Morphisms out of an abelian scheme are translated homomorphisms.** Over a locally Noetherian
base, every morphism `f : A ⟶ G` over `S` to a separated group scheme is the composite of a unique
homomorphism with the translation of `G` by the section `f(0)`. -/
theorem existsUnique_isMonHom_comp_leftTranslation_hom_eq {G : Over S} [GrpObj G]
    [IsSeparated G.hom] (f : A.toOver ⟶ G) :
    ∃! h : A.toOver ⟶ G, IsMonHom h ∧ h ≫ (leftTranslation (η[A.toOver] ≫ f)).hom = f :=
  existsUnique_isMonHom_comp_leftTranslation_hom_eq_of_flat (fun V ↦ A.isIso_app V) f

/-- **Zero-preserving morphisms out of an abelian scheme are homomorphisms.** Over a locally
Noetherian base, a morphism over `S` from an abelian scheme to a separated group scheme that
carries the zero section to the identity section is a homomorphism. -/
theorem isMonHom_of_zero_preserving {G : Over S} [GrpObj G] [IsSeparated G.hom]
    (f : A.toOver ⟶ G) (hf : η[A.toOver] ≫ f = η[G]) : IsMonHom f :=
  isMonHom_of_one_hom_of_flat (fun V ↦ A.isIso_app V) f hf

/-- **Abelian schemes over a locally Noetherian base are commutative.** -/
instance isCommMonObj : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_flat A.toOver fun V ↦ A.isIso_app V

/-- **The group law of an abelian scheme is determined by its zero section.** Over a locally
Noetherian base, a group-object structure on the underlying scheme of an abelian scheme with the
same identity section is the group law of the abelian scheme. -/
theorem grpObj_eq_of_one_eq (g : GrpObj A.toOver) (hone : g.one = A.grpObj.one) : g = A.grpObj :=
  grpObj_eq_of_one_eq_of_flat (fun V ↦ A.isIso_app V) g A.grpObj hone

end TauCeti.AlgebraicGeometry.AbelianScheme
