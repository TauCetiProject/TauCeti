/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.AutSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Bitorsor.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Equivalence

/-!
# Pure inner twisting of torsors

Let `G` be a sheaf of groups on a site and `P` a `G`-torsor. The sheaf `P` is a bitorsor under `G`
and its sheaf of automorphisms `Aut(P)`, so twisting by it is the equivalence
`S ↦ Isom(S, P)` between `G`-torsors and torsors under the pure inner form `Aut(P)` of `G`:

* the equivalence is `P.autBitorsor.twistEquivalence`
  (`CategoryTheory.Sheaf.Bitorsor.twistEquivalence`);
* it sends `P` to the trivial `Aut(P)`-torsor, by `P.autBitorsor.trivialIsoTwistLeft`;
* the bijection from `H¹(G)` to `H¹(Aut(P))` that it induces is `P.autBitorsor.nonabelianH1Equiv`.

If `P` has a global section, then `Aut(P)` is identified with `G`, and the twist is identified with
the functor that lets `Aut(P)` act through this identification.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.autBitorsor P`: the torsor `P` as a bitorsor under `G` and `Aut(P)`.
* `CategoryTheory.Sheaf.Torsor.ofIsoFunctorIsoTwistFunctor`: the twist by a torsor with a global
  section is the change of group along `G ≅ Aut(P)`.

## References

* [Jean Giraud, *Cohomologie non abélienne*][giraud1971], Chapitre III, for the twisting of torsors.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Section III.4.1,
  for the use of this equivalence for torsors on the Fargues–Fontaine curve.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}} [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  (P : Torsor G)

/-- A `G`-torsor `P` as a bitorsor under `G` and its sheaf of automorphisms `Aut(P)`. The two
actions commute because automorphisms of `P` are `G`-equivariant. -/
@[expose, simps]
def autBitorsor : Bitorsor G P.autSheaf where
  left := P
  right := P.autTorsor
  iso := Iso.refl _
  iso_hom_smul_iso_inv_smul _ g x p := (isomApply_smul (P := P) (Q := P) x g p).symm

/-- The group `Aut(P)` acts on the twist `Isom(S, P)` of `S` by post-composition. -/
@[simp]
lemma isomApply_autBitorsor_twist_smul (S : Torsor G) {U : Cᵒᵖ} (x : P.autSheaf.obj.obj U)
    (y : (P.autBitorsor.twist S).sheaf.obj.obj U) (t : S.sheaf.obj.obj U) :
    isomApply (P := S) (Q := P) (x • y) t =
      isomApply (P := P) (Q := P) x (isomApply (P := S) (Q := P) y t) :=
  P.autBitorsor.isomApply_twist_smul S x y t

section OfSection

variable (s : P.sheaf.obj.sections)

/-- For a global section `s` of `P`, the morphism from `S`, on which `Aut(P)` acts through
`G ≅ Aut(P)`, to `Isom(S, P)` that sends `t` to the isomorphism `t ↦ s`. -/
private def ofIsoToTwist (S : Torsor G) :
    ofIso (P.isoAutSheafOfSection s) S ⟶ P.autBitorsor.twist S where
  hom := ObjectProperty.homMk
    { app U := ↾fun t : S.sheaf.obj.obj U ↦ isomMk t (s.val U)
      naturality U V f := by
        ext (t : S.sheaf.obj.obj U)
        -- `ofIso` keeps the sheaf of `S`, and the twist has the sheaf `isomSheaf S P`.
        change isomMk (P := S) (Q := P) (S.sheaf.obj.map f t) (s.val V) =
          (isomSheaf S P).obj.map f (isomMk t (s.val U))
        rw [map_isomMk, s.property f] }
  map_smul U x (t : S.sheaf.obj.obj U) := by
    let y : (P.autBitorsor.twist S).sheaf.obj.obj U := isomMk (P := S) (Q := P) t (s.val U)
    -- By `ofIso_smul`, a section `x` of `Aut(P)` acts on `t` through its preimage in `G`.
    change isomMk (P := S) (Q := P) ((P.isoAutSheafOfSection s).inv.hom.app U x • t) (s.val U) =
      x • y
    refine (isomApply_eq_iff (P := S) (Q := P).1 ?_).symm
    rw [isomApply_autBitorsor_twist_smul, isomApply_smul, isomApply_isomMk, isomApply_smul,
      isoAutSheafOfSection_inv_hom_app, sdiv_smul]

/-- **Twisting by a torsor with a global section is a change of group.** For a global section `s` of
`P`, the twist `S ↦ Isom(S, P)` is isomorphic to the functor that keeps `S` and lets `Aut(P)` act
through the isomorphism `G ≅ Aut(P)` given by `s`. A section `t` of `S` corresponds to the
isomorphism that sends `t` to `s`. -/
def ofIsoFunctorIsoTwistFunctor :
    ofIsoFunctor (P.isoAutSheafOfSection s) ≅ P.autBitorsor.twistFunctor :=
  NatIso.ofComponents
    (fun S ↦ (asIso (P.ofIsoToTwist s S) : ofIso _ S ≅ P.autBitorsor.twist S))
    fun {S S'} φ ↦ by
      ext U (t : S.sheaf.obj.obj U)
      -- `ofIsoFunctor` keeps the morphism `φ`, and `ofIsoToTwist` sends `t` to `isomMk t s`, by
      -- definition.
      change isomMk (P := S') (Q := P) (φ.hom.hom.app U t) (s.val U) =
        (P.autBitorsor.twistMap φ).hom.hom.app U (isomMk (P := S) (Q := P) t (s.val U))
      exact (P.autBitorsor.twistMap_hom_hom_app_isomMk φ t (s.val U)).symm

-- This is not `@[simp]`: `simp` rewrites the types of the sections with `twistFunctor_obj`, so
-- the left-hand side is not in simp normal form.
/-- The comparison `ofIsoFunctorIsoTwistFunctor` sends `t` to the isomorphism `t ↦ s`. -/
lemma ofIsoFunctorIsoTwistFunctor_hom_app_hom_hom_app {S : Torsor G} {U : Cᵒᵖ}
    (t : S.sheaf.obj.obj U) :
    ((P.ofIsoFunctorIsoTwistFunctor s).hom.app S).hom.hom.app U t =
      isomMk (P := S) (Q := P) t (s.val U) :=
  (rfl)

end OfSection

end CategoryTheory.Sheaf.Torsor
