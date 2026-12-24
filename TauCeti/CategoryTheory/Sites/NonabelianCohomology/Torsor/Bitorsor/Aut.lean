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
        ext t
        exact (congrArg (isomMk _) (s.property f).symm).trans (map_isomMk f _ _).symm }
  map_smul U x t := by
    obtain ⟨g, rfl⟩ : ∃ g, (P.isoAutSheafOfSection s).hom.hom.app U g = x :=
      ⟨(P.isoAutSheafOfSection s).inv.hom.app U x,
        congrArg (fun k ↦ k.hom.app U x) (P.isoAutSheafOfSection s).inv_hom_id⟩
    have h₁ : (P.isoAutSheafOfSection s).inv.hom.app U
        ((P.isoAutSheafOfSection s).hom.hom.app U g) • (show S.sheaf.obj.obj U from t) =
          g • (show S.sheaf.obj.obj U from t) :=
      congrArg (fun k : G ⟶ G ↦ k.hom.app U g • (show S.sheaf.obj.obj U from t))
        (P.isoAutSheafOfSection s).hom_inv_id
    refine (congrArg (isomMk (P := S) (Q := P) · (s.val U)) h₁).trans
      (isomApply_eq_iff (P := S) (Q := P).1 ?_).symm
    exact (P.isomApply_autBitorsor_twist_smul S _ _ _).trans <|
      (congrArg (isomApply (P := P) (Q := P) · _) (P.isoAutSheafOfSection_hom_app s g)).trans <|
      (congrArg (isomApply (P := P) (Q := P) (isomMk (g • s.val U) (s.val U)))
        ((isomApply_smul (P := S) (Q := P) _ g t).trans
          (congrArg (g • ·) (isomApply_isomMk (P := S) (Q := P) t (s.val U))))).trans
        (isomApply_isomMk _ _)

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
      exact (P.autBitorsor.twistMap_hom_hom_app_isomMk φ t (s.val U)).symm

/-- The comparison `ofIsoFunctorIsoTwistFunctor` sends `t` to the isomorphism `t ↦ s`. -/
@[simp]
lemma ofIsoFunctorIsoTwistFunctor_hom_app {S : Torsor G} {U : Cᵒᵖ} (t : S.sheaf.obj.obj U) :
    ((P.ofIsoFunctorIsoTwistFunctor s).hom.app S).hom.hom.app U t =
      isomMk (P := S) (Q := P) t (s.val U) :=
  (rfl)

end OfSection

end CategoryTheory.Sheaf.Torsor
