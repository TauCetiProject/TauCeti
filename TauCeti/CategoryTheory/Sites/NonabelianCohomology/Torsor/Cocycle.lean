/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic

/-!
# The cocycle of a family of local sections of a torsor

Let `P` be a torsor under a sheaf of groups `G` and let `s i` be sections of `P` over a family of
objects `U i`. Over an object `T` with maps to `U i` and `U j` there is a unique section `γ i j` of
`G` with `γ i j • s j = s i`. These sections form a `1`-cocycle of `G` on the family (Mathlib's
`CategoryTheory.PresheafOfGroups.OneCocycle`), `CategoryTheory.Sheaf.Torsor.oneCocycle`.

Other sections `t i` of `P` over the same family give a cohomologous cocycle, through the sections
`g i` of `G` with `g i • s i = t i`. When the `U i` cover the site, two torsors with sections over
the `U i` are isomorphic if and only if their cocycles are cohomologous. So a torsor with sections
over a covering family is determined up to isomorphism by its class in
`CategoryTheory.PresheafOfGroups.H1`, and it is trivial if and only if this class is. One covering
family need not account for all torsors: a torsor may have no section over some `U i`.

## Conventions

The group acts on the left, as in `CategoryTheory.Sheaf.Torsor`. For the right action
`p • g = g⁻¹ • p` the cocycle is given by `s i • γ i j = s j`.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.oneCocycle P s`: the cocycle of the sections `s i` of `P`, with the
  characterization `oneCocycle_ev_smul`, `eq_oneCocycle_ev_iff` of its values.
* `CategoryTheory.Sheaf.Torsor.oneCocycle_map_ev`: the cocycle of the restrictions of the
  sections to a refinement of the family is the pullback of their cocycle.
* `CategoryTheory.Sheaf.Torsor.oneCohomologyRelation_oneCocycle`: the change of sections.
* `CategoryTheory.Sheaf.Torsor.nonempty_iso_iff_isCohomologous_oneCocycle`: over a covering family,
  torsors are isomorphic if and only if their cocycles are cohomologous.
* `CategoryTheory.Sheaf.Torsor.nonempty_trivial_iso_iff_isCohomologous_oneCocycle_one`:
  over a covering family, a torsor is trivial if and only if its cocycle is cohomologous to the
  trivial cocycle.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press, corrected printing 2022, Example
  2.72, for torsors under a group scheme and a single flat covering.
-/

public section

open CategoryTheory Opposite

universe t t' w v u

namespace CategoryTheory

/-- Two `1`-cocycles are equal if they have the same values. -/
@[ext]
lemma PresheafOfGroups.OneCocycle.ext {C : Type u} [Category.{v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{w}} {I : Type t} {U : I → C} {γ γ' : OneCocycle G U}
    (h : ∀ (i j : I) ⦃T : C⦄ (a : T ⟶ U i) (b : T ⟶ U j), γ.ev i j a b = γ'.ev i j a b) :
    γ = γ' := by
  cases γ
  cases γ'
  congr
  ext i j T a b
  exact h i j a b

namespace Sheaf.Torsor

open PresheafOfGroups

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}
  {I : Type t} {U : I → C}

section

variable (P : Torsor G) (s s' : ∀ i, P.sheaf.obj.obj (op (U i)))

/-- The cocycle of sections `s i` of a torsor `P` over a family of objects `U i`: its value on
`a : T ⟶ U i` and `b : T ⟶ U j` is the section of `G` over `T` taking the restriction of `s j` to
the restriction of `s i` (`oneCocycle_ev_smul`). -/
noncomputable def oneCocycle : OneCocycle G.obj U where
  ev i j _ a b := P.sdiv (P.sheaf.obj.map a.op (s i)) (P.sheaf.obj.map b.op (s j))
  ev_precomp i j _ _ φ a b := by simp only [map_sdiv, op_comp, Functor.map_comp_apply]
  ev_trans i j k _ a b c := P.sdiv_mul_sdiv_cancel _ _ _

/-- The values of the cocycle of a family of sections are their differences. -/
lemma oneCocycle_ev {i j : I} {T : C} (a : T ⟶ U i) (b : T ⟶ U j) :
    (P.oneCocycle s).ev i j a b =
      P.sdiv (P.sheaf.obj.map a.op (s i)) (P.sheaf.obj.map b.op (s j)) :=
  (rfl)

/-- The value of the cocycle at `(i, j)` takes the section `s j` to the section `s i`. -/
@[simp]
lemma oneCocycle_ev_smul {i j : I} {T : C} (a : T ⟶ U i) (b : T ⟶ U j) :
    (P.oneCocycle s).ev i j a b • P.sheaf.obj.map b.op (s j) = P.sheaf.obj.map a.op (s i) :=
  P.sdiv_smul _ _

/-- The value of the cocycle at `(i, j)` is the only section of `G` taking `s j` to `s i`. -/
lemma eq_oneCocycle_ev_iff {i j : I} {T : C} {a : T ⟶ U i} {b : T ⟶ U j}
    {g : G.obj.obj (op T)} :
    g = (P.oneCocycle s).ev i j a b ↔ g • P.sheaf.obj.map b.op (s j) = P.sheaf.obj.map a.op (s i) :=
  P.eq_sdiv_iff

/-- **Refinement.** Let `f k : V k ⟶ U (σ k)` be morphisms from another family of objects. The
cocycle of the restrictions of the sections `s (σ k)` along `f k` is the pullback of the cocycle of
`s`. -/
lemma oneCocycle_map_ev {K : Type t'} {V : K → C} (σ : K → I) (f : ∀ k, V k ⟶ U (σ k)) {k l : K}
    {T : C} (a : T ⟶ V k) (b : T ⟶ V l) :
    (P.oneCocycle fun k ↦ P.sheaf.obj.map (f k).op (s (σ k))).ev k l a b =
      (P.oneCocycle s).ev (σ k) (σ l) (a ≫ f k) (b ≫ f l) := by
  simp only [oneCocycle_ev, op_comp, Functor.map_comp_apply]

/-- **Change of sections.** The cocycles of two families of sections `s` and `s'` of a torsor are
cohomologous, by the sections of `G` taking `s i` to `s' i`. -/
lemma oneCohomologyRelation_oneCocycle :
    OneCohomologyRelation (P.oneCocycle s).toOneCochain (P.oneCocycle s').toOneCochain
      fun i ↦ P.sdiv (s' i) (s i) := fun i j T a b ↦ by
  rw [oneCocycle_ev, oneCocycle_ev, map_sdiv, map_sdiv, sdiv_mul_sdiv_cancel, sdiv_mul_sdiv_cancel]

/-- The cohomology class of the cocycle of a family of sections of a torsor does not depend on the
sections. -/
lemma isCohomologous_oneCocycle : (P.oneCocycle s).IsCohomologous (P.oneCocycle s') :=
  ⟨_, P.oneCohomologyRelation_oneCocycle s s'⟩

/-- Every cocycle cohomologous to the cocycle of the sections `s` is the cocycle of the sections
`α i • s i`, for `α` the zero-cochain relating them. -/
lemma eq_oneCocycle_smul_of_oneCohomologyRelation {γ : OneCocycle G.obj U}
    {α : ∀ i, G.obj.obj (op (U i))}
    (h : OneCohomologyRelation (P.oneCocycle s).toOneCochain γ.toOneCochain α) :
    γ = P.oneCocycle fun i ↦ α i • s i := by
  ext i j T a b
  rw [eq_oneCocycle_ev_iff, P.map_smul, P.map_smul, ← mul_smul, ← h i j a b, mul_smul,
    oneCocycle_ev_smul]

end

variable {P Q : Torsor G} (s : ∀ i, P.sheaf.obj.obj (op (U i)))
  (t : ∀ i, Q.sheaf.obj.obj (op (U i)))

/-- A morphism of torsors carries a family of sections to a family with the same cocycle. -/
@[simp]
lemma oneCocycle_hom_app (f : P ⟶ Q) :
    Q.oneCocycle (fun i ↦ f.hom.hom.app (op (U i)) (s i)) = P.oneCocycle s := by
  ext i j T a b
  rw [oneCocycle_ev, oneCocycle_ev, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply,
    f.sdiv_map]

/-- The cocycles of sections of two torsors over the same family are cohomologous if there is a
morphism between the torsors. -/
lemma isCohomologous_oneCocycle_of_hom (f : P ⟶ Q) :
    (P.oneCocycle s).IsCohomologous (Q.oneCocycle t) := by
  rw [← oneCocycle_hom_app s f]
  exact Q.isCohomologous_oneCocycle _ _

/-- **Isomorphic torsors have cohomologous cocycles, and conversely.** Two torsors
with sections over a covering family are isomorphic if and only if the cocycles of these sections
are cohomologous. -/
theorem nonempty_iso_iff_isCohomologous_oneCocycle (hU : J.CoversTop U) :
    Nonempty (P ≅ Q) ↔ (P.oneCocycle s).IsCohomologous (Q.oneCocycle t) := by
  refine ⟨fun ⟨e⟩ ↦ isCohomologous_oneCocycle_of_hom s t e.hom, ?_⟩
  rintro ⟨α : ∀ i, G.obj.obj (op (U i)), h⟩
  obtain ⟨f, -⟩ := exists_hom_app_eq_of_sdiv_eq hU (fun i ↦ α i • s i) t fun T i j a b ↦ by
    rw [← P.oneCocycle_ev fun i ↦ α i • s i, ← Q.oneCocycle_ev t,
      ← P.eq_oneCocycle_smul_of_oneCohomologyRelation s h]
  exact ⟨asIso f⟩

section Trivial

/-- The cocycle of sections `g i` of the trivial torsor is `g i * (g j)⁻¹`. -/
lemma oneCocycle_trivial_ev (g : ∀ i, G.obj.obj (op (U i))) {i j : I} {T : C} (a : T ⟶ U i)
    (b : T ⟶ U j) :
    ((trivial G).oneCocycle g).ev i j a b =
      G.obj.map a.op (g i) * (G.obj.map b.op (g j))⁻¹ := by
  refine (((trivial G).eq_oneCocycle_ev_iff g).2 ?_).symm
  rw [trivial_smul]
  exact inv_mul_cancel_right (G.obj.map a.op (g i)) (G.obj.map b.op (g j))

/-- The cocycle of the unit sections of the trivial torsor is trivial. -/
@[simp]
lemma oneCocycle_trivial_one :
    (trivial G).oneCocycle (fun i ↦ (1 : G.obj.obj (op (U i)))) = 1 := by
  ext i j T a b
  rw [oneCocycle_trivial_ev, map_one, map_one, inv_one, mul_one, OneCocycle.one_toOneCochain,
    OneCochain.one_ev]

/-- A torsor with sections over a covering family is trivial if and only if the cocycle of these
sections is cohomologous to the trivial cocycle. -/
theorem nonempty_trivial_iso_iff_isCohomologous_oneCocycle_one (hU : J.CoversTop U) :
    Nonempty (trivial G ≅ P) ↔ (P.oneCocycle s).IsCohomologous 1 := by
  have h := nonempty_iso_iff_isCohomologous_oneCocycle (Q := trivial G) s
    (fun i ↦ (1 : G.obj.obj (op (U i)))) hU
  rw [oneCocycle_trivial_one] at h
  exact ⟨fun ⟨e⟩ ↦ h.1 ⟨e.symm⟩, fun hs ↦ (h.2 hs).map Iso.symm⟩

end Trivial

end Sheaf.Torsor

end CategoryTheory
