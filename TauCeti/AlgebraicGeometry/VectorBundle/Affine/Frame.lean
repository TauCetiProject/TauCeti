/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Affine frames of vector bundles of fixed rank

A finite locally free sheaf `E` of constant rank `r` on a scheme `X` is trivial near every point:
every point `x` has arbitrarily small affine open neighbourhoods `U` on which the
`Γ(X, U)`-module of sections `Γ(E, U)` has a basis indexed by `Fin r`, a *frame* of `E` over `U`.
For finitely many such sheaves the frames can be chosen over a common neighbourhood. Such frames
reduce sheaf-level constructions on vector bundles, such as determinants, to computations with free
modules over the rings of sections.

## Main declarations

* `FiniteLocallyFreeSheaf.FixedRank.exists_isAffineOpen_basis_sections`: a vector bundle of
  fixed rank `r` has a frame indexed by `Fin r` over arbitrarily small affine neighbourhoods of
  each point;
* `FiniteLocallyFreeSheaf.FixedRank.exists_isAffineOpen_basis_sections_pi`: the same
  simultaneously for a finite family of vector bundles.

This file is adapted from `QPainleve.AlgebraicGeometry.VectorBundle.Affine` in
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache 2.0).
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

open _root_.AlgebraicGeometry

/-- A family of generating sections of a sheaf of constant rank `r` over an open `V`, which
presents it as a free sheaf, gives a basis indexed by `Fin r` of its sections over every affine
open `U ≤ V` containing a given point. -/
private theorem nonempty_basis_sections_of_generatingSections {X : Scheme.{u}} {r : ℕ}
    (E : FixedRank X r) {x : X} {U V : X.Opens} (hU : IsAffineOpen U) (hxU : x ∈ U)
    (hUV : U ≤ V) (s : (E.obj.obj.over V).GeneratingSections) [IsIso s.π] [Finite s.I] :
    Nonempty (Module.Basis (Fin r) Γ(X, U) Γ(E.obj.obj, U)) := by
  let t := s.restrict (homOfLE hUV)
  have : IsIso t.π := SheafOfModules.GeneratingSections.isIso_restrict_π s _
  have : Finite t.I :=
    (SheafOfModules.GeneratingSections.restrict_I s _).symm ▸ (inferInstance : Finite s.I)
  let : Fintype t.I := Fintype.ofFinite _
  have hcard : Fintype.card t.I = r := by
    rw [← Nat.card_eq_fintype_card, ← E.obj.rank_apply_eq_natCard hxU t, E.rank_apply]
  let ι := hU.isoSpec.inv
  have hι : ι ≫ U.ι = hU.fromSpec := hU.isoSpec_inv_ι
  -- Transport the free presentation of `E` over `U` to `Spec Γ(X, U)`, take global sections there,
  -- and identify them with `Γ(E, U)`.
  let e := E.obj.obj.restrictIsoFreeOfOverIsoFree U (asIso t.π).symm
  let e' := ((Scheme.Modules.restrictFunctorCongr hι).symm.app E.obj.obj) ≪≫
    (Scheme.Modules.restrictFunctorComp ι U.ι).app E.obj.obj ≪≫
    (Scheme.Modules.restrictFunctor ι).mapIso e ≪≫ Scheme.Modules.restrictFreeIso ι t.I
  let eΓ := ((moduleSpecΓFunctor (R := Γ(X, U))).mapIso e' ≪≫
    moduleSpecΓFunctorFreeIso (R := Γ(X, U)) t.I).toLinearEquiv
  let a := eΓ.symm.trans (E.obj.obj.fromSpecSectionsEquiv hU).symm
  exact ⟨(Finsupp.basisSingleOne.map a).reindex (Fintype.equivFinOfCardEq hcard)⟩

/-- **Frames of finitely many vector bundles.** Finitely many finite locally free sheaves `E i` of
constant ranks `r i` have frames over a common affine neighbourhood `U` of any point `x`: the
sections `Γ(E i, U)` have bases indexed by `Fin (r i)`. The neighbourhood can be chosen inside any
given open neighbourhood `W` of `x`. -/
theorem exists_isAffineOpen_basis_sections_pi {X : Scheme.{u}} {ι : Type*} [Finite ι]
    {r : ι → ℕ} (E : (i : ι) → FixedRank X (r i)) {x : X} {W : X.Opens} (hx : x ∈ W) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧
      ∀ i, Nonempty (Module.Basis (Fin (r i)) Γ(X, U) Γ((E i).obj.obj, U)) := by
  choose V hxV s hs hfin using fun i ↦ (E i).obj.exists_generatingSections x
  have hxVs : x ∈ (⨅ i, V i) := by
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr hxV
  obtain ⟨U, hU, hxU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⨅ i, V i) ⊓ W from ⟨hxVs, hx⟩)
  refine ⟨U, hU, hxU, hUV.trans inf_le_right, fun i ↦ ?_⟩
  have := hs i
  have := hfin i
  exact (E i).nonempty_basis_sections_of_generatingSections hU hxU
    (hUV.trans (inf_le_left.trans (iInf_le V i))) (s i)

/-- **Frames of a vector bundle.** A finite locally free sheaf `E` of constant rank `r` has a frame
over arbitrarily small affine neighbourhoods `U` of any point `x`: the sections `Γ(E, U)` have a
basis indexed by `Fin r`. -/
theorem exists_isAffineOpen_basis_sections {X : Scheme.{u}} {r : ℕ}
    (E : FixedRank X r) {x : X} {W : X.Opens} (hx : x ∈ W) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧
      Nonempty (Module.Basis (Fin r) Γ(X, U) Γ(E.obj.obj, U)) := by
  obtain ⟨U, hU, hxU, hUW, hb⟩ := exists_isAffineOpen_basis_sections_pi (fun _ : Unit ↦ E) hx
  exact ⟨U, hU, hxU, hUW, hb ()⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
