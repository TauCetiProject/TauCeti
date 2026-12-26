/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.Topology.Sets.OpenCover

/-!
# Affine frames of vector bundles

A finite locally free sheaf `E` on a scheme `X` is trivial near every point: every point `x` has
arbitrarily small affine open neighbourhoods `U` on which the `Γ(X, U)`-module of sections `Γ(E, U)`
has a basis indexed by `Fin r`, for `r` the rank of `E` at `x`: a *frame* of `E` over `U`. For
finitely many such sheaves the frames can be chosen over a common neighbourhood. Such frames reduce
sheaf-level constructions on vector bundles, such as determinants, to computations with free modules
over the rings of sections.

## Main declarations

* `FiniteLocallyFreeSheaf.exists_isAffineOpen_basis_sections`: a vector bundle has a frame, indexed
  by `Fin` of its rank at `x`, over arbitrarily small affine neighbourhoods of `x`;
* `FiniteLocallyFreeSheaf.exists_isAffineOpen_basis_sections_pi`: the same simultaneously for a
  finite family of vector bundles;
* `FiniteLocallyFreeSheaf.exists_isAffineOpen_iSup_eq_top_basis_sections`: an affine open cover with
  frames.

This file is adapted from `QPainleve.AlgebraicGeometry.VectorBundle.Affine` in
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache 2.0).
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

/-- **Frames of finitely many vector bundles.** Finitely many finite locally free sheaves `E i` have
frames over a common affine neighbourhood `U` of any point `x`: the sections `Γ(E i, U)` have bases
indexed by `Fin (rank (E i) x)`. The neighbourhood can be chosen inside any given open neighbourhood
`W` of `x`. -/
theorem exists_isAffineOpen_basis_sections_pi {X : Scheme.{u}} {ι : Type*} [Finite ι]
    (E : ι → FiniteLocallyFreeSheaf X) {x : X} {W : X.Opens} (hx : x ∈ W) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧
      ∀ i, Nonempty (Module.Basis (Fin ((E i).rank x)) Γ(X, U) Γ((E i).obj, U)) := by
  choose κ _ hκ V hxV t ht using fun i ↦ (E i).exists_bijective_linearCombination x
  have hxVs : x ∈ (⨅ i, V i) := by
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr hxV
  obtain ⟨U, hU, hxU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⨅ i, V i) ⊓ W from ⟨hxVs, hx⟩)
  refine ⟨U, hU, hxU, hUV.trans inf_le_right, fun i ↦ ?_⟩
  have hb := ht i U (homOfLE (hUV.trans (inf_le_left.trans (iInf_le V i))))
  exact ⟨(Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ hb).symm).reindex
    (Fintype.equivFinOfCardEq (hκ i))⟩

/-- **Frames of a vector bundle.** A finite locally free sheaf `E` has a frame over arbitrarily
small affine neighbourhoods `U` of any point `x`: the sections `Γ(E, U)` have a basis indexed by
`Fin (rank E x)`. -/
theorem exists_isAffineOpen_basis_sections {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) {x : X}
    {W : X.Opens} (hx : x ∈ W) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧
      Nonempty (Module.Basis (Fin (E.rank x)) Γ(X, U) Γ(E.obj, U)) := by
  obtain ⟨U, hU, hxU, hUW, hb⟩ := exists_isAffineOpen_basis_sections_pi (fun _ : Unit ↦ E) hx
  exact ⟨U, hU, hxU, hUW, hb ()⟩

/-- A finite locally free sheaf has frames over the members of an affine open cover, here indexed by
the points of `X`. -/
theorem exists_isAffineOpen_iSup_eq_top_basis_sections {X : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf X) :
    ∃ U : X → X.Opens, (∀ x, IsAffineOpen (U x)) ∧ iSup U = ⊤ ∧
      ∀ x, Nonempty (Module.Basis (Fin (E.rank x)) Γ(X, U x) Γ(E.obj, U x)) := by
  choose U hU hxU _ hb using fun x ↦ E.exists_isAffineOpen_basis_sections (W := ⊤) (x := x) trivial
  exact ⟨U, hU, (TopologicalSpace.Opens.iSup_eq_top_iff_forall_exists_mem U).mpr
    fun x ↦ ⟨x, hxU x⟩, hb⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
