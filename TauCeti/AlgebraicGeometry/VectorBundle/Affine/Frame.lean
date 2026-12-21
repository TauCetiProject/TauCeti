/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Affine frames of vector bundles of fixed rank

A finite locally free sheaf `E` of constant rank `r` on a scheme `X` is trivial near every point:
every point `x` has arbitrarily small affine open neighbourhoods `U` on which the
`Γ(X, U)`-module of sections `Γ(E, U)` has a basis indexed by `Fin r`, a *frame* of `E` over `U`.
For finitely many such sheaves the frames can be chosen over a common neighbourhood. Such frames
reduce sheaf-level constructions on vector bundles, such as determinants, to computations with free
modules over the rings of sections. Over a local ring the rank at the closed point gives
global coordinates via `Scheme.ΓSpecRingEquiv` for the projective bundle fibre comparison.

## Main declarations

* `FiniteLocallyFreeSheaf.FixedRank.exists_isAffineOpen_basis_sections`: a vector bundle of
  fixed rank `r` has a frame indexed by `Fin r` over arbitrarily small affine neighbourhoods of
  each point;
* `FiniteLocallyFreeSheaf.FixedRank.exists_isAffineOpen_basis_sections_pi`: the same
  simultaneously for a finite family of vector bundles.
* `FiniteLocallyFreeSheaf.pullbackSectionsEquiv`: a choice of semilinear coordinates over
  a local ring used by `projectiveBundle.fiberIso`.

This file is adapted from `QPainleve.AlgebraicGeometry.VectorBundle.Affine` in
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache 2.0).
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

open _root_.AlgebraicGeometry

/-- **Frames of finitely many vector bundles.** Finitely many finite locally free sheaves `E i` of
constant ranks `r i` have frames over a common affine neighbourhood `U` of any point `x`: the
sections `Γ(E i, U)` have bases indexed by `Fin (r i)`. The neighbourhood can be chosen inside any
given open neighbourhood `W` of `x`. -/
theorem exists_isAffineOpen_basis_sections_pi {X : Scheme.{u}} {ι : Type*} [Finite ι]
    {r : ι → ℕ} (E : (i : ι) → FixedRank X (r i)) {x : X} {W : X.Opens} (hx : x ∈ W) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧
      ∀ i, Nonempty (Module.Basis (Fin (r i)) Γ(X, U) Γ((E i).obj.obj, U)) := by
  choose κ _ hκ V hxV t ht using fun i ↦ (E i).obj.exists_bijective_linearCombination x
  have hxVs : x ∈ (⨅ i, V i) := by
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr hxV
  obtain ⟨U, hU, hxU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⨅ i, V i) ⊓ W from ⟨hxVs, hx⟩)
  refine ⟨U, hU, hxU, hUV.trans inf_le_right, fun i ↦ ?_⟩
  have hb := ht i U (homOfLE (hUV.trans (inf_le_left.trans (iInf_le V i))))
  exact ⟨(Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ hb).symm).reindex
    (Fintype.equivFinOfCardEq ((hκ i).trans ((E i).rank_apply x)))⟩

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

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable (k : Type u) [CommRing k] [IsLocalRing k] {X : Scheme.{u}} {r : ℕ}
  (E : FiniteLocallyFreeSheaf X)

/-- Noncanonical semilinear coordinates on sections over a local-ring-valued point,
obtained by choosing a basis of the pullback. The rank is measured at the closed point. -/
noncomputable def pullbackSectionsEquiv (p : Spec (.of k) ⟶ X)
    (hr : E.rank (p (IsLocalRing.closedPoint k)) = r) :
    ((Scheme.Modules.sectionsFunctor (⊤ : (Spec (.of k)).Opens)).obj
      ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)).obj) ≃ₛₗ[
        (Scheme.ΓSpecRingEquiv k : Γ(Spec (.of k), ⊤) →+* k)] (Fin r → k) := by
  let F := (FiniteLocallyFreeSheaf.pullback p).obj E
  have := (finite_projective_moduleSpecΓ F).1
  letI : Module.Free k (moduleSpecΓFunctor.obj F.obj) := free_moduleSpecΓ F
  let b := Module.finBasisOfFinrankEq k (moduleSpecΓFunctor.obj F.obj)
    ((finrank_moduleSpecΓ F _).trans ((rank_pullback_apply p E _).trans hr))
  have hF : F.obj = ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)).obj := by
    rw [QuasicoherentSheaf.pullback_obj_obj, toQuasicoherent_obj_obj]
    exact FiniteLocallyFreeSheaf.pullback_obj_obj p E
  rw [← hF]
  let e : Γ(F.obj, ⊤) ≃ₛₗ[(Scheme.ΓSpecRingEquiv k : Γ(Spec (.of k), ⊤) →+* k)]
      moduleSpecΓFunctor.obj F.obj :=
    { F.obj.moduleSpecΓAddEquiv.symm with
      map_smul' := fun a y ↦ by
        have h := F.obj.moduleSpecΓAddEquiv_symm_smul ((Scheme.ΓSpecIso (.of k)).hom a) y
        rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply] at h
        exact h }
  exact e.trans b.equivFun

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
