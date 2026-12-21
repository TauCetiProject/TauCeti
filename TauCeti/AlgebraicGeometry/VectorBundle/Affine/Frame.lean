/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.Algebra.Module.Equiv.Basic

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

/-- A fixed-rank bundle admits a global frame if every point specializes to `x`. -/
theorem nonempty_basis_sections_top_of_specializes {X : Scheme.{u}} {r : ℕ}
    (E : FixedRank X r) {x : X} (hx : ∀ y : X, y ⤳ x) :
    Nonempty (Module.Basis (Fin r) Γ(X, ⊤) Γ(E.obj.obj, ⊤)) := by
  obtain ⟨U, _, hxU, _, hb⟩ :=
    E.exists_isAffineOpen_basis_sections (W := ⊤) (x := x) trivial
  have hU : U = ⊤ := top_unique fun y _ ↦ (hx y).mem_open U.isOpen hxU
  subst U
  exact hb

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable (k : Type u) [CommRing k] [IsLocalRing k] {X : Scheme.{u}} {r : ℕ}
  (E : FiniteLocallyFreeSheaf X)

/-- Global functions on the spectrum identify with the coefficient ring. -/
noncomputable abbrev specRingEquiv : Γ(Spec (.of k), ⊤) ≃+* k :=
  (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv

private lemma pullbackSectionsEquiv_pair (p : Spec (.of k) ⟶ X)
    (hr : E.rank (p (IsLocalRing.closedPoint k)) = r) :
    Nonempty (((Scheme.Modules.sectionsFunctor (⊤ : (Spec (.of k)).Opens)).obj
      ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)).obj) ≃ₗ[Γ(Spec (.of k), ⊤)]
      (Fin r → Γ(Spec (.of k), ⊤))) := by
  let F := FiniteLocallyFreeSheaf.pullbackFixedRank p E (r := r) fun x ↦ by
    exact (((IsLocalRing.specializes_closedPoint (R := k) x).map p.continuous).map
      E.rank.continuous).eq.trans hr
  obtain ⟨b⟩ := F.nonempty_basis_sections_top_of_specializes
    (x := IsLocalRing.closedPoint k) (IsLocalRing.specializes_closedPoint (R := k))
  have hF : F.obj.obj = ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)).obj := by
    dsimp only [F]
    rw [FiniteLocallyFreeSheaf.pullbackFixedRank_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
      QuasicoherentSheaf.pullback_obj_obj, toQuasicoherent_obj_obj]
  rw [← hF]
  exact ⟨b.equivFun⟩

local instance :
    RingHomInvPair (specRingEquiv k : Γ(Spec (.of k), ⊤) →+* k)
      ((specRingEquiv k).symm : k →+* Γ(Spec (.of k), ⊤)) :=
  RingHomInvPair.of_ringEquiv (specRingEquiv k)

local instance :
    RingHomInvPair ((specRingEquiv k).symm : k →+* Γ(Spec (.of k), ⊤))
      (specRingEquiv k : Γ(Spec (.of k), ⊤) →+* k) :=
  RingHomInvPair.of_ringEquiv_symm (specRingEquiv k)

/-- Semilinear coordinates on sections over a local-ring-valued point. -/
noncomputable def pullbackSectionsEquiv (p : Spec (.of k) ⟶ X)
    (hr : E.rank (p (IsLocalRing.closedPoint k)) = r) :
    ((Scheme.Modules.sectionsFunctor (⊤ : (Spec (.of k)).Opens)).obj
      ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)).obj) ≃ₛₗ[
        (specRingEquiv k : Γ(Spec (.of k), ⊤) →+* k)] (Fin r → k) :=
  (pullbackSectionsEquiv_pair k E p hr).some.trans
    (LinearEquiv.piCongrRightₛₗ fun _ : Fin r ↦ (specRingEquiv k).toSemilinearEquiv)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
