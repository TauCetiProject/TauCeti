/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice

/-!
# Local lattices and regular extension for rational difference connections

For rational difference connections `E` and `F` on `(X, σ)`, a rational horizontal morphism
(resp. isomorphism) extends uniquely to a regular horizontal morphism (resp. isomorphism) iff its
generic-fiber map sends `E.bundle.localLattice x` into (resp. onto) `F.bundle.localLattice x` at
every point `x : X`, and in dimension at most one it suffices to check codimension-one points. The
local lattice conditions on `E.connectionIso` also translate directly to conditions on the
semilinear operator `Φ = A⁻¹ ∘ σ_X` of `E.toFrobeniusModule`.
-/

public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}

private theorem existsUnique_toWithRationalHom_map_eq_iff_bundle
    {E F : RationalDifferenceConnection σ}
    (f : (toWithRationalHom σ).obj E ⟶ (toWithRationalHom σ).obj F) :
    (∃! φ : E ⟶ F, (toWithRationalHom σ).map φ = f) ↔
      ∃! ψ : E.bundle ⟶ F.bundle, (genericFiber X).map ψ = WithRationalHom.fiberMap f := by
  refine ⟨fun ⟨φ, hφ, _⟩ ↦ ⟨φ.hom.hom,
      (toWithRationalHom_map_fiberMap φ).symm.trans (congrArg WithRationalHom.fiberMap hφ),
    fun ψ hψ ↦ (genericFiber X).map_injective
      (hψ.trans ((congrArg WithRationalHom.fiberMap hφ).symm.trans
        (toWithRationalHom_map_fiberMap φ)))⟩, fun ⟨ψ, hψ, _⟩ ↦ ?_⟩
  have hmap : (toWithRationalHom σ).map
      (homMk (E := E) (F := F) ψ
        (comm_of_genericFiber_map_eq (E := E) (F := F) f hψ)) = f :=
    WithRationalHom.hom_ext <| by
      rw [toWithRationalHom_map_fiberMap]
      exact (congrArg (genericFiber X).map (homMk_hom_hom (E := E) (F := F) ψ
        (comm_of_genericFiber_map_eq (E := E) (F := F) f hψ))).trans hψ
  exact ⟨_, hmap, fun φ' hφ' ↦ (toWithRationalHom σ).map_injective (hφ'.trans hmap.symm)⟩

/-- A rational horizontal morphism extends (uniquely) to a regular horizontal morphism iff its
generic-fiber map preserves local lattices at every point `x : X`. -/
theorem existsUnique_toWithRationalHom_map_eq_iff_forall_point
    {E F : RationalDifferenceConnection σ}
    (f : (toWithRationalHom σ).obj E ⟶ (toWithRationalHom σ).obj F) :
    (∃! φ : E ⟶ F, (toWithRationalHom σ).map φ = f) ↔
      ∀ x : X, ∀ v ∈ E.bundle.localLattice x,
        (WithRationalHom.fiberMap f).hom v ∈ F.bundle.localLattice x := by
  exact (existsUnique_toWithRationalHom_map_eq_iff_bundle f).trans
    (existsUnique_map_genericFiber_eq_iff_forall_point _)

/-- On an integral scheme of dimension at most one, a rational horizontal morphism extends
(uniquely) to a regular horizontal morphism iff it preserves codimension-one local lattices. -/
theorem existsUnique_toWithRationalHom_map_eq_iff_forall_codimensionOnePoint
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    {E F : RationalDifferenceConnection σ}
    (f : (toWithRationalHom σ).obj E ⟶ (toWithRationalHom σ).obj F) :
    (∃! φ : E ⟶ F, (toWithRationalHom σ).map φ = f) ↔
      ∀ p : CodimensionOnePoint X, ∀ v ∈ E.bundle.localLattice (p : X),
        (WithRationalHom.fiberMap f).hom v ∈ F.bundle.localLattice (p : X) :=
  (existsUnique_toWithRationalHom_map_eq_iff_forall_point f).trans <|
    (existsUnique_map_genericFiber_eq_iff_forall_point _).symm.trans
      (existsUnique_map_genericFiber_eq_iff_forall_codimensionOnePoint hX _)

private theorem existsUnique_toWithRationalHom_mapIso_eq_iff_bundle
    {E F : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F) :
    (∃! φ : E ≅ F, (toWithRationalHom σ).mapIso φ = e) ↔
      ∃! ψ : E.bundle ≅ F.bundle, (genericFiber X).mapIso ψ = WithRationalHom.fiberIso e := by
  refine ⟨fun ⟨φ, hφ, _⟩ ↦ ⟨(forgetBundle σ).mapIso φ, Iso.ext <|
      ((toWithRationalHom_map_fiberMap φ.hom).symm.trans (congrArg (fun α ↦
        WithRationalHom.fiberMap α.hom) hφ)).trans (WithRationalHom.fiberIso_hom e).symm,
    fun ψ hψ ↦ Iso.ext <| (genericFiber X).map_injective <| ((congrArg Iso.hom hψ).trans
      (WithRationalHom.fiberIso_hom e)).trans <|
      (congrArg (fun α : _ ≅ _ ↦ WithRationalHom.fiberMap α.hom) hφ).symm.trans
        (toWithRationalHom_map_fiberMap φ.hom)⟩, fun ⟨ψ, hψ, _⟩ ↦ ?_⟩
  have h1 := (congrArg Iso.hom hψ).trans (WithRationalHom.fiberIso_hom e)
  let φ : E ≅ F := isoMk ψ (comm_of_genericFiber_map_eq (E := E) (F := F) e.hom h1)
  have hφ : (toWithRationalHom σ).mapIso φ = e := Iso.ext <| WithRationalHom.hom_ext <| by
    rw [Functor.mapIso_hom]
    rw [toWithRationalHom_map_fiberMap, isoMk_hom_hom_hom]; exact h1
  exact ⟨φ, hφ, fun φ' hφ' ↦ Iso.ext <| (toWithRationalHom σ).map_injective
    (congrArg Iso.hom (hφ'.trans hφ.symm))⟩

/-- A rational horizontal isomorphism extends (uniquely) to a regular isomorphism iff its
generic-fiber map carries each local lattice of `E.bundle` onto that of `F.bundle`. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_iff_forall_point
    {E F : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F) :
    (∃! φ : E ≅ F, (toWithRationalHom σ).mapIso φ = e) ↔
      ∀ x : X,
        (E.bundle.localLattice x).map
            ((WithRationalHom.fiberMap e.hom).hom.hom.restrictScalars (X.stalkSubring x)) =
          F.bundle.localLattice x := by
  have hcrit := existsUnique_mapIso_genericFiber_eq_iff_forall_point (WithRationalHom.fiberIso e)
  rw [WithRationalHom.fiberIso_hom] at hcrit
  exact (existsUnique_toWithRationalHom_mapIso_eq_iff_bundle e).trans hcrit

/-- On an integral scheme of dimension at most one, a rational horizontal isomorphism extends
(uniquely) to a regular isomorphism iff it maps codimension-one local lattices onto target ones. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_iff_forall_codimensionOnePoint
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    {E F : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F) :
    (∃! φ : E ≅ F, (toWithRationalHom σ).mapIso φ = e) ↔
      ∀ p : CodimensionOnePoint X,
        (E.bundle.localLattice (p : X)).map
            ((WithRationalHom.fiberMap e.hom).hom.hom.restrictScalars (X.stalkSubring (p : X))) =
          F.bundle.localLattice (p : X) := by
  have hall := existsUnique_mapIso_genericFiber_eq_iff_forall_point (WithRationalHom.fiberIso e)
  have hcodim := existsUnique_mapIso_genericFiber_eq_iff_forall_codimensionOnePoint hX
    (WithRationalHom.fiberIso e)
  simp only [WithRationalHom.fiberIso_hom] at hall hcodim
  exact (existsUnique_toWithRationalHom_mapIso_eq_iff_forall_point e).trans
    (hall.symm.trans hcodim)

/-- `A⁻¹` preserves local lattices iff `Φ` sends `localLattice (σ x)` into `localLattice x`. -/
theorem connectionIso_inv_maps_localLattice_iff_frobenius
    (E : RationalDifferenceConnection σ) (x : X) :
    (∀ w ∈ ((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.bundle).localLattice x,
        E.connectionIso.inv.hom w ∈ E.bundle.localLattice x) ↔
      ∀ v ∈ E.bundle.localLattice (σ.hom x),
        E.toFrobeniusModule.obj.frobenius v ∈ E.bundle.localLattice x :=
  ⟨fun h v hv ↦ by
    rw [toFrobeniusModule_frobenius_eq]
    exact h _ ((mem_localLattice_pullback_iff σ E.bundle x _).mpr ⟨v, hv, rfl⟩),
   fun h w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := (mem_localLattice_pullback_iff σ E.bundle x w).mp hw
    exact toFrobeniusModule_frobenius_eq E v ▸ h v hv⟩

/-- `A` maps `localLattice x` into `localLattice (σ^* E) x` iff every vector in `localLattice x`
is in the `Φ`-image of `localLattice (σ x)`. -/
theorem connectionIso_maps_localLattice_iff_frobenius
    (E : RationalDifferenceConnection σ) (x : X) :
    (∀ v ∈ E.bundle.localLattice x,
        E.connectionIso.hom.hom v ∈
          ((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.bundle).localLattice x) ↔
      ∀ v ∈ E.bundle.localLattice x,
        ∃ u ∈ E.bundle.localLattice (σ.hom x), E.toFrobeniusModule.obj.frobenius u = v := by
  refine forall₂_congr fun v _ ↦ ?_
  rw [mem_localLattice_pullback_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [toFrobeniusModule_frobenius_eq]
  exact ⟨fun hu ↦ hu ▸ genericFiber_hom_inv_id_apply E.connectionIso v,
    fun hu ↦ hu ▸ (genericFiber_inv_hom_id_apply E.connectionIso _).symm⟩

/-- `A` identifies `localLattice x` with `localLattice (σ^* E) x` iff `Φ` maps
`localLattice (σ x)` onto `localLattice x`. -/
theorem connectionIso_map_localLattice_eq_iff_frobenius
    (E : RationalDifferenceConnection σ) (x : X) :
    (E.bundle.localLattice x).map
        (E.connectionIso.hom.hom.hom.restrictScalars (X.stalkSubring x)) =
      ((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.bundle).localLattice x ↔
      E.toFrobeniusModule.obj.frobenius '' (E.bundle.localLattice (σ.hom x) : Set _) =
        (E.bundle.localLattice x : Set _) := by
  have hle1 : (E.bundle.localLattice x).map
        (E.connectionIso.hom.hom.hom.restrictScalars (X.stalkSubring x)) ≤
      ((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.bundle).localLattice x ↔
      (E.bundle.localLattice x : Set _) ⊆
        E.toFrobeniusModule.obj.frobenius '' (E.bundle.localLattice (σ.hom x) : Set _) :=
    Iff.trans ⟨fun h v hv ↦ h ⟨v, hv, rfl⟩, fun h _ ⟨v, hv, hw⟩ ↦ hw ▸ h v hv⟩
      (connectionIso_maps_localLattice_iff_frobenius E x)
  have hle2 : ((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.bundle).localLattice x ≤
      (E.bundle.localLattice x).map
        (E.connectionIso.hom.hom.hom.restrictScalars (X.stalkSubring x)) ↔
      E.toFrobeniusModule.obj.frobenius '' (E.bundle.localLattice (σ.hom x) : Set _) ⊆
        (E.bundle.localLattice x : Set _) := by
    rw [Set.image_subset_iff]
    refine Iff.trans ?_ (connectionIso_inv_maps_localLattice_iff_frobenius E x)
    refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ⟨E.connectionIso.inv.hom w, h w hw,
      genericFiber_inv_hom_id_apply E.connectionIso w⟩⟩
    obtain ⟨v, hv, hv_eq⟩ := h hw
    have hinv : E.connectionIso.inv.hom w = v := by
      rw [← hv_eq]
      -- Restricting scalars leaves the underlying generic-fiber map unchanged.
      exact genericFiber_hom_inv_id_apply E.connectionIso v
    exact hinv ▸ hv
  rw [le_antisymm_iff, Set.Subset.antisymm_iff]
  exact (and_congr hle1 hle2).trans and_comm

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
