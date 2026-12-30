/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.LocalLattice
import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.RegularLocus
import TauCeti.Dynamics.PeriodicPts.Finite

/-!
# Extending rational horizontal maps along orbits

A horizontal map that preserves the lattice at `σ x` also preserves it at `x` if the source
connection and the inverse target connection are regular at `x`. Hence to check extension on
a Noetherian integral curve it suffices to test the poles of these two maps and one point
on each periodic orbit. For an isomorphism we test both directions.

Indeed the remaining poles would form a finite forward invariant set disjoint from the
test points. The shift acts injectively on this set, so every point in it is periodic.
-/

public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
  {E F : RationalDifferenceConnection σ}

/-- Pull regularity of a rational horizontal map back one step along the orbit.
Only surjectivity on the source lattice and preservation of the target lattice are needed. -/
theorem mapsTo_localLattice_of_mapsTo_shift
    (f : (toWithRationalHom σ).obj E ⟶ (toWithRationalHom σ).obj F) (x : X)
    (hE : Set.SurjOn E.toFrobeniusModule.obj.frobenius
      (E.bundle.localLattice (σ.hom x)) (E.bundle.localLattice x))
    (hF : Set.MapsTo F.toFrobeniusModule.obj.frobenius
      (F.bundle.localLattice (σ.hom x)) (F.bundle.localLattice x))
    (hf : ∀ v ∈ E.bundle.localLattice (σ.hom x),
      (WithRationalHom.fiberMap f).hom v ∈ F.bundle.localLattice (σ.hom x)) :
    ∀ v ∈ E.bundle.localLattice x,
      (WithRationalHom.fiberMap f).hom v ∈ F.bundle.localLattice x := by
  let φ : ((genericFiber X).obj E.bundle).obj → ((genericFiber X).obj F.bundle).obj :=
    (WithRationalHom.fiberMap f).hom
  have h : Function.Semiconj φ E.toFrobeniusModule.obj.frobenius
      F.toFrobeniusModule.obj.frobenius := by
    unfold φ
    rw [WithRationalHom.fiberMap_hom]
    exact FrobeniusModuleCat.map_frobenius f.hom.hom
  have hf' : Set.MapsTo φ (E.bundle.localLattice (σ.hom x)) (F.bundle.localLattice (σ.hom x)) :=
    fun {_} hv ↦ hf _ hv
  exact fun _ hv ↦ (h.mapsTo_image_right hf').mono hE hF.image_subset hv

variable [NoetherianSpace X] {S : Set (CodimensionOnePoint X)}
  (hS : ∀ p ∈ Function.periodicPts (CodimensionOnePoint.isoCongr σ),
    ∃ n : ℕ, (CodimensionOnePoint.isoCongr σ)^[n] p ∈ S)

include hS in
/-- Propagate lattice preservation from a set meeting every periodic orbit and containing
the poles of the source connection and the inverse of the target connection. This works
in arbitrary dimension at codimension-one points. -/
theorem mapsTo_localLattice_of_forall_mem
    (f : (toWithRationalHom σ).obj E ⟶ (toWithRationalHom σ).obj F)
    (hE : ∀ p : CodimensionOnePoint X, p ∉ S → Set.SurjOn E.toFrobeniusModule.obj.frobenius
      (E.bundle.localLattice (σ.hom p)) (E.bundle.localLattice p))
    (hF : ∀ p : CodimensionOnePoint X, p ∉ S → Set.MapsTo F.toFrobeniusModule.obj.frobenius
      (F.bundle.localLattice (σ.hom p)) (F.bundle.localLattice p))
    (h : ∀ p ∈ S, ∀ v ∈ E.bundle.localLattice p,
      (WithRationalHom.fiberMap f).hom v ∈ F.bundle.localLattice p)
    (p : CodimensionOnePoint X) :
    ∀ v ∈ E.bundle.localLattice p,
      (WithRationalHom.fiberMap f).hom v ∈ F.bundle.localLattice p := by
  let T := {x : CodimensionOnePoint X | ¬ ∀ v ∈ E.bundle.localLattice x,
    (WithRationalHom.fiberMap f).hom v ∈ F.bundle.localLattice x}
  have hT : T.Finite := E.bundle.finite_setOfPred_not_mapsTo_localLattice F.bundle
    (WithRationalHom.fiberMap f).hom.hom
  let e := CodimensionOnePoint.isoCongr σ
  have hd : ∀ x ∈ T, x ∉ S := fun x hx hs ↦ hx (h x hs)
  have he : Set.MapsTo e T T := by
    intro x hx hfx
    dsimp only [e] at hfx
    rw [CodimensionOnePoint.coe_isoCongr_apply] at hfx
    exact hx (mapsTo_localLattice_of_mapsTo_shift f x (hE x (hd x hx)) (hF x (hd x hx)) hfx)
  suffices p ∉ T from not_not.mp this
  intro hp
  obtain ⟨n, hn⟩ := hS p (he.mem_periodicPts hT e.injective.injOn hp)
  exact hd _ (he.iterate n hp) hn

include hS in
/-- On a Noetherian integral scheme of dimension at most one, a rational horizontal
morphism extends uniquely to a regular one iff it preserves the lattices on `S`. The set
must meet every periodic orbit of codimension-one points and contain the poles of the
source connection and the inverse target connection. -/
theorem existsUnique_toWithRationalHom_map_eq_iff_forall_mem
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    (f : (toWithRationalHom σ).obj E ⟶ (toWithRationalHom σ).obj F)
    (hE : ∀ p : CodimensionOnePoint X, p ∉ S → Set.SurjOn E.toFrobeniusModule.obj.frobenius
      (E.bundle.localLattice (σ.hom p)) (E.bundle.localLattice p))
    (hF : ∀ p : CodimensionOnePoint X, p ∉ S → Set.MapsTo F.toFrobeniusModule.obj.frobenius
      (F.bundle.localLattice (σ.hom p)) (F.bundle.localLattice p)) :
    (∃! φ : E ⟶ F, (toWithRationalHom σ).map φ = f) ↔
      ∀ p ∈ S, ∀ v ∈ E.bundle.localLattice p,
        (WithRationalHom.fiberMap f).hom v ∈ F.bundle.localLattice p := by
  rw [existsUnique_toWithRationalHom_map_eq_iff_forall_codimensionOnePoint hX]
  exact ⟨fun h p _ ↦ h p, mapsTo_localLattice_of_forall_mem hS f hE hF⟩

include hS in
/-- On a Noetherian integral scheme of dimension at most one, a rational horizontal
isomorphism extends uniquely to a regular isomorphism iff it identifies the lattices
at each point of `S`. The set must contain the singular points of both connections and
meet every periodic orbit of codimension-one points. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_iff_forall_mem
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F)
    (hE : ∀ p : CodimensionOnePoint X, p ∉ S → E.toFrobeniusModule.obj.frobenius ''
      (E.bundle.localLattice (σ.hom p) : Set _) = E.bundle.localLattice p)
    (hF : ∀ p : CodimensionOnePoint X, p ∉ S → F.toFrobeniusModule.obj.frobenius ''
      (F.bundle.localLattice (σ.hom p) : Set _) = F.bundle.localLattice p) :
    (∃! φ : E ≅ F, (toWithRationalHom σ).mapIso φ = e) ↔
      ∀ p ∈ S, (E.bundle.localLattice p).map
        ((WithRationalHom.fiberMap e.hom).hom.hom.restrictScalars (X.stalkSubring p)) =
          F.bundle.localLattice p := by
  rw [existsUnique_toWithRationalHom_mapIso_eq_iff_forall_codimensionOnePoint hX]
  refine ⟨fun h p _ ↦ h p, ?_⟩
  simp only [Set.image_eq_iff_surjOn_mapsTo] at hE hF
  have he (x : CodimensionOnePoint X) := ModuleCat.fullSubcategory_map_submodule_eq_iff
    (WithRationalHom.fiberIso e) (E.bundle.localLattice x) (F.bundle.localLattice x)
  simp only [WithRationalHom.fiberIso_hom, WithRationalHom.fiberIso_inv] at he
  intro h p
  have hboth (x) (hx : x ∈ S) := (he x).mp (h x hx)
  apply (he p).mpr
  exact ⟨mapsTo_localLattice_of_forall_mem hS e.hom
      (fun x hx ↦ (hE x hx).1) (fun x hx ↦ (hF x hx).2) (fun x hx ↦ (hboth x hx).1) p,
    mapsTo_localLattice_of_forall_mem hS e.inv
      (fun x hx ↦ (hF x hx).1) (fun x hx ↦ (hE x hx).2) (fun x hx ↦ (hboth x hx).2) p⟩

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
