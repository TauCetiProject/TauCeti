/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Modification
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Orbit
import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Gluing

/-!
# Regularizing a difference connection along finite orbit segments

A change of bundle supported on a set of points regularizes the connection there
when the new connection identifies its source and target lattices at each of those
points. In the original generic fiber this amounts to transporting the prescribed
lattices by the semilinear Frobenius.

On a Noetherian integral curve one can make such a change on any finite set
containing no complete orbit. The rational comparison between any two solutions
extends to a unique regular horizontal isomorphism.
-/

public section

open CategoryTheory TopologicalSpace Filter
open scoped AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}

/-- A rational horizontal isomorphism transports the Frobenius image of a local
lattice into the original generic fiber. -/
theorem image_frobenius_modifiedLattice {A B : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B) (x : X) :
    A.toFrobeniusModule.obj.frobenius ''
        (modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x) : Set _) =
      (WithRationalHom.fiberIso e).inv.hom '' (modifiedLattice B.connectionIso x : Set _) := by
  have he : ⇑A.toFrobeniusModule.obj.frobenius ∘ (WithRationalHom.fiberIso e).inv.hom =
      (WithRationalHom.fiberIso e).inv.hom ∘ B.toFrobeniusModule.obj.frobenius := by
    rw [WithRationalHom.fiberIso_inv, WithRationalHom.fiberMap_hom]
    exact funext fun v ↦ (FrobeniusModuleCat.map_frobenius e.inv.hom.hom v).symm
  rw [modifiedLattice_def, Submodule.map_coe, LinearMap.coe_restrictScalars,
    ← Set.image_comp, he, Set.image_comp, image_frobenius_localLattice]

variable {A B C : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B)

/-- At a regular point the new lattice is the Frobenius image of the new lattice
at its successor. This condition is also sufficient. -/
theorem modifiedLattice_connectionIso_eq_iff (x : X) :
    modifiedLattice B.connectionIso x = B.bundle.localLattice x ↔
      A.toFrobeniusModule.obj.frobenius ''
          (modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x) : Set _) =
        (modifiedLattice (WithRationalHom.fiberIso e) x : Set _) := by
  let u := WithRationalHom.fiberIso e
  have hi : Function.LeftInverse u.hom.hom u.inv.hom := Iso.inv_hom_id_apply u
  rw [image_frobenius_modifiedLattice, modifiedLattice_def (WithRationalHom.fiberIso e),
    Submodule.map_coe, LinearMap.coe_restrictScalars, hi.injective.image_injective.eq_iff,
    SetLike.coe_set_eq]

/-- A rational horizontal isomorphism which leaves the lattices outside `s`
unchanged and makes the target connection regular and invertible on `s`. -/
def RegularizesOn (s : Set X) : Prop :=
  (∀ x ∉ s, modifiedLattice (WithRationalHom.fiberIso e) x = A.bundle.localLattice x) ∧
  ∀ x ∈ s, modifiedLattice B.connectionIso x = B.bundle.localLattice x

variable {e} {s t : Set X}

/-- A subsequent change preserves the first regularization if it leaves the
successor of each point still relying on that regularization unchanged. -/
theorem RegularizesOn.trans {f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C}
    (he : RegularizesOn e s) (hf : RegularizesOn f t)
    (h : ∀ x ∈ s, x ∉ t → σ.hom x ∉ t) : RegularizesOn (e ≪≫ f) (s ∪ t) := by
  constructor
  · intro x hx
    rw [WithRationalHom.fiberIso_trans, modifiedLattice_trans,
      hf.1 x (fun ht ↦ hx (.inr ht)), ← modifiedLattice_def, he.1 x (fun hs ↦ hx (.inl hs))]
  intro x hx
  by_cases ht : x ∈ t
  · exact hf.2 x ht
  have hs := hx.resolve_right ht
  rw [modifiedLattice_connectionIso_eq_iff f, hf.1 _ (h x hs ht), hf.1 x ht,
    image_frobenius_localLattice, he.2 x hs]

/-- If the successor is outside the support of the modification, the only
possible lattice at a point of regularization is the inverse image under the
original connection of the local lattice of the pullback. -/
theorem RegularizesOn.modifiedLattice_eq_of_notMem
    (he : RegularizesOn e s) {x : X} (hx : x ∈ s) (hn : σ.hom x ∉ s) :
    modifiedLattice (WithRationalHom.fiberIso e) x = modifiedLattice A.connectionIso x := by
  have h := (modifiedLattice_connectionIso_eq_iff e x).mp (he.2 x hx)
  rw [he.1 _ hn, image_frobenius_localLattice] at h
  exact SetLike.coe_injective h.symm

/-- The rational comparison of two regularizations extends uniquely to a regular
horizontal isomorphism if each periodic orbit leaves the support. The support may
contain entire infinite orbits. -/
theorem RegularizesOn.existsUnique_mapIso [NoetherianSpace X]
    {f : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj C}
    (he : RegularizesOn e s) (hf : RegularizesOn f s)
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    (hexit : ∀ p ∈ Function.periodicPts (CodimensionOnePoint.isoCongr σ),
      ∃ n : ℕ, ((CodimensionOnePoint.isoCongr σ)^[n] p : X) ∉ s) :
    ∃! φ : B ≅ C, (toWithRationalHom σ).mapIso φ = e.symm ≪≫ f := by
  let S := {p : CodimensionOnePoint X | (p : X) ∉ s}
  apply (existsUnique_toWithRationalHom_mapIso_eq_iff_forall_mem (S := S)
    hexit hX (e.symm ≪≫ f) ?_ ?_).mpr
  · intro p hp
    rw [← WithRationalHom.fiberIso_hom, WithRationalHom.fiberIso_trans,
      WithRationalHom.fiberIso_symm]
    exact (map_localLattice_eq_iff_modifiedLattice_eq
      (WithRationalHom.fiberIso e) (WithRationalHom.fiberIso f) p).mpr
      ((he.1 p hp).trans (hf.1 p hp).symm)
  · intro p hp
    rw [image_frobenius_localLattice, he.2 p (not_not.mp hp)]
  · intro p hp
    rw [image_frobenius_localLattice, hf.2 p (not_not.mp hp)]

variable (A) [NoetherianSpace X]

/-- At a nonfixed point one change suffices. Glue the inverse image lattice at
that point and retain the original bundle lattices everywhere else. -/
theorem exists_regularizesOn_singleton (hX : topologicalKrullDim X ≤ 1) (a : X)
    (ha : σ.hom a ≠ a) :
    ∃ (B : RationalDifferenceConnection σ)
      (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B),
      RegularizesOn e {a} := by
  classical
  let M := modifiedLattice A.connectionIso a
  let L := Function.update A.bundle.localLattice a M
  have : Module.Free (X.stalkSubring a) M := by
    unfold M
    rw [modifiedLattice_eq_modelLattice]
    infer_instance
  have hf : ∀ x : X, Module.Free (X.stalkSubring x) (L x) :=
    (Function.forall_update_iff A.bundle.localLattice
      (fun x N ↦ Module.Free (X.stalkSubring x) N)).mpr
      ⟨inferInstance, fun _ _ ↦ inferInstance⟩
  have hl : ∀ x, (L x).IsFullLattice X.functionField :=
    (Function.forall_update_iff A.bundle.localLattice
      (fun _ N ↦ N.IsFullLattice X.functionField)).mpr
      ⟨inferInstance, fun _ _ ↦ inferInstance⟩
  obtain ⟨F, f, h⟩ := exists_forall_modelLattice_eq_of_eventually_eq L A.bundle
    (LinearEquiv.refl _ _) hX (by
      filter_upwards [eventually_cofinite_ne a] with x hx
      rw [modelLattice_refl]
      exact Function.update_of_ne hx _ _)
  let g : (genericFiber X).obj A.bundle ≅ (genericFiber X).obj F :=
    (finiteProjectiveModules _).isoMk f.symm.toModuleIso
  have hg' (x : X) : modifiedLattice g x = L x := by
    rw [modifiedLattice_eq_modelLattice]
    exact h x
  let e := A.modifyIso g
  have hg (x : X) : modifiedLattice (WithRationalHom.fiberIso e) x = L x := by
    rw [show WithRationalHom.fiberIso e = g from A.fiberIso_modifyIso g]
    exact hg' x
  refine ⟨_, e, fun x hx ↦ (hg x).trans (Function.update_of_ne hx _ _), ?_⟩
  rintro x (rfl : x = a)
  rw [modifiedLattice_connectionIso_eq_iff e, hg, hg]
  simp only [L, Function.update_of_ne ha, Function.update_self]
  exact A.image_frobenius_localLattice x

/-- Regularize a finite set containing no complete orbit, even when it contains
adjacent points. Start at an exit, then work backwards along the orbit segments. -/
theorem exists_regularizesOn (A : RationalDifferenceConnection σ)
    (hX : topologicalKrullDim X ≤ 1) (s : Set X) (hs : s.Finite)
    (hexit : ∀ t ⊆ s, t.Nonempty → ∃ x ∈ t, σ.hom x ∉ t) :
    ∃ (B : RationalDifferenceConnection σ)
      (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B),
      RegularizesOn e s := by
  by_cases hn : s.Nonempty
  · obtain ⟨x, hx, hout⟩ := hexit s (Set.Subset.refl s) hn
    obtain ⟨B, e, he⟩ := A.exists_regularizesOn_singleton hX x
      (fun h ↦ hout (h.symm ▸ hx))
    obtain ⟨C, f, hf⟩ := exists_regularizesOn B hX (s \ {x}) hs.sdiff
      (fun t ht ↦ hexit t (ht.trans Set.sdiff_subset))
    have h := he.trans hf (by
      rintro y (rfl : y = x) _ hy
      exact hout hy.1)
    rw [Set.singleton_union, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx] at h
    exact ⟨C, e ≪≫ f, h⟩
  refine ⟨A, Iso.refl _, fun x _ ↦ ?_, fun x hx ↦ (hn ⟨x, hx⟩).elim⟩
  rw [WithRationalHom.fiberIso_refl, modifiedLattice_refl]
termination_by s.ncard
decreasing_by exact Set.ncard_sdiff_singleton_lt_of_mem hx hs

/-- If every periodic orbit leaves the support, the two orders of
regularizing in stages give the same model up to a unique horizontal comparison.
A second stage must not change the successor of a point regularized only in
the first stage. -/
theorem RegularizesOn.existsUnique_mapIso_trans
    {A B C D E : RationalDifferenceConnection σ}
    {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B}
    {f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C}
    {g : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj D}
    {h : (toWithRationalHom σ).obj D ≅ (toWithRationalHom σ).obj E}
    (he : RegularizesOn e s) (hf : RegularizesOn f t)
    (hg : RegularizesOn g t) (hh : RegularizesOn h s)
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    (hst : ∀ x ∈ s, x ∉ t → σ.hom x ∉ t) (hts : ∀ x ∈ t, x ∉ s → σ.hom x ∉ s)
    (hexit : ∀ p ∈ Function.periodicPts (CodimensionOnePoint.isoCongr σ),
      ∃ n : ℕ, ((CodimensionOnePoint.isoCongr σ)^[n] p : X) ∉ s ∪ t) :
    ∃! φ : C ≅ E, (toWithRationalHom σ).mapIso φ = (e ≪≫ f).symm ≪≫ (g ≪≫ h) := by
  have hgh := hg.trans hh hts
  rw [Set.union_comm] at hgh
  exact (he.trans hf hst).existsUnique_mapIso hgh hX hexit

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
