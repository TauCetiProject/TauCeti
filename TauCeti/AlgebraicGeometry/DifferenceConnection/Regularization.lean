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

variable {A B C : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B)

/-- A rational horizontal isomorphism which leaves the lattices outside `s`
unchanged and makes the target connection regular and invertible on `s`. -/
def RegularizesOn (s : Set X) : Prop :=
  (∀ x ∉ s, modifiedLattice (WithRationalHom.fiberIso e) x = A.bundle.localLattice x) ∧
  ∀ x ∈ s, modifiedLattice B.connectionIso x = B.bundle.localLattice x

/-- A change regularizes on `s` exactly when it preserves the lattices off `s`
and the new connection identifies the local lattices with their pullbacks on `s`. -/
theorem regularizesOn_def (s : Set X) :
    RegularizesOn e s ↔
      (∀ x ∉ s, modifiedLattice (WithRationalHom.fiberIso e) x = A.bundle.localLattice x) ∧
      ∀ x ∈ s, modifiedLattice B.connectionIso x = B.bundle.localLattice x :=
  Iff.rfl

variable {e} {s t : Set X}

/-- The identity regularizes exactly the sets where the connection is already regular
and invertible. -/
@[simp] theorem regularizesOn_refl_iff :
    RegularizesOn (Iso.refl ((toWithRationalHom σ).obj A)) s ↔
      ∀ x ∈ s, modifiedLattice A.connectionIso x = A.bundle.localLattice x := by
  simp only [regularizesOn_def, WithRationalHom.fiberIso_refl, modifiedLattice_refl,
    implies_true, true_and]

/-- Regularity with regular inverse is unchanged if neither the point nor its successor
belongs to the support of the regularization. -/
theorem RegularizesOn.modifiedLattice_connectionIso_eq_iff_of_notMem
    (he : RegularizesOn e s) {x : X} (hx : x ∉ s) (hn : σ.hom x ∉ s) :
    modifiedLattice B.connectionIso x = B.bundle.localLattice x ↔
      modifiedLattice A.connectionIso x = A.bundle.localLattice x := by
  rw [modifiedLattice_connectionIso_eq_iff e, he.1 _ hn, he.1 _ hx,
    image_frobenius_localLattice, SetLike.coe_set_eq]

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
  exact (hf.modifiedLattice_connectionIso_eq_iff_of_notMem ht (h x hs ht)).mpr (he.2 x hs)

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

/-- If each successor leaves the support, the regularization is unique over the source
on any integral scheme. -/
theorem RegularizesOn.existsUnique_mapIso_of_forall_notMem
    {f : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj C}
    (he : RegularizesOn e s) (hf : RegularizesOn f s) (hs : ∀ x ∈ s, σ.hom x ∉ s) :
    ∃! φ : B ≅ C, (toWithRationalHom σ).mapIso φ = e.symm ≪≫ f :=
  (Iso.existsUnique_toWithRationalHom_mapIso_eq_iff_forall_modifiedLattice_eq e f).mpr fun x ↦ by
    by_cases hx : x ∈ s
    · exact (he.modifiedLattice_eq_of_notMem hx (hs x hx)).trans
        (hf.modifiedLattice_eq_of_notMem hx (hs x hx)).symm
    exact (he.1 x hx).trans (hf.1 x hx).symm

variable (A) [NoetherianSpace X]

/-- On a Noetherian integral scheme of dimension at most one, a free full lattice at
one point can be realized by a rational change leaving all other lattices unchanged. -/
theorem exists_modifiedLattice_eq_of_isFullLattice (hX : topologicalKrullDim X ≤ 1) (a : X)
    (M : Submodule (X.stalkSubring a) ((genericFiber X).obj A.bundle).obj)
    [Module.Free (X.stalkSubring a) M] [M.IsFullLattice X.functionField] :
    ∃ (B : RationalDifferenceConnection σ)
      (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B),
      modifiedLattice (WithRationalHom.fiberIso e) a = M ∧
      ∀ x ≠ a, modifiedLattice (WithRationalHom.fiberIso e) x = A.bundle.localLattice x := by
  classical
  let L := Function.update A.bundle.localLattice a M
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
    have he : ((finiteProjectiveModules _).ι.mapIso g.symm).toLinearEquiv = f := by
      ext v
      simp [g, Iso.toLinearEquiv_apply, ObjectProperty.ι_map]
    rw [modifiedLattice_eq_modelLattice, he, h x]
  refine ⟨_, A.modifyIso g, ?_⟩
  rw [fiberIso_modifyIso]
  exact ⟨(hg' a).trans (Function.update_self ..),
    fun x hx ↦ (hg' x).trans (Function.update_of_ne hx _ _)⟩

/-- At a nonfixed point one change suffices. Glue the inverse image lattice at
that point and retain the original bundle lattices everywhere else. -/
theorem exists_regularizesOn_singleton (hX : topologicalKrullDim X ≤ 1) (a : X)
    (ha : σ.hom a ≠ a) :
    ∃ (B : RationalDifferenceConnection σ)
      (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B),
      RegularizesOn e {a} := by
  let M := modifiedLattice A.connectionIso a
  have : Module.Free (X.stalkSubring a) M := by
    unfold M
    rw [modifiedLattice_eq_modelLattice]
    infer_instance
  obtain ⟨B, e, hon, hoff⟩ := A.exists_modifiedLattice_eq_of_isFullLattice hX a M
  refine ⟨B, e, fun x hx ↦ hoff x hx, ?_⟩
  rintro x (rfl : x = a)
  rw [modifiedLattice_connectionIso_eq_iff e, hoff _ ha, hon]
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
  exact ⟨A, Iso.refl _, regularizesOn_refl_iff.mpr fun x hx ↦ (hn ⟨x, hx⟩).elim⟩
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
