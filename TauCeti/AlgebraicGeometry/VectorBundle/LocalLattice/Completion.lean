/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Completion
public import TauCeti.RingTheory.AdicCompletion.Finite
public import TauCeti.RingTheory.AdicCompletion.Flat.Basic
public import TauCeti.RingTheory.AdicCompletion.Submodule

/-!
# Completed local lattices of vector bundles

On an integral scheme, extend the generic fiber by scalars to the completed local ring.
When the stalk completion is flat the span of the local lattice identifies with its adic completion.
Since the maximal ideal is the Jacobson radical, flatness implies faithful flatness here.
Thus the completed lattice detects inclusion and equality of lattice images.
In dimension at most one, flat completions at
codimension-one points detect whether generic maps and isomorphisms extend. The flatness
hypothesis holds in particular on locally Noetherian schemes.
-/

public section

open CategoryTheory
open scoped AlgebraicGeometry TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] (E : FiniteLocallyFreeSheaf X) (x : X)

/-- The span of the local lattice in the scalar extension of the generic fiber. -/
noncomputable def completedLocalLattice :
    Submodule (X.completedStalkSubring x)
      (X.completedStalkSubring x ⊗[X.stalkSubring x] ((genericFiber X).obj E).obj) :=
  (E.localLattice x).baseChange _

theorem completedLocalLattice_def :
    E.completedLocalLattice x = (E.localLattice x).baseChange (X.completedStalkSubring x) :=
  (rfl)

/-- A scalar multiple of a local vector belongs to the completed lattice. -/
theorem tmul_mem_completedLocalLattice (a : X.completedStalkSubring x)
    {v : ((genericFiber X).obj E).obj} (hv : v ∈ E.localLattice x) :
    a ⊗ₜ[X.stalkSubring x] v ∈ E.completedLocalLattice x := by
  rw [completedLocalLattice_def]
  exact Submodule.tmul_mem_baseChange_of_mem a hv

section Comparison

variable [Module.Flat (X.stalkSubring x) (X.completedStalkSubring x)]

/-- When the stalk completion is flat, the completed lattice is canonically the adic completion of
the original lattice. -/
noncomputable def completedLocalLatticeEquiv :
    AdicCompletion (IsLocalRing.maximalIdeal (X.stalkSubring x)) (E.localLattice x) ≃ₗ[
      X.completedStalkSubring x] E.completedLocalLattice x := by
  have := Submodule.IsLattice.finite X.functionField (E.localLattice x)
  exact (E.localLattice x).adicCompletionEquivBaseChange _
    (AdicCompletion.ofTensorProduct_bijective_of_finite_projective _ _)

variable {E} {F : FiniteLocallyFreeSheaf X}

@[simp]
theorem coe_completedLocalLatticeEquiv_of (v : E.localLattice x) :
    (E.completedLocalLatticeEquiv x (AdicCompletion.of _ _ v) :
      X.completedStalkSubring x ⊗[X.stalkSubring x] ((genericFiber X).obj E).obj) =
        1 ⊗ₜ[X.stalkSubring x] v.val := by
  have := Submodule.IsLattice.finite X.functionField (E.localLattice x)
  exact Submodule.coe_adicCompletionEquivBaseChange_of _ _
    (AdicCompletion.ofTensorProduct_bijective_of_finite_projective _ _) v

/-- The comparison intertwines completion of a lattice map with scalar extension. -/
theorem coe_completedLocalLatticeEquiv_map
    (f : ((genericFiber X).obj E).obj →ₗ[X.stalkSubring x] ((genericFiber X).obj F).obj)
    (h : ∀ v ∈ E.localLattice x, f v ∈ F.localLattice x)
    (z : AdicCompletion (IsLocalRing.maximalIdeal (X.stalkSubring x)) (E.localLattice x)) :
    (F.completedLocalLatticeEquiv x (AdicCompletion.map _ (f.restrict h) z)).val =
      f.baseChange (X.completedStalkSubring x) (E.completedLocalLatticeEquiv x z) := by
  have := Submodule.IsLattice.finite X.functionField (E.localLattice x)
  have := Submodule.IsLattice.finite X.functionField (F.localLattice x)
  exact Submodule.coe_adicCompletionEquivBaseChange_map _ _
    (AdicCompletion.ofTensorProduct_bijective_of_finite_projective _ _)
    (AdicCompletion.ofTensorProduct_bijective_of_finite_projective _ _) f h z

/-- When completion is flat at `x`, a generic map carries one completed lattice
into the other exactly when it preserves the original lattices. -/
theorem map_completedLocalLattice_le_iff
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F) :
    (E.completedLocalLattice x).map
      ((f.hom.hom.restrictScalars (X.stalkSubring x)).baseChange (X.completedStalkSubring x)) ≤
        F.completedLocalLattice x ↔ ∀ v ∈ E.localLattice x, f.hom v ∈ F.localLattice x := by
  have := AdicCompletion.faithfullyFlat_of_le_jacobson
    (IsLocalRing.ringJacobson_eq_maximalIdeal (X.stalkSubring x)).ge
  rw [completedLocalLattice_def, completedLocalLattice_def]
  rw [← Submodule.baseChange_map, Submodule.baseChange_le_iff, Submodule.map_le_iff_le_comap]
  -- Restricting scalars leaves the underlying function unchanged.
  rfl

/-- When completion is flat at `x`, equality of the image with the target lattice
can be tested after completion. -/
theorem map_completedLocalLattice_eq_iff
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F) :
    (E.completedLocalLattice x).map
      ((f.hom.hom.restrictScalars (X.stalkSubring x)).baseChange (X.completedStalkSubring x)) =
        F.completedLocalLattice x ↔
      (E.localLattice x).map (f.hom.hom.restrictScalars (X.stalkSubring x)) = F.localLattice x := by
  have := AdicCompletion.faithfullyFlat_of_le_jacobson
    (IsLocalRing.ringJacobson_eq_maximalIdeal (X.stalkSubring x)).ge
  rw [completedLocalLattice_def, completedLocalLattice_def]
  rw [← Submodule.baseChange_map, Submodule.baseChange_inj]

end Comparison

section Extension

variable {E} {F : FiniteLocallyFreeSheaf X} [∀ p : CodimensionOnePoint X,
    Module.Flat (X.stalkSubring p) (X.completedStalkSubring p)]
  (hX : ∀ y : X, Order.coheight y ≤ 1)

include hX

/-- On an integral scheme of dimension at most one with flat completions at
codimension-one points, a generic map extends uniquely iff it carries the completed
source lattice into the completed target lattice at every such point. -/
theorem existsUnique_genericFiber_map_eq_iff_map_completedLocalLattice_le
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F) :
    (∃! φ : E ⟶ F, (genericFiber X).map φ = f) ↔
      ∀ p : CodimensionOnePoint X,
        (E.completedLocalLattice p).map
          ((f.hom.hom.restrictScalars (X.stalkSubring p)).baseChange (X.completedStalkSubring p)) ≤
            F.completedLocalLattice p := by
  rw [existsUnique_genericFiber_map_eq_iff_forall_codimensionOnePoint hX]
  exact forall_congr' fun p ↦ (map_completedLocalLattice_le_iff p f).symm

/-- On an integral scheme of dimension at most one with flat completions at
codimension-one points, a generic isomorphism extends uniquely iff it identifies
the completed lattices at all such points. -/
theorem existsUnique_genericFiber_mapIso_eq_iff_map_completedLocalLattice_eq
    (e : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    (∃! φ : E ≅ F, (genericFiber X).mapIso φ = e) ↔
      ∀ p : CodimensionOnePoint X,
        (E.completedLocalLattice p).map
          ((e.hom.hom.hom.restrictScalars (X.stalkSubring p)).baseChange
            (X.completedStalkSubring p)) = F.completedLocalLattice p := by
  rw [existsUnique_genericFiber_mapIso_eq_iff_forall_codimensionOnePoint hX]
  exact forall_congr' fun p ↦ (map_completedLocalLattice_eq_iff p e.hom).symm

end Extension

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
