/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.RegularLocus

/-!
# Local Smith exponents of rational bundle isomorphisms

At a DVR stalk we compare the source lattice with the target lattice pulled back along the
generic isomorphism. The order of the two arguments gives multiplication by a uniformizer
exponent one in rank one. Thus negative exponents detect poles and positive exponents detect
poles of the inverse. The multiset needs no choice of local frames or uniformizer.
-/

public section

open CategoryTheory Module TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] {E F H : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj F)
    (h : (genericFiber X).obj F ≅ (genericFiber X).obj H)
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]

/-- Smith exponents of a generic isomorphism at a point with DVR local ring. -/
noncomputable def smithExponents : Multiset ℤ :=
  (modifiedLattice g x).latticeElementaryDivisors X.functionField (E.localLattice x)

theorem smithExponents_def :
    smithExponents g x =
      (modifiedLattice g x).latticeElementaryDivisors X.functionField (E.localLattice x) := (rfl)

theorem card_smithExponents :
    (smithExponents g x).card = finrank X.functionField ((genericFiber X).obj E).obj :=
  Submodule.card_latticeElementaryDivisors _ _

/-- Absence of poles at the point. -/
theorem forall_smithExponents_nonneg_iff :
    (∀ a ∈ smithExponents g x, 0 ≤ a) ↔
      Set.MapsTo g.hom.hom (E.localLattice x) (F.localLattice x) := by
  rw [smithExponents_def, Submodule.forall_latticeElementaryDivisors_nonneg_iff]
  exact forall_congr' fun v ↦ forall_congr' fun _ ↦ mem_modifiedLattice_iff g x v

/-- The Smith type is trivial precisely at points of regular invertibility. -/
theorem forall_smithExponents_eq_zero_iff :
    (∀ a ∈ smithExponents g x, a = 0) ↔
      (E.localLattice x).map (g.hom.hom.hom.restrictScalars (X.stalkSubring x)) =
        F.localLattice x := by
  rw [← Multiset.eq_replicate_card, card_smithExponents, smithExponents_def,
    Submodule.latticeElementaryDivisors_eq_replicate_zero_iff]
  simpa only [modifiedLattice_refl, Iso.refl_inv, Category.id_comp, eq_comm] using
    (map_localLattice_eq_iff_modifiedLattice_eq (Iso.refl _) g x).symm

private theorem smithExponents_trans_relative :
    (modifiedLattice (g ≪≫ h) x).latticeElementaryDivisors X.functionField
      (modifiedLattice g x) = smithExponents h x := by
  simpa only [modifiedLattice_trans, modifiedLattice_def g, Iso.toLinearMap_toLinearEquiv,
    Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map, smithExponents_def] using
    Submodule.latticeElementaryDivisors_map (modifiedLattice h x) (F.localLattice x)
      (((finiteProjectiveModules _).ι.mapIso g.symm).toLinearEquiv)

/-- Inversion negates all exponents. -/
theorem smithExponents_symm :
    smithExponents g.symm x = (smithExponents g x).map Neg.neg := by
  rw [← smithExponents_trans_relative g g.symm x, Iso.self_symm_id]
  simpa only [modifiedLattice_refl, smithExponents_def] using
    Submodule.latticeElementaryDivisors_swap (modifiedLattice g x) (E.localLattice x)

/-- Absence of poles of the inverse at the point. -/
theorem forall_smithExponents_nonpos_iff :
    (∀ a ∈ smithExponents g x, a ≤ 0) ↔
      Set.MapsTo g.inv.hom (F.localLattice x) (E.localLattice x) := by
  simpa [smithExponents_symm] using forall_smithExponents_nonneg_iff g.symm x

/-- The local sum of exponents is additive under composition. -/
theorem sum_smithExponents_trans :
    (smithExponents (g ≪≫ h) x).sum =
      (smithExponents g x).sum + (smithExponents h x).sum := by
  rw [← smithExponents_trans_relative g h x, add_comm]
  simp only [smithExponents_def, ← Submodule.lengthIndex_eq_sum_latticeElementaryDivisors]
  exact (Submodule.lengthIndex_add_lengthIndex X.functionField _ _ _).symm

/-- A change of source preserving the lattice at this point leaves the Smith type unchanged. -/
theorem smithExponents_trans_of_modifiedLattice_eq_left
    (hg : modifiedLattice g x = E.localLattice x) :
    smithExponents (g ≪≫ h) x = smithExponents h x := by
  simpa only [hg, smithExponents_def] using smithExponents_trans_relative g h x

/-- The corresponding invariance for a change of target. -/
theorem smithExponents_trans_of_modifiedLattice_eq_right
    (hh : modifiedLattice h x = F.localLattice x) :
    smithExponents (g ≪≫ h) x = smithExponents g x := by
  simp only [smithExponents_def, modifiedLattice_trans, hh, modifiedLattice_def g]

/-- On a Noetherian space the Smith type is trivial outside finitely many prime divisors. -/
theorem finite_setOf_exists_smithExponents_ne_zero [NoetherianSpace X]
    [∀ p : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk p)] :
    {p : CodimensionOnePoint X | ∃ a ∈ smithExponents g p, a ≠ 0}.Finite := by
  refine (E.finite_setOfPred_image_localLattice_ne F
    ((finiteProjectiveModules _).ι.mapIso g).toLinearEquiv).subset ?_
  rintro p ⟨a, ha, hne⟩ he
  apply hne
  apply (forall_smithExponents_eq_zero_iff g p).mpr _ a ha
  exact SetLike.coe_injective he

-- Provide the intermediate PID instance explicitly for elaboration of Ring.ordFrac.
local instance : IsNoetherianRing (X.stalkSubring x) := by
  have : IsPrincipalIdealRing (X.stalkSubring x) := inferInstance
  infer_instance

/-- In arbitrary local frames the sum is the order of the determinant of the matrix. -/
theorem sum_smithExponents_eq_log_ordFrac_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι (X.stalkSubring x) (E.localLattice x))
    (c : Basis ι (X.stalkSubring x) (F.localLattice x)) :
    (smithExponents g x).sum = WithZero.log (Ring.ordFrac (X.stalkSubring x)
      (LinearMap.toMatrix (b.extendOfIsFullLattice X.functionField)
        (c.extendOfIsFullLattice X.functionField) g.hom.hom.hom).det) := by
  have ht := Submodule.lengthIndex_map_eq_log_ordFrac_det_toMatrix X.functionField b c
    ((finiteProjectiveModules _).ι.mapIso g).toLinearEquiv
  simp only [Iso.toLinearMap_toLinearEquiv, Functor.mapIso_hom, ObjectProperty.ι_map] at ht
  -- The image of the source is the modified lattice for the inverse.
  rw [← modifiedLattice_symm, ← Submodule.neg_lengthIndex,
    Submodule.lengthIndex_eq_sum_latticeElementaryDivisors X.functionField,
    ← smithExponents_def] at ht
  rw [smithExponents_symm, Multiset.sum_map_neg, neg_neg, Multiset.map_id'] at ht
  exact ht

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
